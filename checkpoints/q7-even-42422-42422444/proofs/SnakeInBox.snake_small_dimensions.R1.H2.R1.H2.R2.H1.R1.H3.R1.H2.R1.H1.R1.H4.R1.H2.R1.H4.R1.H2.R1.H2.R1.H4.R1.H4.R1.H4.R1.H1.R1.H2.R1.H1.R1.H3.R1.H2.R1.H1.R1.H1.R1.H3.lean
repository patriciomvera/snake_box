import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s24438 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8633913994989921583156) (lf 155653) (lf 155653)) (node (lf 7449600047) (lf 6493974571253223391252) (lf 7449600047) (lf 7449600047)) (lf 1794139) (lf 3178801)) (node (node (lf 46732801155093) (lf 117660227125306) (lf 46732801155093) (lf 46732801155093)) (node (lf 34638576050203) (lf 1044931877553078320) (lf 34638576050203) (lf 34638576050203)) (lf 1876069) (lf 3506539)) (node (node (lf 120407060603027) (lf 119860995244116) (lf 120407060603027) (lf 120407060603027)) (lf 40136939708425) (lf 7584194667) (lf 100065759117336)) (node (node (lf 88253503491431971867082756) (lf 936836691678330912) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 16107962577) (lf 1684411688424226870) (lf 8855464061865049227292))) (node (node (node (lf 9463472261) (lf 8634031088580233429044) (lf 9463472261) (lf 9463472261)) (node (lf 3959857203) (lf 7674737329858134196246) (lf 3959857203) (lf 3959857203)) (lf 6510321741) (lf 3547567)) (node (node (lf 117108525670533) (lf 1008918473160097864) (lf 117108525670533) (lf 117108525670533)) (node (lf 499757) (lf 8560262132181328658494) (lf 499757) (lf 499757)) (lf 1900773) (lf 3252619)) (node (node (lf 85837127663781805736230924) (lf 123159664394326) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (lf 57730333745161) (lf 140203907735787) (lf 128653061865496)) (node (node (lf 3288670245) (lf 972886379418288198) (lf 3288670245) (lf 3288670245)) (lf 48933972254741) (lf 14020074998952721350716) (lf 8265096200508301541416))) (node (node (node (lf 1155085) (lf 128654940913716) (lf 1155085) (lf 1155085)) (node (lf 3557072917) (lf 8191210140623480274976) (lf 3557072917) (lf 3557072917)) (lf 17114587355) (lf 3359063)) (node (node (lf 118209782161559) (lf 14630469704) (lf 118209782161559) (lf 118209782161559)) (node (lf 4228259873) (lf 8191327255104513048646) (lf 4228259873) (lf 4228259873)) (lf 9076870067985174806694) (lf 1053928081825431563)) (node (node (lf 1826967) (lf 17047437402) (lf 1826967) (lf 1826967)) (lf 1679437) (lf 16175194345) (lf 98966515908636)) (node (node (lf 102815948431523) (lf 7305631303900850290696) (lf 102815948431523) (lf 102815948431523)) (lf 103367511432038939215151126) (lf 3383707) (lf 1144014372453400620))) (node (node (node (lf 2214731789) (lf 128655075131446) (lf 2214731789) (lf 2214731789)) (node (lf 855784546461073558) (lf 1044957166320730148) (lf 855784546461073558) (lf 855784546461073558)) (lf 15101206689) (lf 3490145)) (node (node (lf 88520954929289) (lf 8265123241897275113548) (lf 88520954929289) (lf 88520954929289)) (lf 55530505183301) (lf 131957033582760) (lf 1008922871206674443)) (node (node (lf 2617548835) (lf 131956831289446) (lf 2617548835) (lf 2617548835)) (lf 5436465223) (lf 679987) (lf 7822338307344378200092)) (node (node (lf 26941055082509) (lf 1044909887320522760) (lf 26941055082509) (lf 26941055082509)) (lf 53332287348809) (lf 3440925) (lf 119858310889516)))) (node (node (node (node (lf 1204357) (lf 954862082686779444) (lf 1204357) (lf 1204357)) (node (lf 3288703017) (lf 8191075026037589147668) (lf 3288703017) (lf 3288703017)) (lf 104576584816600607743361050) (lf 3522869)) (node (node (lf 99516071190675) (lf 8412724206189379584058) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178115550791936065562) (lf 8560226095687728234544) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 59930430971973) (lf 3408241)) (node (node (lf 120409073868947) (lf 1144037464882282580) (lf 120409073868947) (lf 120409073868947)) (lf 57730333745223) (lf 7584194661) (lf 10201137176)) (node (node (lf 88859811084653856798556166) (lf 1044926381270302758) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 6107619411) (lf 16577781975) (lf 8855491083462813499420))) (node (node (node (lf 73735) (lf 117659824472116) (lf 73735) (lf 73735)) (node (lf 12148170915) (lf 8560145018799807512602) (lf 12148170915) (lf 12148170915)) (lf 6241755165) (lf 3490121)) (node (node (lf 7822122132367603810436) (lf 981901273039798344) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4094009373) (lf 936857579513495620) (lf 4094009373) (lf 4094009373)) (lf 108203214782563847118798886) (lf 3375485)) (node (node (lf 87971467575444) (lf 128657222615126) (lf 87971467575444) (lf 87971467575444)) (lf 1663051) (lf 139654084813034) (lf 92369446043676)) (node (node (lf 97318121824393) (lf 1044953869060997208) (lf 97318121824393) (lf 97318121824393)) (lf 102762974708232082422267924) (lf 17114718399) (lf 123156577386536))) (node (node (node (lf 81000834017446539126980612) (lf 17047126068) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12148162708) (lf 972865486348386336) (lf 12148162708) (lf 12148162708)) (lf 53332690018385) (lf 3359067)) (node (node (lf 1253401) (lf 15301640264) (lf 1253401) (lf 1253401)) (node (lf 1441185969645944864) (lf 8781695128555888640080) (lf 1441185969645944864) (lf 1441185969645944864)) (lf 62129454243913) (lf 954862082686615563)) (node (node (lf 2214830105) (lf 128657893703776) (lf 2214830105) (lf 2214830105)) (lf 100344827939109294114947140) (lf 16175145169) (lf 7822257242551085383708)) (node (node (lf 102266125508770) (lf 792708304429416456) (lf 102266125508770) (lf 102266125508770)) (lf 119311441649815) (lf 3178765) (lf 954857684640268332))) (node (node (node (lf 1812127763) (lf 918836583665827898) (lf 1812127763) (lf 1812127763)) (node (lf 1107989974220062870) (lf 936839987327434790) (lf 1107989974220062870) (lf 1107989974220062870)) (lf 7181475939) (lf 3391845)) (node (node (lf 119307817394325) (lf 1144037464345411660) (lf 119307817394325) (lf 119307817394325)) (lf 46734412128261) (lf 109412288176133265261609034) (lf 15301640203)) (node (node (lf 12013854883) (lf 17047568490) (lf 12013854883) (lf 12013854883)) (lf 1712209) (lf 2023603) (lf 8265096193911231774748)) (node (node (lf 90673421238059478307602444) (lf 7969930263337716285448) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (lf 53332287332377) (lf 3178789) (lf 125355869110316)))) (node (node (node (node (lf 1597587) (lf 12080185396) (lf 1597587) (lf 1597587)) (node (lf 7583703057) (lf 999881586956861462) (lf 7583703057) (lf 7583703057)) (lf 122060489179290) (lf 3473723)) (node (node (lf 117110136283283) (lf 125356808634426) (lf 117110136283283) (lf 117110136283283)) (node (lf 104466155454618) (lf 1044939574134472766) (lf 104466155454618) (lf 104466155454618)) (lf 107598678076773038304280612) (lf 3506545)) (node (node (lf 18143888236557) (lf 126458065109076) (lf 18143888236557) (lf 18143888236557)) (lf 57729796874309) (lf 7315693613) (lf 8043735262827291246616)) (node (node (lf 127004935774371) (lf 972874284790382640) (lf 127004935774371) (lf 127004935774371)) (lf 14295916739) (lf 1007707) (lf 17046929436))) (node (node (node (lf 79790579942186610048679940) (lf 123157382692916) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 12282388627) (lf 936836688792289312) (lf 12282388627) (lf 12282388627)) (lf 1576312652513853518) (lf 3457357)) (node (node (lf 7822230220957885309060) (lf 1080980466318344264) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12819325111) (lf 972891874627551300) (lf 12819325111) (lf 12819325111)) (lf 131407277777063) (lf 3473789)) (node (node (lf 1319067) (lf 8634085152666482901082) (lf 1319067) (lf 1319067)) (lf 120410282221763) (lf 62129856913489) (lf 6715425576528734748700)) (node (node (lf 96768366002312) (lf 6272523563778688778248) (lf 96768366002312) (lf 96768366002312)) (lf 14497259730) (lf 140204310257855) (lf 131952670539816))) (node (node (node (lf 112711552966797) (lf 112162400469046) (lf 112711552966797) (lf 112711552966797)) (node (lf 4228309031) (lf 999890383049900068) (lf 4228309031) (lf 4228309031)) (lf 12986944728738600517712) (lf 3490139)) (node (node (lf 1677910025) (lf 16107044936) (lf 1677910025) (lf 1677910025)) (lf 15235342531) (lf 57731139051561) (lf 12080021515)) (node (node (lf 6509830169) (lf 126459138850916) (lf 6509830169) (lf 6509830169)) (lf 114912724082829) (lf 974965) (lf 102265050841116)) (node (node (lf 128655344099490) (lf 7674638242969750470664) (lf 128655344099490) (lf 128655344099490)) (lf 9076798002144061571222) (lf 3244303) (lf 11543314476))) (node (node (node (lf 14161191059) (lf 112162668904506) (lf 14161191059) (lf 14161191059)) (node (lf 450585) (lf 8781505956480817807402) (lf 450585) (lf 450585)) (lf 15772459235) (lf 3539301)) (node (node (lf 972865490711134356) (lf 126457528238156) (lf 972865490711134356) (lf 972865490711134356)) (lf 127008023044291) (lf 109412288176132714901618730) (lf 6862891440528599253016)) (node (node (lf 1017911383730471075) (lf 720652914447876108) (lf 1017911383730471075) (lf 1017911383730471075)) (lf 62128917192781) (lf 135255098540210) (lf 117658213859356)) (node (node (lf 11611226252) (lf 855760899578249228) (lf 11611226252) (lf 11611226252)) (lf 119311441764505) (lf 3260711) (lf 131952938975276)))) (node (node (node (node (lf 1409392645) (lf 7896161325630509187124) (lf 1409392645) (lf 1409392645)) (node (lf 16107577512) (lf 891795194289618966) (lf 16107577512) (lf 16107577512)) (lf 6241869909) (lf 3375425)) (node (node (lf 99516071190661) (lf 131953878499386) (lf 99516071190661) (lf 99516071190661)) (node (lf 4094124085) (lf 7969903271426765963326) (lf 4094124085) (lf 4094124085)) (lf 15571132642) (lf 3473779)) (node (node (lf 33537319477269) (lf 131955623329876) (lf 33537319477269) (lf 33537319477269)) (lf 57729259970569) (lf 62129856897103) (lf 123155503644696)) (node (node (lf 126456052375714) (lf 114357464334404) (lf 126456052375714) (lf 126456052375714)) (lf 14430134419) (lf 1007677) (lf 8264979106917989695528))) (node (node (node (lf 106507) (lf 125356405981236) (lf 106507) (lf 106507)) (node (lf 1482805) (lf 8191147090228696973344) (lf 1482805) (lf 1482805)) (lf 140202833862871) (lf 3424597)) (node (node (lf 10256777044238889312262) (lf 1008926169741606984) (lf 10256777044238889312262) (lf 10256777044238889312262)) (node (lf 139650796044470) (lf 1044957166320730180) (lf 139650796044470) (lf 139650796044470)) (lf 9076870068535266394278) (lf 10200743943)) (node (node (lf 1269911) (lf 126458467762266) (lf 1269911) (lf 1269911)) (lf 119860459299010) (lf 13577312605488510992464) (lf 8043591149838238384156)) (node (node (lf 127555161366664) (lf 675614715459846152) (lf 127555161366664) (lf 127555161366664)) (lf 14497259668) (lf 1974497) (lf 8264952087519248678956))) (node (node (node (lf 112161730035853) (lf 119858981978166) (lf 112161730035853) (lf 112161730035853)) (node (lf 34638307680279) (lf 936853181466918948) (lf 34638307680279) (lf 34638307680279)) (lf 15101321433) (lf 3375457)) (node (node (lf 5972893705) (lf 8855392030659290234956) (lf 5972893705) (lf 5972893705)) (lf 55530236715075) (lf 132506789404841) (lf 954865381221548043)) (node (node (lf 15100813469) (lf 131956697071716) (lf 15100813469) (lf 15100813469)) (lf 114362968260748) (lf 1007715) (lf 1026906483658915868)) (node (node (lf 26941055131661) (lf 7969849198544423469064) (lf 26941055131661) (lf 26941055131661)) (lf 1777753) (lf 3293463) (lf 112161729380396))) (node (node (node (lf 1220629) (lf 8634031091878768312378) (lf 1220629) (lf 1220629)) (node (lf 1405152774043533336) (lf 8191210149419573297200) (lf 1405152774043533336) (lf 1405152774043533336)) (lf 15504007363) (lf 3359083)) (node (node (lf 50031738724379) (lf 17047322700) (lf 50031738724379) (lf 50031738724379)) (lf 15436792007) (lf 130857656139978) (lf 92369177608216)) (node (node (lf 55528357437477) (lf 720657312494387220) (lf 55528357437477) (lf 55528357437477)) (lf 131956429430988) (lf 2023543) (lf 8634085118581622439964)) (node (node (lf 4228259887) (lf 5903633724897170210836) (lf 4228259887) (lf 4228259887)) (lf 1008925627905638552) (lf 3440941) (lf 837768491569725492))))) (node (node (node (node (node (lf 286725) (lf 8855274923874838855732) (lf 286725) (lf 286725)) (node (lf 1450033) (lf 7010483405318030360596) (lf 1450033) (lf 1450033)) (lf 52232909840411) (lf 3375413)) (node (node (lf 46732801187861) (lf 8634058113476532584506) (lf 46732801187861) (lf 46732801187861)) (node (lf 94905178124558541550665770) (lf 7674737344151785357360) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 59930430972003) (lf 3244399)) (node (node (lf 120409073885339) (lf 8412724220483030745172) (lf 120409073885339) (lf 120409073885339)) (lf 48933703852103) (lf 7315742821) (lf 1144014371111223320)) (node (node (lf 1368103) (lf 972865488294707232) (lf 1368103) (lf 1368103)) (lf 1728595) (lf 17114783975) (lf 125354795368476))) (node (node (node (lf 10000343173) (lf 8855392017465150701620) (lf 10000343173) (lf 10000343173)) (node (lf 3959873587) (lf 999883785980117018) (lf 3959873587) (lf 3959873587)) (lf 6510321693) (lf 3227975)) (node (node (lf 117110136348821) (lf 1026932871938015304) (lf 117110136348821) (lf 117110136348821)) (node (lf 499741) (lf 8781623061066245931070) (lf 499741) (lf 499741)) (lf 1892455) (lf 3449251)) (node (node (lf 88521223397517) (lf 125358687682646) (lf 88521223397517) (lf 88521223397517)) (lf 99135754527527676485877828) (lf 140203773485287) (lf 1144042958413971480)) (node (node (lf 2751766537) (lf 972891876573773904) (lf 2751766537) (lf 2751766537)) (lf 51132995510293) (lf 17114783983) (lf 116559507521576))) (node (node (node (lf 42334217805837) (lf 1144042960293019700) (lf 42334217805837) (lf 42334217805837)) (node (lf 93091568025196665124454420) (lf 8560145022098342395936) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (lf 17114587351) (lf 3408215)) (node (node (lf 118209782145171) (lf 1035951066443415624) (lf 118209782145171) (lf 118209782145171)) (node (lf 499761) (lf 8560262136579375169606) (lf 499761) (lf 499761)) (lf 1908841) (lf 1080949679992307723)) (node (node (lf 1827007) (lf 125359358771296) (lf 1827007) (lf 1827007)) (lf 44535388921925) (lf 16175194321) (lf 1144013271868014620)) (node (node (lf 129204227498147) (lf 7674566185375712411656) (lf 129204227498147) (lf 129204227498147)) (lf 103367511405016791359471638) (lf 3178761) (lf 8486340038001930223660))) (node (node (node (lf 5435957261) (lf 1144042960427237430) (lf 5435957261) (lf 5435957261)) (node (lf 1107989974220161190) (lf 855775193229410342) (lf 1107989974220161190) (lf 1107989974220161190)) (lf 1013431976446263456) (lf 3514795)) (node (node (lf 119307817394327) (lf 119860458373196) (lf 119307817394327) (lf 119307817394327)) (lf 55531042054213) (lf 131957033566376) (lf 1053958868151468043)) (node (node (lf 2885984291) (lf 17047535718) (lf 2885984291) (lf 2885984291)) (lf 6376005711) (lf 111830139851395718072385586) (lf 8265060165114212745244)) (node (node (lf 90673421238059478307651620) (lf 7674737322161552801800) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 53332287348761) (lf 3490077) (lf 123156845821996)))) (node (node (node (node (lf 1335429) (lf 963869282075738164) (lf 1335429) (lf 1335429)) (node (lf 62125695672361) (lf 8191291198819703324692) (lf 62125695672361) (lf 62125695672361)) (lf 120410684874907) (lf 3277113)) (node (node (lf 117108257235091) (lf 8634085135074296856634) (lf 117108257235091) (lf 117108257235091)) (node (lf 105015911276715) (lf 891817184522174526) (lf 105015911276715) (lf 105015911276715)) (lf 57731139018789) (lf 3441009)) (node (node (lf 981886983818403986) (lf 8486529211176512684116) (lf 981886983818403986) (lf 981886983818403986)) (lf 48933166964745) (lf 7584194637) (lf 8412634115505134338072)) (node (node (lf 88859811120682653817520134) (lf 855780694075883568) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 5839151123) (lf 16577781943) (lf 128653330300956))) (node (node (node (lf 188423) (lf 119858847760436) (lf 188423) (lf 188423)) (node (lf 12148170899) (lf 936833390257668122) (lf 12148170899) (lf 12148170899)) (lf 1826911) (lf 3375437)) (node (node (lf 7822230220957885309074) (lf 1008922871206674504) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1564735) (lf 972886377069330500) (lf 1564735) (lf 1564735)) (lf 108203214755541699262988326) (lf 3391869)) (node (node (lf 87971467575436) (lf 1144042962574721110) (lf 87971467575436) (lf 87971467575436)) (lf 50033081294923) (lf 139654084813030) (lf 6641602571436743295004)) (node (node (lf 128104984289447) (lf 1071975466825269336) (lf 128104984289447) (lf 128104984289447)) (lf 102762974726246480931749908) (lf 17114587327) (lf 125355600674856))) (node (node (node (lf 95118293049477) (lf 8264979114614571089974) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482900) (lf 999887084515262496) (lf 1482900) (lf 1482900)) (lf 53332690018337) (lf 3391835)) (node (node (lf 18143619768341) (lf 1080990361923141704) (lf 18143619768341) (lf 18143619768341)) (lf 4765294659) (lf 62129454243881) (lf 1008905279020367883)) (node (node (lf 53328528777241) (lf 1144042963245809760) (lf 53328528777241) (lf 53328528777241)) (lf 100344827939109294114947084) (lf 16175145137) (lf 8264979100320919928860)) (node (node (lf 128654404575394) (lf 6494019600652427411464) (lf 128654404575394) (lf 128654404575394)) (lf 122609976631447) (lf 3195149) (lf 981879282807144492))) (node (node (node (lf 10134659219) (lf 954865381221662778) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 972868784883269670) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 7181492323) (lf 3424613)) (node (node (lf 119307280490633) (lf 8634103159368411021388) (lf 119307280490633) (lf 119307280490633)) (lf 55531042021381) (lf 109412288176133265261609002) (lf 139653681070091)) (node (node (lf 15235080355) (lf 17047617648) (lf 15235080355) (lf 15235080355)) (lf 62128917192783) (lf 1859795) (lf 8412670146501176623132)) (node (node (lf 97318390292621) (lf 8560226073697495678984) (lf 97318390292621) (lf 97318390292621)) (lf 48933972287513) (lf 3195173) (lf 126455380754476)))) (node (node (node (node (lf 1597603) (lf 7822338320538517733428) (lf 1597603) (lf 1597603)) (node (lf 91882494582086001678942224) (lf 7969741119849947774998) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 120410617757850) (lf 3506491)) (node (node (lf 86321931657349) (lf 126456320278586) (lf 86321931657349) (lf 86321931657349)) (node (lf 104466155389082) (lf 1071961172301348926) (lf 104466155389082) (lf 104466155389082)) (lf 107598678058756990325784612) (lf 3359091)) (node (node (lf 33537319477275) (lf 1144040763417215060) (lf 33537319477275) (lf 33537319477275)) (lf 44535120437257) (lf 7315497005) (lf 116558433779736)) (node (node (lf 127005875314855) (lf 1044931878828441648) (lf 127005875314855) (lf 127005875314855)) (lf 14295916691) (lf 1007675) (lf 94569274638376))) (node (node (node (lf 92919001325701) (lf 8486529193584326639668) (lf 92919001325701) (lf 92919001325701)) (node (lf 12550824099) (lf 7969759139746015428640) (lf 12550824099) (lf 12550824099)) (lf 1576312102422495310) (lf 3490125)) (node (node (lf 47832447000599) (lf 14227767368) (lf 47832447000599) (lf 47832447000599)) (node (lf 140200551866551) (lf 1044949469739221060) (lf 140200551866551) (lf 140200551866551)) (lf 128108608413863) (lf 3506557)) (node (node (lf 1319063) (lf 123159932829786) (lf 1319063) (lf 1319063)) (lf 129206375243971) (lf 62129856913457) (lf 6862999529118679597084)) (node (node (lf 127555161366694) (lf 6493884492663606050824) (lf 127555161366694) (lf 127555161366694)) (lf 118761551708308) (lf 1148553160883421374) (lf 17047027752))) (node (node (node (lf 94568470126724) (lf 8265096208204882935862) (lf 94568470126724) (lf 94568470126724)) (node (lf 4228309015) (lf 936845484885409828) (lf 4228309015) (lf 4228309015)) (lf 12986944728738600517664) (lf 3211615)) (node (node (lf 5972893719) (lf 2080840) (lf 5972893719) (lf 5972893719)) (lf 14161633475) (lf 62129453998121) (lf 139650056749067)) (node (node (lf 6509830161) (lf 8855491123045232099428) (lf 6509830161) (lf 6509830161)) (lf 13960323274) (lf 958563) (lf 918820090991411228)) (node (node (lf 1417261) (lf 855758700554993672) (lf 1417261) (lf 1417261)) (lf 9076770979996205891734) (lf 3162391) (lf 8412634126500250615852))) (node (node (node (lf 12013756563) (lf 8265096210403906191418) (lf 12013756563) (lf 12013756563)) (node (lf 434217) (lf 936842186350690346) (lf 434217) (lf 434217)) (lf 15369789635) (lf 3359079)) (node (node (lf 972865490711134344) (lf 8855491109851092566092) (lf 972865490711134344) (lf 972865490711134344)) (lf 14362927298) (lf 131407411962027) (lf 7822122132363240767512)) (node (node (lf 55528088969251) (lf 76974068629516) (lf 55528088969251) (lf 55528088969251)) (lf 62128917192777) (lf 958565) (lf 8265123215508996046876)) (node (node (lf 11812577420) (lf 7674701295563557027852) (lf 11812577420) (lf 11812577420)) (lf 123709622509721) (lf 3309863) (lf 17047060524)))) (node (node (node (node (lf 2483134469) (lf 8265096207105371308084) (lf 2483134469) (lf 2483134469)) (node (lf 131953275011240) (lf 936831191234412566) (lf 131953275011240) (lf 131953275011240)) (lf 6241869901) (lf 3408193)) (node (node (lf 117108257235077) (lf 17047175226) (lf 117108257235077) (lf 117108257235077)) (node (lf 4094124077) (lf 7969930293024530235454) (lf 4094124077) (lf 4094124077)) (lf 15571132642) (lf 3506547)) (node (node (lf 85837127663781805736280084) (lf 1144046260975435860) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 57730333810761) (lf 62129856897071) (lf 8855464059666025971736)) (node (node (lf 1384489) (lf 118755510911044) (lf 1384489) (lf 1384489)) (lf 14698569923) (lf 893021) (lf 102265856147496))) (node (node (node (lf 221195) (lf 1144039661758087220) (lf 221195) (lf 221195)) (node (lf 3557187621) (lf 855771894694527008) (lf 3557187621) (lf 3557187621)) (lf 15101321431) (lf 3473749)) (node (node (lf 100615582834835) (lf 1026940568519524424) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228358193) (lf 1071984262045827140) (lf 4228358193) (lf 4228358193)) (lf 8781695141208057757862) (lf 810733698323546123)) (node (node (lf 1564827) (lf 128657491050586) (lf 1564827) (lf 1564827)) (lf 128656552321218) (lf 13577312605488510992432) (lf 8264952078723155656732)) (node (node (lf 1400875) (lf 7969669054559328321544) (lf 1400875) (lf 1400875)) (lf 1761367) (lf 17047617760) (lf 98967589650476))) (node (node (node (lf 918828892453707908) (lf 123157516910646) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 65425170161687) (lf 1044939574134423588) (lf 65425170161687) (lf 65425170161687)) (lf 15101321425) (lf 3408225)) (node (node (lf 88520954929301) (lf 116561923440716) (lf 88520954929301) (lf 88520954929301)) (lf 46734412128323) (lf 132506789388457) (lf 1053944574500093963)) (node (node (lf 15100813465) (lf 1144046262049177700) (lf 15100813465) (lf 15100813465)) (lf 13758972044) (lf 1007699) (lf 1035913683047874588)) (node (node (lf 33538124898341) (lf 891787497708224520) (lf 33538124898341) (lf 33538124898341)) (lf 53332287348821) (lf 3326231) (lf 8634031084182186917932))) (node (node (node (lf 46731190509587) (lf 8855392020763685584954) (lf 46731190509587) (lf 46731190509587)) (node (lf 1531963) (lf 891809487940780080) (lf 1531963) (lf 1531963)) (lf 15504007331) (lf 3391851)) (node (node (lf 12550643867) (lf 117661971955796) (lf 12550643867) (lf 12550643867)) (lf 44535120453701) (lf 130857656139946) (lf 94568200896536)) (node (node (lf 55528894308389) (lf 936830094608564244) (lf 55528894308389) (lf 55528894308389)) (lf 15034097868) (lf 7986798679) (lf 123155772080156)) (node (node (lf 7449485359) (lf 8191048004439824875540) (lf 7449485359) (lf 7449485359)) (lf 119311374647448) (lf 3457325) (lf 7822257255745224917044))))) (node (node (node (node (node (lf 286739) (lf 102266661453876) (lf 286739) (lf 286739)) (node (lf 62125695688745) (lf 7674566191972782178324) (lf 62125695688745) (lf 62125695688745)) (lf 104576584825608357357961290) (lf 3424565)) (node (node (lf 46732801122309) (lf 119859250413626) (lf 46732801122309) (lf 46732801122309)) (node (lf 94905178124558541550665754) (lf 7969885249331675054128) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 57731139264581) (lf 3285391)) (node (node (lf 14698111123) (lf 8634085149367948017748) (lf 14698111123) (lf 14698111123)) (lf 57729796874311) (lf 7315742797) (lf 102264782405656)) (node (node (lf 56628540153895) (lf 1044923082735419424) (lf 56628540153895) (lf 56628540153895)) (lf 5839167571) (lf 17114783959) (lf 1144039660147474460))) (node (node (node (lf 10000375941) (lf 116560312827956) (lf 10000375941) (lf 10000375941)) (node (lf 12282405043) (lf 7674638252865355120666) (lf 12282405043) (lf 12282405043)) (lf 6241820749) (lf 3408201)) (node (node (lf 117110136283269) (lf 1080976068271767624) (lf 117110136283269) (lf 117110136283269)) (node (lf 4094074925) (lf 8560289153779092930622) (lf 4094074925) (lf 4094074925)) (lf 61029808136231) (lf 3187075)) (node (node (lf 86322065875085) (lf 1144039664039788630) (lf 86322065875085) (lf 86322065875085)) (lf 99135754527527676485877768) (lf 1144046262788374758) (lf 131951596797976)) (node (node (lf 3288670217) (lf 972891876976427088) (lf 3288670217) (lf 3288670217)) (lf 102762974726248130400632900) (lf 17114783967) (lf 117659019165736))) (node (node (node (lf 80999653353768227677749252) (lf 131953475846196) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1482930) (lf 891800691847757856) (lf 1482930) (lf 1482930)) (lf 1144037465621479638) (lf 3424599)) (node (node (lf 14429905047) (lf 15033172040) (lf 14429905047) (lf 14429905047)) (node (lf 499745) (lf 8781623065464292442182) (lf 499745) (lf 499745)) (lf 62129454243941) (lf 10469212171)) (node (node (lf 999903581619568790) (lf 1144039664710877280) (lf 999903581619568790) (lf 999903581619568790)) (lf 44535388921869) (lf 16175194289) (lf 100066027552796)) (node (node (lf 129205167038635) (lf 7969714090555602108424) (lf 129205167038635) (lf 129205167038635)) (lf 122610110881991) (lf 3211529) (lf 102266124582956))) (node (node (node (lf 5436219409) (lf 131953610063926) (lf 5436219409) (lf 5436219409)) (node (lf 1107989974220161174) (lf 7969849215037097885734) (lf 1107989974220161174) (lf 1107989974220161174)) (lf 1859683) (lf 3539297)) (node (node (lf 119307280507017) (lf 8412724216084984234060) (lf 119307280507017) (lf 119307280507017)) (lf 55530236715013) (lf 1925227) (lf 1080980466318344203)) (node (node (lf 2886000675) (lf 131957099724906) (lf 2886000675) (lf 2886000675)) (lf 7449747535) (lf 2023651) (lf 112160655638556)) (node (node (lf 90673421238059478307651596) (lf 7969885227341442498568) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 48934106505241) (lf 3522845) (lf 8634103141776224976940)))) (node (node (node (node (lf 1597573) (lf 1035926877187407924) (lf 1597573) (lf 1597573)) (node (lf 7583703085) (lf 7010483406417541988374) (lf 7583703085) (lf 7583703085)) (lf 122060489244874) (lf 3359035)) (node (node (lf 99516339626131) (lf 123157785346106) (lf 99516339626131) (lf 99516339626131)) (node (lf 102816351084699) (lf 936853181466968126) (lf 102816351084699) (lf 102816351084699)) (lf 59930162274341) (lf 3457393)) (node (node (lf 1286173) (lf 125358553464916) (lf 1286173) (lf 1286173)) (lf 57729259986953) (lf 7584194605) (lf 8855355973274968883224)) (node (node (lf 88859811120685952419553286) (lf 936845487368699952) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 14430150867) (lf 16577650871) (lf 1144042958682406940))) (node (node (node (lf 319495) (lf 8412724202890844700724) (lf 319495) (lf 319495)) (node (lf 12550856883) (lf 972862187813503002) (lf 12550856883) (lf 12550856883)) (lf 53332690034775) (lf 3391821)) (node (node (lf 7822230218758660702340) (lf 1026937269984591944) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228341815) (lf 1044943972181000260) (lf 4228341815) (lf 4228341815)) (lf 128108608643271) (lf 3416479)) (node (node (lf 86321998758028) (lf 131955757547606) (lf 86321998758028) (lf 86321998758028)) (lf 58829174317131) (lf 139654017663206) (lf 6862963500321660567580)) (node (node (lf 128104447402121) (lf 1044957167595880542) (lf 128104447402121) (lf 128104447402121)) (lf 102762974726248130400518164) (lf 140204310388959) (lf 126455112319016))) (node (node (node (lf 112710479093893) (lf 102266795671606) (lf 112710479093893) (lf 112710479093893)) (node (lf 1499191) (lf 7674737335355692335136) (lf 1499191) (lf 1499191)) (lf 53332689952801) (lf 3440987)) (node (node (lf 48929945346069) (lf 15435874376) (lf 48929945346069) (lf 48929945346069)) (lf 13624729795) (lf 62129454227529) (lf 1053941275965161483)) (node (node (lf 53328528777233) (lf 131956428636256) (lf 53328528777233) (lf 53328528777233)) (lf 100344827939107644646129676) (lf 132506789224625) (lf 8412553052910864777244)) (node (node (lf 128655344107691) (lf 792708305771692040) (lf 128655344107691) (lf 128655344107691)) (lf 9076798002144061571270) (lf 3162383) (lf 1026915279751938092))) (node (node (node (lf 10403094675) (lf 981886979388538938) (lf 10403094675) (lf 10403094675)) (node (lf 450613) (lf 855777392252665898) (lf 450613) (lf 450613)) (lf 6913024035) (lf 3457381)) (node (node (lf 119307817394313) (lf 8855464088253328293964) (lf 119307817394313) (lf 119307817394313)) (lf 56630687899719) (lf 109412288176133265261412394) (lf 2080779)) (node (node (lf 12013887651) (lf 936823497136144392) (lf 12013887651) (lf 12013887651)) (lf 53331750395977) (lf 1859763) (lf 8634031075386093895708)) (node (node (lf 11812577450) (lf 8560262102494514708488) (lf 11812577450) (lf 11812577450)) (lf 53332287234073) (lf 3162407) (lf 8855491092258906521644)))) (node (node (node (node (lf 106663500726404) (lf 112162266251316) (lf 106663500726404) (lf 106663500726404)) (node (lf 132503030833321) (lf 8560036930209727168534) (lf 132503030833321) (lf 132503030833321)) (lf 999919527894007962) (lf 3522875)) (node (node (lf 99516339658901) (lf 128655343566906) (lf 99516339658901) (lf 99516339658901)) (node (lf 102816283967642) (lf 7674737351848366751806) (lf 102816283967642) (lf 102816283967642)) (lf 107598678076771388835266596) (lf 3391859)) (node (node (lf 33537051025429) (lf 128657088397396) (lf 33537051025429) (lf 33537051025429)) (lf 57730333745221) (lf 1957999) (lf 117657945423896)) (node (node (lf 127005875298467) (lf 972881980969123902) (lf 127005875298467) (lf 127005875298467)) (lf 14698602707) (lf 1007725) (lf 98967321215016))) (node (node (node (lf 10201669764) (lf 8634103146174271488052) (lf 10201669764) (lf 10201669764)) (node (lf 12550824083) (lf 7674638256163890004000) (lf 12550824083) (lf 12550824083)) (lf 123710025195735) (lf 3375445)) (node (node (lf 10256632912558071889926) (lf 1053959967663112264) (lf 10256632912558071889926) (lf 10256632912558071889926)) (node (lf 17114325179) (lf 999917870841004100) (lf 17114325179) (lf 17114325179)) (lf 131407143297191) (lf 3539325)) (node (node (lf 1564833) (lf 1144037465284935770) (lf 1564833) (lf 1564833)) (lf 129207314784459) (lf 62129856716849) (lf 810733699665920028)) (node (node (lf 127554691580040) (lf 5903633718300100444168) (lf 127554691580040) (lf 127554691580040)) (lf 118761551708308) (lf 2089201) (lf 6862999537914772619308))) (node (node (node (lf 112160656171140) (lf 116560447045686) (lf 112160656171140) (lf 112160656171140)) (node (lf 7986470967) (lf 1044931877552914468) (lf 7986470967) (lf 7986470967)) (lf 12986944728738600452128) (lf 3318163)) (node (node (lf 2214797321) (lf 8043735291414593568844) (lf 2214797321) (lf 2214797321)) (lf 15235375299) (lf 132506789404901) (lf 12214255623)) (node (node (lf 10625756950164750401552) (lf 128658162139236) (lf 10625756950164750401552) (lf 10625756950164750401552)) (lf 114362968260748) (lf 958547) (lf 954848888547246108)) (node (node (lf 26941055131685) (lf 7305766411889671651336) (lf 26941055131685) (lf 26941055131685)) (lf 9076798002144061472918) (lf 3227927) (lf 8633995055385167888428))) (node (node (node (lf 14161240211) (lf 8412670162993851039802) (lf 14161240211) (lf 14161240211)) (node (lf 434201) (lf 7674701315354766327856) (lf 434201) (lf 434201)) (lf 15369789603) (lf 3424615)) (node (node (lf 1269787) (lf 128656551526476) (lf 1269787) (lf 1269787)) (lf 15436669122) (lf 131407411765419) (lf 8043483061248158040088)) (node (node (lf 55528894275619) (lf 792710508083281932) (lf 55528894275619) (lf 55528894275619)) (lf 62128917192721) (lf 958549) (lf 119857237147676)) (node (node (lf 3288719403) (lf 8560145011103226118156) (lf 3288719403) (lf 3288719403)) (lf 123709622493337) (lf 3195179) (lf 819754093060210740)))) (node (node (node (node (lf 2483200005) (lf 8412670159695316156468) (lf 2483200005) (lf 2483200005)) (node (lf 1466419) (lf 972859988790247446) (lf 1466419) (lf 1466419)) (lf 6241869853) (lf 3440961)) (node (node (lf 117110136316053) (lf 954875276826345544) (lf 117110136316053) (lf 117110136316053)) (node (lf 4094124061) (lf 8560226103384309628990) (lf 4094124061) (lf 4094124061)) (lf 15571132642) (lf 3539315)) (node (node (lf 85837127663781805736280076) (lf 17047388244) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (lf 48933703852041) (lf 13503516619794991923246) (lf 125354526933016)) (node (node (lf 26940786663461) (lf 127551604064324) (lf 26940786663461) (lf 26940786663461)) (lf 14698569875) (lf 892989) (lf 11274879016))) (node (node (node (lf 352267) (lf 126455917625396) (lf 352267) (lf 352267)) (node (lf 3557187605) (lf 7674701306558673305632) (lf 3557187605) (lf 3557187605)) (lf 140202699612375) (lf 3490133)) (node (node (lf 12282175639) (lf 1035947767908483144) (lf 12282175639) (lf 12282175639)) (node (lf 516145) (lf 7969930297422576746566) (lf 516145) (lf 516145)) (lf 9076843046387410583718) (lf 837755296490422283)) (node (node (lf 1826971) (lf 1144042962843156570) (lf 1826971) (lf 1826971)) (lf 128657491853515) (lf 13577312605488510795824) (lf 8412526031313100505116)) (node (node (lf 58827831877675) (lf 7010483398720960593928) (lf 58827831877675) (lf 58827831877675)) (lf 52232775720983) (lf 3195139) (lf 1144013272941756460))) (node (node (node (lf 9961593105863934033926) (lf 125356540198966) (lf 9961593105863934033926) (lf 9961593105863934033926)) (node (lf 100617327796375) (lf 972886377069330468) (lf 100617327796375) (lf 100617327796375)) (lf 15101272273) (lf 3440993)) (node (node (lf 84122774184073) (lf 1144030867275546700) (lf 84122774184073) (lf 84122774184073)) (lf 55531042021443) (lf 131957033582820) (lf 1080966172666970123)) (node (node (lf 123705863938201) (lf 17047519332) (lf 123705863938201) (lf 123705863938201)) (lf 13960323212) (lf 811091) (lf 1080949679992668188)) (node (node (lf 24741897609229) (lf 936823494653018120) (lf 24741897609229) (lf 24741897609229)) (lf 48934106603593) (lf 3375389) (lf 116559775957036))) (node (node (node (lf 29139004497941) (lf 116560715481146) (lf 29139004497941) (lf 29139004497941)) (node (lf 34638710399003) (lf 936845484885573680) (lf 34638710399003) (lf 34638710399003)) (lf 15772442819) (lf 3441003)) (node (node (lf 14698127515) (lf 8265123246295321624660) (lf 14698127515) (lf 14698127515)) (lf 48933166964805) (lf 130857655943338) (lf 8264952076524132401176)) (node (node (lf 29140078338053) (lf 999880489391865876) (lf 29140078338053) (lf 29140078338053)) (lf 16107839692) (lf 7986798647) (lf 8486529180390187106332)) (node (node (lf 3154468903) (lf 720657306655916052) (lf 3154468903) (lf 3154468903)) (lf 123159866687640) (lf 3506477) (lf 8264979113515059462196))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1144016572013559860) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 7583703087) (lf 7969714097152671875092) (lf 7583703087) (lf 7583703087)) (lf 104576584825608357357961242) (lf 3473717)) (node (node (lf 86321931657363) (lf 1144034164602519610) (lf 86321931657363) (lf 86321931657363)) (node (lf 94905178124558541550600218) (lf 8781541988576371720240) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 55531981545509) (lf 3375473)) (node (node (lf 14698373275) (lf 123159530176596) (lf 14698373275) (lf 14698373275)) (lf 44535120453641) (lf 7315742765) (lf 1144016570134511640)) (node (node (lf 88858040197222780681601030) (lf 127551604064292) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 6107603027) (lf 17114783927) (lf 126454307012636))) (node (node (node (lf 81373256810629) (lf 1144030865664933940) (lf 81373256810629) (lf 81373256810629)) (node (lf 12550840499) (lf 7674701303260138422298) (lf 12550840499) (lf 12550840499)) (lf 6241820701) (lf 3424585)) (node (node (lf 6641530511650192507012) (lf 13690830920) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4094074909) (lf 8781695118660283990078) (lf 4094074909) (lf 4094074909)) (lf 108203214782563847118798918) (lf 3219847)) (node (node (lf 88521223348365) (lf 126458199326806) (lf 88521223348365) (lf 88521223348365)) (lf 99135754527527676485861384) (lf 131957436268774) (lf 17046896664)) (node (node (lf 7046766601) (lf 1044949471014486096) (lf 7046766601) (lf 7046766601)) (lf 102762974726248130400632852) (lf 17114718431) (lf 119858042454056))) (node (node (node (lf 81000833945388945089052676) (lf 1144046258827952180) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148162708) (lf 936836688792551456) (lf 12148162708) (lf 12148162708)) (lf 1843297) (lf 3490135)) (node (node (lf 963870386017198226) (lf 1080989262411497544) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 401441) (lf 8560262142076933308496) (lf 401441) (lf 401441)) (lf 57731273498697) (lf 11274616843)) (node (node (lf 1318945) (lf 126458870415456) (lf 1318945) (lf 1318945)) (lf 59928820162629) (lf 132507191877809) (lf 837755297430192156)) (node (node (lf 129205167022243) (lf 765686706262540296) (lf 129205167022243) (lf 129205167022243)) (lf 122610110881943) (lf 3293449) (lf 1144016571476688940))) (node (node (node (lf 1543675923) (lf 17047142454) (lf 1543675923) (lf 1543675923)) (node (lf 1107986125593821334) (lf 8560145025396877279270) (lf 1107986125593821334) (lf 1107986125593821334)) (lf 6913040483) (lf 3375461)) (node (node (lf 88520954912905) (lf 123158993305676) (lf 88520954912905) (lf 88520954912905)) (lf 55531042086981) (lf 61030076604459) (lf 15301640199)) (node (node (lf 11476983971) (lf 1144046262451830890) (lf 11476983971) (lf 11476983971)) (lf 7449862223) (lf 2023635) (lf 8043735265026314502172)) (node (node (lf 90673421238057828838834188) (lf 8560181037701221892104) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (lf 53332287332425) (lf 3211553) (lf 8855464070661142249516)))) (node (node (node (node (lf 1335443) (lf 1053941275965325364) (lf 1335443) (lf 1335443)) (node (lf 7583703081) (lf 7969714098252183502870) (lf 7583703081) (lf 7583703081)) (lf 122060489244826) (lf 3391803)) (node (node (lf 117108525670547) (lf 8634103149472806371386) (lf 117108525670547) (lf 117108525670547)) (node (lf 104466155454634) (lf 972881979022803006) (lf 104466155454634) (lf 104466155454634)) (lf 107598678076773038304280644) (lf 3482023)) (node (node (lf 18143888236565) (lf 1144039663905570900) (lf 18143888236565) (lf 18143888236565)) (lf 48933703852101) (lf 7315693645) (lf 112160387203096)) (node (node (lf 100616656707747) (lf 936845487771353136) (lf 100616656707747) (lf 100616656707747)) (lf 14698586323) (lf 1007723) (lf 131951865233436))) (node (node (node (lf 581639) (lf 8634085131775761973300) (lf 581639) (lf 581639)) (node (lf 12282388643) (lf 1044919782925172762) (lf 12282388643) (lf 12282388643)) (lf 53332690001999) (lf 3440973)) (node (node (lf 7822230220957683957892) (lf 1035944469373550664) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228341807) (lf 1044946171204288580) (lf 4228341807) (lf 4228341807)) (lf 131407277777095) (lf 3441021)) (node (node (lf 87971467526284) (lf 17047404630) (lf 87971467526284) (lf 87971467526284)) (lf 58829979623499) (lf 1974385) (lf 94568469331996)) (node (node (lf 128104984289417) (lf 630578717038575624) (lf 128104984289417) (lf 128104984289417)) (lf 119311307530389) (lf 140204310388927) (lf 128654135607336))) (node (node (node (lf 112711552835717) (lf 12214403126) (lf 112711552835717) (lf 112711552835717)) (node (lf 4228309043) (lf 8781587015776552484896) (lf 4228309043) (lf 4228309043)) (lf 53332287299617) (lf 3473755)) (node (node (lf 2214797335) (lf 15704342600) (lf 2214797335) (lf 2214797335)) (lf 14161600707) (lf 62129454227497) (lf 1080962874132037643)) (node (node (lf 6509830173) (lf 17047486560) (lf 6509830173) (lf 6509830173)) (lf 100344827939109294114897932) (lf 16174948529) (lf 8633913981795782049820)) (node (node (lf 1053944578930204834) (lf 7305703361494888349704) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 8191327264458147414166) (lf 3211535) (lf 1035922479140896812))) (node (node (node (lf 12013707411) (lf 12482838586) (lf 12013707411) (lf 12013707411)) (node (lf 450601) (lf 7969849217236121141290) (lf 450601) (lf 450601)) (lf 15504023779) (lf 3506533)) (node (node (lf 720660063086346376) (lf 125358016593996) (lf 720660063086346376) (lf 720660063086346376)) (lf 98531217785703672605851654) (lf 109412288167125515646877738) (lf 6641530511643681980440)) (node (node (lf 15235113123) (lf 720652914045222924) (lf 15235113123) (lf 15235113123)) (lf 62127843418185) (lf 1728691) (lf 116558702215196)) (node (node (lf 96768634470540) (lf 7969714092754625363980) (lf 96768634470540) (lf 96768634470540)) (lf 123709622509781) (lf 3211559) (lf 128654404042796)))) (node (node (node (node (lf 872488965) (lf 1144026467618357300) (lf 872488965) (lf 872488965)) (node (lf 16107577516) (lf 7969849206241004863510) (lf 16107577516) (lf 16107577516)) (lf 6510321755) (lf 3350935)) (node (node (lf 117108525703317) (lf 1144042960695672890) (lf 117108525703317) (lf 117108525703317)) (node (lf 499771) (lf 7969885257028256448574) (lf 499771) (lf 499771)) (lf 107598678076773038304034852) (lf 3424627)) (node (node (lf 18143888187405) (lf 1144042962440503380) (lf 18143888187405) (lf 18143888187405)) (lf 48933166948361) (lf 62129856929895) (lf 119856968712216)) (node (node (lf 100066833784994) (lf 972881981371777086) (lf 100066833784994) (lf 100066833784994)) (lf 14430134467) (lf 1007709) (lf 100066832859176))) (node (node (node (lf 11275411588) (lf 8855464075059188760628) (lf 11275411588) (lf 11275411588)) (node (lf 6863008549520194945170) (lf 7969786161343779700768) (lf 6863008549520194945170) (lf 6863008549520194945170)) (lf 15101321435) (lf 3391829)) (node (node (lf 10256777027746147745798) (lf 14362001480) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 17114325175) (lf 1044953867785797700) (lf 17114325175) (lf 17114325175)) (lf 9076870068535266394310) (lf 3383707)) (node (node (lf 1826977) (lf 125358956118106) (lf 1826977) (lf 1826977)) (lf 129207314768067) (lf 62129722499121) (lf 7822230220953321111580)) (node (node (lf 1044931881915957384) (lf 7010438362724686807048) (lf 1044931881915957384) (lf 1044931881915957384)) (lf 14295908500) (lf 2089185) (lf 810742495758942252))) (node (node (node (lf 112161729912964) (lf 117659958689846) (lf 112161729912964) (lf 112161729912964)) (node (lf 3691307031) (lf 104458168549412) (lf 3691307031) (lf 3691307031)) (lf 12986944727638820388896) (lf 3342687)) (node (node (lf 5972959257) (lf 8265096220299510841420) (lf 5972959257) (lf 5972959257)) (lf 1017928978064261315) (lf 128108608659625) (lf 12214255627)) (node (node (lf 10805813401) (lf 1144042963514245220) (lf 10805813401) (lf 10805813401)) (lf 114362968260748) (lf 1007735) (lf 1008892084880998428)) (node (node (lf 33538393350187) (lf 7674701293364533772296) (lf 33538393350187) (lf 33538393350187)) (lf 9076798001593970114710) (lf 3277079) (lf 8855355984270085161004))) (node (node (node (lf 7748434236364146507923) (lf 8486457139288823463994) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 335897) (lf 7969849220534656024624) (lf 335897) (lf 335897)) (lf 15772475619) (lf 3457383)) (node (node (lf 32437539397651) (lf 131955086458956) (lf 32437539397651) (lf 32437539397651)) (lf 126458200121538) (lf 129207851638955) (lf 85772107743256)) (node (node (lf 29140078370853) (lf 792710508485935116) (lf 29140078370853) (lf 29140078370853)) (lf 132506252353741) (lf 958517) (lf 8412724189696705167388)) (node (node (lf 3288719399) (lf 1044912086343778316) (lf 3288719399) (lf 3288719399)) (lf 123159866687700) (lf 3375405) (lf 100067638165556)))) (node (node (node (node (lf 4630814725) (lf 8486457135990288580660) (lf 4630814725) (lf 4630814725)) (node (lf 3691421747) (lf 1044917583901917206) (lf 3691421747) (lf 3691421747)) (lf 6510321749) (lf 3522881)) (node (node (lf 99516339626117) (lf 981896874993221704) (lf 99516339626117) (lf 99516339626117)) (node (lf 499765) (lf 8191327250706466537534) (lf 499765) (lf 499765)) (lf 1876194) (lf 3228023)) (node (node (lf 85837127663780156267462668) (lf 119861129461846) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 57729796874249) (lf 132507192090855) (lf 126454038577176)) (node (node (lf 2751782921) (lf 936857581996605510) (lf 2751782921) (lf 2751782921)) (lf 46734814781461) (lf 761917) (lf 112161460944936))) (node (node (node (lf 614411) (lf 8855491096656953032756) (lf 614411) (lf 614411)) (node (lf 4094074917) (lf 7969849211738563002400) (lf 4094074917) (lf 4094074917)) (lf 14967070935) (lf 3539285)) (node (node (lf 14429659287) (lf 1080983764853276744) (lf 14429659287) (lf 14429659287)) (node (lf 516129) (lf 8560226107782356140102) (lf 516129) (lf 516129)) (lf 9076870068535266164902) (lf 954848888546885643)) (node (node (lf 1564823) (lf 131956025983066) (lf 1564823) (lf 1564823)) (lf 128657491845314) (lf 13577312604388730732592) (lf 8633886960198017777692)) (node (node (lf 90068884478223274941366282) (lf 720650711733633032) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 103367511432038939215151174) (lf 3482023) (lf 100067101294636))) (node (node (node (lf 1140957193) (lf 126456051843126) (lf 1140957193) (lf 1140957193)) (node (lf 135801968320663) (lf 1071965570347876388) (lf 135801968320663) (lf 135801968320663)) (lf 15101272225) (lf 3473761)) (node (node (lf 119307280507029) (lf 117661435084876) (lf 119307280507029) (lf 119307280507029)) (lf 46734412161093) (lf 1080992019110461608) (lf 12482723851)) (node (node (lf 123156108116120) (lf 128658296356966) (lf 123156108116120) (lf 123156108116120)) (lf 5436465227) (lf 811059) (lf 10469572636)) (node (node (lf 33538393350181) (lf 972852292208853000) (lf 33538393350181) (lf 33538393350181)) (lf 48934106603545) (lf 3391773) (lf 117659287601196))) (node (node (node (lf 46731190542357) (lf 1144030866067587130) (lf 46731190542357) (lf 46731190542357)) (node (lf 34638576115755) (lf 972874282441408560) (lf 34638576115755) (lf 34638576115755)) (lf 15772442787) (lf 3457387)) (node (node (lf 102814874558611) (lf 8634058127770183745620) (lf 102814874558611) (lf 102814874558611)) (lf 57729259987013) (lf 129207784521898) (lf 98966247473176)) (node (node (lf 55528894341157) (lf 792721503199559712) (lf 55528894341157) (lf 55528894341157)) (lf 131956429430988) (lf 7986667575) (lf 8634103132980131954716)) (node (node (lf 7449468967) (lf 6125039689778361270292) (lf 7449468967) (lf 7449468967)) (lf 123159866671256) (lf 3522861) (lf 8486340042399976734772))))))
set_option maxRecDepth 524288 in
private def p24438 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1d22592c59f07b62c92509c25314252e3e2338490971b0e141ed83a69717195c3334b89812a091a058c395081d02ae058800901552e1e2ef865a850f168430a8286970b0e3c1d84b83859a0bd25c0c6630cf92dfe02881f296fb08341b984cd16f71a742df853e96f315b424f4b778c7a1aaa5bac41708a52dce1c783b28c93192433b46a9866a1aa25b8c6370cd2123c2ae83a496df0e3c1db4b6d80a2040c09644eb8d3e19cc2754b6b8b1a0f5a5b4c58d04c92d9e34e8b658cf213a25b1c38d076517de33985f696c30cd42094b5f8b1a03041324b5d844e2d6e0e2829496b310ac2074b57866a10325aac5e30d552d4e32d845096a3163406083f107a12d3e081840e969b18e41d34b4b81420eda5a4c47508e60052359c4230d652d1e238849e968b19cc34f4b43871e103233bc4190ced2d060518248967f08340f24b3d8106047a59dc3350a4d2ce61448b378c02177259ac1c509f52cc6598869e96671a7c1108b318c020a22568c1c5051d2b3e113828e8d6f088414446b58146092a2d8c5b105211ace01d80390d630a8c08ec14f02391a4e23484e88cef0e1c20445d38b0a16ca2e4c6770d25032e1ae833c8033006401580610d62032c2e985c88d63045c02246af88ee13e2356c02100a906361ca840c82ab01140c681548d530e5421a840c8be711fc2f946a785a20b3c2b846a3871a0ec2350c22504891a5e23884988bcf08b414a406f815202c403782448baf16fc349418d8b96179a05ac257016a175c0c642cb870e0b2a2b1c22105050b2e30a8562805f0b2c017468f8c3e1682278caf1030d096612c85d7016913be3238698879f1aac330845084d318cc355426184c215a4134404980720122018c3cf07a100a6014803089db163c27844eb8b1e13b2274c58f09dd12562c784ea8927163c27444058b221012177c5730925061e2b98494805b00b40c3402f805e0bba022c0390089062e016818a831b00b40c640b7805602da05cc02b0171011e01c80468d0b0dc456842438aee090a1d4c57507510eb62ba83ac875715d41d543a78aea0e9a141c593050510262c88408880f164420340758b2201d2144c59305110a1e2c98286850b164c14243a58aea0e9233fc2a1159d125e2b98496891f15cc24744918ae6124233ac6a30d2d19ae35186748c8b1a8c32246278d46189a331c6a30cd518b635686a88c431ab431645df8d5a177a2c0c6a10b01187e310861e8c2b188430a46098c4218222ffc6210bfd179631085e48cc3198c33046518cc61942323c6630c8d18f6331863c8c67198c31946298cc618a22f1c6630bc519e6347867e8cef1a3c33b46318d1e18c2336c68f0cd916f635b85bc8ce71adc33c46578d6e19ca30bc6170cad182e342860a800f1a9c00345eb8d4e17aa2d0c6b50b411aae35985a08d531aac2d0469f8d52168234ec6b10b411a6e35785a08b031a7c2c045638d3a158a34cc69b0ac51a4e34c85628b7b1a4c2b140078b7a001a12cc02d04b102d6034802b01691a562c88b328cab0b3417945fb804200d22f9c47d0029176634785fa81c3038401a45cd872a104a000c2570001032e03380cb0169171e110829915d1084e06e83d2833b067410945c387e600d212dc38515d101262e6804884b307f4598400584b6096457440038d5a1a542b140018052000432a85f3030e001400185c2800300a42e385d900010176003805d166a16f22e6c5cd00b9173e2e7805c9667105c1c4842d080d183e356860e8c971ab432546378d5a18da306c19304c517062e0860c8beb0e1c57441bf837e017459a85f48c031adc30645cb8d4e172a109c60104252ba62b185a115d21a4a352c5631666199a0b2c02d02c917362e686a50b91188e0108023025917462e8805c83131a84311416582ca0622000c031000202d22eac05d0baa1a842e84127824e2cba2e9c6a50ba517b635285ec966b1a9c2e745d78bae1a142f845c3816a00c42e986a50b852cce35b8692803b090400e81808cf71ab433d4b3182ca061a300c05d0c021a942e64b2f804a014a346c53b0b7f16fc346416b86d20d4a0b4c16902d615c2596c0c104cd2cae07c811a9653025458c4b278af60bb41df4b19844a091a30cc5a108aa2c6435545c18b821862592c4530aea0e1432e8639074d2c8e04a8b1e9643028c1d94b1f844e091a58ec451163718dc58cc6ad0cb52c5e1c683f1162b025c1d94b13844e02741234ac587c20bb456246978d2e158a588c5e10c731a8c31c46498c921adc2ee46138ca2198c3094b0f8c6a2c3635b86489617101c584c5630c9a1a8c34b4b078c6a190635b8640960b0a441498233039518163518604960705bc0e540b38afe0f8c05983c096030cd41a94aff8aea0f741c283a495fb0b3419c4afb859a0cfa57cc06b014d2bde34285d695eb089c1224af38ae6125c578c5a10cd61a8c35743cf8b120bd41e74aef81d20ffa1eac3d50ace0f3a576c40515d716843248ae98d6e1aa2573c167039119a6356866895cb078c571c5a10bf61a3c3584ae18ade159c0c9826695bf164420d832f08112b7625a8ad480eb105c203407180e201d40944adb87220e4c00a4ad98a1a083429f4ad78b26088c156829705052b560b3819895a7105c2c8842d07121012568c50b08420d22567c20d0a1a078a566c36f06e6239a565c2ed0645) (q (ReplayFast.packedGroup 6 0x1cec3fa8537105d06763a48873120624142818362823f1de444582a7023d0416020840b020a041c0ce825f893e15b42b2825e8ed714043fd419d81ea06ec19487810aee1d243b6858f033a1d243b5878910e91d2614c82a70e911fee2bb836310fd1db614f88790eda1e261108b3902391e0640e87370ff620843fa85378ae6140c234829d16cd067e2c7819d8a0614da082c19d093e05bc0828014833b07ac020819f020a06720fcc29906c506762ba80f503760ca40e9813b015e07e40838139026200540b3829f033a1dfc1b1874f0e9a163c29bc46916cd0d8e2c98b32833b0d8c2808503033a1e021b1c363033b020c0a7819d140a14dc500477f81061cd44be897b089a25e21b1c77f0a121e220fcc13b0aea03d40dd832903a614bc0838139026200540b38363053e07e42c787fe86c707e4281819d0f0507e63c5819d8106053c5028a0913f228044ff89fd14060d8c01581f900ca067208fc08304422ce408f47ff8d3e1cd4300867309d2157c23482890e991cd62ba82a701062ef2275c9650a1225520cfc40b020a04ec0cf84eb0e6a20dc2ba81bb065200540e087ff0e621a7c339884309d211a441c47ff9086140c41d47358b6a174c2d985830b0e202c00a81c10e621cd23fac5930b1e200239ac575100a210441487f7107a164c41a473387b620a2398c2a3052e1cca275c13109d614b400a8ba10b121cd41fb8a4889d7168c5d08014891b163c275419f815e07ac0cf87f5026204ec2ba880f0e6212343ff473f90020a7439f48378b1e210a3ffc7ff147a0b1c53a47ff857e260451a82bb138512362468a5314b20b0451847318aea06ec2da85b30b06161c405801503821ffc2c982970d3e270c0a7860115ae1cc23ffc7330ffe2004401814f0a2e293a41ac223070a2f42407c3a11416112c502448d891a20ea405c80b106a140441b480b8a12140c41f47f5833e1cd62ba8015174207042bc85a30a5a16242c5883b05c61fd439a87f9101e202c1118593053a11a4281825a833f07ac53e813102762a341608a4682ab01840aa4001833e0002224c363089131061f886a29877140c6204c1b86d230ea595c29d1655305e1868c1683fb07f460d4bb588322ed25f4c50317d12e6e2818b9a97b714045ed4b9f898a2e7a5c6c41f1719316e14c8c5a960713cc5814c6789b20bd2632cb6f0679318e2ae840898c3040c2084c5f82063176207856f0529316e01d803d0d6d31661b8845098af05fc0f34c55820630b2629cb0d08112b8e57181e498a308b41314c4f8d1214ea626c509091d312e2b684bc989315bc1334c47844e0a42293c4f50a4d31162c28395087a0f32621c43d01612e4614b8b9098830b9c5cd48f3988223cc285850911d523ce62089530a1e23ca620c5010a0a140c4764c3f854e0aa43dd47118af6258a379c711083a1bca61ac4cd186930f626684c912a130ee18389c098731e7426588cc986f232461ac4d30f5530ce48882e711e130c626284cd119930be011806b01ba02a2616c38f081d0126031836500912cae20e8b2a985711ec00a4c29895e0bd227bc1670395097e5d0857109ee074212ec47d066613e20b4c25f04ba05a42b882d50029309e0e281ec984b0f7c1f189069847143c2474c21853e087c5744123824601525ccc419070e0e92556c6370cb6115a016c5ef0059270e5cc8456938327041898319157d2706554831f155926fe4df89c305f6270260bc305182d307e0de8ad6983b15a41eb430986120c544ed4c1b98362aac1908aac98370c5c18c8ac283fb0c04186830b156d05960fe81649833279c17e89e097f3040c5fc4bb388322eca522ca45060e291a60bc2ff13b9305623485030921304e2b5856507a5304627184e1181f11bc24f44bf88ce123a25dc4bf0aca12ea606c38d076d302e19a84f8981301441ae4c0782fe144424b4c058a122f2a601c385074926d606989b49803040c0944bff96f20912277c57b09de2c9a5fec385164e11443208658800303440004bfb83a22fe6116829097ef0e5c5fac2d50ae12fce13b82750f292fc634e867909252fbe33c864e961710742c8822301f22c2a5f6c38d17d716342b84be985c62f9e234848e97cb03042c68be3872a10345c183d697c3142420f83e7099a0b8c5b8439f8aba0e7c0c34bdf8d3a18c41a74bdd845602441244269884209a43424bdb8a2e11ac2494bd980a207ba5ebc07904952f56331868a97a710ac22a4bd18afa11ac5744bcf88ce15cc5744bcd86e20f3a5e5cb9908a52f2634c8bc78c7a0e925e2c3a70c7a1a625e1c09d04952f0604b812c8c0f19b43034bbf80f204b25dec5a10bca047a5ddc46909212ee6261849a976f0cbc2494bb587d22ece1c383a69763164c5bb4029871e104a00bc01700512ebe34e85bf0a71184633c86108d1b1a3434e4bad8d3a19b42474bab8cf212525a2cb4509292e8e2c9829b174514f634e85bf0a792ea62c98ba2969b2d3434d4ba796ee0e925d2c6690c5a15642484ba38a0e06f434f860105052e860b6816f0ae12ad62b8816f0529292e04c824a889311242184a49949211242278a4a94932ad42268a48973f14245c74b9d872a2d3a590c3ef071a2c825cdc469030d12d625a8198973319843554b9789f62bea2eac4790b1615c205cc5d501712e560dd828e972701440974b918546) (ReplayFast.packedGroup 6 0x145c232895b122127f64fc85771046070457d81bb065227f43c78501091a21fc28a851708ca256c3c349fd865206ec41189f90aee27f4501c501140321fc232849e93fb020c2db8329129a24fc50089fd0b0a24b45698b0f171927f64fe85b294030acc4ffc26d10c927f6607852693f3208c0e08afb03760ca44458845100e140443f848d08ca11ac28a883d12b7160c25b84c10b66135c159819690472104411895b1303159424f495b8b66149c19f846f05a615c4116897a90470acc4bd43778196041405cc1bb065202e41bb467d85c6233a324c3d9079902e62db81c115f606ec19488230c9202e44ad87370cf9256e4ad829f0aee067c3c1495b8aee0a9c0cf80830b1e2564280869b10fe18e42ae83a7171a0f641f4892307aa1c74060897c8c93245414f878b1292020c49d897b05662fec07a86490ef1246e07a877890470ca4411491381ea0a42482c14f024122d65aa812090f7119c2628509175921de1b989c290e719ec344853890c711ac43f4843856209923b6c50916f51ce61c38677161e0e921bbc83706ed17861cc80c316d5032e39c8105067e0b5424f80ca881704d40998c1d0521032e0e08105067e032c1698afb03760ca40f980410b72102c0a3813502660a445fd856907ae208c2bb85e1053e067c4a18577033e218c48645e1922a25242f0878a88170ca4082833f0022003405785b90376102c15a876d106f15dc4b4829f12091db6421888b0e8206ec41b440b837616d41bb85770eda0a7c0cf89450816243a3b6c94b0eda245a1bbc88b06ee210a431c577053e067c3c185e1853e020c09085e10c722e3441fc26d10ad208e445884106ef0ddc3a0480184e61eba205c40b0f051db6205878a8e7307ac2a7835c8197041419f80f505aa208c39c876d107e15dc06581bb06520a7c0cf835d06d224344a1829f101620023b6c73901ea1db241fc499104f15241ae476d81960d741b485b50eda245a32ccb0d0cb11db64a4829f0ffe1db239cc33f01ea0b540dd8329104e0d742da87390a92126239cc88b0e7120de151883e86ef0a8c43140cb86ee032a413c5b51085208e082833f01ea0b540dd83290082127c39e85b50f1a208614f8577033e243c40cc819167a1e0a40cc5dd161a19dc49b478d8b6a25a239ec1bb0b6a222c4218739906e167439b82a30e721cf433b846916ca193a082c1050e93014408f80fd0e911e062db88488e9304b4095840f073a074400586b782ae02b2347c2990d6d13b634782c8823f0144081812b081e15bc09a8290820b041420780b10ace15ac1b1878d0f02047c4138749122e15dc2948537066206ec19482f30982246c280848d0a2e244a08fc0b1081e159c2b583630f0214dc19881bb06522e442768577122a16dc179811f0982145440c848c823f0fdc2c785770376149c2d982ab11f6047c2b186150b4220662808918823f21dc43d8873023e21aa276cb910a6e0cc40dd83291042208c28082f31032130440f851709d920660dd83290a2a222c246478183760ca45c885b5104e245c24f867d8aee21d2276c819103e11ac2bd878109da126c33e84c30cd62024444c2ed094d1e360828363081e15ac194878d111222d424f81bb105d22d639881bb0652127c2ba883e91130d8c207856b0ace06ec19488890b6a127c14f8575033e163c407848d0b42145430a85b30556158c448488986c61cc4194840f0ad606ec24f88888eef14043bb48898aea218e0cf8838908f0b8c57f478d820a02c420783630f1a25a241ac3db0106053c5568b8c8f1b21042b585b70b6a127c14f892912921e34041878a8f1b15d45c6889509d62ec21b1c40f073a15bc2b58383016206ec14883630f1a16dc423482f853e15dc482478d838206ec14f89810aee0ca43c68917093e20ba3c6c86313020cc4194878d093e15dc0cf8835111222d40418784916b163c5c6895b0c7a14043554889833e24923c6c0151296013c155878d0106053c45a83a70c7e187c44482c8916b0f9c1ed88b493030a7c159832912f6127c2bb819f12fb09b442e497b84da2182431c5b5108f0a7c2bb8329093e24144b44363881e15ac0dd8362906f20fc4214363900e222c1948841033e0d8a403c2a30e810d8e24f8838820b06ec07a81050b7216dc08381390276201c2bb829f106e25ac2808363113520de29b8862900f1cc44458837065206ec4218807108d25e62ba8806920b067c4ae474385461d0a431c26d04c2218a481c78f01062462445c5751049201e28085a110fe18542af8289100d222610181f2906b067c4a240b9853e250c2bb819e805700ac05c4105820a20d243fc58f16cd20d641a835c8c1f183c56b4879829e270a43ac19f12191db63b6878a907f067c41d474f85320a9c3a748358702153c0f9482f833e243a416cb81092120761f3875e901f14044ac480b87ce2322400c76d0f051ffe1f388ce8ff70a7c0cf4737853e0a8c39b47f58ae6067a3c4c4cd17d11de60a7811a8eef0dcc5bd476d81061d2a377c1510ddd1d2e0a78457170e046a29bc16703a1102e041814f14020af4501425f8106053c503419d87ce0f6c45b411f8a2e2b12082c40b01ea0cc40dd832900820d440278105020e097c29b8577033a15dc08f876d0eee1d2c28181f88edb163c1538b3d0e6a177428186010d6e222229bc7fd105a))) (q (ReplayFast.packedGroup 6 0xe4194895d0ed6040c62f840f037615bc14882b110920a7c3fa841f0e791dae3a0872f02fe0a7c281858f0aea1dec20f869d0cda2e6c171875e833f067c4b4473f872a1b762c680c107a1067e01c8849054e109c2ba83290ed61b740cf81bb0b1e0a9c2ba84270a0616842f2869b0cc61814041873f02fe2e6c12182e3043e213a3b5c2a7084e15d419486dd033e1af60dd86bc8dbb020c153858f084e15d42dc89430fd2141c34d85a10c7217945c687790dba248a3b1c4f718a11bf60a781490df91d8617385050aea1aac34d819f0c66198c1a681dd18751d261698bf48e870e0c07a840e8e7f16e462e891b0fc5047e281811e8e6f198c61d47358b1631421bbc3770a22143c3ea43778fca144c475411f8a0e14143e940398b6a0ddc01c811f0e6a1cdc211876e8e6f1cd42dc89088e6b0ddc01c841f084e047c39a46ed8dda1cdc3b084210ed11cde211842911ad1bb6212841f084e1d8a1bbc37700721b8e371876f0852236a371c425084e1d92364c6c5104900e6371891500720ddc371876f0b1e00e41bb86e30d921cdc412857711b614142d086ed0b72241a376c6ed045a1b12303c60704851b8e2da86e28e7b09b442d47358b721dea371c5b90dc61b2439886c38d8620c2371c9690d9200e41bb86e30e621acc3a046e38d9200e43714731842a07b2371c58f0aea0a8c0a78849010623e428285a10bca1b8c09046ed8bca187c0a782a3052a0a3c07a82ab023a0b24020820303dd1bae282850311dd1b9631e83ac8dc701040f846db87ce2332364c5b50d911b4e13688508d9300e436486db03760ddc26a89150e6e0ca4371857711b61b4c48846e39116204c369881e8db700e41bb86db108223d43c580830b7225240a787ff119e0b7c1b68aad07591b7e0dc86ad03e51b6e36480390dbe1b6a370c2730f3d1b7e2ba81bb06ee0ca426a88f90a0a1b7c3c3829f0da51b7e15388748dbb03d405844d588de135236dc6c900720ddc0dd8329102e1d0c28285750da621fc41e846509ab135424d4109873a042420746d9808207ca364c5b50d911b4e28288628d9b2ddc1d646c98d920ca436646cf92860f6c49146cd837620da2eac22d0ba91b26194803903760ddc364433b859a0cea365c56f05211b2641c88070fea21021bbc103081e0b4c19d40398072317c1bb46c584da2152361c2730f511b0613687448d7709b442c454b8f2a09bc3fb437786ee00e40f6854b09410dde2dc85b5123a00e435f8377067e0d8c008800d015e0b4c2da8afb065228d43c686bb129d1afe098813505251aee2da829f06ba010435d813b027e0a542b483d712ba163c2ba85030d5619444a08ad3125d1aee14f829301ea1aec2c785751032140c3bf86ab0ca219dc3ba46bd845a0ac414746bb8b1e250c3bd85030e691ace13987288bbb04ec14743778072041c62e436386a2153c0f740db8b1e11a428180cb95e2124205cc58f08d2140c5f8403981720ddc06580b901b600e2065c0cb0b6a1bb205cc7490073032c05c8363007606ec19485dd0b6e16e4359829f00711ace2c7803b0d921b3c39889788bbb0d8c0dd86b30bb900e635e80390ed61b922eec03b0d7615dc14f86bd00721b942ee86d88d7b15dc01d86c30d7a177628081f88073163c01d8039167a1cd42ee85010c02316c36e46bb8b1e1b2435d86cf0d8215d4151850116a91ace2da86d30d8a1b8436c86bf18b62cdc35946c5853e1b1401d8039167a17743008c5b0dbd1b0635d86b30d950d8e01d80390e7e1b3436086e30db62cf459b8c5a817302e41b189f881731bac1b180b88dd70d8c065803b007206ec19485b50e7a20843754363820e0d8a4b3c3b107220e3c19f493d8b0a15c2205c051038224f456d8afb01f6102c095495795b60ec24a5c29f100d24f6006833e9257133446747f9853e0a5c3fc491787b20ec2082c5731071032e08280cb06ed21d62ba8a008ff7192c5a946b795a624b2293c2730f61123613987b28197032c082848d01b7036c2938a310aee06ec194829f13f221d2293c9f90a4d1a0613a87268a4f036c51881bb065220bc0dd83290a4e282435b86810ff61404274846912f91fee2bb87fb12b11ade2bb86b681b727e45188a3d127a245c2c8857700a22bec19480db129613ac14f869f161a19dc07a812b02ba1c8e13a872081b701441c385910aee259c4ab8509053e1a6c34f8639161a19dc56980f5125604b40958079176a0e9c39183d901b60f52523c3ad074a09041cf4a3d8a4e28244bd448d820a032c51881bb091a16d43c68329105d1a4e28186928d6f1fec49b468180a20ca434086510cee03d419f8011001a1ada293c0510a4e0cfc2c18011001a0b4c16a86b7051a15c235bc12d0d6e04aa51ac5b5109128c65188848904f03d4096448d80a2209c2464a0985662822518c5b50b6e282e1c08c088e9f0a7c398473f8e9e1cfa065c10501960dda504c5870b65281631e866e9407280c2a9855509d22fbc2044a038d3e21fc5868c6293fb160c26049f9867e0b5424f495b83a205bc24f448d867e0b5424c437783a2004c19f40cb820a032c1bb848d12b62124153879092b7256c065810506ee12342bb81bb065225ac501896892b7032c0828377091a2122411c13904c912364fc829f13f215dc41181c115f606ec19489fd12321404246887f0a2a) (q (ReplayFast.packedGroup 6 0x14fa66fc2e311c10d561b4835497571a742348baa8bf3198c2fc4cdd88d615f428b81850951336e34a865110c5336615a829099af0eac5028be6902f03d434a4029820600a239bc7370d351ede14f87b68e730cbc1738b990e7218ec07a8679102e0a5266ac2e71921334e10f838919a315fc57443778ae6206208fc11f06ed333e2b980da815b002c00780ac999b15fc1e048638b1e141c4314ccb87da22ca0b5c32902d514f610682a10a791fee20b87fb08091a36106868c99932c342034cc7813e0922662c3ad126301e412340ad815a24c258ec2df06da0f9c58e8b9881670e2421680b299870b7c3bf4cc1841a14ea65fc1dd06991a1e25486578cae1a1a65ec58f12d132ee03c81289973163c3164cb781022ed246ac0c104d5208641088d4996b0e1c19783e705be0db41d28349196718c431d4c3b84da213a03ac38700e924c602b812c91fb24745d38c3b16a5235e2c8858f12610f2e1e5857091ab235c210841711a9235e46b841b11f9227644e8421115532c621e8b9c995f135c24d4cad853e0a843dd4ca99952327247fc5910b1e23fa655c00d009a31aa654c3e907d62312653c85b07ce213a652c41f083224ca651c933070e241a650c81110620f9c4124c9f902209d43844c6d84da31b264ec7190e120f9c3894c9b84e61be23b4c0fb0ed22de414a4c938b562de41484c91870a1dfa0cecc93033a324239cc4190e71326611a828e984b324c0ce8713184a23ea649cc93120d325e20b8900992b04a409c80f0991f105c6474c93918a0f744904c9191f60f844594c8f8d2a10b43fd4c8d88d6145c24a4c8b87020d4a644c6ff04e21fda3dbc2a10f6d321e3b5835c977b0ec45de83b6990b132441e4c83844e2d023dec2a10f7932061488c7f826a04a263ec78d076d31ee11a829098f310b44964235846608d400a4c77812e31d613682750e0131ce1b98ad898e308343f74c6f8b22163c49d4c6d84e61e5a635c33f06b531a607d8ba688170f1c1d8426b845a0acc2c3840b04d52c0e1168a090566161c1478b030ae12b7e34f8b0d15bd318e62a810316092f362108bcc98bb10b43fd8ad2833f0fb40cf49f993f2141c28087f098b7316c28285070fb1316e3f7851311e9314e1ec83b88c1b162c3064c3f8986128261dc0f50376280a60ec3830761301e17984bc960b050c5824bfb8f1a0ec23b1c0f50811187611687628bf308342fc861d0cfe07a40dd8041051e04bc5dfc2ab028e0b220f3c5770d361a7430285d90486079c0208bbe97eb051c0944ba7845a0acc1484b8783762d4e11682b3051d23862c888e0967308b415985870ec50d2e1b88043069527e64b2850d0fdd25ce6038bd515b1254e02189728fdb05fc579464d877e191432647e58fda143428487e48fdb254c28887ec92cf025c1dc477988461de201cc5b5007225a23a5c4230e9523ae152817f170d00e62dc8b3900720cf22afc2750e2d0b5616a83638836105c47342d59266108447140a78c0a157c12140398b6a21242da803916722e9c05382d51672302401c836312cd0b5605380390aee2ce414f82d516a6140c2b7838306522fd44fc88eb0fe91d8e3b1828e96a715bc1c18b3917ea0ca44ae8769052a03d44fc85070fe527e62c7869f18a6250216ac29f0aee163c16a89f912ba140c5fd869b183a2fbc5a94c1d843e219a5fdc6bb082e1cf216ac22d05a92fd64a08417129d1af62c5847b0ae113de49b84171285029e01c8b3909ee2e9c5e8829f0aee163c281869f161a1af419483b1076e1aec39e8ad3014d2fc6597835c814f0cfc008800d014e0fc449746bd86522f4414f86bd0fe92fbe0bf87f297a32f1c499841d0ef52f1e20b84230ee913de59c89f912b9102e27b828e86c70edc1b1809708160ff23dcc2a10f71072e0e5829485ab259c19f82d305aa0edc5f68bbd812e0ff25d8c22d17d92e9e1c8833e972315b41474b878d362d4e3028b5304850476021811c9703136c2504b77848207a25b5c26d0f7d2d9e2da895c96cb16242b84b5380f20eda59cc039071e041c2074b339062108c3a04b0f961e1d94210877a961f10a421188e6958b0f641d9476992f2072a01cc5b500711d9e3b38417083a1da23b3c8fd08461d9a01cc03912392ab610a81f2807316d401c4a758a2218b2529ca4917cd293e1718be914932f1c3374a3d870e28c61c2891e8e570a8c150872a8bcf109c2f34a0181020e9a4bcc475093d12162428ae8807300e44b449358a1e246e173877e8ee70f9c17183a48bcf106420f8772807316e401c89f90bcd23ae07a81bb052923861c3877e90eb01440f8473583261cd2417c2a502fe1a6c3318b9b103f0b8c4694819854a20622f3c0390bcd08f611e8ae88bcf0ca44248941103e163c2ba829f12ba20bc28181bb0d3e2c34136867710ce03d42f3486385421aaa41bc2730f4d208620c8425083e238240fc419083e24d240cc17f01b5205e0dd86928dcb1b9433748138016065a01cc5b50071201e10f857d0b791f561b489c2807300e448e419f82a2270a01cc19f0faa00e43c847d58206103c3c6c56b093d00e62dc80388e87162c1334039909200e461f894f0fe61d0c1f388d28e87053c0418969084e15d42c785070b421aac2f2863d02361d0c1d3419f8b72067a3bfc575174d067e0cf89688ed701040f4419f833e) (ReplayFast.packedGroup 6 0x7944a0841910c618b431e86510c360e9c03c826b01ea10241aa817f049221220f2c0db02060a540dd843702b23184095832900821a4c2fb81e48bf317e45dd4aeb8542337a529c2e3099a294a567cacf0832106c46d4acf92021094471491b8d4a2e7a489c2b501f60a4246ac2e3114d0e8e17383a2905f245447a82a112351da648f8cd511c50e8e171889e84b715fc12d426b85222efc0944255870e0e2447d41d7898a145c0eb424f8b6e036e06d876912861da406d89550ed2036c4ae876901b620bc41c824f045a25f2127c0db0ed21fa4417825509ee24dc41c824f0746248c58b826b18e90e8e2c782a50aee141c34f8b0d0d2a0e8c48942558ed2036c12a8838905f089c41740db91aa036c1138acf106123ae2b988ea95bf133440848d591aa2b3e06d856f049e08b463b83b691ab036c113856f11aa2c14415497b8b1e106c56f48fd8ad60e4460348d784ea1c6240bc5890d7715c430ec4791855036e06d861d0e7a2ce44a7461d81b620bc418440b99da1a52135c38d04d6102c5814533887e2e7206dc24f01b62c5c41785330b1a1aec30e82b30d011aee57588488a67093c06d8b17105e079e63a8c8881b71aec06d882f03ce105c2c8824f0ed614cc07a81e7053e105c2c8876b0ae61a7c5868695167224ba299c29f0ae62e9c14a87f3037616842ff827518ae1c9c0208bc083cf105c2b988410f7620a443186510d2a03d45d3884881b71aec41788d503ce03d406d41e7882e10042b9826d19b5036e41786bb11aa0a7c20b85910ed615cc14a81bb03ce11a406d817f0f7e334c3ef41e7853e1dac3f781e710c1036e46a84170b2211a414f876b0ae61a7c06d8673092a2dac2b985a10bfe205c0f185331989235620b85910ed615cc3dd82a1109216d44228b7d10211aee46a882f11ae093c63186ba91af093c631882a91ab093c6348c631281157e2af882a905f2d04127476185421f82127c24f0ed22574127894f049e1fcc3b08af50ed6093c20f8573197a21244178968902f212443382a503cd1f6e424826d10cd1ee62c68b2c8ed7144428187ee8ec32474127c24f0ed224343b487e915ea20e415289550a0e163c4a1841f0aea1aac31e865104aa24dc65b871d12fa23545d3881712450e8e159897c84ab040c5d3897c849f0e8c658824f11ae161448389331946329412a894908d2140c3f185730ed620c43f184690a0615cc39e8ba70ec22d4a3b5cc47159e1d8607a81bb0542218c34f86510ce6101c3ed849484ab093c15982550c071cf44184255849e0acc42d822704e22e2438c424f87461ee457a841f196215cc637824f0f761fbc3f08503053e1a6c31c8cb70df623545b5424f92f60e8c6588c6f0f722bd420f85730a223364150869b0cc618e412a824f089e05fc65b826d17360b8c42788d50e11113e2da884484ab210465b826d0e422354430424f8ae632c463785110542107c34e85d9070e16143b0824f02fe19fc0dd8b530c061b4a127c2a1083e11a410685730a220e1c12a824f0c3a1fda12ac20d0a22107c2b982a10d56194434e85d90d3618e43168689070e051c22783a70ed601e447e8ad8849f18b430d82c9049e095457446038a2215cc15086ab0ca2180c1aa8515080a10ac2e94cd999622bd42c2861d17e925ee57a82b312f62dac3dd497b87461ee457a82b319620aac4bd8cc58b6a308265dc4c7102130864ff884492f731bc5fa8c2112f62102610c3870a22107c2b982a1041a218c316869d0c7a194430d85d90592051c22783a70ed601e45bd88fd8252113447e444f828e107c4318651070e112c2278075080a14f407a84e719d204aa3b5c511074e0e9403c848b0ed604ba369c6d310292fd635d882a91ff2c3403a48fd81ea01d20edc2e71989075e288857303ae18b434f80db0d1219cc29d81d519cd075e0eb86890cd219ec5dd81db19cd1f6e21585150b651ee61d18cb111fe1f6c3ee891512021ee441282a5082e15cc34e85d904da21545a988fd03760ca41978c5711b601041ad47b98b0a1ee4575c2b30c391ee642a8227171233d21d1caf515d61ee448389490fc62484418817f07462ce442d43a3870a11a4281858f0ae6087c2bf83a318412bae3b48cf715d62bd466c8cbb17ea0f6c1368b3910ad2fd665d8b390ae6107c637829f0d5618f435d8387074e01e41368c6f10ae336c21680f517ea2f2a65dcc6f083e15cc3dd882910561ccc42082a110c610b431e8651179601d45c6814701ea32ea67bc5b50fc91cde2b9858f0e6d1f6e28885030fb52bae57a8aea99b333642b78441169d33660818cd895d715cc47d87dd122a209428882a10b1e33dc07a810315d6240267bcba70d89336e43087bf10ae336c42c4cf584e21c4a679c2e705c622923b0c58f0ec1180e281858f0ae60d5405c43a388d2163c2b983850b7a199c3018b9b0746090a3dcc29f0f7133c6026812e99df198c5cf41e782fe087c0f34675843e15fc33a4ced81ea04a2675c6630cb920b621683be8f7b0a7c3de4761865e1d820efc3711385075e234853b03ae077c4168ce686ab0ca410682a10ae616842ff81e9008219fc27383550a7933a60208ce28fcb1f9428085070a061f9a575c41715d61a52673c46909292ad655a81ca960b040c5828b4e99cb163c5788be68ce317fc3384ce3854208345714ce197aa)))) (q (q (ReplayFast.packedGroup 6 0x1f3628685090f9934fe1118284832f07ac0b8416782ce065a57cc02315f132be2378cae9a7b17ec0d8406b80d6031a5bac42d16e934de69b8c750f7134ee2118bca9a73322400a8089048d34de23c82f1097934d62b7856907a117262e484a69a6711dc25c4d3188e232ba697c337081934b656a81b29a570a7431647678cf21d9a439c8730925063621e818c8c27184c2034bab8ae62eaa659c42507b61a146598c029a53143c47a4d2790be09b441e4067877a019a0b7c1cd039205bc27c44f589ea14a21a8c35100aa003419c4d2588e213ea691c3710c31148629084fa9a4318dc3124d1f88ee2cd268ec0f51a2d09a628582688b6315a42b381030b622d3a68dc32909f131662108c589a3303e434a4d1784420a641424d1586022aca1d6c4270759344e2b6856504cd34462c982210b791d9e3b381bb03d91de6151877899cf01441ad47398a061ce23b3c50319cd179e2f387668e570a7c3954be78a062f9a082c577020930162b98c0494eb15cc53a4d0f842a06e25d2c573174934360a48b109a170fd41d94d09854208341644b11883a0e1c03f83a716222caa683c14f0846114a682cd0512ca142c47a4d058a02141447b4d0389f62b9c2604d0180a22ab221fc1fd13be10fc4f64cff8176099a67ec4db093533ee2c58193180d33e649788d307ba247251bca3714ee0b1c51f48e18832238213bcb8104ed33de24d856d0aca099267ac18f02e122861c383aa836f03ac0db489d913a107c21288a09903162c25e4c7b846a320400a4b29802a03fc63d4b05845a1ee213bc48d160a1ecc59482770e4d1b86370881499db20dc4154ce9837a078a3dac2970f69338e21a80b099bf0bb449748978b26163c44b4c5d882e3172443c5910b26221a66dc391076d336628f84fa99ab040c09544bb95ce12ea484c26f0f7d23a647489070842236a474c41f084a239a46ec8dd121210944744cd382860a425f5cc7517d5334620f8456999711cc24c44bb89762c0c32a4819820220625f5c39517d52a965218a9d089a2a92664c91d1992253a033c067016d33264b488d311f231844a045638532158a651cca30f750b4e1698338998b0edc65fc56f048d32de133813f04c51da62b7856d0ed1222e2bb888a993b32743f94a8391360ab44334a7d86620d4a518c85904de1e9a4e8c9d114fa0c04541443f85fe279212ac2551462240207ec43f01fa103a640c08f01fe320265ac51303d132a6139879c994f09cc3d24ca3900a06f44204c9d92d206f444d4c9b839213fa23ac49b0ada11cc23a8249011b023400a4c89845208ac00a4c75845e31d263bc7d10fc60f9c3ee4c7584620052634c42106da115a631cca9193a332c48348dd883e108446e4c618a0a32d2246c48d10910e662c68399046215c236ecadb002a023c1d9439781821b741ea839705e90d66028835898af03041304c47812a092a615c56f04c507e62bb81f897e732841368bef994e215253cc8d3123a0f9c4a74a41910a2b5c42c4a37857a0afc51b4707855a1c1a51cca39057a0b1c5204a3994f20afc51c487f90fe2fcc64d4bc1978209bc13886f897831c0413b8796977f33d442a4b058f6609bc4334aeb8f4609cc4124ab5987223423f6c36d0fd926364c68b7a90330e7420747ed85be0f9c558454b98da152a2fcc845041e1e52127c2a50fd902b606d85b9015a0f6412788190d4624a446783e512ce1c82127c24f0fe62064582822d0bf20e342c680fb156917e6127896b15d602b440c87e5160a093c116884902fe0a84469892f099a0f942fc80970e4d2bae40c8b05045a2d0250cc2e311a120661278969049e1fcc582824f143215cc48e8aeb1282212420c8819177725ac26688d295d708b408182b105212866116824487bf2bac50c83eb07be22da582cb05049e1f6a5cec2e319c92df61c384190bed2c161278227015a320c48e8b890e4e0fac4694b038b1212e2575c8fb0e260f944594a198e120f7438a49b9943626e41838a1895bf0f4c0a083cc89d306ec2744acf8206104a417cbef10911cde2b383b0815b02b441789670e6d23560c781b28e6f1cdc127868090ff2fcc37f44e9865213a2431c7eb02fe20f2417c0ad01b6093c39b83f50d01200640088408d031a0442447ef82fe05ec3c9476985ae08d23b0cadf10891ce623484928e6f320c0564693898e258233ec5b901b514ce17388d4815b02b406d822d044e16dc3ed41e588d233420edc517111102b606d80ad03ca047c299867d03b61fbc49d83870a6631bc567882e83b719f40f280ad01b614cc56780db0a6631bc08f81db0e721f6457588a683b715cc3b087e111c61a6c39b863902fe076c415467d815a079406d811f0fba236c48a8533159e14cc480832f08d2163c2b982a111660b8434e887f0cda18c465f8b9a8a6710d45ce41e583ca02b2135c7f102fe21120f2c24f0ed614cc48e81e50fde24ec15084190cfa23820f2c0db0b72093c48e81e50a6625020f2c38703c9072e13a8824815b093c135811f197a24740568acf0396095465e88f90e7220bc3f741cb8ec21da2056c0db0b72040c14a81bb0396247465e857301b62bd4056815d025601043f9896b11f21094671426b849e09aa2fbccc90d3d09ae135896886ab19c40f4426b81b624bc48e83850b7207963f982a1197a1dac2b9896b041a) (q (ReplayFast.packedGroup 6 0x112c6cc4dd98a1236ea6ebc3710a7d35761948db09a7f0dcc43c40c588760312609c501108102be008800d015d184e17a8c1280ff109c07c83870c2634fa02fcafd05a60f4a00bc05f002d01f66eb8d5d00fe01f44124dd78e261bdc04186fe9bab201413a870491af235c4184dd3855a34fa08bcc390cb615d416f836d07ce02a422b811717bd37460a78d3a9b9f1d0413a86f69af71eac13988388e1b0e5421e8c430b0a04e41e8470b8e1614243864d4d929a053c3c747ff8ffe25221e3cbe301630f1c09c80b096b303d45ac4d4b8e3a09d441c4ce98ad215bc409407380e6042a66bc5b510c933061978c5c98c3022c04d801493931434660411b854e046a3b9c41f0ee50c1618289c898930cc46bd4bc98a0e33a2056c4810159283e2138a0e8d63108c35844b78b1212da57cc0dd15f12cf623b8d4c819b0fc46a54067819a019a475c51111d52c762ba8bc8940716445014a538a06294a555c50319ad0d2e211834a8a7b143429e474b85461d2a08ec2a1023920d6213883483af163c0eb46758aee19d2554c41f1639283e1538b3c92e3106463046bd845e1af2181c56718910bf64b88a0f06160c0c17e89dc92e325c45548317061e278a554caa9063a276a4b8c97115550bde2b2856d05ed13b62c984ec8a3702746c6416b88a205ac2024207840e146c29d4dcd86762d0a6e5c2ab0a2a174a4d8c4211361372610183690a7d371e2338b9d098a28144f24dc58d3e370e3008d3e9b23142c6c84dc1832a05c26dfc5751699208e2c38ba7045a0acc41145f7883a03e42fb4dbd8caa0d4a6ddc2a30d352bc62b984c708ce143c5788d4292e325c455e43ad81060eb208dc083084e046a6dcc96312d6145c4b44db7866a36d627f84fd0ad6169c2064db388821044206813b0ace16ca6d8c5230d5d36be2c382b704c522b62b98575115936b629584f8837f00f40df4cdd899633726d5c1c702e1090e1108299048536a607c829d02920ab45958b371a7d369e07c8d3e9b4b119c4f241198ca2192c355865b0232114a39fc43d0e7d000e2c982230005368e21e8be497a7145429a8bd30b65368621e839516ad360e20f83e705c6291a679cd830ad62d82669c2e301511a3e0de868e973b0f6c66948d999e622c417088d8879f105c1f0842d079d1dde2818b9c8e5b163c3bb46cd85420a5c39640a98aea1b32007c00b001e02a2695c5931a55367e0958025025136760de8c8c997f027465f83b28c23125430882828933126434b847318d5366e5a4849e9b330a745aa8b2a8d4f009402a42f78d4e0bda61ec21d04912de65bc8248965b16240c98b2d18ae03042b7814307a119662298659080917061568ad70b820b220c4c1890d2730f434989589b2f213c13688108d27120461e86929b2b004c0e4435586aa12426c9c1c503e136461b885389757140c5d54c23871a0e4467d4843817a08b442149e585ce308a25bc47905e212da132c5670ade09924b8ca0f062627924b7c47708e2137245ac96f12e222d24dac509098a119c29c8bd5091d02de05b89b49b1f16d413b4d8d87e22d8a646c5011919362e28b84c90a712d3e1168b4e9b1314546924d8787fa0eca669c38505ce10941d24b4f99a62d3a6c2c1c509fd360e19a84fe9b0302941244d799af2109c2118906994b2b6c1db4c97994a325c4834c2980a60d6a5bec5910aea2df21b0c56d0aca098a0c4c8c918622342017c18906c20bec01745af895e30a426e82d1093d13ce2d784f30ae1151e2a3838090272e840e840378352204c01b4d33817a09925d4c5b70d01283e50789df060e2ac2507c2fb060227a2441c58f11052716387827510291f1e14d822317511f063e082ad0f8d1c1e3838702936b26d44e280d1141d26d606c89b4818b03142c683d0910716442c98882986730cc4a84879854621e2625c51f1a652d962ee82949397056c231423785a60ce411b857082ab15c414584fe822304440aa474785460a5c3a349c9860e0bec4f0497b8a0a25ea4e0c14f165526ce1c68b6483bf10840ef49b186e2115a276c29709d902e62b980b8935f15a42b684b6861b180456b41d989860c344e040f781ee01720eac9b103b226bc0ea89b283b307640ee89c890f3108c43c49c78ad2312a4d8c9b1138e07844e54d4f8b0611dc6a742378026004411b4d7f88de12dc26084d702cd35f60c9821509b206ca6bdc39b1aa535e63b7841f0ef535de198835a9aeb07146b9c05503e135c6260865509f135be1738be69adb209417388149ad7145459a4d6988560f32352c6a5091d359e0cc81b09acb14245d6c4671759358e041875e99cb140c6724d61921a202c4a14d5f899a22ca6aec76f01021d026adc50f17bd2c0e2718b029ab311dc27d4d5788ee148c27d476784061d9a338c1bd182a19c433f4d5585661cd26a9c413027a10326a8c2ab050533a614d8ce89a9f148c25b4ce1804a016a0d2c2290489068e28481a3034a338424b4cd3827a334a6a6c5830a4612e20edc4c903b5352e1c68d498b1a03041e9405787ea0ee2010c02100ad2d461c68b5099b311dc66c4d478a3e1aba615c567185535160c981b29a870b846114c398aea109c31649bb82ee05e441c40d781ae1e743d584cd0f61035e06b88d109a313444ac40d789a630e205bc0cf01aa035c4dd406980d202da6a0cba10391) (ReplayFast.packedGroup 6 0x204215dc02f08321aac2f1869d0b7e1454346853b0fa2080c5bf81f30ebe010435080f9141e2042143c419005e0a1c14b85a10c2a213c56b81bb1aae2332143c419070e00bc233884f044615f414b8ae88493014409640678b6a019a0b6c4c304f9019e45388b311a22304033886f119223cc1738425115a00bc14b8de90d3a19cc336863102da24ac19787390a620d220b6c2e717ce233a033c8a7116614740b68067115a21bc460842501ea00bc14b816f8a4611dc34f8b0d1a3619da033c8a7116605b4437851d09ba062409c80f511920b9c50f816f05ce22fc4658067097d05be173842502dd019e337863d0cce2c3421283870cee2e6420383ab06560ef403385db0c2e10c4224844706f22aca0b6c16d04920b4c6d8427d9a9e2bf46d84249914e22cc21281890a3a21bc45688c905ce0a5c017816f175a232a0b7c02f034a23320b6c8a702da2bf40b78d57118222cc20d84770a4627f46a784e30356160c28e832915ce16dc46482e704921b641a64249870e18bc3158639161a2e6420283d91ad206720b7c8c11166234426e818911920b9c20d802f10de16dc1bc8ab306e20694461416d82da36c427e88a7005e05bc43688bb115222fc45e83a3084a069614b887a82df13740c488c911660b9c2d3816e82db229c0b682491b6200bc0d2886d117622a445f88bd0f960e8c212829b10f506966d8841b0a3a22b4017818909ba232413e886b116222bc3e4829b0d3a19b45cf817f101206940e4427d85ce05bc2d28d408493229c6d884dd031200bc124886d117622a445f88bd074610945488a2f04fa21ea124cdb10a3a13740c488ad1192106c017824910d622c401785b706f222ac14b8371153a0af45bd424988360b9c5488aaf02de16dc2d3837909f22acc232834513ca27dc33681eb0d3a0aec540416d82da06ec45682ab049200bc44f8869114a228c20e80f9053a14241434249885222b401785ab0b5213e4357896f031213cc43688bb115222fc45e829d049113ce0c4810902dd09261d18d6482df2ae45578403145d05b612481c902de05b4279424983860aac0dd88ad005e16dc2d4882109f21abc2b6847d0312148412487550eb21d4c3ad87470eba0b9c6b245219042229c3fc88ad005e204428e869f0c02158c437451d8a16143c4634249811a0922226c14316ad08060e28b911b09038e2b78ace805f234c2c788cf168e36d42db8ded01c610f40ce802e821322cc29988c881c716dc6da8ded01c60f640ce83950b0a31142268b830819038e29085b5021208042db8db501c638c404c83fe840316dc6da8ded04020f640ce83950b0a10f46218c45081a0b3417a8523027616ca100cded130a10f4017c5b51b6a16dc1fb8ded0b1e38c425184770a46302c4d58379133626941b28e25132e0804357851d0caa1a0c01789a0930b38b42da80e38b6e36d46f680e30a43160c226c5231c4a16ca071c18909ba38c44d683f707fe16146d08be317ca0de407189a7130a113430141099c3e37b408485b71b6a148471783f71c62355c0e38d2e9c63062426e89a89c5f04241ca85f31a5e08cc49e4521821217cc2908d2f873a34bc00a4e2d963e387a715c5f30ae136d66f68b6f0b6e38ac6da847f1bd938ae6f68e1f1c53041c6214521838e14826dacded071e38a471584131bda38a411b8e1f071e38ac7168571051a36d2716cded1c5616945a14e2b9bda026c70f833718c208d40e38e25051d38a62c788ce9ac7358c4594e2787e22dca68fc5231a3d2c6e6838b1b1719389670f82b31876388e57a88109bdb164446043e387c637b26c4c1bb1b11388632d8d069c3f164c4374131826204ba576c59115d9023604f808c9c3b01445c981310259386e3848271109d076e23581da97ab2f545cf4bb7870a36fa282c505176d386614e85f6989b0a7403f4a4d86022932423c2e308ce211c502ca051899385e23383851639385628b89c89c2714045744485890a1dfa708c2971ba5383e28085170a71383623384c5091d382e0e382949c1307140a1829290f715cc43d4d15839213ea182c30513d6345455f4c1b9b722a9a4f3cd4109fd0c1660d830513cd0d0e28b83430a7130de2da848c986b2264266886e92572554495896489a330d446884d10f6130d661a8c37099e1e72654cca91021381e104820f0fe138162b985751219356e21282e71ab50ed663083b488970a74225439d873a0e6c00a4e0390ba380613787aa9bff219415688989bfb1ca413787449bf721946fcc26f0f6137de3d8820d0f2537d63928275108937ce2c9889a97ef253449683db1231174656a81b088ff0ff45c2434788fe070c27d41ef838a07ba11bc47d08fe318202fc05f0672030423e8bf709f60a2c11b4343868e0d0c24943d1872a0f420fac8d307ba24ba039c0731892322201ec03d03ea17421f1c8c507c61c226f8c1c51a492d563bc842316a92d062b78b409bdf109417386e513c937b638a88b707da24826f5c5690ada12e2690cd2111de144c3f44d218a22143c3ec476b8ed61fa4283895486470f7457f8d21064537a6285869e9bcf131c2338d4299eb070c23f8cf489df0f841c4842d09dd37962708696837f058c0df4de38a122f3a588c14b07d22c426f0c0f91ba5377e2b985091a5537762b98ce49bb70dcc408444b870e03e42c98b7d169a))) (q (q (ReplayFast.packedGroup 6 0x77c69d88790c5a229c215842d0c3623041c781e516ae2d0c42788cf0652161c0f180b8880f327c3508e1a850f148c143434d887a0d32143c25d05e6353a098c5830a4616ca096c13102590a0e46884f30f9a0a1c03384070b6e147406d8493012e00bc4648573118a1f4446082a1082e16842ff8283086114764688067080e025c629851c8a4310b430c451d89e61f340338287080e16dc58b8097005e23242b9851d0f6e229c46288b703be2f340a3842d1802230228ec287080e13f6589806689e723440338287080e16dc04b8b1709e62db44648b1f18a62e4c0a3802f118a230445b8811082e10b414f8c0489e7019c1438407012e13cc62980670b6e2c5c01788c90ae6142445388c5118222dc1b8842d18ba323c5e6832f01ea0a7c4678b5d102113ce0818c55005238246324493866a00a2242cdc91811101e14380671906327a1a4cb4b19490a1e0338407090a327c04b8287098613440c482d3076d0a1e20388c900ce327c58b8097020a16dc2498383071e314c3fc88d10a12204464f802f06920d1443788c5116e230414387d10442105c216827f0d1a0ddc57688cd0a2a233c19486ae8927327c244c097076d0d2601788d1114e231421083710692077a242c4071b2d0a1e1438810890704fc1eb4449806a06d2203c6b500cd0b4e2b58c22850f05fc3e8416f827631fa08dc04313dd019e2da88b3119205bc2db82d3050e019c45688d1118a046c6318af5080d046e017875f0546142435585e31b7618e40a78af51022358c08d8bb301ea310c46041e38a2a14d42d982ab059105be1438067196216dc0b78419083e22e20b7c8c90b6e019c0b7828711a223140f18c631646101e650826d109e0f1e11682b316bd0a0e0bf826d080e19fa0f1c067196223041c38509115a078a0b7c5b7050e019c65888ad005e23241e388d1114e042446288c106e20e1c14184490d5621ec1348d5b0c7a233419780410756233c03c882702dd11262248c628507042414188e107fe112614f8c47102110162f98b34850f232445b82870b6e1014169819d00ce22b401783850ebe0a8c5a680791ac610c658f8810880b22dc2db88c908620a1c2024431883e2312202c3850b6e101403388c9033a22b446888c503c7388c017829f0b422d342ff8079077a1f440bf820d04da078c203cb87109d10161fb819d05050f1e287850911490a0e1bc88d1114e042414188c487470a7c40840678b6a019a1d0c33b08290d362c283c70e190cae07a8c4285a7109c20f875684ff119c2bd891a80cf21bc03388ad11920cac4688509116600bc14b85b7118a107c316869b0b42196c31c85ff04fe10ac21e819d116e2f2c2288d07171a051c1b4875f00f204bc5808b930082233c3e881bd167d09fe14b8509005e22cc462841f0b4217fc34f86010d3618e4316861b03ca213c169858707421f441d188b7171a300c13f80790af6233420285b305560d32202c20d052e142401785150a461a34467848b17910e8e1ca8da1081a233c19481bd0fe909fe2c38297005e142420f869f0c021a6c31c862d0c362e3403c827f069b34241d1814f0ebd09fe14b85090d3618e460183850b4217fc15585b30a2a1a341a6848b04fe19fa1d1cd09028e2c640948d1d10210e86459841f03ca213c2c38297005e1a7c33986010d3618e41d088b7072a3684621840d119e03d41948469092614542d982ab050a15841d183a6874300bc459841f0d3618e45c6807907420ef65c98c09028e1f521d1c0791c3a0e866b18b191021079614b802f0d3e18041118dd315ae03d40dd8c43081e33cc45b838303ca233a1a6c4850906122458e432b865622ca1a4c2c716f50cae46485b711a221bc14b889d00ce22b401785090d3618e44538109118a09a45ce8329031a22da169c3d9033a318c39f8bee85070dc455840678b6a019a08cc05119ce04b41948762822b11dc68141138d3e1aac586866102d501d6216807517662c9431a811311fd01d608a811900e9020607c8dc280cf22cc460886f0506019c456802f070e1064464832b098624ac268818908d2140c14b869d0d5616842ec86790c7a185446882d3109e064c04087d1041a06f45e48495091605fc28a83ab102237ac498408188320a5c01785a10c121aac31e83870d421d841a4848b075601e40408d631726055c38443498486327c03c8d63068b055c5c942d3852e0b4a195c8ad00ce0a0c43788c911a2142420c8297119e333c01785a10c2a0b4c4278ce50d3a1a84408827306ee1e743e8832b0742327c28488cf08320aec28b88cd032616dc462819d089620743dc805119d207c2195c8d10a1200bc20c86ab0c7a1a844088387169a280403c832b1ac61c240ae8b9285a7088c1568ad71ba62e8c0dd80f90fa221d43af42bb8b7e14243b3853a850723044648283050f14244684283883222b4437802f0506130c26881891a9e2cf423b8db10a462e5c0c981bb052e168430a8ad7109d0a0e20c8387115a019c464886f005e0a1c2c382970b42185415d88cd08ee36c429184fb065206ec576842b0b660aac1698282857700bc20c886f050e0a5c355863d0d3a19b42c3838709462e3c46882bb04ba0b4c5e7857b116e16dc462832b176a36fc38483d901820bd41e983d50b560992195c079163220440bf8d6314161f42169c2210d42) (ReplayFast.packedGroup 6 0xfb60ec824b00de008c57a8245045215b41f64a7b842e359a1f6c1c9042e13ec0dc81b1096214aa0eccb47048a092c57a8229012227b42b685690ade16ec4f38333048a15bc2b6856915ea279c57e84f3048a08a42b68af507da0dec0ec85411a29287e51e8dbe93db0cdc39c49eb955e24324f4c5910b262212476c56d0fae32223f3cc49002901fe48c88650f1e24fc03f88988deb221c054891c8de71bcc21384190de9120e2b4856f0286120a3ebc33309fd069e1c481a68553253448388e71286287c4a342838f222b5447c82a905051f4e3eb850d0a1614243e947d78fae1f9c28988ec8faf143c28887d693c31e3c48c893f11321c94588894c93bb1434288895893ab253c4a0842d125d00d601a8023049523962c488e493671fa426687f090d306e425981b0848f0bc4123443f822e25321e9c06f001a0bd218dc31b07ad091e123886913650f3656688f706da2532190caef02660f4a18dc0df07990c561e28dcc861f0aa40218cb486132a6c1898a8e84af0c3c12b8321062a0c6c4ee41fd887e07f41848b12860f0c1c4ea830106262a52183ca8d13a60c1c545431d8dee0fac3b7431786260c1c53d430f84ae0c7418b830f13d50c764f0831d156511ce2b5856508e60bd456f431986a62e0c0ec425784ae0c64188831313d90c664f48319158d275e46888a706e223124eac9d505f6275a4e3c4b103611c0e39284cd0e390f9605b870287c70f941f141a9835e06a44e34b1f86662082509cacd11ee24643f6894c89eb13d41998d7293bf17cc27d431f83b213ca12bcab715620c7c4ef42519426095c1288a169427284c5324b1d85f20b5a58cc06f0495288628b853a939f11ac28b85c8939b0bcc17e46e58fba1b943f44305939a0bec4e741d983b20c124dcc0d113720c4c1808a20962707f460c43ed806a029412543e587ca0fb41f0871487cb1c641f289209617377c62744798ada0b5a123c56d08f2091a4c1c79f065e1e9a372c2e30dca2fa20a5cd790ede1c4c483887d02960a744c1887695ab1c9c4a7814b0f212b3e38a892102961dc255cc1bd0fb91dd621384190ee92abe3c1889110ba313449b4aad86da23da540c4270b260a746df4a2f8aea1a7433682e3091e15743bf4a0f86de283a191c36f05be0c8a50fc4c508ce37ba507c2df05da0c8a1e8c58d07e603041e84a01969231d45f649f781422dba4f7cc4918e9204e409887493c706346218331020200524edcc7d093e022c04d8b48935b092c03c8dbe9357123c2ae83aa82332ecc03c811893372de404c80891b35265e5d9807916f122ee2a58caf1175261607c8e1092df341c5ac87788e770e2439d46bb876225e435d493180f230f22dec58f08d230742de491b82ba025c1fa8c9491ff304425048e585e2232e1ff8ade918f08645bf408f98fa127c050808f169112162428b7e91870dcc70748bf988a2e0c0c648bd86e6239245dc4db0f951bf610a88ba8ddf1bf437748bb83da07cc56a8d3c91732f746cd849f0ada3602434c56f10d11ed63da872a8eb311bc3ac48b58aee3442458c5091c1905ae2c7884081ef105c0b5403b807603da457cc97199117de2c985f6915b163c5a246598b2636621e7c591079d0d562888354834f105c32c41a3834e068a439c50110e522ae2c78baa8b830a5c2e048078a02362a39dc577100d0d2e289834a823b108c08e41db8af6076a274c87509d2339a377c6ef0e751bc615182970de121b62c4856d10da3222454c24b048a08a4451806f009e22960e881f09147074443a489f801a01ba026c04d004d091e23d8246911f028c5a08d8690db0bc4260486b85e21f52434c22901220eda413c091049520761b48b7a8f6b036c3da4191832220721acc36906b11d3614b82a30e99200e14b829f100520866448244903b07040b8404b80962ab23e1c2a1052e1f0a3aec56b0eba2d22404c2e716391f562b78ade813f0914125809f19111ed614f82a10f691f360a784ec88eb11d424d856d198d1f2e10a8d2d0e6107660ec8c1713b60c444f142478122091a153c427054d1f2630e84b88f6f0bc46444767856e34ca3b1c43d17c51d8626186968ebb023c1db439988e20e623adc14f18d11d6623986128eaf0e1449a475585ce02a2153c2a7010636fa3a9c42d054634ea2d2c5930b491d1e1c683d681fb0e5407e4739871e354a39ac38f0ae11c2605e82608123029404846cd87621aee1c88c6107710ed623d856b08f20ed2341c2a30d9919de69b8033036918be1518dd08693025c1a4462b80da042a048c0910029185e1188cfe8bb70acc5fc45a98a16077a2d2c58f111d15861518c388a6b0fd465f43d1886a0f42298c33709f11476028812a89fb057464a44f380ce234a218cba1039d101e0a78283808622d20f2c42d07122c2a05cc07916c5019e2da80b900ce208c6cb40b9817213f403340b983ca019e14187470172019c01788c90ae621bc468875f0a1216dc462814f08461aac3288b851182366468c807916c622da05cc8c90ae602e41ec828300ce00bc3af82a303ca0fc41fa8b131b2e23441598509118a22dc408814f03be09cc453879d0e6a108c01786ab0cc22f2c5ba842b1182282459d8b4283cb2bd464f41e38b061aea05cc067080e0fc42db82830e8e0f6401788c90ae61d7c43788d1118a22dc284814f0846)) (q (ReplayFast.packedGroup 6 0x10ac4f582fd05520b1451d401f83a6032426e81890612296c5148a910d4e039c00f89f50222290a01fc6a703e500ae02d824b006209141148a4b01b203a431585bb0e622a0c0e8821514962f0c122822904960ae40648b1f1a8e06643e581b10a9203ac07380dd028a11141dd8a7914ee2a6c54c8a6504a2285c03281f7007e0d7c015437b89ba062460d435787ee067422289d5153d0aa6154862d00fe1a24266853a85531674284807e83c30b5c1ab85af15ba07ac0d9412785fa084c48640d980b616ec10a87310dbe07cc26c86ad0ba1016e06c85b917fe00c402d82a901b214d45258e0515060a0c09381e085070774624882083bb1dd4480841d0edd049e29a8e05112e1f94341869b0c72198c54184f31c0a1f94125824500f2087409382e307561574247892b186a2e8c4d9405b8572016c1228229168e073c5418caf0a4a36e464e8a7080b7016c4ae41338266208202dc0311496016c06c85350d060a0c37187d30ae632f434d86390cc62a0c15c84f305fa07744f8430b973624aa0eec5730496091452b80790ade08742b48431024e29b41d581dd0aba26cc247428380620c2c65f86e3061600c465f85730fa61a0c525824b048a01e42b78283110e1a6c31c891d0a660eac1c38940863b384448080f90edd0c2e06c803107ea1b8c01880d909e60fd41ec87d30d06292c125824500f215bc14182fd0de90c260cc81b48553092c122809909750a1648a88f50eae24a20f0c89110ba255411182a882670cdc1ce8d5281d3312469c40d981d20914114856d0ad208742b78031049601e406c868303c233f470284f31af22a0c6f98133024e25a41548a790509084e16f82e311dd04ce54184f301320ae464d813305062bf44ae82fd15162a3c185819d0426274a17ec2e105c6236a0f0c0e9048a15b42b4821d0ade00c4125809901b22ffc6f98a831af21a0c70284f303c227e44b581270d36198c4b4878912b907862798e051be62a0c6bc8683057204cc1bc805b0fa62574509862d14b22a6c4f98a8d0d12122c63b81e10a7e2362141cd53066e2082074c3d9048a15b42b4821d0ade00c4125809900f2036434180e919fa38142798d79150637cc141813312d2049c14282a991222e8c3f442858a06334a093c1270fb90a0e01880d9049609142b7856d04520fdc0748cfd09e637cc5418d791c0a03ac10e80790d060ae469085a10c2a0a0c154828501ea0bf41e283a0850b0a144468b550ea10bf654a83068553091411480310572092c2b680eb01b203a467e84f3150622bc141cc9b07da2e0c1bd40e997fe03a212bcacd13ad03a601880d9049601e404c82450ade15a42b68a831af20f6410e86830572381427980e9026625ac4b4895d099a1b943bb812681d30fdc12580e901d60f641228229013201e41bc8307078a095c1788d3884af0de426e8693154a0aa2099cb1f13cd03665e1803081ab09c443240d384e2216a067c50b0a1223ba052c14f0e3100c601a803080a709c4428403195ea0ae402980d3019e0294122824b0a3e2ffc2b7889f09e60354541803107be10ec69a403186122a3c4ec8301152e00c417940d597fe13cc037802500f20ae409c813300d605046718463110e07cc1b482031506035437886f30e063814392876d0e39035606a831d07d6215443e8da91201029612580cf01a60ae444f80a5048a2e042b78569195e2d1c17a852515be2a0c6dc83df1545029602980a508c203620eaca9914de139c55140d980a616e406c4127922a2e8c43e40d98572033c06983af016e1c1c05284f3113e003c02982450ade036454789d906020a0c54b40d987be00c622d8030814b13cc069889f019e095c17e80a50266319c093821703a9029606784f305fa095c069800f0572014c23185b9075e137405b84ad095e1c1c18483df048a10d410e81c909f61bcc05240cf81a6014c06c845f04962ffc28f805309e601bc01283d9057211741ae83ef1506033c371871d0e061c2c3788df3145e1c4a385c70b0a16143c38d43ef89e60fec15c83c9067b2a0c18340d984962ffc06c805308ba2fc206cc0d309e6036402985b9165e085c1be81d481b30fec15c83c915060c1c54a837c81a709142b783b100a6117c12583ef00d60ae45418aae81a3034c50b80d113b1034e06980d9136d075627982b9037206c426e8ae709660c1c38387c1137207520ecc56910d5014e4658af500a6076419e82b90faa1f1a06ac9d901aa28fa3eac27110cd1f1e3838c631af21bec38287010e4226543e343af801e0914035856905061f5219ec05307fd0a0e10b886914f5014e57a8053023f283412240a58e0e1bec382871d0e4215cc5d140538b7607641258245014a322401a824504962e042b683af014a01e454a805307fa0ae40af835d023e0a0c19e8aaf819e1c9a54ac5490a9e06e2506c56f07610a0e587815f05061f024dec4dd089123b643681ad096d0cf605883c9067a0b5a0ecc1d9119700d428f85ba86130c244ec40cf9196035406789b69197283406889bc8a3f1bf426c8d0e897732246ca88ec819715cc06543ed89b2336423b8d470a3e12ea1bdc37b060d0f4e138874483b3057c125824515ea15bc2b4856d04520ae40ec806f00462d1c1f689e709e60ffc63183d300d6195405b8707151e27641808a9687a7232c1e981c919b1) (ReplayFast.packedGroup 6 0x14e350824b07ae16dc08f8c2507f2046c37e8c5b00a5046e61283431a0a03545ff815b06fa06ba029c15f00f21a0c670839d059e0f4c02981490235047e08f85b708fd0e760af839c823f1a842db83d70496047c2f38079110630945ff815b05720eac1a983ae823f16dc1fe811e861b0d4c186869e81a70d4c34f860101a60e8438040d386a6052402981df01a50f5e1228b470b6a0346112822909ba03421e2c4c7128d0eae1d58700875f23a4029875504e221521d5c70504461c04387871f0e2a1c4c2be8467070a20221d0cad70e090b3e16787be873f0ab43e2439d961e1bec38786f7080e1c621bec15b098a217c138871e86f724341f489428687164c2c78894835f06bc2348e050dc60d4c316869f1bba1a243398c33068605621afc1bd0b810296090814901490d5e2b285a309f10d4e15182970ea1035606a872480ff37fc03f41c38e0a0ab4380412d8a26143447b408d838604b4046833319cd00c658c802300610d46350833d8b6e005a18fcd75004a364a02dc5f300b60052189c13b0286103a185c5f30a620052048c9ed01210bfe1988c2885fb005c2c1852308ee0bec04f84c1059a36c217dcae71aad0b5e0dd8cf285a30dc443c41518b0a1d8a08ac5830a461abc32a8114829305440a4877a859f09c437d42b98dd634a2154c59112810a864df8a4506262932142c6f708461c62141c2a10d190946212893483e30a5c43e41af8dc606bc14241e18852010c57141d991be109447d41d58e3a243449b88911a1a1e0a0d7c2a30f1506b64ee87f10a121fa20d4c3b316c6159c47e41819426049c55840f3854203ca0a0c139028230b20adc85d04e21c720acc0530e1d052e1858496826722440de87e881fb1ffc5174037899a35e40af8c63145e052a018c4dd0611005e01885b915ea00dc00b852505722a0c5ff837a802f091400b8c47006e08a40688b4709b9034601a8308806f2bd401b40c79282106448e4037848a005c6238017013e092c006822b01fa031c06882290ada00c400b80a302b6127427983df07f6112409984b502b2060401b80b682b703444d7815b0a51066614b870482b7034400b80a3045603f4018815902b5060615c8a3682b71a5c06384f307be0fec0998035016d04ce15c87070e062a82068c017188e08ac15c80fd002e031c06884b30d6a0f7c1fd825110cd0346125822b01fa031c2b685690572005c05183fb026613040d68a8301a21c9a099c4b1002e03f40188159057208ac06380a307f60f7c128803507c903f657a8245002e027c00b803101fa04cc25b85290d2e00340ec82f108ba170c18f4133802e027c099803109ae005c5908e050452087400682f111da056c12e88a3150625a444d89410fe6247420c8ba282cb09c4430415b89e60df415c833c8267135c0188017095e04cc04a83f309f904ce2b7858915be13cc2b782b90b12056422e845907ae04e409585fb067900c657a80170062027a079c2970f8900c607985bb0062056c099824519d21cc2099c0170b7600c4079815b0026073c15c86b5094213cc541895d026612dc48e82e312c6131c5484133833a0fdc547813314dd056e23e815b09f209143e582cd135d058e20f894e81e716ec0b28017002603cc018815b039e2a0c26d84f309b2130c15c86b512ba060448e82e30a920d4c53e82cd192e2a2c1838163094a06b45314181952629c4099c2e30265059600980170b7603cc018815b039e2a0c26d84f305721ad44ae82fd193a29b20b1c7c31bba257a0adc00d0022004c0e489de81e71364079414588ce129c5c584908267245455c887c822315bc23c40e9898a0aea06cc297113102fe067801b12b100c600b809f002e00c405f801305a21ad406c811115060b3c15c80e905e214b2088cd47193603ce62386fc81b3005c01886b5059e02fc15c80d90a4a2a0c17880e99aa60d5a06ccb47002e311c06c8031002612d4006844881b300c425784dc817f0b3404f40738d3a02a43bf866d073d019604f847d00b736543eb4031802e311c00b86b5150616ec15c83ff18c609dc2798a8f152e0bec17f85410a862a72015c02101da04ba00bcaf5002d007e483891906e2236a00bcbff057200ac2dc80651506005c6dc852509ba062455340178062016c5e1802b048a005c2dc8a4b10423124032895d05062a0c039824b00f208a415c84f3003e14a405f803719d207b201bc1af006e37aa05fc5b903a207c406c835308c203cc05f896903aa24741718a3d07ba2aac073c4cd1259036657d8351060d007e15c801e80cb00c4525802b048a005c2dc856d163e36b4018805b049600ac12280170b72292c410825d0ada1f5c58f80730ade0ae40ad806501b203740a2845b03c103664e381b880cb20842b687d7163e07ac1ad403f8a1225aa00fc15b08b2037c0a24017805616e400b401b8a12143c47b401780b600c45e182b909e62a0c00f8127002e13740c48db90a4a2aea00bc2450452092c52580c90472128c01f8a5703a6066c02a81d113e229b400d8163030217a42f585ed0b8a059400b8a63006e274a00fc03100b62f0c1258a830056111c12282290572292c41081330c56007c01f86e309e62a0c2b6856f0572019435782cd03520df41834065840635cc44384f31506381415c851509ea0b5c1be815b0b5e2b740da80eb1396))))) (q (q (q (ReplayFast.packedGroup 6 0x367466e884c814b1e6c137884c813f1e8c3d8879f0f521eb43d58dc70f4902661ed885a811b1ea43d283db0f4502263d587a50f361e7c3d183850b2624d203fc13908821042037c26f10b501ae0a7875280cb09bc4304037927e01fc63c894c806b0de412b820f1512134c55a403187b61dc2012c85504de1e8a00bc12d0fb2142c3f8400f95ea1a84018800f0b12005c0128035072a10f4125809901120c6c3db8816806b009462389e9004a005c0188353049601e404e81dd067a16d465783e51c0a00dc068869b0b42198c30a83e9006a066201bc025048a15bc0188caf001e005c2da809d01321624291886d1b62208458f82f1096e23b41bc81ab09e60c84182403589e61e2426680fc804b005c00780250b6e1c341ff8017087a00c42c4824702821d1a012c031001e09142b78025067a00d4472809e806b0cf40128031002e16d465789e906a627840ea8509006d00960188017048a16d4657824b001e16dc05184f3006a057c123838109060a8415f830680471334517400f8062023435080310b0601941a880b3001e027c0098011001a0e6c2da8023195e0094409811a8047003c6238031001e0d442da82fd13f20d0c07980b3177e05640ad8431083e0292007c0b3006201941a8800f048a092c6578229045616d40118a4b002a312408d40258a460c2a011ccaf1c0a35e41fc815f00de01ac0ad80d5004a008c28480b703e61bdc38287190386080c3e6400f8b6a003c0598351006201941258099048a32246248caf02350296702869b0c72067427982e315fe039c517400f8b6a0d440598bbf0aea0b3c0af8c2507f235e41a980d5014a14341a181650d3618e41258079001e0fac5db81cf037a2b3c51940b380ca02cc04e8b6e816701941a8847e80cb00c403280b3002e08940c980d3817a1d0a059c6a100ca311c0598351006216d4032824b195e292c03c8e0507da02fc0688b1f1b6102ce5e18064814b0454018406580620194046c263002d0196350808d06a200c42da80a5013e034c03280f3195e22a4059815a80cb0d442da80d5011a029404f80d302ca14045df857513d20192069c0311a62148c12e8180814b0d440468bbf0aea16d406a89e906a602940b2850100c902961a98351011a2efc2ba80310b6a03544f48d3102b61424032c24b00f20192046c031011a08940c98dae811b0d442da888f06a2034c0ac80d5011a092c03c824504520d440b2850106a627a45e8815b0ae616842f288a5008202941e986f6811b27a45e8816501aa14041a9815b0ae61a7c58685a10c2a0b3c1fd81bd17a2023460f8407063b216c34a885681a70d445e889e9006234c4291815b0b6a15cc06a8509022a0d1c6ac8827037609741f180d284c7162c112819304c604fc3a14199863a21f2040c74d01010566657803081672efc0ac82e711d2309451e8199074a2c1c059419993d228f449a8caf02b502ce0cc82971102221444680b3109905960b2872085f70bec59e4305860a0b1c15043d786e60f3a18bc50d05050c164e8831706090ebe0e28b6481b30e5449e40d189d6140c40740958f1e108c4a64065992e30943558a1f0c8e215438988fb120e02cc48040538a02145c456403195ea03640188c4700a616d406840538062014c2db83af188e0ffc239849e80a703641d7803100a6019404a8c47115102563508065006216d41d7824b012a2efc03c80f30b6e035461282cf07ae107c218c85b04e21c62046c85904e21c5a032c03100a60194028808d10e90fbe4f48c97143d0ebe35a803086fb337c469403181b216d401842cb8b0e1d9a018c0530d420914125821d00f216dc1d780311336292c41083531c0a31241f282cb13d235e434e85a10cda18541f4843106fa22c41f7831c886327a4449884d10fa2214233857d0be90b2e4f4859d0a12258448c8865127e0fa4233857d05950f964488783126e250c1f28b37138100c61d782450452092c3508bff00610fb61a989e91af21a6c2d083ed0d5506be49b8923035e10b44a1440793d2290418680f90e890fee42682710e090c7618e885487df0b8c03343ed8c72194430a83eb07da1dbc3b88b8d0ef50fb61f683ef089603e4708885a87df247c5c6893287db23ec4808d19120d0fae43e8881171a22321f4c78f113237fc4328da7127d06be0d789ea87cb224442e8985126d00de03383ff006d0f7e20e865886f733bc34d41d58e3a0dec0ea40d181a209121ebc3430a1a15d434f8673176e249c4408d9d1251014e02980d8861304ec09a812a80a7014c12285b5188e0c220c0c06706f2318c1ff818086df0dbc45e405395ea014a1d5c8fb12220bb4459412791f2234c57889628213049c084405380a60366350801680a716d402983af17fe23cc2db8067031213741bc83ab024e03645668ab2875f09145e1830997fe0342029c2450b6a0ebc5a384dd048a08a412586a100a60c2401a8c2f01d6110c69a43af968e2f0c06843ab86f21bb40c484dd024e26745598acd003e1e3c21f88f680a716d42db8053049602745ff811a8743224c4408871112222644468dc710f90e76493891111e22e744a3437d91261e1c49c8de110bd02064f488ef112225643c1885d126e06bc0408de8835f2244156885c82930cbc50141338266255208fc92712220f6c4a3411b80ce06741fb83790301) (q (ReplayFast.packedGroup 6 0xbd41ea40f181822d7c09a80f081ff161c2918193006103f60bf8952813f0e2404f40f389020ae204cc47b013101fe23d807e81cf11f43eb40d787220ec2067c50b179902ee2b986a4816f109408b40b385462d52058c57304fd02962c884ee813f0a742fb409984660642043c593034902062668846801b07146ba831f001a2dbc040856d0bba2d6a040c3391b0901de26a8217010101c611680ff010e02ec038807681232e145b78c6107f902360c78daa81130e1445a408189ae351203fc22f1b8100ae075802a80f703041f9875880eb16341e58b6880df10845bd4065838e31ea02ec3351b5901267038df6807700ec2b840058d42001201dc17115b500de4e68066806b019c17a81fc806311dc6b84025866a0d5a00fc42d16f9001657a8005188e03ca002c5b5000a003c6fd400580ba0d0401b800f000a007c01280d106860d4c2db80a5006a38146bc80910c5a168430d86890bca1854032820f1bfa09bc03786d510ba21540a784cf00620b246ee8ccf16f614ec15782eb05ba05cc1b58375009200ec35840658f2e027c1958e1080bb00dc067800f000a007c012834306a616dc58780a500ba381434d80910cc60194137885110ba21542678d6e80cb2c3c1a985a10c2a1ca43cf87a9013e0dc438683d910f101760078005003e00dc2db80250b0a017421e870d062a02c43a3405d801e01742b98e0280bb0d4c1a1800f019e029402e820f161e18b40408689099e095c29f405d961e003c3d5879f0ae637a43008bc1013e0274713402588ee148c0128b02806f303c00f40258a46059c6ac401f801e37ec002801f0b6e01740078bff01ae0d4c012834301a200dc701857301221a7415d851704de217a02ec34d17a100de3d687290f521ebc3d584230a2e15cc15d869c804b001401285b706a6003c6d080fd17a201bc4f48e030ae614242d080a50bca185404f826f1bfa21645eb89c0804b003c012805d041e0d4c06b80cf04de21343a2885110ba164c214857316f60dc42db885a804b0d4c00f8005001e1eb43cb879b0f3e0ab4111850b004a03f43d7846b0a2e18440dd821903d9009639484290f36164c1a987ab0ae637a4300834d0119007e00780250b6e007c3f8886511321ec46a6896504120d7a00fc00f004a16dc00f89f91212019413780b310bd009600780251bf500d6007851b1781009600785b7003e001401a8da11212082c4f4806f17a200dc5e08dfd04de146c012814f10be213442c857509960e1c70c84ed050610ac6e54035801e16dc00f821b01fa137c01a40378a1a242200fc21b0f261ea43cb879b0e5237dc28682ad0846053c276897f026a262a002c5b506a616dc01b8d79003e00140078bff00ea034404483431af209bc42a885701320e144d640759c0a35e423b852309f6302c0dd816700f602fc59e84c3014a164c18688650b26083c1868b7b10b60dc442840378b6e007c5c28b6f013a0ff200fc3530b6e007c03a825513d22f44007803717fe38140d785090d3e01fc5868dfd146209bc07c831c80eb1d44440888d10fa01d4442842d07b6265c31b8e20813f1e5c0468728812301943d7408d930a1e9a044ce0506861ebc3cb879b0f4a1e8c3d584690446096a03fc7a90f4a1ca43d3842d0bed01ee0468088806311a426781790195007e0078bc3178100162da800506860d4c00f800f0b6e35e40188bff1c0a034406b862d0d1209bc42f886110ca083c510405d801e1384250403181aa0d0c3d787ad0f2e1e6c3d287a30f6211ac11183850aea384a00fc5b5000a00c445c800f01ae034402e8e0304de217c426885b0e8a218443285170846007a02ec00f0f2e09c4662809d0df100c629a80f2803f083c58540058b6a039c2db8091001e03f470280d701aa001402e809f003e026442a401f8b6e2fdc284800f011a164c6bc8223003e36dc08d8353037603d4598401f84462fdc28485931af2007c03d829d0061007e5fb85090b2635e4488876f003e01fa04fc6cf12190176002859301aa039c2db80911af203f4702805d10ba215442b885f0e8a21941c28467053a1424540893115d101762c985b71af23814007822300ba36dc08d8353037603d414486150b4238042848df880bb088c2c98d7901ae381404f80bf025a017405b807b053a1dec3b887871b8e1d9205bc961125a236470b407b8d3a1a6c3368639073a119c6f189e5016d017605f859312861b9c3c1895112461ba44ac88ef053a0e141b8877f03be2f345db8ae916f60b6c174814d085e01ec236820500b904b605f85931af23814488876f003e243448c807f88ce0a745bd81a10195001607385b7012235e400780fd01ae137c70288930f362134440889110fa22641d08467030a0e1428483351b6e046c03f835302ce04ec50a8989000a299a08dc33516c210442b585a7181500c6018877a8133026442b407593d238142f38751110a2204448888d10fa226421683db0a1201d41f78c05021e2df207ec00f1bc9024612282290122039e122821d168e16dc00789e901aa01bc0528e030ae6039c42b885910be1d141c48d1908ce2c22073c26f01aa1e5c07387a681e7003c5e040e78ae61eb43d2872908ce0792037c06f0f51035606a88570af6217a06ac57d0afe249a048c09116dd02de1c288de8167132c10585170a761a24345867b0cd6) (ReplayFast.packedGroup 6 0xacc568402b8b0e003c0c980ff0a461abc62b8e2707e2017a004c0350012336c01c8b6f076e31ac1c9804f0056005201cc009007200d2004cd8d004215cc0048cbd01e62dbc4ea804b929e1e4449788d307c218ba004c0350b7635f46c68021001e252c10a857316de0024046804b007715cc01d8246811b08b40e2829503de04e409186ad01dd00ee58782a90ae61a7c58682b715e2234a004c00f0ae60024019800d0372042c261803b0097143c46f88e7102a229c43888f111c608840a1403b93aa0aa42228b0f129615cc123869f08ce2c340658849056e090457889fb0ebe230407c886e80730edc2b781d519ea329201ac0390b6a120401c806701fa0084007872b0ae606b4025807901ca2f4401d8c410312137401a8c6f03be02340b740359882022c04d85870222004c117818f04ce037c06e80348077022c04d858703263554066861d022a0734070856f007503860c983b101d60382072c09b0451012e0258038811b121c15d8831105220ac1eb88448097012c1db403981fa00840078c410b76096c22282a100f202340728039013630a2072cbd105521cac2b984810ed61a6c302882f1092090c44d408d8542026c07e802101ca310411b824b011a318456d81ce811b08b4046424b8542022c04d80fd0b76008402d802b0116026c02d818f04960ec2150c0fd0042310412d800f0542253c395857317a20aa4240876b0d56198434e85d919b6275441787f3077231ac1ec804108a60b1c0f442a185720a8215dc57302fe1f8c3e887df0fc21fac11d80a485730edc2b38842854316ec15c82a1076d0ae601983b70ad60ae457384fb0a8a15040dc42b9985604fc181425b81fa16ec0108b6f0116026c3f3818f04b50a765ab813d16c10a261be896281cb03940ee82a917a216ec26c82d3051103f6010829d01f90ade46f88e710e21d9468c88e2853b003c39584811a422c3c03382010539033608b80cd05e2318214ec5b501db12041bc818909ba03b41e689a684ff237c47b88e711c6095c1e741df8ae61a743368b8f014e20f207ec021161e1204690800f0b76077c67082b701fa0a74620827e853b0e3c03c8b0f0e5615cc35585e30cc203b40d48b8507b2258c263896f0ebd03b60b780ed05390ade045809b0b16064c07284d90c3a0b4c6258c81197a195439c828883bf16ec2408d210042003c0ef8b6f1b1a09fe587872b0ae60aa4123827f01db15cc34e866d02de2e3c07687d905c21f42123c8cd048e251a07ec79110921fcc07e88f885132754222800f0e56162c0c986170192066c12681b5036600cc101861d19f6175408587f3109202f40bf815b1422294412c8a2283bf162c0c9861709b206d40d980330a8a1f220b7c57305122eb43f540ed82fe121c40a8d43102103961f88b2c80430084244804b8ade0b2a010c021012e2c5c141844513aa16ec10a804b01ca23540dc8adb162a03b4094813b1471039610a81ed0096025c0ef80e503823292072c53702dd0086240802101ca16d40d640e58042009e28887f280430084013848101ca16d40c44247927223c4493836d079d009e123802683530f1446240e5962e06a40724027804e1fca13fc4c711a5009e010827f001e32b424484c300562b6c01981b50326130c01981b904060aa416a85730d3a176404b800f004e01044b181e9098e05fc408427f871e2d3c007827f1092088444d427f871e2d3c6f9800f109209fc47540218042091e1238489054300ac56d4247812e00cc026402b831e02f41814021805616d4240802109ba091a144c573049e2eb441e402b8fe6025c629800f05120a0c16a82a9109215cc0078cad0d3a19b4127817f171e00ac14ec8cd05c223c2144cb17001e0a0c2228cad13aa0b541548a750cb60a24422883118b22052144c48102fe298407284dc8507025c5b7427f929e108447c40b98172029a138c10f0d29029e2b980a6849f1444127426387e6031421d8396822f08bc08b425d87022c0212dcb8516de092e07581b5036215345f840d387ea1b340c7822f01a506a604b8cdb09b20b4c67d847b069104be26c8c4a8057025c26c8193036a00ac0d440e58326025c24483b915c20394070402183260084070c2170361008604b8021006600ac0978b1501c22b82123c097048e00ac1dc4247842e06e20cac0d70b160652118c63d0ee506561da8c07032a1b32112c225002908ae1178cf4845327bc16541d580660752112c231059503161f980c115c20312107c2010b7508161028d010b75082605e830904c108162da84dd0403064c0e141fd812e0d120f2c19302df025c05e816f04c1077e2a08347194907761c78c490d7a31841db41d5809e026c01341cf86662c72088cadb002a38ac19982f90221070e15b8708835f30241b481a5858614fa0d0c2b318a10666117818f196d06462f9852b02e106161998014830300142dd4101871e124c19a8b4b16c22d5c08085f3181616b44f340a78d36029c065417389ba0c620b8c25d09f6071c00a4167812633c20b2c593053218b20a0c141165105662df815882b715cc288817f15c9056619a8b0106d214e428a8db281cf07146c9804f01ce08d45b2414d88ce22d20a1c467014905060e38c98825b1454357411b866a3614100856b0899045e0c787b881e30b1422b40af81822d7c07880af0286))) (q (q (ReplayFast.packedGroup 6 0x37e26382e301bd0376009801d01c2258a013c013003a03840a58163103e003c07284670ae6009c01788110fa214440bf84f0804f003c072894f098e119c007802701b903962b98947119a1fac43182e307ce144403940e18b1a064c26c867681a7368c64b40bd91d234046bc401d8902007409c814a803b004c2da88d30012004c069801d07ee067410a80b512c602f4007892f098e119c1c28711180618ec31e80e1109102f624088e91af2107c10281a901c902d6064819b0946064c05e8a6b14fe287413081f7016a04ec51640ed80a208140858ac281a70024009814b0b6a034a06ec41f02de037424740d3801e0584097894f033a003c20f80ed02da00bc3e8851101a505b60078027098e037e06f884881db1fac28880ec825f162c0c9812e82c30674240876b197a058c069c0d31091052e0048013003b16d448e401380120074009800f011b023417183a282870a7c424404d82fe032a025c04b1185004e107801d002600240264123870a107c5db82a700f20ef43c34093870a08f45db404d801e12040918189009a024c09c8509090206240078573104a241c459891106e6119c48e8da3078e325c4f48901141621f40658b7b0ede090416383de8127120409c8825120e22cc3ee891106e605fc5ea8ad8809b048c240818909ba04e40ce83f7120e22cc1b98381158d00ce0198093009904e617184f28247286448c40e18cda038208fc63d075103f630b80fc821719541ad40fd836606d4019861d0f9212f42a38dbc806b030401a8d49170636b201ac47d0c250076004800f006a01a4046801d01e103ce046859f053e019c601882881e30a7c418401d801e0a7c00e881081db15cc431811f00e701cc2ac855b1492061a070c573091e0bbc2ca823b0d3100d60098009001e1204070820f09ba06240768035128e03940788087111a0f1c4a740f1992e368c4a740e587ee067455b40358a12107c072803510f61b6a076c509104a241c459891106e622c44da89730cce19a448e85170fba180434489150a7e00e415e887d1a2e021c2b180f505ae325a072c5590ab600bc3b984cd140903860098009001e1204422894d1232234420f83e7041e13740c489611bba259406f81ad01c225ac1e38da11132282c49f878f173203e4041863f0bca1de2070c94d11a224641f383f7156d037e1f3841f01a612fc06ec55b046219ba069c5730152090403940cd853e0b0c4188dd71029027e14f883c811b0a7c4124069853e211202ac5930b1e25ac44c803912c9012e32b81da803b167c1b98be107ce196c078401386f21204004800f021223a400d807f003a064c0258013160a200c0f887f900aa0a7c6504055899a2dc434481a480970fdc0ce8ab080271204004810906f201fc4cc88e9003615cc34d86390d3a19b400e800f0096004c1ec8af300e6357c02a401d89ba0624559401380361204004810906f201fc4cc88e90ae61a7c300801303a603240cd824d0946064c0258a6907b20fdc0b083bb0182315c582818b14360aac2f785f10bd62bdc305801d00d209e40548d1710f9019e4188733104900d62b9869d0d3619b431c8055116200d202ac845148e246201ac911148e20f2009c4811a420024007857306f2004c01a8067021223a4656807f01da2664558869d18ee32840ce866d02fe093c39f816d029500d6240804b021212040c4800f11ba1ef42408d21001e03b401a404b86f22cb401dc109033a01fc55840138012004c0c984811a42003c08488e9195a03b40c480358ae600bc44e8bad0f9e093c406402b8b0e0682009c4810012004c1bc80c903360934060811718ae2c140e4813b021201fc50d8a6914560964539401387ee002600485b90012034c1fa84811236137402b809b12ae004c39b809e80430fd45c24009819a16d401a80cd0012023401d80551882022c04d80210056275465e857312d2140c025402b842a0e3c00787e7031e06c457c802a819b0024046803b004212042dd858700ce137404f80d701d612041c08172813f026c0078c6118ea063c0da8af904cd01566208237013e0e440e7403b801200d4010803b042a026c02a81f280bf08b41d7403b9882120401080350012023401d88f306f2003c2b980cd00ce252c587818909ba01fc02f89a71bba1a7417085bf11e2383c47b40cd804200d4004808d007612042928379031213746dc8ac900ff095c4a68aad11a100ee045809b013e31040078573090200ec033803912962c3c00d89ed048e01fc4f48af0807700ec29584048077003c3a789ed003600ea04fc09b18c231d467a408d801200d40c980cd041e085426c81b7032900ae1898260801300ac2da800880ff237c473876510e2238c216809e805700840078009129600d4240802b19b636340ea8c75011a034403f84dd01ba08940c788d5076e31ac2b5819681bb0754114407f83aa31d42c3800f0ae6064c6aa860d0c2e0d0c155801503ba187403f8bd103761a7c30080dd1156145417989fc81bb21042b18894811b0754027cc7519ea0892015c0090042003c4a5848100ce15cc1bc8b0f003600ac0278d8d0312137402f8ddd05c22dbc13f405f91ea25243c5892912ca0db41f089a71a7d013e10080088057002400d8021161e003c4a5848100ce00d42b9802b1b1a00e45b7824713d22bc413f4039845a) (ReplayFast.packedGroup 6 0x16ec2938509016a333c4008273012e2c5c240879b0b26032c2338b6f0f5a138c143827c816b2c5c65380970a4e14242b9817b0f36164c05a8b6f0f4d02d63558651085a1a5407a8129028e231c30c83710dc1029e2b987a30f360a640b280b50d120b9c242879e80bf02e400485730d86149c4a585090d66108c02f80a7091a00e45d3880101ea163c66782410165029e00485270a12047c00486c30d66108c4a58573014e1a7434d817b0cda18e4066405f80121b0c293805f104616ea02fc0090d66252c02f811f8b26042e139879a80bf00f413985090ae6108c2d085e50c5a196c004879b00be1e9c085807916dd042e1c7896f07b22e1202fc4230ae6142435586510b42179407c89c10d2a090465383f100bd03ce004848c819b1e8c6c1879c8173002424080cd108a1e543dd820b02f202e2066c48100121fbc06640e5883e2baa053cd79014e2bac13980830e5103863d4841f0f4502e610d80b8819b086c02480b989c62952009c013102102866ed8b7a80bf142405c403d801221fa00dc03902d5004e1718be106e618940d183268013003c00980090b6a050a004c013001e006c0078009002632b414b8dd500be02f401e800f00120a5c6ea8cad1bea252c2ce809f01421a045a981bb191a19ec34481af0199037e3038b9e81bb058c48e40d79292108447a40c5928e108447840bb929a105c49f40b1929a108447b4023858e21da009c0130b6e02ea009c013104602ea009c0bb001e002400985b50045004e058801280e320a413a87148027003c004801300e2031406b80dc815f02bc38f40dd8b1a003c00480a11bea142446b85730902327c26e83730d020acc06e8df511ae327c1b985910b1e269c2af80bd1b420de206ec62d175e2dec32d82c717a5035e46b8423082e373c2af85db0b750316038800f0012004c0508df511ae031464f83730a1215cc6ea85930d361a7c3168baf16f6067c33186010d1207ec1068211057a1bfc35c871f0ac6201c28c81bf171d03161c6800f0012235c2408423082e373c2af8b4b0b7622fc21e818d02a20f242f08169137902be13a883c814337d401d84c504ea1c7a038c00f001237d4284801311ae15cc2408c9f07c613740c483fd13521a042c38199004e34fc6e7402781ae1b7405083b8802702c4004800f015e004c004800f004737d40138c9f18c63754038859300462092009c013016316d405d4013802600f66aa85ba8027003c0048013193e37d446b80b10a120eec004800f0ae609341b980bb007a37542c9819e807b0dcc2668509094615cc38286ff0d72164c110869f175e2dec3008211058e0af443b86190ac60f641b381bb1aae00f405e85810b7902ee004800f0d0102c61c68009001e16ec35e80b110622ccc2108417138a20ac5a589e281630e3405882750e320a1421084170e1e278c38b40b184ea2d2c14240138012003c0578013016204bc1a1800f001202f42818c9f0b6a02ea05ec723108102ee01385730d36198c31c884904ea1c646c187128163002400983fd09b20b4c1d84013801e002400980af9aaa1a02056c1cb0e25004e0078009193e37d426683e30a12004c0138dd500e2164c517882480e309d46ea87130b26008a013c02704ea0136418841f1049009e38c841f0e25004e00483fd0b16064c1d8856f196d00260098009001e006e2db81428013004c2db80130b72004c05784810312006c0138009001e2474026805f01622122026c91d018e109c212879111f205740288cd4804f004c2dc8026806b14440264027815e006c11680130012003c01382b116bd009e24081ad123a00d440f8027109100d648e8481031206b42cb8035084e23e43c8815d015a059c0388190816312040688cbd103e02d2013c57303ea009c3f940af8b16210c00d408d884a23e201fc17f016100ee42284c5107900d621282e702dd006e00985b9003616dc009401b91a600ec01f808d002637cc24081890012003c17180bb01820fcc1e880c7017a006c06880350ade09940578051061102f62b98bad016a20f205dc2e31be624bc1c2871107ba02ec57f80230c6a211444c814d12c102ee497859b05c637cc1c287111092226c11080bb08ce258a046c009123900fe00985b9002616dc5dd88d3001e21240048013007624741718df3018a120401f80d1016a24bc212842707ba0e14171896b0f2223e44b4815d17261e2403c811f0cdd00fe004803b123a0b8c6f9808d007e02d62b98af30d3609043318639135502360c98013018a0024213808d03b21dc40288208811b1094213859b002603142c58193006214541718009070a0f7404686890b3625ac063879111f214e419a8358811b19a431b849704820ea201dc0130b7200ea039c38507ba293a01dc0130b6e003c4248013001224744b58263125e0e146f988d303ea1fcc44d82e3099a008c128817f0ce225cc06388f912d20da458040238a12008a00ec37907ee00ea009c00f002600740788009129632b403980e11a02027c14f8ca1102220541628de719d631a2039c00f00120074009808d195a08542ce83f7033a03cc05a863b013e19b42338187091e08fc65d402782fe01ca00ec0130b6a234c4a780130296002400e8027017a0374171800f07ce037c2ca821501c2003c09388491a021e440a783ad010618fc2f286d90241)) (q (ReplayFast.packedGroup 6 0x6c20f8423006600ac00480a704ee35e46208dce805700ac13b8b0f009235e2019c959012a02c448c89f700921d745b78beb066235dc09285cc803702ec5e3827709ed005e00080330036000402d80410b6a00040048959002e37d403b8da2802f00042bb87f1054a005c48c83e7125a0e1405089f912ca163c01c8bb71132176c48140a180122d1c4ac40178002005c21e8b511be9005e1c7800100122564024892d1bea01fc00b83e1168e25942c789c30912353202dc05b0f6500f663183ff0079016e0158b81000225aa024c38f17f60ff44bc8b6f0912024404d82fe8037000400d8033946a211200dc03300360004020c5b50f6100e611082a50aee141c6df8241007100ce00d85b5006500f6056815f1b9e02ac12f40338002010449f8df500660f641f386bb123100ce2c887f1054a276c48c8387009200f41e38033002e330c47b40339132045c3f880a113f20e64019805a814308841c38591054a15dc6df824100722d1c4b24075870e1644089403d925a10b455488f7007a01d44b0403d885a0e1c59386430c8a00f2024c9191a9a1e3c4818bb30c7e18dc2f2865b13822dd444c83c71259010600485b512b1006e3d9802b170216ea000c00103361b0c00d80010336107c57580010036066c020838f10fe09cc2448b328083105c0cd8cec803700040cd86c3008200040cd80b50036030c1b9888b09a6066c297821b009232b457580a116f60f9c1bc858f132220046d083f68187066c24640b586e60104445800109a6066c05a801b8a1a006a05ac52f009232b45bd859119d90106000804103361b0a020c00109a6066c00483730082276c43f40a1931e263200dc01b0f7501060cd852f09c6041441c81ad0fd226ec10582a5130e2dea000c0010d860104000852f0012250c46b80a100ee310406985ba81431f8c1068009128614bc4908077128e0bb44ed83f7033a0be410b8a8480bf0e3c5de404180021b0c0008009128620c446b804100ee251c02f894f0b260f1c446405f8fc620c4152850d0aee18b434488d70082045c00489430992385418b894f129214541e384711a2901063f180091286017c1fb819d120e01dc106892100820e1428682a5128e132417680b51986028447340b585f22682050c20d0a1a0a942bb8b7b062e0da428b8b01129101061c2850d054a15dc49985910b422edc66185ff0482239c0f4804109320d74261881c80bf00244ed8942800314bc004800111fe1eaa000c05f000101d626b846f199633ea02fc421083e108c0048075014e02d4050805f195e0634198843d0012029c2c68da317c6373c05680c313ee280205ac8e9161e2c5c4e240a790721e0c4868275162e1c7203ac41f084601d46578423083e108403a80a7017202d406280d70096237a05ac0b5014102e647d89151222012e264804a816b25e46248090814f108c20f8b4700e9028620b8c9713b6157a03ac00909ee20e43c1890d04ea0a0c38e402b80122572000c37300be028403b8373014214bc0008b4713f100061b980a1195a01d4642883d0f762b64344868b0cf619ac00080a70c5a15442a9888b016a00ac1e38bb1030611c42548517017902d63dd88051b3a2d1c42040a78b22164c0b5882b100a11c411680d8800301d43dd8373190a2b6434886610d1619ac3228627107a029c41485510aa615541f082ed08ae0c9425584a70786054c0ff800080eb0dcc0508cad0aee01d426184c9015e1fac05a8761078e03044af889304422e8c1558cf6816b249c411857707c21fac4498593044221dc15f8ba3168e257a03ac57706e602842c38cad00ea02bc3f5820d16f61cb42c8859312be24e444984710bb608b41e387870e6a249c41a891080eb15dc1b980a1195a029c05c822d056600ac1e38183016a145428b8a09017a11c403a40b98aee32b41b98b4706862dec5d7851718e1029e65680b916720dcc05383430a2e31c45bd40b986e62d1c05040b5975e14e42ac85570d0d029e1b98baf0a7215642c985570d162204335888880470dcc0118b7a8143161c656852f0012041441c81ad0fd208340508d55032622442c982210b4214f45bd86150a2a130c25c8b3d06c204cc6a840a18a5e062426e8b7b042e264a02fc52f0b7500f6325865d01ed004e21681a680131a8400485b701e50026009800901e500e60de859315ca0af45d14009801212042da84d0803f080c2764013801230dc009401b84e61e4a009c03d001202e400f88450f2a00e400d8825002620c200dc05f1062211458b80971bb620a400d8421082e20545b6882a803721142848831001217e429f86910cc21a2400d82c508ae11541ec842d16e620aa00dc8450a1215cc316801b0b75017e0048805052e164c2fc8845106214242b98ddb16f6108446388148073007c05c805f100a252c59980090bf2211441885730b7600e4400872d1021017e00f883112962ccc00485f9108a14242b985930141004e6508012803f02e401e805f014e0a7c13980b50012149c28486c30f4603cc2ed8ba7078e1e9c07a801f194d02d600486c3012e0a7c05a8421082e1b845b68836816b00242dd80390bb62d4c40081bb199e08643fa817b16fe260a053c0090d86017c05c80b501ca149c13985090f36164c05340b580121b0c05c805f007a02d421088c70dc102d6004829f0d86) (ReplayFast.packedGroup 6 0x2bc0ae8d8f070102be6c780af001e231a057cba91b1e060403a40ad8a160b42055ce0918bd028e00080a31a4d029e1c48674814700144b140a1885a105c3558bcb0ca2051c205407b801e01ea04fc0010d91025e3a2808310a90256000883f105100ee01d883881270c44047c08f1022000461d408f8002213c007826f0f39023600085b50fb501f6000854a80f700045e040778146025c03ac00103cd01c6284837a80b7215420f885a805f140c2b9869d0cf213a2011c02f0a5e09745a3885d066a14bc02d874519ce1efc0208b0106d21424354802310ae215442783dd05c6133424b866f0cd218a43448acb0a7204b442f405b80b6216c432833510ba142443380051b62368414e87f710be215c1c784c510aa020c5c681590c75016e2db886680ab01644ba405197722b62027c51701d101260028866808305fc0bc87f7001e1e5a01ecbb9062d00c6152815a805f21942da88668047008c48d87008047032435a81e68013148c01840018d4200242da8001091900661b98bfc8013002400088fe801300040048d7a80231404153400180022e040048b6700030044000801900b62ea4000401980a2000600080110032008c08b8b470182127c2508d13035607b40e883c70b75008e0088019004632bc6fa8c9f015e271403f84c91bea2d1c05e846b0a2e21cc194832f0abe06342dd40238002004400c8caf193e02bc0118c6307fe282c01e40239bea132446b8373181a2d1c24f808f00f202f4232894b1b9e163c2808517118621cc2118baf0d120ca42dd85770bbe06344118dd50dde2cac41540198022008c0048839053e352c0608959128623bc1b88421017e041400081d3049a23241bc802f014e202c1098999143602a45ef8019138500be00488c910720a7c4778d4b188224340848999016d008e0008a0b001200446a58c41121a20e408289590f06020c4a18783029e107c4648d6106e633443a5865b01ea18dc1d38bb30706156c49b8b61009100460118b810021008e0048b670023008c00885b712d500460118011195e0104038802f0b6e24bc2db89630af6165c445891d1b7214944698849051225a41c284c908d60be403a85c8805f008c02a80230082013c0088023008201c4657849f08ca16dc4b48501005d01d611d8a5e80e32d1c00840558b6e24ba027c5b719f100e614b829f100900be445891d10921c4465e81430125008e017892d005e01040ce888b002222dc41488fb1242107c657892709920a7c5a389290b1e1404011402f80820fdc008803906f200bc47b8919129a1fb4468402f87ee01fc0ce8379134a23a46578b471a0a00bc47888cd1222027c16f8c90807300e402083f7033a222c0008011195e2464422894d12c2234402a8385083e15ec1768b4712ca11ac24f82f7009e297201cc0410002004401c807101ba35e464b85db10ea2d1c29b81c280e301040ce888b000200446578b47005e257c4888947107a027c2c78501024500be1fb819d111615ec24f846505ee00bc17680711342241c418894901e201d2017c88b005e204445983a3119e01d6280809280e315ec44582ed0172012c4d08a5d070a2104027c24104762f12020c01113b600e2008c0090082013c008801c80bb10b45fe404f801225640088039009e0de400488c906de079402e406b8b221482027c009002204141bc88c912b2248c4a1836f07c22574027805d9246232426e818912a20bb417c8abe80230044028c0090081004600080390022081402883f700ba162c0c980fc80bb0024491894311920f840c480ed05da2542028c1fd0001004600481051192250c49183e112b20dcc00883f700a2013c02e405187c213740c4805105da0be456140118012250c464892307c204141b9895d0022013e6aa80ff0b4a01263c180d110f10046004895d000200e4024858703aa08ac027801102210146028890a80bb25143c289251076243c1b9883480a31df441a88328093250c49188c912a2012c4aa4039975200e40248caf00fe0de41fe83e3193e01c405782ed05f22af2024c0010072012402885bb0b0e208c0cc8b471149012601c83fd07c62fec01ec0ab02be235c03e803d0dde281a01cc0091a95000600085b7091a00042db8001009200e4340805b80f6127a01cc05b009201dc00085b7109200e42db800080730174024896b12c624bc01c88d300d6023448e406b85da132448e832311f100e646987f3195a222c17c820d05da132448e83dd00d600e42928db9042e2a1a035c91d0a1a0aa406385a116f62edc2ff83690482321a02ec0010b6e0004024868107ea2fea02dc5b9000101260048001008316dc4ae403988e20172019c591085a033a015c3db085a01d200dc59100d5005e3dd850d1089000600b80011951005e00088c5002e00042da88d2802f000440880010036005c2bb87d111a214341528077119a00cc64f83c710de2d1c467851708d606f44568c4101a5006e0008811003600cc000802b007201dc466402b882e107c210802a807300e44378b47167100e63e882a50aee00bc468850d0d3a19e46ce8b47119d00ce00088d28057229c46080491165006e000801780122322000c001002e25342da894f002f000400d844f0002005c00d85b50336149a00dc0c3002f006c0048001002e107c2da80330175006e00b80090002)))) (q (q (ReplayFast.packedGroup 6 0x2fc09085b7105220c4025808e80b7016c08dcb470209016e42480e7102a06c408d851500b603842c88d1f035204643168689168e20542da80b9007636440a6411b9092016c68f80a3035237c407480e701c2164440a81b10259016e08d805a836b0dcc0474119946a02e428480e9168e04620acc08f10620f6465083e10d4620a208cc0bf02b2046200bc0b9002e142c284881500da03a20acc5070a061eec0ac80e8836706cc0e98831020206d40db41018042013420b810101c106de0db810502c6222a0dbc1d3002e02e4402829b0b2620c43168689011e321463941b58366074c17d84c3002e02e4402829b0b2620c40478373041a2dec6078104836702e40e98ca3100a20c40d2808f000231cc344860f0fed06c6210814c835f32bc05141a99296006442441a780021fda0a4c41b029106960478c3f099a03a20a1c5b5042d03be26b814280b7364c02d86ad0d4e071408386bf01de0a4a088c083013b08e404f405781ea02ca010c075034a044402b802101c1015e20e80010e8a06940888057013a09b43a040fd84da03f20d2c001034a069c21386c0834f1b140d2c049034a003c3a084271049069639484270f450446088894f08461e42088c005034902462da81a70242024411981c10221069e1c08a7c834b2ccc000826d019a108c3a241a3829e1cba0d0c0490f35006e41888290e820f8400d419f83161eea09fc43d01c103be09f80ee811b056c046412b825611d40ac419d80921e8a0cdc26d109902fe05f8968833334fc04740bf800a02fc4204197903203820cac38f01c1064e5b780e0804f2dfc43a81c1004e302422e854f14150646194818f881a03820c6cc2d01c104a609487b0831700045b54187847216dc0784183847203c20c0c3dd011d05ee1ec875b011d03a6074895c82f325c404741738aee0a7c34f416f98860382074c00501d105b62b98dd882d31f943da862c82cf25641358c1482c7276c03a415b8092056a0a9c5cb02a50546170808e824f089c0934133899a023a070c15101c104b6578808e816f02dc0474127971201d2092c2e3011d03fe1298ccc800f081c00340af870a19d2052c005010332bc03e405d8466382a012c15700e9006607d812c800716dc0014011800a049a001c05d0032020401284010006058c02680051116161c42a802319ae160c051846b0b1e16142c38857070a15e428080110b62171c42640818b06028c02685870b0a159402e885510b6215c428808110ba16d4432849b0986283c42740818b0a161c42b85830146371c66b405d84da000a015c2df011d006600c808f0b0a000c2c180a302c6001444585870af201742da802a80bb31bc12a804d09920174490885b12920bb410f89ce80bb31bc12a805d10ae24a410f812480bb0dcc025891500ba24ea015c965129a2194496893f08d6087c05240198b06028c0b1858500320fdc17c85b5125a24fc468894d05da159421681330652052c56040198b0a160c0b18019015e14bc1fb88b307560be41b98381157900662c28005012a0014066804d0b06028c0158019168e24da00cc5830146058c026842d0032023a015c081011d000e2c180a302c60134002888b0b0a20c441488250b6a02e44c08839007614246e3881500061eec0eb8841004a20ac656802a8007160c0518585000a20a441c8dc7102a161c3fb8579000605a41b48c0902ce18ec07f8b8c82cf013c0b3884081ff00143a088390a12193c32f80ff1056046c4a5816b0d3905a60028583014616144148dc7102a15940b4863b0cbe2e3422b8079028e2e4c0a7874082d314242df804f0a7235ac4204003900a088c2c9838508ce14246e38de3000620543a786890909008e01188608023215c4308745070a00420b3c569075d059600280cc82c716140ce41618a16348a0afc591083a18b2004c583001105762db80cc82b7003c00287b2811315ec0444159800222ea095c4db17fe01f2016c005013d001e016812b000d054e09585ce81df03bc03a4151800a25020a6c5b71061052e2d684f88287001403e413b902a1d0402187ba8273140465c4133885a2b4c1c4857b05da0f84326412b825609b4368800f00921b1a097c4c9011d04b60e282b5052504ae00086d68253003c05c41278b6a02e2092c46b0bae03da074c0e91071048e58b80748243310403a411f826e04aa08ccc130171045e0688d0500da27e2089c5910e75044615a828e80f7040c03d403588ce00d207fc27116e903f60008744809309cc02440f78992230a079c0011bf903c600087da81db000439e40e9800225f2072c4191141038e0008c6c81c300045fa40dd80022fca06cc50b1bad01be285837100dd035e235850480e7133403940d38cfe36244e440cd8002180a064c0b90472003c02487b0818f253443c878e818b000406380c50f31031e00787fd04da212a062c26f1095030e1cf87be817702ec3df40c1812e1fda05fc26d0002218205ec0010da5012613780488177010442e407b81c60a52024c00100921fda011c02310b101d603d80748173000461040b58b6e0132058c387023102be000885304da09bc40d800f0f4102ae200833e80b7040c0e280aa809b000402d826d009a003c13780e080a711ac029406d90ea02bc5c9851d00da2d1c0588cab1b3502c6057851d168e040c4ad40af9812) (q (ReplayFast.packedGroup 6 0x946cf4027929a1f8c418817f00b500762db8017009a001444580030032036c2da8d571b6232b41948027035a00740538aed085601a4098828b0e9101a600c8017003a029c00285b701b632b42da8027035a222c0268db1065201a411a8912814f0e1c01640698b221aac3288aed081210ac07a8131026a367a00ec0190b6e036c2da80271b62005c048810502de0072032c141002a16ac0cb4027803216dc06d80ef0d2d005e00080190b6e036c2da8005002e355c2c18db10a46009c6bf82cd0caa01941c68b4a804f006406d80270b2232b407480690f7602e4418841714ea1a240998081836a2b62034c01901d206ec06d802700d203b42c88417006208344ff40698032062a00bc019002e062c00b85b70032036c0008069168e03a2034c0a30032036c0138005195a16d4288817f024601a420b80ec80d3119c2bb859100b61a7c43281131259009e0488195025a01745a580f718f5005e09182b5003216dc06d80050b6a32b44188829002e0a442b78bbc802f005c07a80910b22105c34a865102361aaa00cc00101620ad404080e90032140c05880050036035c0dd80e103d616dc01380e300d210ac05380fb01ea024414f8b7d0292236a07dc0d701c207ac071811f00d1029e00c80b1000a006c04080e90246029c048811e81c7035c0dd80e1004e02c40408019000a006c2b485850522045c048406981ae06ec07080270162038c2d94027816216d42db8203010203a400c84690a0600140138003009a03ec2d98515092a22ac33d80690d1204cc29d40fb826e04f428e40e196fe035c0dd80190162001400d808101d2038c07d811701220a442b780a101c1045e07481bb030e029e1b1829f08d2140c2c785730d361fd419780a681f7048c2db85d3009a04fc14f826d0fea0cbc42840a790a2029c46f40e3810203a400c850308d2035c0dd8515092a19cc2c780b1000a006c2db85a701f60a442b780e301c103ee05885b7010203a400c850308d21254339858f000a006c04880e386c605ca06bc0fb052500660588019017d02c605880e3044e035a071c0b1048a035e0c3801a816302342dd408195ea020405880e302562bd400d8b47017e01b408b80a31b7223e42c780d708360712058c0e30256072405885ba81c72d1c08b8af5025602fc00d85b7039601b41b1858f01c602e405e8caf065e028c0e28bda839b05ac47041cb8122324c0e4c0910f1a03820e2c67302e5045e08b812b0cf905860488160838706045db41c180921ecc00780f0824b049407441bf82b237720dcc6b71299056609980b8825306541d9411d832a063a081c781009204a43a081bf0372201408e81590b22163c4208103038104763a0883101f21eec39580210232205409d811d0bca168442485b5017201661068058837f03e43dd80f5037e16442c78849108216d405c820d038204ec02cc14300b225da0e0c10502c106fe3a08a350172056608c8831036a056443c4129946a04a20dcc74101f21eec39580210232164c69585a10c361794424859304f620c40a781190b6a06cc05c88151a1208340f082810239069e2db88310b6a02e4215813f00ce316207cc01b100a164c010874f023221243c085a10c2a1d04695865b106206e407c816f1052069c21581791a0d069e42481b90f02006c402859300421d3c08c85b50b42185405c87411a5620c40a780f902de196c070819500ce06d422b40f9803620143a080f9034d06e600d88050b2600843a781190b42185407a81a79c22069a047c301011d06de16c808e83630b9404741a985da023a0bcc3e1011d05ae1f3808e81c3103c070416188220382096c41301c1041e20a80e0820b0cd40704103820e038207bc33701c102de19880e0816310dc07040a188820382048c10301c101ee1cd80e080e70e54070404b8846012a038c591014101ae20b806a80bf1064058405b8ae601c2025c2a3120900a62c98dc48037212400d8e29109200a42db801b012204642da80b900b605ac445804b0e8220c403381988097212401485b70036024402688250b6a02e402d80bf00da32c4074882900e6023a00dc8490b6e038400d8ca101c221242db88310b6a02e402581b50e82212400d888b0b6e20c402d816b023221e2025c0e1003620941c38849005216dc41884170b6a02e402d80bf00da03a4529808e803721242db88310b6a016c05f80b9024220a4047804b0146303c42485b5017200a42db8831011e0dcc090882907c210b41c487fb065204640828ce7003500a602d80bf109216d405c8119102a06c403d81050f0220c41b8802901c20cbc02f8121105231741c4842d07b22bb403a89671295017e40a80bf01c205e4412402990921e04418881500b605ac08c8029024232c405b882480531e0403d88490b6a017c014801c80bf20a43c0883100f603a440a88490b6a02e402f88251ada32ca02fc8490b6a1e04418807b020a205405c805b02d60e3c02f8741122e02b2014c81500b602fc19780e106521e04418807b020a21240d885b5017205ac0148b430e8210ac4a580a5829e058203dc84900f60294051407b902a21242da80b900b605ac05f8119025a20943c0883102f2038407b8bdb191a0ca40dd807b016f1d044a580b681ef016c05f88490b6a02e43c088310cf61a2407b808e825b21242da80b900b6) (ReplayFast.packedGroup 6 0x2d42d086090d3a176434f86010c5a1a240018341021a02fc13686d5005206ec0fc856301ea0abc018803f0f7e02ec106817d15c611c4028803d00c6011c1b28152807f02d40068577047202442c986ab0c7a1a7c586800300be16dc06e4031848619fc03c82490f7d00a60018593047202442bb869d0bb218b43448d57014600a402d80e900da1efc09780d2805315dc43a87bf0176349428a8068802f007c001801704da008a00bc5b7001a00b42c9801f047202442bb80b50c5a1a2400180290146005c074806d08de09b442d87bf036a014200bc00d003e00b405a8577047202442c9869b08d200bc01887bf015e005a018c593041a06f4018402f88d2164c00f80b5047202440178002805308e404885770b261a7c339869d000636742358089002e01b402780e8802f1efc06187df002e00a2016c19b003f007c012802d1009007e0ad801f0f02013200fc7f7055a02444458593001a1a7c014860101ea2b5c0dd803f1092000c28e8bd9028e007a01fc7bb007e16dc0e0403f84f6023407881b30005004604180fc801b07040068010806716dc07b400d8a1203a4280800c8057001406e401781ea05ba001c0590022005c0158121088e0014001827b0072164c03285b506f200fc41481790066065402183290caa011432d89b1029e2ef43a0404586e2108409084470c4218b434289a3133e023c1fe819301d625b2021c02b00b20014001827b0072004400b8121007e20a401981950142063a019c17906e200cc660842d071231742a880bf18b20ca432e8db10c8a028c0d483be807f01640088017000a000c13d80390b2615dc01f81a500dd00fe002800304f600e402c8593002e15dc0158121002202540bc82c70b5100ae002800304f600e4032859300b2111c445804d0d561984008803f102a2094053805d00560e0c0d3819104d100fe00180051116019413d803900b2111c02680110b6a01fc01f80bf017a027c2c9869f0c021a6c31c869d0c6201740b5802b0b52033c05483ad04d20d3c601877f00c210ac0428329065a10cc1c18653020e172c07a868f008900fe00280bd168e016422385b500fe0de4002800304f600e42c9888b002203a40848133156609a46ae84dc8033164c110803e800700142db80cd0022006408d8065000a000c012872b0042015434e85d90d56178c0358017031603f4021804a80ab046c012800300a901ae2da8005017201ec40a40558b6a00142bb87bb017204ec106814300a90166002815c809708345bb804a8033001408c8025000616d400280190f7602e409d8058803316dc00280cd004a03f4001818b0022005c00c80e902fe010c2c780bf0ab21664106830f06aa17f461886331aba0d2a00cc58f001b2d1c05f400380ca0014006800310e220140858005007220142bb85b5017e163c2db80c508421a742df889906e20064051812f1c1d006600280390b6a16dc0628899017e32bc074842102a204cc6ee4003817e000c0358001024200140088095000a006c00c829f0aee0194010858f0d821aac328826d10a201cc1978ad30b6e03b2039c0050b6e033405980a501ea10ac0c6406b800602fc03c81210032001400d829f004215dc2c780650b6a1aac3288661002e16dc039806b012901ce090878f129a05ec094832f037101ae00c800500360a7c03280210b1e15dc35580170b6e19440358073065e0e24569897b021e1dea039c079032501ae00c800500360a7c03280210b1e15dc3558661002e16dc03c80cd06e226c403581128007000400c800500360a7c2bb8065004202fc2c7811f0b6e1aac31e80030b6a005c0b280fb067603bc3628b8d0d8209b44328857015a01cc09f864881df006400280ef003503ee2c780190b6e0594002801b053e15dc01086ab0c7a178c07d811101f903ee00c800500361b145c6826d0e8a215c3bc8073027e03ea08fc5b700ca005c0b2800500360a7c02e809e802f001405e400d823616dc00b8d1f168e03a40088c310019046e0028119900a0366000819a801b03a468f80a3000a16d405c80bd019a309c10180d90d1219a46d2800d013d01962da800500c9045e32a8c8a8227065456240fb81ea041a07bcaf501e103be13680c081c72094007819c81c3056c09088250e82046444581030856212421c813f106216440b5862e81b716d40bf81b281af1efc0bb879681631eec2db81b2814f20942128119194200ac3bf409180720064656407b92961d04081842b014901a6097831680cb02e428580bc80bb00ac0e64037819a10b404a402d801e0682012c0170002219c1368127109100763f181b50fe1005e00c85b50b6e036c00b801d012201740b78025005a04140328d9f0c460dfc0ab8b4707f200da016c09102c204b42d586ca804b01ec07b812c803b00642da801d035a16dc5a380da803b01a400e80190b6a16dc0028017111601342c880db004a0ca4489856d09fe01a427c8515014e0a340a180030ade0554645802d0b220014445804d0c5a196c2da837900fe270c2288403144a0b04513402d82d600b2053c94d007a1f8a034c019000a32b2012c019000a32b400c85b701b6009423e849f003b00642db8017014e164400e80a3009a00042da80e9122608745e7857d0176016c4324025800a005c44580a70b6e01342c886ab0ca2102407a8913046a))) (q (q (ReplayFast.packedGroup 5 0x36c40bc83290026041200bc0e9000a002c2db857301f20004076826d02f221342c9801c802b000c2da80050161002e03a800b00230014007c00d02420252005c00b0b6a00cc01280050036003c05f80d1002203a42b9894b0042163c34d8469002a19d400b8179000200762da886503321d1200bc005004a252c01085b50ae6253442d827300521ea200ac0030b6a00340908033022e00141c18389076e01f4045809b0132078c00a80b70ed10046002894b01d215cc010858f0d3a16d4051804f0171003e00180e70017001400180251296008400685b501d215cc09081ad001615e42c180a3002216dc00b83d9001e164404a869f004e06a41c486411059003e2b281050296003a00bc73700190046005800d0ace005c1d8400b801a007400583f501d216d40d68003004a16d400883291915004600681950ae60084002894b0706048401b8aec8017003400e81950b220e4c2b585b5035a001400180251296008407485730242007c2db86cd0016071c34f81711aae13fc586851503120ca40dc83170021007e00683b9001a00741c88195004a026c00180ab1851007600683b1000600940068017076e022c04d8e2b185208cc0c24017801a0fd41ec85b5000a009401080e90ae602fc2c781690cb61a2406680b9036a115c0998ad90345004600e8bae801f041408e400d811a03240078183003e005c007857700221394010800d0006000413680fd012e008c2c88dbb0c7203945a38124803f0274007c0e3002e007c3a0800f01e5007e0ad82a30aea004400b8021011a003407c81030f7610ac0168849000603844148385003e00ac2b0815f0aae1e04082883100ce36c4683865d0cca191430f8b4707823424074803b04a600040208ba48057005c2ba80f901c220a41c287bb020610ac30d86431a12000401580c0805b15d400b81030856038441487811062019c58d4011802e008400680bf0b1e0704002894b0022209407088290386070405f8017000a00443a0894b104a222c07c80e110520e143dd81030856008409c86430c360004060801f1a1200ae0c080fe803f00140a7814c80230704002809f0382005c002888b017e163c006801f070a0e1c2db801101fa0254076805702dd004600b8010803f005c008801e80530acc11680bf1aaa028c5ca8052803f0704002800d017e163c00b8021129636fc2db802a802f00040128017011a007c0c385ba802f007c04689ff003e08e404f801f0aee08e4048800d005a164c05a869d0bb21a7c3398017005200bc13687bf037a00c433f402f800601b401780e88063074c6ce80bb035e035a014c01f0aee08e4048800d0b26) (ReplayFast.packedGroup 3 0x6403a80df028a0e0c03c85171a1602fc0768101006900260088583001a000c2da81210026005c00d80bf050e002427181ab16fd006e2db8005001600e400680e90ae61394281801b019a05e403b80708037000c006800b032a204a00bc005001600342da80e90242045400a80bf002e05640cf8005000616d406d8c150cd21a24064808101d9005e00581870029004e005800d0242004c08a80bf068616dc00280cd001600542da81ad0042001401c80e90ae605e400b8133036a0ddc0d189c2802f03a42b98021000a002c01c85b5035a1a7433681bf02ce024c0634013800616d407485b7002e1424068894d1a9a)) (q (ReplayFast.packedGroup 2 0xe42da8573000201d4064809501aa07f401080f901fa08840d48509009200042c984670ae605b4043826d0d3a032c574866b036e06c436a85bf02ea0e2c00384aa8023002c08d400f8016005406c85b5000a02e400580150012028c07480050b6a003c0d681890072067c11085930af6003400181a902fe) (ReplayFast.packedGroup 0 0x68163038203a42da800b001206240078011001a000c09080a3000a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24438 : (runProg 6 (evenMask 217) (s24438,get4 s24438 0) p24438).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H2_R1_H1_R1_H1_R1.H3 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1348 := (m.upC 26 0 [27, 30, 58] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1360 := (m.upC 26 0 [30, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1730 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1936 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2560 := (m.sepC 49 (by decide))
  have Z2561 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2572 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2783 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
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
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3043 := (m.lowC 58 0 [59, 62, 50, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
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
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3853 := (m.bitC 58 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4361 := (m.poolC true [26, 59] [2] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 39] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6111 := (m.poolC false [9, 15] [60] 0 0 (by decide))
  have Z6151 := (m.poolC false [9, 39] [60] 0 0 (by decide))
  have Z6159 := (m.poolC false [9, 46] [60] 0 0 (by decide))
  have Z6305 := (m.poolC false [15, 23] [57] 0 0 (by decide))
  have Z6331 := (m.poolC false [15, 39] [60] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6443 := (m.poolC false [18, 51] [60] 0 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6515 := (m.poolC false [23, 39] [60] 0 0 (by decide))
  have Z6519 := (m.poolC false [23, 43] [60] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6611 := (m.poolC false [33, 39] [60] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6633 := (m.poolC false [34, 39] [57] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6673 := (m.poolC false [39, 43] [57] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6683 := (m.poolC false [39, 51] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6699 := (m.poolC false [43, 54] [60] 0 0 (by decide))
  have Z6703 := (m.poolC false [46, 51] [60] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [10, 17, 46] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [12, 17, 46] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [12, 30, 51] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h60 h63 h64 h79 h82 h94 h96 h98 h100 h124 h128
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := negOk (f:=f) (i:=63) (fun eq => h63 ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u82 := negOk (f:=f) (i:=82) (fun eq => h82 ((cell (p:=z) (x:=17) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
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
  have u92 := (R u28 Z1394 28)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have good : Claims4 f s24438 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z5336,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z1149 7),Z7071,(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2295,Z3545⟩,⟨⟨Z456,(R (R Z5557 u60 60) u124 124),Z456,Z456⟩,⟨Z1461,(R Z7710 u98 98),Z1461,Z1461⟩,Z2560,Z3808⟩,⟨⟨Z632,(R (R Z5766 u60 60) u124 124),Z632,Z632⟩,Z1822,(R u62 Z2774 62),(R (R Z4811 u60 60) u124 124)⟩,⟨⟨Z885,Z6331,Z885,Z885⟩,(R (R (R Z2081 u72 72) u100 100) u103 103),(R (R Z3043 u60 60) u63 63),Z5044⟩⟩,⟨⟨⟨(R u65 Z62 65),Z5378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u57 Z1242 57),Z7273,(R u57 Z1242 57),(R u57 Z1242 57)⟩,(R u62 Z2362 62),Z3620⟩,⟨⟨Z484,(R Z5656 u100 100),Z484,Z484⟩,⟨(R u62 (R u32 Z1515 32) 62),Z7792,(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,(R (R (R (R Z2612 u82 82) u98 98) u118 118) u122 122),Z3854⟩,⟨⟨Z678,(R (R Z5800 u60 60) u124 124),Z678,Z678⟩,Z1838,Z2853,(R (R Z4899 u60 60) u124 124)⟩,⟨⟨(R u28 Z981 28),Z6639,(R u28 Z981 28),(R u28 Z981 28)⟩,Z2151,(R (R u62 Z3194 62) u64 64),Z5150⟩⟩,⟨⟨⟨Z247,(R (R Z5413 u60 60) u124 124),Z247,Z247⟩,⟨(R u28 Z1302 28),Z7458,(R u28 Z1302 28),(R u28 Z1302 28)⟩,(R u79 Z2443 79),Z3716⟩,⟨⟨Z529,(R (R (R Z5685 u60 60) u100 100) u124 124),Z529,Z529⟩,⟨(R u32 Z1614 32),Z7827,(R u32 Z1614 32),(R u32 Z1614 32)⟩,Z2665,Z4107⟩,⟨⟨(R u79 (R u71 Z749 71) 79),(R (R (R Z5837 u60 60) u63 63) u124 124),(R u79 (R u71 Z749 71) 79),(R u79 (R u71 Z749 71) 79)⟩,Z1924,(R u128 Z2909 128),(R (R Z4950 u60 60) u124 124)⟩,⟨⟨Z1054,Z6786,Z1054,Z1054⟩,Z2212,Z3341,(R Z5221 u63 63)⟩⟩,⟨⟨⟨(R u7 Z336 7),(R (R Z5504 u60 60) u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1388 u92 92),(R Z7564 u82 82),(R Z1388 u92 92),(R Z1388 u92 92)⟩,(R u128 Z2500 128),Z3762⟩,⟨⟨Z577,Z5725,Z577,Z577⟩,Z1724,(R (R Z2717 u100 100) u124 124),Z4563⟩,⟨⟨(R u1 Z814 1),(R (R Z5866 u60 60) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u7 Z1984 7),(R u57 Z2947 57),Z5002⟩,⟨⟨Z1088,(R Z6861 u98 98),Z1088,Z1088⟩,Z2247,Z3454,(R (R Z5290 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z5353 u100 100),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u32 Z1193 32),Z7079,(R u32 Z1193 32),(R u32 Z1193 32)⟩,Z2320,Z3570⟩,⟨⟨Z469,Z5566,Z469,Z469⟩,⟨Z1472,Z7725,Z1472,Z1472⟩,Z2572,Z3827⟩,⟨⟨Z644,(R Z5773 u63 63),Z644,Z644⟩,Z1826,(R u62 Z2783 62),(R (R (R Z4847 u60 60) u100 100) u124 124)⟩,⟨⟨Z940,Z6443,Z940,Z940⟩,(R u57 Z2095 57),(R u121 Z3058 121),Z5051⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5388 u60 60) u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u121 Z1270 121),Z7368,(R u121 Z1270 121),(R u121 Z1270 121)⟩,(R u62 Z2368 62),Z3658⟩,⟨⟨Z488,(R Z5664 u100 100),Z488,Z488⟩,⟨(R u62 Z1520 62),(R Z7798 u98 98),(R u62 Z1520 62),(R u62 Z1520 62)⟩,Z2635,Z3873⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R (R Z5812 u60 60) u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,Z1871,(R (R Z2875 u87 87) u103 103),(R (R Z4919 u60 60) u124 124)⟩,⟨⟨Z1002,Z6695,Z1002,Z1002⟩,Z2160,(R u128 Z3246 128),(R (R Z5176 u60 60) u124 124)⟩⟩,⟨⟨⟨Z270,(R (R (R Z5417 u60 60) u63 63) u124 124),Z270,Z270⟩,⟨(R (R (R Z1339 u82 82) u94 94) u122 122),(R Z7464 u98 98),(R (R (R Z1339 u82 82) u94 94) u122 122),(R (R (R Z1339 u82 82) u94 94) u122 122)⟩,Z2459,Z3733⟩,⟨⟨Z546,(R (R (R Z5696 u60 60) u100 100) u124 124),Z546,Z546⟩,⟨(R (R u32 Z1630 32) u64 64),Z7848,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,Z2672,Z4275⟩,⟨⟨(R u32 Z770 32),(R (R Z5848 u60 60) u124 124),(R u32 Z770 32),(R u32 Z770 32)⟩,Z1945,(R u128 Z2921 128),Z4969⟩,⟨⟨(R (R Z1070 u69 69) u87 87),(R Z6795 u82 82),(R (R Z1070 u69 69) u87 87),(R (R Z1070 u69 69) u87 87)⟩,Z2224,Z3372,(R Z5248 u100 100)⟩⟩,⟨⟨⟨(R u1 Z398 1),(R Z5521 u100 100),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1392 u92 92),(R Z7607 u98 98),(R Z1392 u92 92),(R Z1392 u92 92)⟩,(R u57 Z2512 57),Z3776⟩,⟨⟨Z585,(R Z5737 u63 63),Z585,Z585⟩,Z1730,Z2740,(R (R Z4687 u60 60) u124 124)⟩,⟨⟨(R u65 Z851 65),(R (R (R Z5871 u60 60) u63 63) u124 124),(R u65 Z851 65),(R u65 Z851 65)⟩,Z2030,(R u121 Z2957 121),Z5014⟩,⟨⟨Z1102,Z6874,Z1102,Z1102⟩,Z2255,Z3488,(R (R Z5301 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R (R Z5361 u60 60) u100 100) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u32 Z1202 32),(R Z7212 u82 82),(R u32 Z1202 32),(R u32 Z1202 32)⟩,(R (R Z2345 u110 110) u125 125),Z3594⟩,⟨⟨Z476,(R (R Z5575 u60 60) u124 124),Z476,Z476⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z7774 u98 98),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,Z2582,Z3831⟩,⟨⟨Z654,(R (R Z5781 u60 60) u124 124),Z654,Z654⟩,Z1830,(R u62 Z2790 62),Z4860⟩,⟨⟨Z947,Z6519,Z947,Z947⟩,(R u121 Z2117 121),(R u62 (R u57 Z3130 57) 62),(R (R (R Z5056 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨Z162,(R (R Z5401 u60 60) u124 124),Z162,Z162⟩,⟨(R u121 Z1277 121),(R Z7406 u82 82),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R (R Z2426 u15 15) u63 63),Z3675⟩,⟨⟨Z492,(R Z5669 u100 100),Z492,Z492⟩,⟨(R u79 Z1591 79),(R Z7808 u98 98),(R u79 Z1591 79),(R u79 Z1591 79)⟩,Z2646,Z3877⟩,⟨⟨(R u79 (R u71 Z733 71) 79),Z5819,(R u79 (R u71 Z733 71) 79),(R u79 (R u71 Z733 71) 79)⟩,Z1902,Z2884,Z4937⟩,⟨⟨(R (R Z1017 u82 82) u92 92),Z6719,(R (R Z1017 u82 82) u92 92),(R (R Z1017 u82 82) u92 92)⟩,(R (R (R Z2183 u98 98) u110 110) u122 122),Z3256,(R (R Z5190 u60 60) u124 124)⟩⟩,⟨⟨⟨Z293,(R (R Z5462 u60 60) u124 124),Z293,Z293⟩,⟨(R u28 Z1346 28),(R Z7498 u82 82),(R u28 Z1346 28),(R u28 Z1346 28)⟩,(R Z2475 u64 64),Z3739⟩,⟨⟨(R u28 Z554 28),(R (R (R Z5705 u60 60) u100 100) u124 124),(R u28 Z554 28),(R u28 Z554 28)⟩,(R u65 Z1701 65),Z2682,(R (R Z4307 u60 60) u124 124)⟩,⟨⟨(R u32 Z777 32),(R (R Z5855 u60 60) u124 124),(R u32 Z777 32),(R u32 Z777 32)⟩,Z1954,(R u57 Z2933 57),(R (R Z4977 u60 60) u124 124)⟩,⟨⟨(R (R Z1075 u69 69) u87 87),Z6834,(R (R Z1075 u69 69) u87 87),(R (R Z1075 u69 69) u87 87)⟩,Z2238,Z3385,(R (R (R Z5256 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u65 Z422 65),(R (R Z5540 u60 60) u124 124),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u32 (R u28 Z1400 28) 32),Z7659,(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,(R u121 Z2538 121),Z3783⟩,⟨⟨(R Z595 u92 92),(R (R Z5745 u60 60) u124 124),(R Z595 u92 92),(R Z595 u92 92)⟩,Z1805,Z2745,Z4737⟩,⟨⟨(R Z859 u82 82),Z6043,(R Z859 u82 82),(R Z859 u82 82)⟩,Z2044,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R Z5027 u60 60) u124 124)⟩,⟨⟨(R (R (R Z1127 u82 82) u94 94) u118 118),(R Z7001 u98 98),(R (R (R Z1127 u82 82) u94 94) u118 118),(R (R (R Z1127 u82 82) u94 94) u118 118)⟩,Z2272,Z3503,(R (R Z5310 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5373,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R (R (R Z1233 u72 72) u87 87) u96 96),(R Z7265 u98 98),(R (R (R Z1233 u72 72) u87 87) u96 96),(R (R (R Z1233 u72 72) u87 87) u96 96)⟩,(R u62 Z2354 62),Z3614⟩,⟨⟨Z480,(R (R Z5584 u60 60) u124 124),Z480,Z480⟩,⟨(R u62 Z1507 62),Z7783,(R u62 Z1507 62),(R u62 Z1507 62)⟩,(R (R (R Z2607 u98 98) u118 118) u122 122),Z3839⟩,⟨⟨Z664,(R (R Z5786 u60 60) u124 124),Z664,Z664⟩,Z1834,Z2831,(R (R Z4887 u60 60) u124 124)⟩,⟨⟨(R (R Z969 u67 67) u87 87),(R Z6611 u98 98),(R (R Z969 u67 67) u87 87),(R (R Z969 u67 67) u87 87)⟩,(R u121 Z2125 121),(R u62 Z3183 62),Z5108⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5406 u60 60) u124 124),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1288,Z7441,Z1288,Z1288⟩,Z2433,Z3710⟩,⟨⟨(R Z518 u15 15),(R Z5680 u100 100),(R Z518 u15 15),(R Z518 u15 15)⟩,⟨(R (R Z1601 u87 87) u96 96),(R Z7815 u98 98),(R (R Z1601 u87 87) u96 96),(R (R Z1601 u87 87) u96 96)⟩,Z2661,(R (R Z4041 u60 60) u124 124)⟩,⟨⟨(R u79 (R u71 Z742 71) 79),(R (R Z5830 u60 60) u124 124),(R u79 (R u71 Z742 71) 79),(R u79 (R u71 Z742 71) 79)⟩,(R (R Z1919 u69 69) u103 103),(R Z2899 u64 64),Z4944⟩,⟨⟨(R (R Z1022 u82 82) u92 92),(R Z6756 u98 98),(R (R Z1022 u82 82) u92 92),(R (R Z1022 u82 82) u92 92)⟩,(R (R (R Z2188 u98 98) u110 110) u122 122),(R u128 (R u126 Z3304 126) 128),Z5201⟩⟩,⟨⟨⟨(R (R Z297 u69 69) u72 72),(R (R Z5486 u60 60) u124 124),(R (R Z297 u69 69) u72 72),(R (R Z297 u69 69) u72 72)⟩,⟨Z1353,(R Z7534 u82 82),Z1353,Z1353⟩,(R u128 Z2486 128),Z3758⟩,⟨⟨(R u28 Z566 28),Z5714,(R u28 Z566 28),(R u28 Z566 28)⟩,Z1715,Z2699,Z4383⟩,⟨⟨(R u79 Z788 79),(R (R Z5860 u60 60) u124 124),(R u79 Z788 79),(R u79 Z788 79)⟩,(R (R Z1974 u110 110) u118 118),(R u57 Z2942 57),(R Z4996 u100 100)⟩,⟨⟨Z1079,Z6852,Z1079,Z1079⟩,Z2242,Z3428,(R (R Z5266 u60 60) u124 124)⟩⟩,⟨⟨⟨Z440,Z5547,Z440,Z440⟩,⟨(R (R u28 Z1418 28) u60 60),Z7702,(R (R u28 Z1418 28) u60 60),(R (R u28 Z1418 28) u60 60)⟩,(R u121 Z2547 121),Z3801⟩,⟨⟨Z609,(R (R (R Z5752 u60 60) u63 63) u124 124),Z609,Z609⟩,(R (R (R Z1816 u67 67) u100 100) u103 103),(R (R Z2766 u118 118) u125 125),(R (R Z4766 u60 60) u124 124)⟩,⟨⟨Z877,Z6111,Z877,Z877⟩,(R (R Z2077 u100 100) u103 103),Z3018,Z5038⟩,⟨⟨(R u7 Z1137 7),Z7038,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R Z2291 u124 124),Z3530,(R Z5328 u100 100)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z5337,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1182,Z7073,Z1182,Z1182⟩,Z2310,Z3563⟩,⟨⟨Z459,Z5562,Z459,Z459⟩,⟨Z1469,Z7713,Z1469,Z1469⟩,Z2561,Z3821⟩,⟨⟨Z635,Z5768,Z635,Z635⟩,Z1823,(R u62 Z2777 62),(R Z4812 u63 63)⟩,⟨⟨Z917,Z6333,Z917,Z917⟩,Z2083,(R u121 Z3055 121),(R (R Z5045 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z5379,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u57 Z1248 57),(R Z7317 u82 82),(R u57 Z1248 57),(R u57 Z1248 57)⟩,(R u62 Z2364 62),Z3645⟩,⟨⟨Z485,(R Z5657 u100 100),Z485,Z485⟩,⟨(R u62 (R u32 Z1516 32) 62),Z7793,(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,Z2613,Z3861⟩,⟨⟨Z680,(R (R Z5805 u60 60) u124 124),Z680,Z680⟩,Z1839,Z2862,(R Z4900 u63 63)⟩,⟨⟨(R u28 Z984 28),Z6673,(R u28 Z984 28),(R u28 Z984 28)⟩,Z2154,(R u128 Z3242 128),(R (R Z5155 u60 60) u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5414 u63 63),Z267,Z267⟩,⟨Z1313,Z7459,Z1313,Z1313⟩,(R u79 Z2446 79),Z3718⟩,⟨⟨Z535,(R Z5688 u100 100),Z535,Z535⟩,⟨(R u32 (R u28 Z1617 28) 32),Z7828,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,Z2666,Z4111⟩,⟨⟨(R u79 (R u71 Z751 71) 79),(R (R Z5841 u60 60) u124 124),(R u79 (R u71 Z751 71) 79),(R u79 (R u71 Z751 71) 79)⟩,Z1925,(R u128 Z2912 128),(R Z4951 u63 63)⟩,⟨⟨Z1056,Z6788,Z1056,Z1056⟩,Z2213,Z3351,Z5230⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z5505 u63 63),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1389 u92 92),(R Z7597 u98 98),(R Z1389 u92 92),(R Z1389 u92 92)⟩,(R Z2502 u110 110),Z3763⟩,⟨⟨Z579,(R (R Z5730 u60 60) u124 124),Z579,Z579⟩,Z1726,(R (R Z2718 u100 100) u124 124),Z4575⟩,⟨⟨(R u1 Z817 1),(R (R (R Z5868 u60 60) u63 63) u124 124),(R u1 Z817 1),(R u1 Z817 1)⟩,(R u7 Z1986 7),(R u57 Z2948 57),Z5005⟩,⟨⟨Z1098,Z6864,Z1098,Z1098⟩,Z2249,Z3456,(R (R Z5296 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z5354 u100 100),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1195,Z7164,Z1195,Z1195⟩,Z2339,Z3585⟩,⟨⟨Z470,Z5568,Z470,Z470⟩,⟨Z1484,(R Z7769 u98 98),Z1484,Z1484⟩,Z2576,Z3828⟩,⟨⟨(R Z650 u69 69),Z5774,(R Z650 u69 69),(R Z650 u69 69)⟩,Z1827,(R u62 Z2786 62),Z4853⟩,⟨⟨Z941,Z6497,Z941,Z941⟩,(R u57 Z2099 57),(R u121 Z3059 121),(R (R Z5052 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5395 u60 60) u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u121 Z1271 121),(R Z7372 u98 98),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2401,Z3671⟩,⟨⟨Z489,(R Z5665 u100 100),Z489,Z489⟩,⟨Z1553,(R Z7799 u98 98),Z1553,Z1553⟩,Z2637,Z3874⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z5813 u63 63),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,Z1873,(R (R Z2876 u87 87) u103 103),Z4921⟩,⟨⟨Z1003,Z6699,Z1003,Z1003⟩,Z2161,(R u128 Z3247 128),(R (R Z5181 u60 60) u124 124)⟩⟩,⟨⟨⟨Z290,Z5424,Z290,Z290⟩,⟨(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R Z7465 u98 98),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1340 u82 82) u92 92) u94 94) u122 122)⟩,Z2461,Z3735⟩,⟨⟨Z547,(R Z5699 u100 100),Z547,Z547⟩,(R u1 Z1663 1),Z2673,Z4287⟩,⟨⟨Z771,(R Z5849 u63 63),Z771,Z771⟩,Z1948,(R u128 Z2922 128),Z4972⟩,⟨⟨(R (R Z1072 u69 69) u87 87),Z6818,(R (R Z1072 u69 69) u87 87),(R (R Z1072 u69 69) u87 87)⟩,Z2228,Z3373,(R Z5250 u100 100)⟩⟩,⟨⟨⟨(R u65 Z415 65),(R Z5522 u100 100),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1393,(R Z7608 u98 98),Z1393,Z1393⟩,(R u57 Z2518 57),Z3778⟩,⟨⟨Z587,Z5739,Z587,Z587⟩,Z1732,Z2741,(R Z4719 u63 63)⟩,⟨⟨(R u65 Z853 65),(R (R (R Z5872 u60 60) u63 63) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,Z2038,(R u121 Z2961 121),Z5015⟩,⟨⟨Z1105,Z6876,Z1105,Z1105⟩,Z2257,Z3489,(R (R Z5305 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z5363,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1205,Z7223,Z1205,Z1205⟩,(R (R Z2346 u110 110) u125 125),Z3595⟩,⟨⟨Z477,(R (R Z5579 u60 60) u124 124),Z477,Z477⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z7775 u98 98),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,Z2584,Z3833⟩,⟨⟨Z655,(R Z5782 u63 63),Z655,Z655⟩,Z1831,(R u62 Z2792 62),(R (R Z4866 u60 60) u124 124)⟩,⟨⟨Z952,Z6527,Z952,Z952⟩,(R u121 Z2119 121),(R u62 (R u57 Z3131 57) 62),(R (R Z5071 u60 60) u124 124)⟩⟩,⟨⟨⟨Z181,Z5403,Z181,Z181⟩,⟨(R u121 Z1279 121),Z7430,(R u121 Z1279 121),(R u121 Z1279 121)⟩,(R (R Z2427 u15 15) u63 63),Z3677⟩,⟨⟨Z503,(R (R (R Z5670 u60 60) u100 100) u124 124),Z503,Z503⟩,⟨Z1592,(R Z7810 u98 98),Z1592,Z1592⟩,Z2649,Z3878⟩,⟨⟨(R u79 (R u71 Z736 71) 79),(R (R Z5821 u60 60) u124 124),(R u79 (R u71 Z736 71) 79),(R u79 (R u71 Z736 71) 79)⟩,Z1903,Z2885,Z4938⟩,⟨⟨(R (R Z1018 u82 82) u92 92),Z6720,(R (R Z1018 u82 82) u92 92),(R (R Z1018 u82 82) u92 92)⟩,(R (R Z2185 u110 110) u122 122),(R Z3263 u125 125),(R (R (R Z5192 u60 60) u63 63) u124 124)⟩⟩,⟨⟨⟨(R (R Z294 u69 69) u72 72),Z5466,(R (R Z294 u69 69) u72 72),(R (R Z294 u69 69) u72 72)⟩,⟨(R u28 Z1347 28),(R Z7517 u82 82),(R u28 Z1347 28),(R u28 Z1347 28)⟩,(R Z2477 u64 64),Z3752⟩,⟨⟨(R u28 Z556 28),(R (R (R (R Z5707 u60 60) u63 63) u100 100) u124 124),(R u28 Z556 28),(R u28 Z556 28)⟩,(R u65 Z1703 65),Z2685,(R Z4311 u63 63)⟩,⟨⟨(R u32 Z778 32),Z5857,(R u32 Z778 32),(R u32 Z778 32)⟩,(R (R (R Z1971 u98 98) u110 110) u118 118),(R u57 Z2935 57),(R Z4991 u100 100)⟩,⟨⟨Z1076,(R Z6848 u98 98),Z1076,Z1076⟩,Z2239,Z3422,Z5262⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5544,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z7662 u98 98),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,(R u121 Z2541 121),Z3784⟩,⟨⟨(R Z597 u92 92),Z5747,(R Z597 u92 92),(R Z597 u92 92)⟩,(R (R (R Z1813 u67 67) u100 100) u103 103),Z2758,Z4741⟩,⟨⟨Z868,(R Z6047 u82 82),Z868,Z868⟩,Z2047,(R u62 (R u57 Z2970 57) 62),Z5029⟩,⟨⟨(R (R (R Z1128 u82 82) u94 94) u118 118),Z7004,(R (R (R Z1128 u82 82) u94 94) u118 118),(R (R (R Z1128 u82 82) u94 94) u118 118)⟩,Z2275,Z3505,(R (R (R Z5312 u60 60) u63 63) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),Z5375,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R (R Z1234 u72 72) u96 96),(R Z7267 u98 98),(R (R Z1234 u72 72) u96 96),(R (R Z1234 u72 72) u96 96)⟩,(R u62 Z2356 62),Z3615⟩,⟨⟨Z481,(R (R (R Z5586 u60 60) u63 63) u124 124),Z481,Z481⟩,⟨(R u62 Z1509 62),Z7787,(R u62 Z1509 62),(R u62 Z1509 62)⟩,(R (R (R Z2608 u82 82) u118 118) u122 122),Z3840⟩,⟨⟨Z675,(R Z5787 u63 63),Z675,Z675⟩,Z1835,Z2832,Z4891⟩,⟨⟨Z970,(R Z6615 u98 98),Z970,Z970⟩,(R u121 Z2126 121),(R u62 Z3191 62),(R (R Z5113 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5407 u63 63),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u28 Z1290 28),(R Z7453 u98 98),(R u28 Z1290 28),(R u28 Z1290 28)⟩,(R u79 Z2434 79),Z3712⟩,⟨⟨Z522,(R Z5681 u100 100),Z522,Z522⟩,⟨(R u32 Z1608 32),(R Z7817 u98 98),(R u32 Z1608 32),(R u32 Z1608 32)⟩,Z2662,Z4059⟩,⟨⟨(R u79 (R u71 Z745 71) 79),(R (R Z5833 u60 60) u124 124),(R u79 (R u71 Z745 71) 79),(R u79 (R u71 Z745 71) 79)⟩,(R (R Z1920 u69 69) u103 103),(R Z2900 u64 64),Z4945⟩,⟨⟨Z1023,Z6760,Z1023,Z1023⟩,Z2189,(R u128 (R (R Z3315 u96 96) u124 124) 128),(R (R Z5206 u60 60) u124 124)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z5492 u60 60) u124 124),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z1360,(R Z7537 u82 82),Z1360,Z1360⟩,(R u128 Z2488 128),Z3759⟩,⟨⟨Z573,(R (R Z5715 u60 60) u124 124),Z573,Z573⟩,Z1717,Z2705,Z4407⟩,⟨⟨(R u79 Z791 79),(R Z5861 u63 63),(R u79 Z791 79),(R u79 Z791 79)⟩,(R (R (R Z1975 u98 98) u110 110) u118 118),(R u57 Z2943 57),(R Z4997 u100 100)⟩,⟨⟨Z1081,(R Z6856 u98 98),Z1081,Z1081⟩,Z2243,Z3430,Z5273⟩⟩,⟨⟨⟨Z447,Z5548,Z447,Z447⟩,⟨Z1447,(R Z7705 u98 98),Z1447,Z1447⟩,(R u121 Z2548 121),Z3803⟩,⟨⟨(R u79 Z628 79),(R (R Z5759 u60 60) u124 124),(R u79 Z628 79),(R u79 Z628 79)⟩,Z1819,(R (R Z2767 u118 118) u125 125),(R (R Z4782 u60 60) u124 124)⟩,⟨⟨Z879,Z6151,Z879,Z879⟩,(R (R (R Z2078 u72 72) u100 100) u103 103),(R u57 Z3032 57),(R (R Z5040 u60 60) u124 124)⟩,⟨⟨(R u7 Z1139 7),Z7065,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2292 u100 100) u124 124),Z3531,Z5330⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5338 u60 60) u124 124),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1189,Z7077,Z1189,Z1189⟩,Z2316,Z3566⟩,⟨⟨Z460,(R (R Z5564 u60 60) u124 124),Z460,Z460⟩,⟨Z1470,Z7714,Z1470,Z1470⟩,Z2563,Z3823⟩,⟨⟨(R u79 Z638 79),Z5770,(R u79 Z638 79),(R u79 Z638 79)⟩,Z1824,(R u62 Z2780 62),(R (R Z4824 u60 60) u124 124)⟩,⟨⟨Z926,Z6343,Z926,Z926⟩,(R u57 Z2086 57),(R u121 Z3056 121),(R Z5046 u63 63)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5380 u60 60) u124 124),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u121 Z1265 121),Z7348,(R u121 Z1265 121),(R u121 Z1265 121)⟩,(R u62 Z2365 62),Z3653⟩,⟨⟨Z486,(R Z5660 u100 100),Z486,Z486⟩,⟨(R u62 Z1518 62),Z7794,(R u62 Z1518 62),(R u62 Z1518 62)⟩,Z2632,Z3866⟩,⟨⟨Z683,(R Z5806 u63 63),Z683,Z683⟩,Z1843,(R Z2872 u103 103),(R (R Z4901 u60 60) u124 124)⟩,⟨⟨(R u28 Z987 28),Z6675,(R u28 Z987 28),(R u28 Z987 28)⟩,Z2157,(R u128 Z3243 128),(R (R Z5163 u60 60) u124 124)⟩⟩,⟨⟨⟨Z268,(R (R Z5415 u60 60) u124 124),Z268,Z268⟩,⟨(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R Z7461 u98 98),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122),(R (R (R (R Z1336 u82 82) u92 92) u94 94) u122 122)⟩,(R Z2448 u103 103),Z3719⟩,⟨⟨(R u79 Z538 79),(R (R (R Z5691 u60 60) u100 100) u124 124),(R u79 Z538 79),(R u79 Z538 79)⟩,⟨(R u32 (R u28 Z1618 28) 32),Z7829,(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,Z2667,(R (R Z4115 u60 60) u124 124)⟩,⟨⟨(R u79 Z754 79),(R Z5842 u63 63),(R u79 Z754 79),(R u79 Z754 79)⟩,Z1928,(R u128 Z2913 128),(R (R Z4964 u60 60) u124 124)⟩,⟨⟨Z1058,Z6789,Z1058,Z1058⟩,Z2220,Z3352,(R (R Z5233 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R (R Z5506 u60 60) u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R Z1390 u92 92),Z7601,(R Z1390 u92 92),(R Z1390 u92 92)⟩,Z2507,Z3764⟩,⟨⟨Z581,Z5732,Z581,Z581⟩,Z1728,Z2719,Z4579⟩,⟨⟨(R u1 Z823 1),(R (R Z5869 u60 60) u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u7 Z1987 7),(R u121 Z2955 121),(R (R Z5010 u60 60) u124 124)⟩,⟨⟨Z1100,Z6865,Z1100,Z1100⟩,Z2251,Z3458,Z5299⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z5358 u100 100),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u32 Z1197 32),Z7193,(R u32 Z1197 32),(R u32 Z1197 32)⟩,(R (R Z2342 u110 110) u125 125),Z3589⟩,⟨⟨Z472,(R (R Z5570 u60 60) u124 124),Z472,Z472⟩,⟨Z1490,(R Z7771 u98 98),Z1490,Z1490⟩,Z2579,Z3829⟩,⟨⟨Z652,(R (R Z5777 u60 60) u124 124),Z652,Z652⟩,Z1828,(R u62 Z2787 62),Z4856⟩,⟨⟨Z942,Z6513,Z942,Z942⟩,(R u121 Z2112 121),(R u121 Z3060 121),(R Z5053 u63 63)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5397,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u121 Z1274 121),(R Z7373 u98 98),(R u121 Z1274 121),(R u121 Z1274 121)⟩,Z2402,Z3672⟩,⟨⟨Z490,(R Z5666 u100 100),Z490,Z490⟩,⟨(R u32 Z1554 32),(R Z7801 u98 98),(R u32 Z1554 32),(R u32 Z1554 32)⟩,Z2642,Z3875⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R (R Z5814 u60 60) u124 124),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,Z1874,(R (R Z2877 u87 87) u103 103),Z4923⟩,⟨⟨Z1006,Z6703,Z1006,Z1006⟩,Z2162,Z3254,(R (R Z5185 u60 60) u124 124)⟩⟩,⟨⟨⟨Z291,(R (R Z5429 u60 60) u124 124),Z291,Z291⟩,⟨Z1341,Z7469,Z1341,Z1341⟩,Z2463,Z3737⟩,⟨⟨Z550,(R (R (R Z5700 u60 60) u100 100) u124 124),Z550,Z550⟩,(R u65 Z1698 65),Z2678,Z4299⟩,⟨⟨Z773,(R (R Z5850 u60 60) u124 124),Z773,Z773⟩,Z1949,Z2923,Z4973⟩,⟨⟨(R (R Z1073 u69 69) u87 87),(R Z6831 u98 98),(R (R Z1073 u69 69) u87 87),(R (R Z1073 u69 69) u87 87)⟩,Z2236,Z3382,(R Z5252 u100 100)⟩⟩,⟨⟨⟨(R u65 Z418 65),(R Z5524 u100 100),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z7652 u98 98),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,(R u57 Z2522 57),Z3780⟩,⟨⟨Z590,Z5740,Z590,Z590⟩,Z1773,Z2743,(R (R (R Z4731 u60 60) u63 63) u124 124)⟩,⟨⟨(R u65 Z854 65),Z6009,(R u65 Z854 65),(R u65 Z854 65)⟩,Z2041,(R u121 Z2962 121),Z5017⟩,⟨⟨(R (R (R Z1124 u82 82) u94 94) u118 118),Z6879,(R (R (R Z1124 u82 82) u94 94) u118 118),(R (R (R Z1124 u82 82) u94 94) u118 118)⟩,Z2260,Z3498,Z5307⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),(R (R Z5371 u60 60) u124 124),(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨Z1221,Z7225,Z1221,Z1221⟩,(R Z2347 u125 125),Z3596⟩,⟨⟨Z478,(R (R Z5582 u60 60) u124 124),Z478,Z478⟩,⟨(R (R Z1498 u94 94) u125 125),Z7777,(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,Z2585,Z3835⟩,⟨⟨Z658,(R (R Z5784 u60 60) u124 124),Z658,Z658⟩,Z1832,Z2825,(R (R Z4874 u60 60) u124 124)⟩,⟨⟨Z958,Z6585,Z958,Z958⟩,(R u121 Z2121 121),(R u62 Z3181 62),(R (R Z5086 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u72 72) u100 100),Z5404,(R (R (R Z189 u67 67) u72 72) u100 100),(R (R (R Z189 u67 67) u72 72) u100 100)⟩,⟨(R u121 Z1280 121),Z7439,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2428,Z3707⟩,⟨⟨(R Z514 u15 15),(R Z5676 u100 100),(R Z514 u15 15),(R Z514 u15 15)⟩,⟨(R u79 Z1595 79),(R Z7812 u98 98),(R u79 Z1595 79),(R u79 Z1595 79)⟩,Z2658,Z3879⟩,⟨⟨(R u79 (R u71 Z739 71) 79),(R Z5822 u63 63),(R u79 (R u71 Z739 71) 79),(R u79 (R u71 Z739 71) 79)⟩,Z1905,Z2888,(R Z4940 u100 100)⟩,⟨⟨(R (R Z1020 u82 82) u92 92),Z6749,(R (R Z1020 u82 82) u92 92),(R (R Z1020 u82 82) u92 92)⟩,(R (R Z2186 u98 98) u122 122),(R u128 (R u126 Z3292 126) 128),Z5194⟩⟩,⟨⟨⟨(R (R Z295 u69 69) u72 72),(R (R Z5471 u60 60) u124 124),(R (R Z295 u69 69) u72 72),(R (R Z295 u69 69) u72 72)⟩,⟨(R u28 Z1348 28),(R Z7520 u82 82),(R u28 Z1348 28),(R u28 Z1348 28)⟩,(R Z2478 u64 64),Z3756⟩,⟨⟨(R u28 Z563 28),Z5709,(R u28 Z563 28),(R u28 Z563 28)⟩,(R u65 Z1704 65),Z2693,(R (R Z4361 u60 60) u124 124)⟩,⟨⟨(R Z780 u15 15),(R (R Z5858 u60 60) u124 124),(R Z780 u15 15),(R Z780 u15 15)⟩,(R (R Z1972 u98 98) u110 110),(R u57 Z2936 57),(R Z4992 u100 100)⟩,⟨⟨Z1077,Z6849,Z1077,Z1077⟩,Z2240,Z3425,Z5264⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5545,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u32 (R u28 Z1406 28) 32),Z7700,(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,(R u121 Z2542 121),Z3787⟩,⟨⟨Z599,(R (R Z5748 u60 60) u124 124),Z599,Z599⟩,(R (R (R Z1814 u67 67) u100 100) u103 103),Z2761,Z4743⟩,⟨⟨Z873,Z6057,Z873,Z873⟩,Z2050,(R u62 (R u57 Z2971 57) 62),(R (R Z5034 u60 60) u124 124)⟩,⟨⟨(R u7 Z1132 7),Z7007,(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2281,Z3519,(R Z5315 u100 100)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z5376,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1235,(R Z7268 u98 98),Z1235,Z1235⟩,(R u62 Z2358 62),Z3616⟩,⟨⟨Z482,(R Z5653 u100 100),Z482,Z482⟩,⟨(R u62 Z1510 62),Z7789,(R u62 Z1510 62),(R u62 Z1510 62)⟩,(R (R (R Z2610 u82 82) u98 98) u122 122),Z3841⟩,⟨⟨Z676,(R (R (R Z5788 u60 60) u63 63) u124 124),Z676,Z676⟩,Z1836,(R Z2851 u63 63),(R (R Z4892 u60 60) u124 124)⟩,⟨⟨Z971,(R Z6623 u98 98),Z971,Z971⟩,(R u121 Z2128 121),(R u62 Z3192 62),(R (R (R Z5136 u60 60) u100 100) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5410 u60 60) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u28 Z1291 28),Z7456,(R u28 Z1291 28),(R u28 Z1291 28)⟩,Z2439,Z3713⟩,⟨⟨(R u79 Z525 79),(R Z5682 u100 100),(R u79 Z525 79),(R u79 Z525 79)⟩,⟨(R u32 (R u28 Z1611 28) 32),Z7823,(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,Z2663,Z4067⟩,⟨⟨(R u79 (R u71 Z746 71) 79),(R Z5834 u63 63),(R u79 (R u71 Z746 71) 79),(R u79 (R u71 Z746 71) 79)⟩,(R (R Z1921 u69 69) u103 103),(R Z2902 u64 64),Z4946⟩,⟨⟨Z1032,Z6784,Z1032,Z1032⟩,Z2196,Z3319,(R Z5207 u63 63)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u15 15),(R (R Z5497 u60 60) u124 124),(R (R u7 Z317 7) u15 15),(R (R u7 Z317 7) u15 15)⟩,⟨Z1381,(R Z7548 u82 82),Z1381,Z1381⟩,(R u128 Z2497 128),Z3760⟩,⟨⟨Z574,(R Z5716 u63 63),Z574,Z574⟩,Z1720,(R (R Z2713 u100 100) u124 124),Z4411⟩,⟨⟨Z797,(R (R (R Z5862 u60 60) u63 63) u124 124),Z797,Z797⟩,(R (R (R Z1976 u98 98) u110 110) u118 118),(R u57 Z2945 57),(R Z4999 u100 100)⟩,⟨⟨Z1082,(R Z6858 u98 98),Z1082,Z1082⟩,Z2244,Z3451,(R (R Z5275 u60 60) u124 124)⟩⟩,⟨⟨⟨Z452,(R (R Z5549 u60 60) u124 124),Z452,Z452⟩,⟨Z1450,(R Z7707 u98 98),Z1450,Z1450⟩,(R u121 Z2550 121),Z3805⟩,⟨⟨(R u79 Z629 79),Z5761,(R u79 Z629 79),(R u79 Z629 79)⟩,Z1820,(R (R Z2769 u118 118) u125 125),Z4792⟩,⟨⟨Z881,Z6159,Z881,Z881⟩,(R (R (R Z2079 u72 72) u100 100) u103 103),(R u57 Z3033 57),Z5042⟩,⟨⟨(R u7 Z1141 7),(R Z7068 u82 82),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2293 u100 100) u124 124),Z3533,Z5333⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5339 u63 63),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u32 Z1191 32),Z7078,(R u32 Z1191 32),(R u32 Z1191 32)⟩,Z2318,Z3568⟩,⟨⟨Z467,(R Z5565 u63 63),Z467,Z467⟩,⟨Z1471,Z7717,Z1471,Z1471⟩,Z2570,Z3826⟩,⟨⟨(R u79 Z641 79),(R (R Z5772 u60 60) u124 124),(R u79 Z641 79),(R u79 Z641 79)⟩,Z1825,(R u62 Z2781 62),(R Z4825 u63 63)⟩,⟨⟨Z938,(R Z6395 u82 82),Z938,Z938⟩,(R u57 Z2089 57),(R u121 Z3057 121),(R (R Z5049 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R Z87 u82 82) u98 98),(R Z5381 u63 63),(R (R Z87 u82 82) u98 98),(R (R Z87 u82 82) u98 98)⟩,⟨(R u121 Z1268 121),Z7365,(R u121 Z1268 121),(R u121 Z1268 121)⟩,(R u62 Z2367 62),Z3654⟩,⟨⟨Z487,(R (R (R Z5661 u60 60) u100 100) u124 124),Z487,Z487⟩,⟨(R u62 Z1519 62),Z7796,(R u62 Z1519 62),(R u62 Z1519 62)⟩,Z2634,Z3868⟩,⟨⟨Z689,(R (R Z5809 u60 60) u124 124),Z689,Z689⟩,Z1844,(R (R Z2874 u87 87) u103 103),(R (R (R Z4903 u60 60) u63 63) u124 124)⟩,⟨⟨(R u28 Z990 28),Z6683,(R u28 Z990 28),(R u28 Z990 28)⟩,Z2159,(R u128 Z3245 128),(R (R Z5170 u60 60) u124 124)⟩⟩,⟨⟨⟨Z269,(R Z5416 u63 63),Z269,Z269⟩,⟨(R (R (R Z1337 u92 92) u94 94) u122 122),(R Z7463 u98 98),(R (R (R Z1337 u92 92) u94 94) u122 122),(R (R (R Z1337 u92 92) u94 94) u122 122)⟩,Z2454,Z3722⟩,⟨⟨(R Z543 u67 67),(R Z5695 u100 100),(R Z543 u67 67),(R Z543 u67 67)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z7844,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,Z2669,(R (R Z4183 u60 60) u124 124)⟩,⟨⟨Z758,(R (R Z5845 u60 60) u124 124),Z758,Z758⟩,Z1936,Z2914,(R Z4967 u100 100)⟩,⟨⟨Z1067,(R Z6794 u82 82),Z1067,Z1067⟩,Z2222,Z3357,(R Z5234 u63 63)⟩⟩,⟨⟨⟨(R u1 Z389 1),(R (R (R Z5508 u60 60) u63 63) u124 124),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1391 u92 92),Z7603,(R Z1391 u92 92),(R Z1391 u92 92)⟩,(R u57 Z2509 57),Z3775⟩,⟨⟨Z583,(R (R Z5736 u60 60) u124 124),Z583,Z583⟩,Z1729,Z2735,(R (R Z4685 u60 60) u124 124)⟩,⟨⟨(R u65 Z849 65),(R Z5870 u63 63),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u7 Z1997 7),(R u121 Z2956 121),Z5013⟩,⟨⟨Z1101,Z6867,Z1101,Z1101⟩,Z2253,Z3470,Z5300⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5359 u100 100),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u32 Z1200 32),Z7198,(R u32 Z1200 32),(R u32 Z1200 32)⟩,(R (R Z2344 u110 110) u125 125),Z3591⟩,⟨⟨Z473,Z5573,Z473,Z473⟩,⟨(R (R Z1495 u94 94) u125 125),(R Z7772 u98 98),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,Z2581,Z3830⟩,⟨⟨Z653,(R Z5778 u63 63),Z653,Z653⟩,Z1829,(R u62 Z2789 62),(R (R Z4857 u60 60) u124 124)⟩,⟨⟨Z945,Z6515,Z945,Z945⟩,(R u121 Z2115 121),(R u62 (R u57 Z3129 57) 62),(R (R Z5054 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5399,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u121 Z1276 121),(R Z7375 u98 98),(R u121 Z1276 121),(R u121 Z1276 121)⟩,Z2406,Z3674⟩,⟨⟨Z491,(R Z5667 u100 100),Z491,Z491⟩,⟨(R u32 Z1555 32),(R Z7806 u98 98),(R u32 Z1555 32),(R u32 Z1555 32)⟩,Z2645,Z3876⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R (R (R Z5816 u60 60) u63 63) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,Z1879,Z2878,(R (R Z4935 u60 60) u124 124)⟩,⟨⟨Z1015,(R Z6717 u82 82),Z1015,Z1015⟩,Z2166,Z3255,(R (R Z5188 u60 60) u124 124)⟩⟩,⟨⟨⟨Z292,(R (R (R Z5452 u60 60) u100 100) u124 124),Z292,Z292⟩,⟨(R u28 Z1342 28),Z7482,(R u28 Z1342 28),(R u28 Z1342 28)⟩,Z2472,Z3738⟩,⟨⟨(R u28 Z552 28),(R (R (R Z5703 u60 60) u100 100) u124 124),(R u28 Z552 28),(R u28 Z552 28)⟩,(R u65 Z1700 65),Z2679,Z4303⟩,⟨⟨(R u32 Z774 32),(R (R (R Z5852 u60 60) u63 63) u124 124),(R u32 Z774 32),(R u32 Z774 32)⟩,Z1950,(R u128 Z2924 128),Z4975⟩,⟨⟨(R Z1074 u69 69),Z6832,(R Z1074 u69 69),(R Z1074 u69 69)⟩,Z2237,Z3384,(R Z5253 u100 100)⟩⟩,⟨⟨⟨(R u65 Z421 65),(R (R (R Z5530 u60 60) u100 100) u124 124),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u32 (R u28 Z1399 28) 32),Z7656,(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,(R u121 Z2535 121),Z3782⟩,⟨⟨(R Z593 u92 92),(R (R Z5741 u60 60) u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,Z1788,Z2744,Z4735⟩,⟨⟨(R u65 Z856 65),Z6041,(R u65 Z856 65),(R u65 Z856 65)⟩,Z2042,(R u121 Z2963 121),(R (R Z5019 u60 60) u124 124)⟩,⟨⟨(R (R Z1126 u94 94) u118 118),Z6942,(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,Z2269,Z3500,(R (R Z5308 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5372 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R (R (R Z1232 u72 72) u87 87) u96 96),Z7261,(R (R (R Z1232 u72 72) u87 87) u96 96),(R (R (R Z1232 u72 72) u87 87) u96 96)⟩,(R u62 Z2351 62),Z3613⟩,⟨⟨Z479,(R Z5583 u63 63),Z479,Z479⟩,⟨(R u62 (R u32 Z1504 32) 62),Z7778,(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,Z2586,Z3837⟩,⟨⟨Z663,(R Z5785 u63 63),Z663,Z663⟩,Z1833,Z2826,(R (R Z4881 u60 60) u124 124)⟩,⟨⟨(R (R Z964 u67 67) u87 87),Z6587,(R (R Z964 u67 67) u87 87),(R (R Z964 u67 67) u87 87)⟩,(R u121 Z2123 121),(R u62 Z3182 62),(R (R Z5100 u60 60) u124 124)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u72 72) u100 100),Z5405,(R (R (R Z190 u67 67) u72 72) u100 100),(R (R (R Z190 u67 67) u72 72) u100 100)⟩,⟨Z1282,Z7440,Z1282,Z1282⟩,(R u79 Z2431 79),Z3708⟩,⟨⟨(R Z515 u15 15),(R (R (R Z5678 u60 60) u100 100) u124 124),(R Z515 u15 15),(R Z515 u15 15)⟩,⟨(R u79 Z1598 79),(R Z7813 u98 98),(R u79 Z1598 79),(R u79 Z1598 79)⟩,Z2660,Z3881⟩,⟨⟨(R u79 (R u71 Z740 71) 79),(R (R Z5826 u60 60) u124 124),(R u79 (R u71 Z740 71) 79),(R u79 (R u71 Z740 71) 79)⟩,Z1914,Z2894,Z4942⟩,⟨⟨(R Z1021 u92 92),Z6755,(R Z1021 u92 92),(R Z1021 u92 92)⟩,(R (R (R Z2187 u98 98) u110 110) u122 122),(R u128 (R u126 Z3293 126) 128),(R Z5196 u100 100)⟩⟩,⟨⟨⟨(R (R Z296 u69 69) u72 72),(R (R Z5479 u60 60) u124 124),(R (R Z296 u69 69) u72 72),(R (R Z296 u69 69) u72 72)⟩,⟨(R u28 Z1349 28),(R (R Z7531 u82 82) u98 98),(R u28 Z1349 28),(R u28 Z1349 28)⟩,(R Z2480 u64 64),Z3757⟩,⟨⟨(R u28 Z565 28),Z5710,(R u28 Z565 28),(R u28 Z565 28)⟩,(R Z1706 u98 98),Z2696,(R (R Z4363 u60 60) u124 124)⟩,⟨⟨(R u79 Z785 79),(R Z5859 u63 63),(R u79 Z785 79),(R u79 Z785 79)⟩,(R (R Z1973 u98 98) u118 118),(R u57 Z2938 57),(R Z4995 u100 100)⟩,⟨⟨Z1078,Z6851,Z1078,Z1078⟩,Z2241,Z3427,Z5265⟩⟩,⟨⟨⟨Z436,Z5546,Z436,Z436⟩,⟨(R u32 (R u28 Z1411 28) 32),Z7701,(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,(R u121 Z2544 121),Z3789⟩,⟨⟨Z605,(R (R Z5750 u60 60) u124 124),Z605,Z605⟩,(R (R Z1815 u67 67) u100 100),Z2764,(R (R Z4749 u60 60) u124 124)⟩,⟨⟨Z875,Z6059,Z875,Z875⟩,Z2070,(R u62 (R u57 Z2972 57) 62),Z5036⟩,⟨⟨(R u7 Z1135 7),(R Z7014 u98 98),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2289 u100 100) u124 124),Z3527,(R (R Z5325 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5377,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u57 Z1239 57),(R Z7270 u98 98),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u62 Z2360 62),Z3619⟩,⟨⟨Z483,(R Z5655 u100 100),Z483,Z483⟩,⟨(R u62 (R u32 Z1513 32) 62),Z7791,(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,(R (R (R (R Z2611 u82 82) u98 98) u118 118) u122 122),Z3853⟩,⟨⟨Z677,(R (R Z5794 u60 60) u124 124),Z677,Z677⟩,Z1837,Z2852,(R (R Z4896 u60 60) u124 124)⟩,⟨⟨(R u28 Z978 28),Z6633,(R u28 Z978 28),(R u28 Z978 28)⟩,Z2145,(R u62 Z3193 62),(R (R Z5146 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5412,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u28 Z1299 28),Z7457,(R u28 Z1299 28),(R u28 Z1299 28)⟩,(R u79 Z2440 79),Z3715⟩,⟨⟨(R u79 Z526 79),(R Z5684 u100 100),(R u79 Z526 79),(R u79 Z526 79)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z7825,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,Z2664,Z4083⟩,⟨⟨(R u79 (R u71 Z748 71) 79),(R (R Z5835 u60 60) u124 124),(R u79 (R u71 Z748 71) 79),(R u79 (R u71 Z748 71) 79)⟩,(R (R Z1923 u69 69) u103 103),(R Z2904 u64 64),Z4948⟩,⟨⟨Z1046,(R Z6785 u98 98),Z1046,Z1046⟩,Z2210,Z3335,(R (R Z5220 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u7 Z335 7),(R (R Z5501 u60 60) u124 124),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1387,(R Z7551 u82 82),Z1387,Z1387⟩,(R u128 Z2499 128),Z3761⟩,⟨⟨Z576,(R (R Z5723 u60 60) u124 124),Z576,Z576⟩,Z1723,(R Z2714 u124 124),(R (R Z4415 u60 60) u124 124)⟩,⟨⟨(R (R Z810 u72 72) u96 96),(R (R Z5864 u60 60) u124 124),(R (R Z810 u72 72) u96 96),(R (R Z810 u72 72) u96 96)⟩,(R u7 Z1981 7),(R u57 Z2946 57),(R (R (R Z5000 u60 60) u100 100) u124 124)⟩,⟨⟨Z1087,(R Z6859 u98 98),Z1087,Z1087⟩,Z2246,Z3452,(R (R Z5283 u60 60) u124 124)⟩⟩,⟨⟨⟨Z453,(R Z5550 u63 63),Z453,Z453⟩,⟨Z1458,(R Z7708 u98 98),Z1458,Z1458⟩,(R u121 Z2551 121),Z3806⟩,⟨⟨Z631,Z5764,Z631,Z631⟩,Z1821,(R (R Z2770 u118 118) u125 125),(R (R Z4797 u60 60) u124 124)⟩,⟨⟨Z882,Z6305,Z882,Z882⟩,(R (R Z2080 u72 72) u103 103),(R u57 Z3034 57),Z5043⟩,⟨⟨(R u7 Z1148 7),Z7069,(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R (R Z2294 u100 100) u124 124),Z3534,Z5335⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24438 ok24438)
