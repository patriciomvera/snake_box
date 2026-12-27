import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1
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
private def s27772 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 8855355973274968883224) (lf 155653) (lf 155653)) (node (lf 11476983971) (lf 9372026955618059157562) (lf 11476983971) (lf 11476983971)) (node (lf 129207314768067) (lf 96766418878476) (lf 129207314768067) (lf 129207314768067)) (lf 1007675)) (node (node (lf 6346382602072256233604) (lf 7895981175048344272936) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 90068884532267569981440010) (lf 1035940072535146572) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 12544308436063486509076) (lf 720660608680460314) (lf 12544308436063486509076) (lf 12544308436063486509076)) (lf 3227961)) (node (node (lf 117108525670533) (lf 981879284820557868) (lf 117108525670533) (lf 117108525670533)) (node (lf 1080961229026328720) (lf 9371972933313251541088) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 140202833862875) (lf 891803991590617126) (lf 140202833862875) (lf 140202833862875)) (lf 3457393)) (node (node (lf 1286173) (lf 131953610063926) (lf 1286173) (lf 1286173)) (node (lf 1144019320927797406) (lf 675614716802023432) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 15973834954) (lf 999907975236354118) (lf 15973834954) (lf 15973834954)) (lf 15033524320))) (node (node (node (lf 7158066364012550996100) (lf 8412724187497681911832) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 99517145063557) (lf 14228062292) (lf 99517145063557) (lf 99517145063557)) (node (lf 114912724033677) (lf 7010456383720266088468) (lf 114912724033677) (lf 114912724033677)) (lf 3178761)) (node (node (lf 1433735) (lf 128654135607336) (lf 1433735) (lf 1433735)) (node (lf 26941055131661) (lf 9371927890719907987540) (lf 26941055131661) (lf 26941055131661)) (node (lf 122609976533143) (lf 999883785980543002) (lf 122609976533143) (lf 122609976533143)) (lf 3391821)) (node (node (lf 118207768879251) (lf 837768494790950964) (lf 118207768879251) (lf 118207768879251)) (node (lf 30239992635415) (lf 1080990362460094566) (lf 30239992635415) (lf 30239992635415)) (node (lf 9371954918370892693662) (lf 108863060230186) (lf 9371954918370892693662) (lf 9371954918370892693662)) (lf 3391869)) (node (node (lf 2214846491) (lf 8855464076158700388406) (lf 2214846491) (lf 2214846491)) (node (lf 125908377247941) (lf 7674638242969750470664) (lf 125908377247941) (lf 125908377247941)) (lf 132507192058031) (lf 116557561659476))) (node (node (node (lf 13221666949) (lf 102265050841116) (lf 13221666949) (lf 13221666949)) (node (lf 100617059377319) (lf 128657893703776) (lf 100617059377319) (lf 100617059377319)) (node (lf 14966972615) (lf 9932832788) (lf 14966972615) (lf 14966972615)) (lf 3326231)) (node (node (lf 14026940557) (lf 98967589650476) (lf 14026940557) (lf 14026940557)) (node (lf 1433647) (lf 1080980466855444564) (lf 1433647) (lf 1433647)) (node (lf 8120901717) (lf 7674737335355692335136) (lf 8120901717) (lf 8120901717)) (lf 3391835)) (node (node (lf 1677893641) (lf 918833288083767348) (lf 1677893641) (lf 1677893641)) (node (lf 1531963) (lf 855771897982861344) (lf 1531963) (lf 1531963)) (node (lf 7181492323) (lf 11811881008) (lf 7181492323) (lf 7181492323)) (lf 10201653272)) (node (node (lf 12819095703) (lf 7822338323837052616762) (lf 12819095703) (lf 12819095703)) (node (lf 963883583311200390) (lf 936823495189987336) (lf 963883583311200390) (lf 963883583311200390)) (lf 202317723713616) (lf 7895963151853741735960))) (node (node (node (lf 756688309476966532) (lf 8634040082585348653084) (lf 756688309476966532) (lf 756688309476966532)) (node (lf 3288670217) (lf 8043735291414593568844) (lf 3288670217) (lf 3288670217)) (node (lf 1080987069898670284) (lf 765694405930991638) (lf 1080987069898670284) (lf 1080987069898670284)) (lf 3195179)) (node (node (lf 1220629) (lf 123156845821996) (lf 1220629) (lf 1220629)) (node (lf 16040452263) (lf 9371999949413457674326) (lf 16040452263) (lf 16040452263)) (node (lf 122060489179290) (lf 104464611000356) (lf 122060489179290) (lf 122060489179290)) (lf 3424613)) (node (node (lf 50031738740763) (lf 8634112153373526245428) (lf 50031738740763) (lf 50031738740763)) (node (lf 102266662387868) (lf 114357464399952) (lf 102266662387868) (lf 102266662387868)) (node (lf 1612349146651181094) (lf 8781587032269226901566) (lf 1612349146651181094) (lf 1612349146651181094)) (lf 981883684142137396)) (node (node (lf 88521223381137) (lf 9371909862027747311674) (lf 88521223381137) (lf 88521223381137)) (node (lf 1477229060987322376) (lf 7010456379322219577356) (lf 1477229060987322376) (lf 1477229060987322376)) (lf 13651140117477859147826) (lf 7896044216647034552344)))) (node (node (node (node (lf 1138821) (lf 8486457120597125791768) (lf 1138821) (lf 1138821)) (node (lf 55528357437477) (lf 125358016593996) (lf 55528357437477) (lf 55528357437477)) (node (lf 8634058123378647646346) (lf 104463000387596) (lf 8634058123378647646346) (lf 8634058123378647646346)) (lf 1720444884832075870)) (node (node (lf 7527046286980775231620) (lf 100066832859176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 129205167038635) (lf 1144026463994839116) (lf 129205167038635) (lf 129205167038635)) (node (lf 14295793812) (lf 765696604954247194) (lf 14295793812) (lf 14295793812)) (lf 3440955)) (node (node (lf 7822122132367603810436) (lf 8634103141776224976940) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959857203) (lf 1053965466160939104) (lf 3959857203) (lf 3959857203)) (node (lf 123710025162911) (lf 11140792358) (lf 123710025162911) (lf 123710025162911)) (lf 3473779)) (node (node (lf 18143888187405) (lf 8412634131997808754742) (lf 18143888187405) (lf 18143888187405)) (node (lf 13356277955) (lf 7305631303900850290696) (lf 13356277955) (lf 13356277955)) (node (lf 130857655943338) (lf 999910174259609674) (lf 130857655943338) (lf 130857655943338)) (lf 15436177510))) (node (node (node (lf 2483134469) (lf 1026904285978066968) (lf 2483134469) (lf 2483134469)) (node (lf 125905692565637) (lf 125358687682646) (lf 125905692565637) (lf 125905692565637)) (node (lf 114362968211596) (lf 720657310145576980) (lf 114362968211596) (lf 114362968211596)) (lf 3178765)) (node (node (lf 1695919) (lf 918826691014000680) (lf 1695919) (lf 1695919)) (node (lf 1351104630041640972) (lf 9371954912317672259668) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53332287348821) (lf 738678305724858400) (lf 53332287348821) (lf 53332287348821)) (lf 3375445)) (node (node (lf 100615985488019) (lf 119858847760436) (lf 100615985488019) (lf 100615985488019)) (node (lf 3691421737) (lf 1144042956669255786) (lf 3691421737) (lf 3691421737)) (node (lf 1585320401457315920) (lf 1071950177185234986) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3506557)) (node (node (lf 4228112411) (lf 1080963974181027894) (lf 4228112411) (lf 4228112411)) (node (lf 1026937276964839618) (lf 7305766411889671651336) (lf 1026937276964839618) (lf 1026937276964839618)) (lf 131407411994799) (lf 119856096542810))) (node (node (node (lf 319495) (lf 117658213859356) (lf 319495) (lf 319495)) (node (lf 6715398561535624495238) (lf 128658162139236) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 6510223437) (lf 8191048005539336503318) (lf 6510223437) (lf 6510223437)) (lf 3473693)) (node (node (lf 11879587985) (lf 810742498980167724) (lf 11879587985) (lf 11879587985)) (node (lf 3154468903) (lf 981902374564741206) (lf 3154468903) (lf 3154468903)) (node (lf 6510288921) (lf 999887084515426336) (lf 6510288921) (lf 6510288921)) (lf 3211615)) (node (node (lf 5972893705) (lf 9371900851529957670964) (lf 5972893705) (lf 5972893705)) (node (lf 11585104749883086422042) (lf 11006861348) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 1603345245797105700) (lf 7674728344649111994430) (lf 1603345245797105700) (lf 1603345245797105700)) (lf 85771236081692)) (node (node (lf 1318945) (lf 9371864826031473524794) (lf 1318945) (lf 1318945)) (node (lf 8486466157489704943750) (lf 1071931485487562760) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 16175186128) (lf 94568200896536))) (node (node (node (lf 352267) (lf 8634085118581622439964) (lf 352267) (lf 352267)) (node (lf 97318121808009) (lf 954875279242330188) (lf 97318121808009) (lf 97318121808009)) (node (lf 1080987069898653840) (lf 7453340372176197894166) (lf 1080987069898653840) (lf 1080987069898653840)) (lf 3440941)) (node (node (lf 46732801187861) (lf 11543707692) (lf 46732801187861) (lf 46732801187861)) (node (lf 11215841098488869093392) (lf 1008926171352268890) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 53332690034775) (lf 999889283538681892) (lf 53332690034775) (lf 53332690034775)) (lf 3359079)) (node (node (lf 120407194837147) (lf 1080962874669400116) (lf 120407194837147) (lf 120407194837147)) (node (lf 69823216705591) (lf 5682227753418909384712) (lf 69823216705591) (lf 69823216705591)) (node (lf 16040911047) (lf 130854635290686) (lf 16040911047) (lf 16040911047)) (lf 100064887242806)) (node (node (lf 725166411895472272) (lf 9371927876426256826426) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 58829979623499) (lf 7010483400919983849484) (lf 58829979623499) (lf 58829979623499)) (lf 958517) (lf 116558433779736)))) (node (node (node (node (lf 1335431) (lf 8412679151501408124952) (lf 1335431) (lf 1335431)) (node (lf 95119098552483) (lf 139651667968076) (lf 95119098552483) (lf 95119098552483)) (node (lf 44535388872717) (lf 111060070252556) (lf 44535388872717) (lf 44535388872717)) (lf 17114587327)) (node (node (lf 1187975) (lf 9371783751342576058408) (lf 1187975) (lf 1187975)) (node (lf 129205167022243) (lf 8486466160781729382484) (lf 129205167022243) (lf 129205167022243)) (node (lf 52232775720983) (lf 855768597501820954) (lf 52232775720983) (lf 52232775720983)) (lf 3244351)) (node (node (lf 7822230220957885309060) (lf 1053936878858616876) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3557072917) (lf 1035953266674679908) (lf 3557072917) (lf 3557072917)) (node (lf 140202699612375) (lf 7231979454286396899370) (lf 140202699612375) (lf 140202699612375)) (lf 3408249)) (node (node (lf 88521223397525) (lf 8634031089679745056822) (lf 88521223397525) (lf 88521223397525)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (node (lf 69826572574823) (lf 130855843250256) (lf 69826572574823) (lf 69826572574823)) (lf 983047))) (node (node (node (lf 9463472261) (lf 1143997876692516888) (lf 9463472261) (lf 9463472261)) (node (lf 8412526037914533249156) (lf 14362280022) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 7449731143) (lf 96766955749396) (lf 7449731143) (lf 7449731143)) (lf 3244303)) (node (node (lf 3288473613) (lf 8265105207707556298792) (lf 3288473613) (lf 3288473613)) (node (lf 11611234469) (lf 9371972926716181774420) (lf 11611234469) (lf 11611234469)) (node (lf 6510288983) (lf 96767761055776) (lf 6510288983) (lf 6510288983)) (lf 3490133)) (node (node (lf 7896026205551489900678) (lf 128654940913716) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 8120623145) (lf 738667312957390860) (lf 8120623145) (lf 8120623145)) (node (lf 123710025113761) (lf 7305793455477668479024) (lf 123710025113761) (lf 123710025113761)) (lf 3408255)) (node (node (lf 6375858207) (lf 117660227125306) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 7305793433487435923464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 140203773452463) (lf 128652189565034))) (node (node (node (lf 1368199) (lf 128653330300956) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 15436021862) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 7583965201) (lf 6493992586751244533782) (lf 7583965201) (lf 7583965201)) (lf 3244321)) (node (node (lf 1204243) (lf 8412535047308448284716) (lf 1204243) (lf 1204243)) (node (lf 7449600047) (lf 1008923972329013334) (lf 7449600047) (lf 7449600047)) (node (lf 52232909840411) (lf 91270471270436) (lf 52232909840411) (lf 52232909840411)) (lf 3342687)) (node (node (lf 88520954912905) (lf 8634058110177997701172) (lf 88520954912905) (lf 88520954912905)) (node (lf 105015911211163) (lf 104461457096766) (lf 105015911211163) (lf 105015911211163)) (node (lf 1876132) (lf 7674737351848366751806) (lf 1876132) (lf 1876132)) (lf 11275427880)) (node (node (lf 10625473221738958618640) (lf 8412670162993851039802) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 5973352519) (lf 666609716570521612) (lf 5973352519) (lf 5973352519)) (lf 16174940336) (lf 774702706844860440))) (node (node (node (lf 1400971) (lf 1035913684256079900) (lf 1400971) (lf 1400971)) (node (lf 92919873962120) (lf 8634085144969901506636) (lf 92919873962120) (lf 92919873962120)) (node (lf 5839151123) (lf 108861718052886) (lf 5839151123) (lf 5839151123)) (lf 3211569)) (node (node (lf 117108257235091) (lf 918828890037256236) (lf 117108257235091) (lf 117108257235091)) (node (lf 132503030849705) (lf 8855491117547673960538) (lf 132503030849705) (lf 132503030849705)) (node (lf 53332690001951) (lf 792724799788285990) (lf 53332690001951) (lf 53332690001951)) (lf 3359083)) (node (node (lf 120407194820755) (lf 112162400469046) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911309471) (lf 6493884492663606050824) (lf 105015911309471) (lf 105015911309471)) (node (lf 130857387475110) (lf 936856480538820676) (lf 130857387475110) (lf 130857387475110)) (lf 1144016569262653498)) (node (node (lf 1008894837821472912) (lf 8855464078357723643962) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 120410416455883) (lf 90169349013516) (lf 120410416455883) (lf 120410416455883)) (lf 1892567) (lf 125354526933016)))) (node (node (node (node (lf 1597579) (lf 9371909843336049639448) (lf 1597579) (lf 1597579)) (node (lf 125906229436579) (lf 125358553464916) (lf 125906229436579) (lf 125906229436579)) (node (lf 1495239061920055308) (lf 1071933684510818316) (lf 1495239061920055308) (lf 1495239061920055308)) (lf 3260675)) (node (node (lf 1302667) (lf 119858042454056) (lf 1302667) (lf 1302667)) (node (lf 8633913990596238000266) (lf 9371909876321398472788) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12617996333166656897046) (lf 891797394520850458) (lf 12617996333166656897046) (lf 12617996333166656897046)) (lf 3408201)) (node (node (lf 84023517438318590189256710) (lf 100067638165556) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1499191) (lf 1080989262948466788) (lf 1499191) (lf 1499191)) (node (lf 9371954918371161194702) (lf 8781505956480817807402) (lf 9371954918371161194702) (lf 9371954918371161194702)) (lf 3506553)) (node (node (lf 88521223348365) (lf 963870383869182006) (lf 88521223348365) (lf 88521223348365)) (node (lf 55531042086981) (lf 6494019600652427411464) (lf 55531042086981) (lf 55531042086981)) (node (lf 140203907735787) (lf 130856782774366) (lf 140203907735787) (lf 140203907735787)) (lf 17046757502))) (node (node (node (lf 10000375941) (lf 98966515908636) (lf 10000375941) (lf 10000375941)) (node (lf 88858040197222780681601030) (lf 14630715482) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 16040730831) (lf 104463537258516) (lf 16040730831) (lf 16040730831)) (lf 3211543)) (node (node (lf 5436219409) (lf 1026913082071089192) (lf 5436219409) (lf 5436219409)) (node (lf 97318390243469) (lf 9371981933915436531796) (lf 97318390243469) (lf 97318390243469)) (node (lf 5973401625) (lf 7305793446681575456800) (lf 5973401625) (lf 5973401625)) (lf 3424599)) (node (node (lf 2214797335) (lf 7822338320538517733428) (lf 2214797335) (lf 2214797335)) (node (lf 8120606745) (lf 81372115566612) (lf 8120606745) (lf 8120606745)) (node (lf 123709957996704) (lf 7674737344151785357360) (lf 123709957996704) (lf 123709957996704)) (lf 702645114081869848)) (node (node (lf 14966595743) (lf 126456320278586) (lf 14966595743) (lf 14966595743)) (node (lf 98531217821735768159698950) (lf 7674737322161552801800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 9372026984762365821102) (lf 7822122132363240767512))) (node (node (node (lf 92919001391241) (lf 918820093944234012) (lf 92919001391241) (lf 92919001391241)) (node (lf 2751782921) (lf 139653681234026) (lf 2751782921) (lf 2751782921)) (node (lf 132506252353741) (lf 7453232285785140805654) (lf 132506252353741) (lf 132506252353741)) (lf 3195173)) (node (node (lf 10134659219) (lf 9371783753541599313964) (lf 10134659219) (lf 10134659219)) (node (lf 16040468655) (lf 1035945570093285462) (lf 16040468655) (lf 16040468655)) (node (lf 12765696388194831515674) (lf 7010555471708161441828) (lf 12765696388194831515674) (lf 12765696388194831515674)) (lf 3490145)) (node (node (lf 87971199107208) (lf 1008905280631341108) (lf 87971199107208) (lf 87971199107208)) (node (lf 1532061) (lf 13154345028) (lf 1532061) (lf 1532061)) (node (lf 61029808365607) (lf 909831584239665214) (lf 61029808365607) (lf 61029808365607)) (lf 12080701492)) (node (node (lf 10625756950164750401552) (lf 954865383637680186) (lf 10625756950164750401552) (lf 10625756950164750401552)) (node (lf 5436383241) (lf 6493929530858903093260) (lf 5436383241) (lf 5436383241)) (lf 1007667) (lf 100065759117336))) (node (node (node (lf 80999653353768227677749252) (lf 9372026939125384740892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 58827831877675) (lf 1026932873280389196) (lf 58827831877675) (lf 58827831877675)) (node (lf 12544308436063486623812) (lf 1071939182068957206) (lf 12544308436063486623812) (lf 12544308436063486623812)) (lf 3391797)) (node (node (lf 117108525703317) (lf 954857687056285740) (lf 117108525703317) (lf 117108525703317)) (node (lf 132503030800529) (lf 9372026973210245202010) (lf 132503030800529) (lf 132503030800529)) (node (lf 105784551419033653416149022) (lf 7453340380972290916390) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3285391)) (node (node (lf 8043492070650799079562) (lf 123157516910646) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 860289795624386718) (lf 5903624711100845686792) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 13355992209000575549482) (lf 130855037943876) (lf 13355992209000575549482) (lf 13355992209000575549482)) (lf 14362402902)) (node (node (lf 2885984291) (lf 8855491099955487916090) (lf 2885984291) (lf 2885984291)) (node (lf 129207314784459) (lf 765688908372852748) (lf 129207314784459) (lf 129207314784459)) (lf 206716307144792) (lf 10201530392))))) (node (node (node (node (node (lf 286725) (lf 918817894920978456) (lf 286725) (lf 286725)) (node (lf 93469629776035) (lf 1144016568390189114) (lf 93469629776035) (lf 93469629776035)) (node (lf 8043708269824413548682) (lf 7231979437793722482700) (lf 8043708269824413548682) (lf 8043708269824413548682)) (lf 25502367860)) (node (node (lf 7526974222789667537028) (lf 774711502937882664) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 96218878664867) (lf 1053954471044661324) (lf 96218878664867) (lf 96218878664867)) (node (lf 1745092) (lf 738675007189975066) (lf 1745092) (lf 1745092)) (lf 3277113)) (node (node (lf 117110136348821) (lf 8412724198492798189612) (lf 117110136348821) (lf 117110136348821)) (node (lf 1080961229026295952) (lf 8634112177562782056544) (lf 1080961229026295952) (lf 1080961229026295952)) (node (lf 123710025195679) (lf 108862791794726) (lf 123710025195679) (lf 123710025195679)) (lf 3482023)) (node (node (lf 18143888236565) (lf 12214796342) (lf 18143888236565) (lf 18143888236565)) (node (lf 4765294659) (lf 5903651732698609958920) (lf 4765294659) (lf 4765294659)) (node (lf 15973834922) (lf 13288276038) (lf 15973834922) (lf 15973834922)) (lf 15301927012))) (node (node (node (lf 872488965) (lf 8855446045267516456984) (lf 872488965) (lf 872488965)) (node (lf 125906229469349) (lf 139652204838996) (lf 125906229469349) (lf 125906229469349)) (node (lf 114362968260804) (lf 693635712381304852) (lf 114362968260804) (lf 114362968260804)) (lf 3227913)) (node (node (lf 1695879) (lf 131952670539816) (lf 1695879) (lf 1695879)) (node (lf 24741897609229) (lf 8412724220483030745172) (lf 24741897609229) (lf 24741897609229)) (node (lf 14967038103) (lf 10335485978) (lf 14967038103) (lf 14967038103)) (lf 3440973)) (node (node (lf 100615985504407) (lf 112162266251316) (lf 100615985504407) (lf 100615985504407)) (node (lf 12819292327) (lf 1144040757646000230) (lf 12819292327) (lf 12819292327)) (node (lf 9371950412022486253726) (lf 909820589123387434) (lf 9371950412022486253726) (lf 9371950412022486253726)) (lf 3416479)) (node (node (lf 2214846487) (lf 1026920778652483638) (lf 2214846487) (lf 2214846487)) (node (lf 117111747289221) (lf 792708307113869320) (lf 117111747289221) (lf 117111747289221)) (lf 140203907735759) (lf 117657073287254))) (node (node (node (lf 13221798021) (lf 9371783744745506291740) (lf 13221798021) (lf 13221798021)) (node (lf 127005338443943) (lf 15033368672) (lf 127005338443943) (lf 127005338443943)) (node (lf 16040714439) (lf 122055723565076) (lf 16040714439) (lf 16040714439)) (lf 3195163)) (node (node (lf 10805715081) (lf 7822230229749414133804) (lf 10805715081) (lf 10805715081)) (node (lf 3288719403) (lf 9372026969911710318676) (lf 3288719403) (lf 3288719403)) (node (lf 5973385241) (lf 891800693055733792) (lf 5973385241) (lf 5973385241)) (lf 3440987)) (node (node (lf 5972893717) (lf 9371864822732938641460) (lf 5972893717) (lf 5972893717)) (node (lf 34638576050203) (lf 87968782680096) (lf 34638576050203) (lf 34638576050203)) (node (lf 1876069) (lf 130853695766576) (lf 1876069) (lf 1876069)) (lf 10201686040)) (node (node (lf 14966579351) (lf 8043699252721969889338) (lf 14966579351) (lf 14966579351)) (node (lf 1035941177349128326) (lf 114358336749576) (lf 1035941177349128326) (lf 1035941177349128326)) (lf 202317723713584) (lf 8264898033328603856920))) (node (node (node (lf 1138699) (lf 963856090218020892) (lf 1138699) (lf 1138699)) (node (lf 97318121824421) (lf 8486457149184428113996) (lf 97318121824421) (lf 97318121824421)) (node (lf 1008921229322190992) (lf 792716003695263766) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 3244331)) (node (node (lf 29139004497941) (lf 125355869110316) (lf 29139004497941) (lf 29139004497941)) (node (lf 16040583343) (lf 1080981566367072342) (lf 16040583343) (lf 16040583343)) (node (lf 14698496154) (lf 107763145932836) (lf 14698496154) (lf 14698496154)) (lf 3457381)) (node (node (lf 85231410240267290920763402) (lf 1035926878395613236) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1564735) (lf 1007704) (lf 1564735) (lf 1564735)) (node (lf 1612345298024710182) (lf 999903577189843006) (lf 1612345298024710182) (lf 1612345298024710182)) (lf 12214919222)) (node (node (lf 123705863938201) (lf 8412697184591615311930) (lf 123705863938201) (lf 123705863938201)) (node (lf 1477229061658411016) (lf 693631314334793740) (lf 1477229061658411016) (lf 1477229061658411016)) (lf 991349) (lf 8043618169236979400728)))) (node (node (node (node (lf 1204357) (lf 954846691940007960) (lf 1204357) (lf 1204357)) (node (lf 55528894308389) (lf 126457528238156) (lf 55528894308389) (lf 55528894308389)) (node (lf 8634058124478159274122) (lf 107761535320076) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 1720444884832075838)) (node (node (lf 253969) (lf 819747499211669544) (lf 253969) (lf 253969)) (node (lf 102816082649251) (lf 8043744303011894837332) (lf 102816082649251) (lf 102816082649251)) (node (lf 14295793812) (lf 792718202718519322) (lf 14295793812) (lf 14295793812)) (lf 3473723)) (node (node (lf 7822230220957885309074) (lf 8855464070661142249516) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3959873587) (lf 9371999954911015813216) (lf 3959873587) (lf 3959873587)) (node (lf 140202833862863) (lf 7010555475006696325162) (lf 140202833862863) (lf 140202833862863)) (lf 3506547)) (node (node (lf 1279039888305635348) (lf 918834387595395126) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 13624713411) (lf 7674566185375712411656) (lf 13624713411) (lf 13624713411)) (node (lf 1957999) (lf 13556711498) (lf 1957999) (lf 1957999)) (lf 15704580202))) (node (node (node (lf 4630618117) (lf 1035911485232824344) (lf 4630618117) (lf 4630618117)) (node (lf 125906229436549) (lf 126458199326806) (lf 125906229436549) (lf 125906229436549)) (node (lf 5302214727) (lf 7231862348601457147924) (lf 5302214727) (lf 5302214727)) (lf 3195149)) (node (node (lf 7600842271574581133446) (lf 7896161319033439420456) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1351106279510409228) (lf 8634103163766457532500) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 5973401685) (lf 90170691190816) (lf 5973401685) (lf 5973401685)) (lf 3391829)) (node (node (lf 6715326495144419672198) (lf 123157382692916) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 3691421721) (lf 1144046255204139120) (lf 3691421721) (lf 3691421721)) (node (lf 1585320401457315872) (lf 130853293113386) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3539325)) (node (node (lf 6375596059) (lf 1144014369366933558) (lf 6375596059) (lf 6375596059)) (node (lf 954875284410613892) (lf 7674701293364533772296) (lf 954875284410613892) (lf 954875284410613892)) (lf 140203773485263) (lf 1144034161448697946))) (node (node (node (lf 581639) (lf 123155772080156) (lf 581639) (lf 581639)) (node (lf 8486285992611741450374) (lf 15301804132) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 7583965261) (lf 720658409657204758) (lf 7583965261) (lf 7583965261)) (lf 3490077)) (node (node (lf 14027071633) (lf 100067101294636) (lf 14027071633) (lf 14027071633)) (node (lf 4228243499) (lf 9371927891819419615318) (lf 4228243499) (lf 4228243499)) (node (lf 66526963769369) (lf 10738139168) (lf 66526963769369) (lf 66526963769369)) (lf 3244383)) (node (node (lf 88520954929301) (lf 963869284357554228) (lf 88520954929301) (lf 88520954929301)) (node (lf 12819325099) (lf 855777395541000234) (lf 12819325099) (lf 12819325099)) (node (lf 13134604253569890156580) (lf 882809986475393086) (lf 13134604253569890156580) (lf 13134604253569890156580)) (lf 774711504212951080)) (node (node (lf 53328528793629) (lf 7896161328929044070458) (lf 53328528793629) (lf 53328528793629)) (node (lf 5436399685) (lf 130851011411976) (lf 5436399685) (lf 5436399685)) (lf 16175186096) (lf 7822194189957278826520))) (node (node (node (lf 614411) (lf 1008892086491807772) (lf 614411) (lf 614411)) (node (lf 792726454291169416) (lf 9371900864724097204300) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 5839167571) (lf 855766398478565398) (lf 5839167571) (lf 5839167571)) (lf 3457325)) (node (node (lf 46732801122309) (lf 139649520484396) (lf 46732801122309) (lf 46732801122309)) (node (lf 11216124826914795094032) (lf 1026940569861783642) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 69825498701915) (lf 11006574628) (lf 69825498701915) (lf 69825498701915)) (lf 3408231)) (node (node (lf 120407060603027) (lf 1144013269855305780) (lf 120407060603027) (lf 120407060603027)) (node (lf 69823216705583) (lf 5903588682303826657288) (lf 69823216705583) (lf 69823216705583)) (node (lf 16040911015) (lf 7674737355146901635140) (lf 16040911015) (lf 16040911015)) (lf 12483387450)) (node (node (lf 8264866511433774596240) (lf 8412724206189379584058) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 58829979639883) (lf 720652912099065868) (lf 58829979639883) (lf 58829979639883)) (lf 2089191) (lf 117657945423896)))) (node (node (node (node (lf 1597575) (lf 8486466127796380549144) (lf 1597575) (lf 1597575)) (node (lf 99517145063587) (lf 117661971955796) (lf 99517145063587) (lf 99517145063587)) (node (lf 1495239061920104516) (lf 936825694213242892) (lf 1495239061920104516) (lf 1495239061920104516)) (lf 140203773386943)) (node (node (lf 1302673) (lf 112161460944936) (lf 1302673) (lf 1302673)) (node (lf 6862972516324592599178) (lf 8634040113371674230868) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48934106488855) (lf 8191210137324945391642) (lf 48934106488855) (lf 48934106488855)) (lf 3350935)) (node (node (lf 1237015) (lf 9371999926323713490988) (lf 1237015) (lf 1237015)) (node (lf 11363716796102272647188) (lf 8855491123045232099428) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245099679) (lf 7674701312056231444522) (lf 122610245099679) (lf 122610245099679)) (lf 3424633)) (node (node (lf 10805813403) (lf 8855392018564662329398) (lf 10805813403) (lf 10805813403)) (node (lf 5704884293) (lf 90169080578056) (lf 5704884293) (lf 5704884293)) (node (lf 69826438324327) (lf 14898937944) (lf 69826438324327) (lf 69826438324327)) (lf 1106040))) (node (node (node (lf 10000343173) (lf 92369446043676) (lf 10000343173) (lf 10000343173)) (node (lf 8412526040113556504708) (lf 139652339056726) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14027448523) (lf 7231979442191768993812) (lf 14027448523) (lf 14027448523)) (lf 3260687)) (node (node (lf 5435957261) (lf 963862687287787560) (lf 5435957261) (lf 5435957261)) (node (lf 95119232770189) (lf 8634112170965712289876) (lf 95119232770189) (lf 95119232770189)) (node (lf 66526963769431) (lf 7231979448788838760480) (lf 66526963769431) (lf 66526963769431)) (lf 3539285)) (node (node (lf 7896026205551422750854) (lf 131953475846196) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120623129) (lf 855760903269236748) (lf 8120623129) (lf 8120623129)) (node (lf 15101313232) (lf 7674728336952530599984) (lf 15101313232) (lf 15101313232)) (lf 3441023)) (node (node (lf 10805829787) (lf 119859250413626) (lf 10805829787) (lf 10805829787)) (node (lf 1026937276964839556) (lf 7674728314962298044424) (lf 1026937276964839556) (lf 1026937276964839556)) (lf 9372026984762366017742) (lf 131950724448368))) (node (node (node (lf 1630343) (lf 10469965852) (lf 1630343) (lf 1630343)) (node (lf 1384489) (lf 139653412798566) (lf 1384489) (lf 1384489)) (node (lf 123709085573325) (lf 7010501420816051503126) (lf 123709085573325) (lf 123709085573325)) (lf 3277089)) (node (node (lf 1543675923) (lf 8633895976193365557292) (lf 1543675923) (lf 1543675923)) (node (lf 11879702699) (lf 9371954913417183887446) (lf 11879702699) (lf 11879702699)) (node (lf 12765696389844703002698) (lf 7010528450110397169700) (lf 12765696389844703002698) (lf 12765696389844703002698)) (lf 3375457)) (node (node (lf 720660063086346376) (lf 981883682867068980) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 104466155389082) (lf 104461859749950) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369535652) (lf 891817185730150462) (lf 15369535652) (lf 15369535652)) (lf 819749699509993516)) (node (node (lf 87046200935750735069642768) (lf 8486457139288823463994) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 5436399625) (lf 81373255860236) (lf 5436399625) (lf 5436399625)) (lf 958563) (lf 9371720692151699734552))) (node (node (node (lf 1663115) (lf 1053928082765594652) (lf 1663115) (lf 1663115)) (node (lf 96768366002312) (lf 1008918474770874444) (lf 96768366002312) (lf 96768366002312)) (node (lf 1744981) (lf 909809594007109654) (lf 1744981) (lf 1744981)) (lf 3244337)) (node (node (lf 117108525670547) (lf 7896161321232462676012) (lf 117108525670547) (lf 117108525670547)) (node (lf 97318390276241) (lf 1053962167626055770) (lf 97318390276241) (lf 97318390276241)) (node (lf 69825364451415) (lf 96768163708966) (lf 69825364451415) (lf 69825364451415)) (lf 3391851)) (node (node (lf 120409073901723) (lf 116560447045686) (lf 120409073901723) (lf 120409073901723)) (node (lf 140200551866551) (lf 630578720528236552) (lf 140200551866551) (lf 140200551866551)) (node (lf 1925227) (lf 114362363281476) (lf 1925227) (lf 1925227)) (lf 13691347020)) (node (node (lf 1008894837687255184) (lf 1026922977675739194) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 129206509478091) (lf 747674509863337996) (lf 129206509478091) (lf 129206509478091)) (lf 1892535) (lf 126454038577176)))) (node (node (node (node (lf 1335443) (lf 8265123213309972791320) (lf 1335443) (lf 1335443)) (node (lf 99517413531813) (lf 126458065109076) (lf 99517413531813) (lf 99517413531813)) (node (lf 114912724082885) (lf 5903633724897170210836) (lf 114912724082885) (lf 114912724082885)) (lf 3318163)) (node (node (lf 1433739) (lf 123156577386536) (lf 1433739) (lf 1433739)) (node (lf 8633913991695749628042) (lf 8265123246295321624660) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 12617969311018801217558) (lf 108861986488346) (lf 12617969311018801217558) (lf 12617969311018801217558)) (lf 3457353)) (node (node (lf 84023517546408279848181766) (lf 819754096281436212) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 4228309031) (lf 9372026978707803340900) (lf 4228309031) (lf 4228309031)) (node (lf 8265145767599913156766) (lf 7305793452179133595690) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3187075)) (node (node (lf 10805813389) (lf 981884782378696758) (lf 10805813389) (lf 10805813389)) (node (lf 117111747289283) (lf 7010555456314998652936) (lf 117111747289283) (lf 117111747289283)) (lf 132507192090831) (lf 17046790270))) (node (node (node (lf 11074117765) (lf 810733702887145500) (lf 11074117765) (lf 11074117765)) (node (lf 88859811084653856798556166) (lf 139652607492186) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 13893198023) (lf 107762072190996) (lf 13893198023) (lf 13893198023)) (lf 3227927)) (node (node (lf 9731940489) (lf 1035920281325846568) (lf 9731940489) (lf 9731940489)) (node (lf 11879686285) (lf 8855491114249139077204) (lf 11879686285) (lf 11879686285)) (node (lf 66526426882073) (lf 7674728328156437577760) (lf 66526426882073) (lf 66526426882073)) (lf 3473751)) (node (node (lf 1677910025) (lf 8412634130898297126964) (lf 1677910025) (lf 1677910025)) (node (lf 8120508441) (lf 720658412006014998) (lf 8120508441) (lf 8120508441)) (node (lf 15101198496) (lf 891809489148756016) (lf 15101198496) (lf 15101198496)) (lf 756688309610414104)) (node (node (lf 10671579287) (lf 128655343566906) (lf 10671579287) (lf 10671579287)) (node (lf 118211393151171) (lf 891787498916200456) (lf 118211393151171) (lf 118211393151171)) (lf 9372026984762097385646) (lf 702645112806801432))) (node (node (node (lf 6198790635083801870468) (lf 8412670146501176623132) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 3288670245) (lf 16107110512) (lf 3288670245) (lf 3288670245)) (node (lf 123709085556881) (lf 747680007421476886) (lf 123709085556881) (lf 123709085556881)) (lf 3211559)) (node (node (lf 10403094675) (lf 112161729380396) (lf 10403094675) (lf 10403094675)) (node (lf 11745452199) (lf 9371981935014948159574) (lf 11745452199) (lf 11745452199)) (node (lf 122610245001371) (lf 792723700276658212) (lf 122610245001371) (lf 122610245001371)) (lf 3514795)) (node (node (lf 87971199090824) (lf 8634103146174271488052) (lf 87971199090824) (lf 87971199090824)) (node (lf 1482925) (lf 936857582399258694) (lf 1482925) (lf 1482925)) (node (lf 56631493189671) (lf 111063425695806) (lf 56631493189671) (lf 56631493189671)) (lf 12080021515)) (node (node (lf 88521357631641) (lf 9371900854828492554298) (lf 88521357631641) (lf 88521357631641)) (node (lf 5973254153) (lf 675616915825278988) (lf 5973254153) (lf 5973254153)) (lf 811091) (lf 7896026202248525037592))) (node (node (node (lf 81000833945388945089052676) (lf 1144000075715772444) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 90067113590792198824411146) (lf 9371972922318135263308) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12544308436063486623764) (lf 130851950936086) (lf 12544308436063486623764) (lf 12544308436063486623764)) (lf 3424565)) (node (node (lf 99516071190661) (lf 8634040091381441675308) (lf 99516071190661) (lf 99516071190661)) (node (lf 797232803100295312) (lf 1144034160576233562) (lf 797232803100295312) (lf 797232803100295312)) (node (lf 105785658223678075989245982) (lf 855775194571587622) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3375473)) (node (node (lf 8043618172539944263818) (lf 125356540198966) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 1144019321196298414) (lf 666607517547266056) (lf 1144019321196298414) (lf 1144019321196298414)) (node (lf 13355992209000575352874) (lf 111063962566726) (lf 13355992209000575352874) (lf 13355992209000575352874)) (lf 14362435670)) (node (node (lf 2886000675) (lf 1053944575440011322) (lf 2886000675) (lf 2886000675)) (node (lf 120410416439491) (lf 93467883945996) (lf 120410416439491) (lf 120410416439491)) (lf 1040507) (lf 139648178307096))))) (node (node (node (node (node (lf 286739) (lf 8265096191712208519192) (lf 286739) (lf 286739)) (node (lf 1351717) (lf 116561923440716) (lf 1351717) (lf 1351717)) (node (lf 8634004080183119200394) (lf 855760900920426508) (lf 8634004080183119200394) (lf 8634004080183119200394)) (lf 2089087)) (node (node (lf 7527046280383705464964) (lf 98967321215016) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 129204361732267) (lf 1080976068808933452) (lf 129204361732267) (lf 129204361732267)) (node (lf 1745044) (lf 90170288537626) (lf 1745044) (lf 1745044)) (lf 3359035)) (node (node (lf 117110136283269) (lf 8634085127377715462188) (lf 117110136283269) (lf 117110136283269)) (node (lf 1080961228892078224) (lf 1035951067651424352) (lf 1080961228892078224) (lf 1080961228892078224)) (node (lf 123710025162959) (lf 111061815083046) (lf 123710025162959) (lf 123710025162959)) (lf 3359091)) (node (node (lf 18143888236557) (lf 139650191573046) (lf 18143888236557) (lf 18143888236557)) (node (lf 5033730115) (lf 693629115311538184) (lf 5033730115) (lf 5033730115)) (node (lf 130857655943338) (lf 1071965570348023878) (lf 130857655943338) (lf 130857655943338)) (lf 15301959780))) (node (node (node (lf 2483101701) (lf 1008889887468552216) (lf 2483101701) (lf 2483101701)) (node (lf 125905424130181) (lf 119861129461846) (lf 125905424130181) (lf 125905424130181)) (node (lf 114362968260748) (lf 6125039689778361270292) (lf 114362968260748) (lf 114362968260748)) (lf 3260681)) (node (node (lf 1433759) (lf 11275272232) (lf 1433759) (lf 1433759)) (node (lf 26941055082509) (lf 8634085149367948017748) (lf 26941055082509) (lf 26941055082509)) (node (lf 14430036119) (lf 1071941381092212762) (lf 14430036119) (lf 14430036119)) (lf 3457357)) (node (node (lf 118208171548823) (lf 116560312827956) (lf 118208171548823) (lf 118208171548823)) (node (lf 12282290327) (lf 1080992561483350122) (lf 12282290327) (lf 12282290327)) (node (lf 1843297) (lf 999892582073565226) (lf 1843297) (lf 1843297)) (lf 3441021)) (node (node (lf 6375612447) (lf 1035927977907241014) (lf 6375612447) (lf 6375612447)) (node (lf 125907840311429) (lf 96766150443016) (lf 125907840311429) (lf 125907840311429)) (lf 140203907735727) (lf 1144031962425442390))) (node (node (node (lf 73735) (lf 112160655638556) (lf 73735) (lf 73735)) (node (lf 127005875314855) (lf 139653010145376) (lf 127005875314855) (lf 127005875314855)) (node (lf 16040845519) (lf 7010456384819777716246) (lf 16040845519) (lf 16040845519)) (lf 3277083)) (node (node (lf 11879456905) (lf 8412526040109193527340) (lf 11879456905) (lf 11879456905)) (node (lf 4228259887) (lf 1144030862041350228) (lf 4228259887) (lf 4228259887)) (node (lf 66526426865689) (lf 8781541979780278698016) (lf 66526426865689) (lf 66526426865689)) (lf 3473755)) (node (node (lf 2214797321) (lf 8412670159695316156468) (lf 2214797321) (lf 2214797321)) (node (lf 11585104751532957909034) (lf 10738376736) (lf 11585104751532957909034) (lf 11585104751532957909034)) (node (lf 55531981545509) (lf 7305793463174249873470) (lf 55531981545509) (lf 55531981545509)) (lf 10470121500)) (node (node (lf 14966841503) (lf 8412634134196832010298) (lf 14966841503) (lf 14966841503)) (node (lf 1035945575395639430) (lf 999873890375893000) (lf 1035945575395639430) (lf 1035945575395639430)) (lf 202317723467824) (lf 756688308335345688))) (node (node (node (lf 106507) (lf 8634058096983858167836) (lf 106507) (lf 106507)) (node (lf 92919941079177) (lf 8634031101774372962380) (lf 92919941079177) (lf 92919941079177)) (node (lf 1080978823360118928) (lf 96767089967126) (lf 1080978823360118928) (lf 1080978823360118928)) (lf 3260715)) (node (node (lf 46731190542357) (lf 126455380754476) (lf 46731190542357) (lf 46731190542357)) (node (lf 1450033) (lf 1144031961552978006) (lf 1450033) (lf 1450033)) (node (lf 122060489179290) (lf 108862657576996) (lf 122060489179290) (lf 122060489179290)) (lf 3506533)) (node (node (lf 85232590831888008332066826) (lf 1053941276905127988) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 34638576148527) (lf 130849736343640) (lf 34638576148527) (lf 34638576148527)) (node (lf 1612349146650951718) (lf 12751405118) (lf 1612349146650951718) (lf 1612349146650951718)) (lf 12214255627)) (node (node (lf 123705863938193) (lf 8634058113476532584506) (lf 123705863938193) (lf 123705863938193)) (node (lf 1663051) (lf 84671790792716) (lf 1663051) (lf 1663051)) (lf 958565) (lf 837753101628162072)))) (node (node (node (node (lf 1335429) (lf 8043744270026546003992) (lf 1335429) (lf 1335429)) (node (lf 55528894341157) (lf 128656551526476) (lf 55528894341157) (lf 55528894341157)) (node (lf 1679437) (lf 891789697939456012) (lf 1679437) (lf 1679437)) (lf 1720444884831944766)) (node (node (lf 81605370723245044590002182) (lf 102265856147496) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 129204361715875) (lf 8265105231896812109908) (lf 129204361715875) (lf 129204361715875)) (node (lf 1761367) (lf 96767358402586) (lf 1761367) (lf 1761367)) (lf 3506491)) (node (node (lf 7822230218758660702340) (lf 1026915281094344748) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 1482805) (lf 1080987063925211232) (lf 1482805) (lf 1482805)) (node (lf 140202833862815) (lf 792726998811541546) (lf 140202833862815) (lf 140202833862815)) (lf 3252619)) (node (node (lf 1279038238836817932) (lf 8265096208204882935862) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 13624729795) (lf 720650713075810312) (lf 13624729795) (lf 13624729795)) (node (lf 62129856929895) (lf 130855440597066) (lf 62129856929895) (lf 62129856929895)) (lf 15704612970))) (node (node (node (lf 2483200005) (lf 1053925883742339096) (lf 2483200005) (lf 2483200005)) (node (lf 6641602578041397330052) (lf 128657222615126) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 6375989323) (lf 7305649324896429572116) (lf 6375989323) (lf 6375989323)) (lf 3244301)) (node (node (lf 1140957193) (lf 8265096200508301541416) (lf 1140957193) (lf 1140957193)) (node (lf 97318390292645) (lf 8855464092651374805076) (lf 97318390292645) (lf 97318390292645)) (node (lf 66526426882133) (lf 765699903489130528) (lf 66526426882133) (lf 66526426882133)) (lf 3424597)) (node (node (lf 7895918115861830975622) (lf 125356405981236) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8120623157) (lf 720652914045222924) (lf 8120623157) (lf 8120623157)) (node (lf 1585320401457250336) (lf 855780692129726512) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3359103)) (node (node (lf 4228112407) (lf 112162668904506) (lf 4228112407) (lf 4228112407)) (node (lf 1026932878448541828) (lf 855758701897170952) (lf 1026932878448541828) (lf 1026932878448541828)) (lf 140203773485231) (lf 1144037459983581280))) (node (node (node (lf 1122439) (lf 125354795368476) (lf 1122439) (lf 1122439)) (node (lf 8486322021408760414342) (lf 139653278580836) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 62128917192781) (lf 6125057705276382412822) (lf 62128917192781) (lf 62128917192781)) (lf 3522845)) (node (node (lf 14027202705) (lf 7527091331768779194412) (lf 14027202705) (lf 14027202705)) (node (lf 4228243495) (lf 8412724221582542372950) (lf 4228243495) (lf 4228243495)) (node (lf 8120901657) (lf 1071944679627096096) (lf 8120901657) (lf 8120901657)) (lf 3277151)) (node (node (lf 84122774184073) (lf 9371909858729212428340) (lf 84122774184073) (lf 84122774184073)) (node (lf 12819325083) (lf 11812118576) (lf 12819325083) (lf 12819325083)) (node (lf 1603345245796859940) (lf 107764890763326) (lf 1603345245796859940) (lf 1603345245796859940)) (lf 11275395112)) (node (node (lf 53328528777241) (lf 8043735281518988918842) (lf 53328528777241) (lf 53328528777241)) (node (lf 5973270597) (lf 6124985642184786214924) (lf 5973270597) (lf 5973270597)) (lf 132507124760752) (lf 7895981166252251250712))) (node (node (node (lf 1155211) (lf 1026906485001322524) (lf 1155211) (lf 1155211)) (node (lf 96768366002340) (lf 963882478497087564) (lf 96768366002340) (lf 96768366002340)) (node (lf 6107603027) (lf 8191210135125922136086) (lf 6107603027) (lf 6107603027)) (lf 3522861)) (node (node (lf 86321931657363) (lf 8412634126500250615852) (lf 86321931657363) (lf 86321931657363)) (node (lf 97318524526761) (lf 1035947769116541018) (lf 97318524526761) (lf 97318524526761)) (node (lf 53332690001999) (lf 1071946878650351652) (lf 53332690001999) (lf 53332690001999)) (lf 3424615)) (node (node (lf 120409073885339) (lf 102266795671606) (lf 120409073885339) (lf 120409073885339)) (node (lf 11732412989545260630046) (lf 6051162634893771505672) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 131407143297191) (lf 891820484265033796) (lf 131407143297191) (lf 131407143297191)) (lf 1053944576715079738)) (node (node (lf 1008894837821505688) (lf 1008908579166224442) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 99739700883462732043010058) (lf 7010501415318493364236) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (lf 2089175) (lf 119856968712216)))) (node (node (node (node (lf 1204363) (lf 8634040080386325397528) (lf 1204363) (lf 1204363)) (node (lf 125905424130211) (lf 119860995244116) (lf 125905424130211) (lf 125905424130211)) (node (lf 1495239061920104460) (lf 999876089399148556) (lf 1495239061920104460) (lf 1495239061920104460)) (lf 140203706269886)) (node (node (lf 1433745) (lf 116559507521576) (lf 1433745) (lf 1433745)) (node (lf 8633859947400709554314) (lf 8855401042256591503444) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 52232641372183) (lf 882790195266093082) (lf 52232641372183) (lf 52232641372183)) (lf 3547567)) (node (node (lf 47832447000599) (lf 1080958476622889004) (lf 47832447000599) (lf 47832447000599)) (node (lf 12148056213) (lf 1053967665184194660) (lf 12148056213) (lf 12148056213)) (node (lf 140202699612367) (lf 855777393594843178) (lf 140202699612367) (lf 140202699612367)) (lf 3449251)) (node (node (lf 10537361557) (lf 954863184614424630) (lf 10537361557) (lf 10537361557)) (node (lf 6778626117) (lf 747672310840082440) (lf 6778626117) (lf 6778626117)) (node (lf 69826438291535) (lf 1071978764487606360) (lf 69826438291535) (lf 69826438291535)) (lf 983051))) (node (node (node (lf 11074084997) (lf 756690507358601244) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 125358956118106) (lf 1368103) (lf 1368103)) (node (lf 14027448519) (lf 855765298966937620) (lf 14027448519) (lf 14027448519)) (lf 3293455)) (node (node (lf 3288473609) (lf 981877085797302312) (lf 3288473609) (lf 3288473609)) (node (lf 11611234445) (lf 8855473099850629562452) (lf 11611234445) (lf 11611234445)) (node (lf 53332287348761) (lf 855771896036704288) (lf 53332287348761) (lf 53332287348761)) (lf 3359063)) (node (node (lf 1253401) (lf 12080578612) (lf 1253401) (lf 1253401)) (node (lf 3557105689) (lf 936825696562053132) (lf 3557105689) (lf 3557105689)) (node (lf 15101313184) (lf 882802289893998640) (lf 15101313184) (lf 15101313184)) (lf 3473791)) (node (node (lf 10805829783) (lf 123157785346106) (lf 10805829783) (lf 10805829783)) (node (lf 6912860231) (lf 882780299661443080) (lf 6912860231) (lf 6912860231)) (lf 9372026984762366017710) (lf 139647305891960))) (node (node (node (lf 1122313) (lf 139648446742556) (lf 1122313) (lf 1122313)) (node (lf 2751782949) (lf 131957099724906) (lf 2751782949) (lf 2751782949)) (node (lf 132505178595533) (lf 738672808166719510) (lf 132505178595533) (lf 132505178595533)) (lf 3293473)) (node (node (lf 1812111379) (lf 102266124582956) (lf 1812111379) (lf 1812111379)) (node (lf 11879702695) (lf 1026938370838528086) (lf 11879702695) (lf 11879702695)) (node (lf 12765696389844703002650) (lf 765702102512386084) (lf 12765696389844703002650) (lf 12765696389844703002650)) (lf 3408225)) (node (node (lf 87971199107220) (lf 8412724202890844700724) (lf 87971199107220) (lf 87971199107220)) (node (lf 1532085) (lf 999903578733396030) (lf 1532085) (lf 1532085)) (node (lf 15369535652) (lf 8191246185913173721150) (lf 15369535652) (lf 15369535652)) (lf 11543863340)) (node (node (lf 10625756950164884652056) (lf 8634031091878768312378) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 5973270537) (lf 6051207673089068548108) (lf 5973270537) (lf 5973270537)) (lf 1007715) (lf 98966247473176))) (node (node (node (lf 1155085) (lf 9371999917527620468764) (lf 1155085) (lf 1155085)) (node (lf 96768365985928) (lf 8486529206778466173004) (lf 96768365985928) (lf 96768365985928)) (node (lf 46734814781461) (lf 999881586957287446) (lf 46734814781461) (lf 46734814781461)) (lf 3260721)) (node (node (lf 117110136283283) (lf 8412670155297269645356) (lf 117110136283283) (lf 117110136283283)) (node (lf 132503030833321) (lf 9371999951612480929882) (lf 132503030833321) (lf 132503030833321)) (node (lf 69825364451407) (lf 7231979452087373643814) (lf 69825364451407) (lf 69825364451407)) (lf 3441003)) (node (node (lf 120409073868947) (lf 117659958689846) (lf 120409073868947) (lf 120409073868947)) (node (lf 140200551866543) (lf 5534689829625983565832) (lf 140200551866543) (lf 140200551866543)) (node (lf 61030076604459) (lf 999906875724726340) (lf 61030076604459) (lf 61030076604459)) (lf 14228185172)) (node (node (lf 1335331) (lf 9371972912422530613306) (lf 1335331) (lf 1335331)) (node (lf 120410282221763) (lf 7305676342096147333132) (lf 120410282221763) (lf 120410282221763)) (lf 1761463) (lf 128653061865496)))) (node (node (node (node (lf 1597587) (lf 981868289704280088) (lf 1597587) (lf 1597587)) (node (lf 95119098552453) (lf 128657088397396) (lf 95119098552453) (lf 95119098552453)) (node (lf 114912724082829) (lf 675621313871790100) (lf 114912724082829) (lf 114912724082829)) (lf 3482023)) (node (node (lf 1695883) (lf 125355600674856) (lf 1695883) (lf 1695883)) (node (lf 1417261) (lf 8412697198885266473044) (lf 1417261) (lf 1417261)) (node (lf 12617996333166656798742) (lf 909811793030365210) (lf 12617996333166656798742) (lf 12617996333166656798742)) (lf 3490121)) (node (node (lf 87421443301523) (lf 102266661453876) (lf 87421443301523) (lf 87421443301523)) (node (lf 4228309015) (lf 1144039658134372452) (lf 4228309015) (lf 4228309015)) (node (lf 9371954918371161194654) (lf 882798991359115306) (lf 9371954918371161194654) (lf 9371954918371161194654)) (lf 3219847)) (node (node (lf 720662262378037388) (lf 8412724203990356328502) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 125907840311491) (lf 7231916385199915925512) (lf 125907840311491) (lf 125907840311491)) (lf 132507192090799) (lf 112159515148364))) (node (node (node (lf 13221601413) (lf 9371756723147742019612) (lf 13221601413) (lf 13221601413)) (node (lf 100616656707747) (lf 125359358771296) (lf 100616656707747) (lf 100616656707747)) (node (lf 14966972619) (lf 891794095985967124) (lf 14966972619) (lf 14966972619)) (lf 3277079)) (node (node (lf 10805715085) (lf 1080956277599633448) (lf 10805715085) (lf 10805715085)) (node (lf 11611185293) (lf 1053958869091172436) (lf 11611185293) (lf 11611185293)) (node (lf 6510288981) (lf 882793493800976416) (lf 6510288981) (lf 6510288981)) (lf 3490135)) (node (node (lf 5972893719) (lf 8486421107193269551156) (lf 5972893719) (lf 5972893719)) (node (lf 1405189058061467672) (lf 82471224541206) (lf 1405189058061467672) (lf 1405189058061467672)) (node (lf 6913040483) (lf 909823887658270768) (lf 6913040483) (lf 6913040483)) (lf 774702708119928856)) (node (node (lf 12819095707) (lf 12483231802) (lf 12819095707) (lf 12819095707)) (node (lf 127007486173379) (lf 108860778528776) (lf 127007486173379) (lf 127007486173379)) (lf 9372022478413690945710) (lf 6346436649659320827928))) (node (node (node (lf 684626317392527492) (lf 8634031075386093895708) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 26940786647049) (lf 17046683768) (lf 26940786647049) (lf 26940786647049)) (node (lf 132505178579089) (lf 91269531746326) (lf 132505178579089) (lf 132505178579089)) (lf 3227943)) (node (node (lf 10403111059) (lf 116559775957036) (lf 10403111059) (lf 10403111059)) (node (lf 12819226795) (lf 8855491115348650704982) (lf 12819226795) (lf 12819226795)) (node (lf 14899962058) (lf 96768029491236) (lf 14899962058) (lf 14899962058)) (lf 3375461)) (node (node (lf 1269787) (lf 1026919679140855860) (lf 1269787) (lf 1269787)) (node (lf 1482909) (lf 108859906261062) (lf 1482909) (lf 1482909)) (node (lf 61029808136231) (lf 936853182003937342) (lf 61029808136231) (lf 61029808136231)) (lf 12080734260)) (node (node (lf 123705863954589) (lf 8265105217603160948794) (lf 123705863954589) (lf 123705863954589)) (node (lf 5973352457) (lf 6125012663782550487052) (lf 5973352457) (lf 5973352457)) (lf 811059) (lf 819738703118647320))) (node (node (node (lf 81000834017446539126980612) (lf 6715389554328785485864) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 90068884478223274941366282) (lf 8634112166567665778764) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 102762974708232082422267924) (lf 6125039693076896153626) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (lf 3506485)) (node (node (lf 117108257235077) (lf 963864886311043116) (lf 117108257235077) (lf 117108257235077)) (node (lf 1080961229026328744) (lf 8634103170363527299168) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 123710025195735) (lf 104464745218086) (lf 123710025195735) (lf 123710025195735)) (lf 3408241)) (node (node (lf 8043618171440365453450) (lf 126456051843126) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 1144019321196298398) (lf 5903633718300100444168) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 13355992207350703931434) (lf 936857580050448454) (lf 13355992207350703931434) (lf 13355992207350703931434)) (lf 14630871130)) (node (node (lf 11208532131) (lf 9371999934020294885434) (lf 11208532131) (lf 11208532131)) (node (lf 129206509461699) (lf 7010555458514021908492) (lf 129206509461699) (lf 129206509461699)) (lf 1007723) (lf 7822338305145354944536))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 8412670144302153367576) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 29140078370853) (lf 117661435084876) (lf 29140078370853) (lf 29140078370853)) (node (lf 8634058124478226456714) (lf 8191210129628363997196) (lf 8634058124478226456714) (lf 8634058124478226456714)) (lf 69826438225983)) (node (node (lf 7527046286980976582794) (lf 810740299956912168) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 129204227498147) (lf 9372026965513663807564) (lf 129204227498147) (lf 129204227498147)) (node (lf 14295793812) (lf 747682206444732442) (lf 14295793812) (lf 14295793812)) (lf 3391803)) (node (node (lf 6641530511650192507012) (lf 1008900882584829996) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691421747) (lf 9371981940512506298464) (lf 3691421747) (lf 3691421747)) (node (lf 140202833862871) (lf 936839987864404006) (lf 140202833862871) (lf 140202833862871)) (lf 3424627)) (node (node (lf 15944730714125) (lf 7822338321638029361206) (lf 15944730714125) (lf 15944730714125)) (node (lf 5033746499) (lf 7231844327605877866504) (lf 5033746499) (lf 5033746499)) (node (lf 15772237994) (lf 130855172161606) (lf 15772237994) (lf 15772237994)) (lf 15436144742))) (node (node (node (lf 1409392645) (lf 9371954879332323426328) (lf 1409392645) (lf 1409392645)) (node (lf 125906229502117) (lf 123159664394326) (lf 125906229502117) (lf 125906229502117)) (node (lf 112713499443340) (lf 7010483405318030360596) (lf 112713499443340) (lf 112713499443340)) (lf 3293449)) (node (node (lf 1695903) (lf 139649252048936) (lf 1695903) (lf 1695903)) (node (lf 1351106279510458404) (lf 1008922872817385556) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 122060220711062) (lf 130852219371546) (lf 122060220711062) (lf 122060220711062)) (lf 3490125)) (node (node (lf 118209782161559) (lf 117659824472116) (lf 118209782161559) (lf 118209782161559)) (node (lf 104465886920854) (lf 9372026982006338224234) (lf 104465886920854) (lf 104465886920854)) (node (lf 53332690018337) (lf 11409227818) (lf 53332690018337) (lf 53332690018337)) (lf 3473789)) (node (node (lf 2080595991) (lf 1053942376416755766) (lf 2080595991) (lf 2080595991)) (node (lf 125908377182341) (lf 7231979435594699227144) (lf 125908377182341) (lf 125908377182341)) (lf 140203773485287) (lf 1008926172627337306))) (node (node (node (lf 188423) (lf 116558702215196) (lf 188423) (lf 188423)) (node (lf 100617059360931) (lf 126459138850916) (lf 100617059360931) (lf 100617059360931)) (node (lf 1712209) (lf 693636811892932630) (lf 1712209) (lf 1712209)) (lf 3375389)) (node (node (lf 14026940553) (lf 8633886968994110799916) (lf 14026940553) (lf 14026940553)) (node (lf 7449485359) (lf 8412697199984778100822) (lf 7449485359) (lf 7449485359)) (node (lf 8120967257) (lf 909815091565248544) (lf 8120967257) (lf 8120967257)) (lf 3490139)) (node (node (lf 5972959257) (lf 954862085102796852) (lf 5972959257) (lf 5972959257)) (node (lf 11585104751532957909018) (lf 10738425888) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 1603345245797105732) (lf 7453367415764194721854) (lf 1603345245797105732) (lf 1603345245797105732)) (lf 1053928084040663068)) (node (node (lf 8191210140627843104918) (lf 918836586618650682) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 1035945575865442438) (lf 9127526408) (lf 1035945575865442438) (lf 1035945575865442438)) (lf 132507191877809) (lf 6862963498122637312024))) (node (node (node (lf 221195) (lf 981870488727535644) (lf 221195) (lf 221195)) (node (lf 97318121824393) (lf 8855392030659290234956) (lf 97318121824393) (lf 97318121824393)) (node (lf 1080987069898670224) (lf 7305766419586253045782) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 3375405)) (node (node (lf 46732801155093) (lf 128654404042796) (lf 46732801155093) (lf 46732801155093)) (node (lf 62125695672361) (lf 8412724223781565628506) (lf 62125695672361) (lf 62125695672361)) (node (lf 1826911) (lf 909817290588504100) (lf 1826911) (lf 1826911)) (lf 3539301)) (node (node (lf 87421711769747) (lf 9371999930721760002100) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576148511) (lf 5460866824533992112136) (lf 34638576148511) (lf 34638576148511)) (node (lf 13208364209366475784230) (lf 1071961172301512766) (lf 13208364209366475784230) (lf 13208364209366475784230)) (lf 12214951990)) (node (node (lf 123705863905425) (lf 981886981401952314) (lf 123705863905425) (lf 123705863905425)) (node (lf 58829174317131) (lf 6125039685380314759180) (lf 58829174317131) (lf 58829174317131)) (lf 958549) (lf 112160387203096)))) (node (node (node (node (lf 1597573) (lf 8265105198911463276568) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 13691191372) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 44535388921869) (lf 909804096448970764) (lf 44535388921869) (lf 44535388921869)) (lf 17114718431)) (node (node (lf 1187979) (lf 837761897721184296) (lf 1187979) (lf 1187979)) (node (lf 129205167055019) (lf 8412679184486756958292) (lf 129205167055019) (lf 129205167055019)) (node (lf 52232775721031) (lf 7231979445490303877146) (lf 52232775721031) (lf 52232775721031)) (lf 3522875)) (node (node (lf 7822230220957683957892) (lf 1035922480349102124) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3557187621) (lf 1144037459111116896) (lf 3557187621) (lf 3557187621)) (node (lf 122610245099727) (lf 96768432144426) (lf 122610245099727) (lf 122610245099727)) (lf 3375481)) (node (node (lf 1279039888305586188) (lf 8412670160794827784246) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 111063963566275) (lf 6272631650169745866760) (lf 111063963566275) (lf 111063963566275)) (node (lf 69826572574827) (lf 13959364688) (lf 69826572574827) (lf 69826572574827)) (lf 16107233392))) (node (node (node (lf 4630814725) (lf 1080947481506611224) (lf 4630814725) (lf 4630814725)) (node (lf 8412490009117514285188) (lf 131955757547606) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 7449731147) (lf 792714904183635988) (lf 7449731147) (lf 7449731147)) (lf 3162383)) (node (node (lf 2214731789) (lf 954855488033030184) (lf 2214731789) (lf 2214731789)) (node (lf 11879686315) (lf 1026937271326900308) (lf 11879686315) (lf 11879686315)) (node (lf 48934106603545) (lf 792721501253402656) (lf 48934106603545) (lf 48934106603545)) (lf 3473749)) (node (node (lf 7896026202252887867526) (lf 126455917625396) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 3691323417) (lf 720652914447876108) (lf 3691323417) (lf 3691323417)) (node (lf 1585320401054597152) (lf 104465416306736) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3383707)) (node (node (lf 6375596055) (lf 116560715481146) (lf 6375596055) (lf 6375596055)) (node (lf 1026937276495052932) (lf 104462731952136) (lf 1026937276495052932) (lf 1026937276495052932)) (lf 140203773452495) (lf 126453166309478))) (node (node (node (lf 1237127) (lf 126454307012636) (lf 1237127) (lf 1237127)) (node (lf 8486322024707362447494) (lf 128658296356966) (lf 8486322024707362447494) (lf 8486322024707362447494)) (node (lf 7584096337) (lf 6272631657866327261206) (lf 7584096337) (lf 7584096337)) (lf 3211553)) (node (node (lf 7674638256168252833928) (lf 7822239236948668891180) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 7449468967) (lf 8634085150467459645526) (lf 7449468967) (lf 7449468967)) (node (lf 1794139) (lf 7010510435711887654948) (lf 1794139) (lf 1794139)) (lf 3318163)) (node (node (lf 88520954929289) (lf 8412697181293080428596) (lf 88520954929289) (lf 88520954929289)) (node (lf 12550758555) (lf 11812167728) (lf 12550758555) (lf 12550758555)) (node (lf 1876164) (lf 8781532989073698357310) (lf 1876164) (lf 1876164)) (lf 11274616843)) (node (node (lf 53328528777233) (lf 8265096210403906191418) (lf 53328528777233) (lf 53328528777233)) (node (lf 4765294601) (lf 7010429357724455305228) (lf 4765294601) (lf 4765294601)) (lf 132507124760752) (lf 8043555118842196099096))) (node (node (node (lf 1269899) (lf 8634112140179386712092) (lf 1269899) (lf 1269899)) (node (lf 792726454291169416) (lf 981896877006602316) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 6107619411) (lf 104463671476246) (lf 6107619411) (lf 6107619411)) (lf 3178801)) (node (node (lf 99516071190675) (lf 8633995055385167888428) (lf 99516071190675) (lf 99516071190675)) (node (lf 132503030849709) (lf 9371981937213971415130) (lf 132503030849709) (lf 132503030849709)) (node (lf 69825498701911) (lf 122056797306916) (lf 69825498701911) (lf 69825498701911)) (lf 3457383)) (node (node (lf 102815008776339) (lf 9371783759039157452854) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911309487) (lf 6272523563778688778248) (lf 105015911309487) (lf 105015911309487)) (node (lf 15503777959) (lf 108864805060676) (lf 15503777959) (lf 15503777959)) (lf 102263910498362)) (node (node (lf 1008894837821505680) (lf 8634103149472806371386) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 113813212455107) (lf 738667310608580620) (lf 113813212455107) (lf 113813212455107)) (lf 2089143) (lf 123155503644696)))) (node (node (node (node (lf 1335435) (lf 963853891194765336) (lf 1335435) (lf 1335435)) (node (lf 125905692565667) (lf 123159530176596) (lf 125905692565667) (lf 125905692565667)) (node (lf 1495237412451287052) (lf 9395961868) (lf 1495237412451287052) (lf 1495237412451287052)) (lf 3162371)) (node (node (lf 1695889) (lf 117659019165736) (lf 1695889) (lf 1695889)) (node (lf 8633913991695816810634) (lf 963886876543598676) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 12617996333166656897094) (lf 107762474844186) (lf 12617996333166656897094) (lf 12617996333166656897094)) (lf 3342663)) (node (node (lf 84022336846697872777953286) (lf 1144008871808794668) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12148048020) (lf 9371999957110039068772) (lf 12148048020) (lf 12148048020)) (node (lf 140202699612319) (lf 104465013653546) (lf 140202699612319) (lf 140202699612319)) (lf 3473785)) (node (node (lf 10537361549) (lf 9371900852629469298742) (lf 10537361549) (lf 10537361549)) (node (lf 6778691653) (lf 91268592222216) (lf 6778691653) (lf 6778691653)) (node (lf 132507192090855) (lf 15972810840) (lf 132507192090855) (lf 132507192090855)) (lf 1138808))) (node (node (node (lf 13221568645) (lf 94568469331996) (lf 13221568645) (lf 13221568645)) (node (lf 56628540153895) (lf 126458467762266) (lf 56628540153895) (lf 56628540153895)) (node (lf 14966989007) (lf 8191210134026410508308) (lf 14966989007) (lf 14966989007)) (lf 3162391)) (node (node (lf 3288604689) (lf 1008898683561574440) (lf 3288604689) (lf 3288604689)) (node (lf 11879686309) (lf 1035944470581657684) (lf 11879686309) (lf 11879686309)) (node (lf 8120901719) (lf 104464342564896) (lf 8120901719) (lf 8120901719)) (lf 3408215)) (node (node (lf 1677910037) (lf 139650057355316) (lf 1677910037) (lf 1677910037)) (node (lf 8120606761) (lf 9396248588) (lf 8120606761) (lf 8120606761)) (node (lf 123709957996704) (lf 107763951239216) (lf 123709957996704) (lf 123709957996704)) (lf 3506559)) (node (node (lf 12819112095) (lf 125356808634426) (lf 12819112095) (lf 12819112095)) (node (lf 6912925767) (lf 107761266884616) (lf 6912925767) (lf 6912925767)) (lf 8855513644349823500462) (lf 85772107743256))) (node (node (node (lf 79790579942186610048679940) (lf 7822338307344378200092) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 3288670247) (lf 15704457322) (lf 3288670247) (lf 3288670247)) (node (lf 132506252353743) (lf 90170020102166) (lf 132506252353743) (lf 132506252353743)) (lf 3178789)) (node (node (lf 1812127763) (lf 8043618180232095678508) (lf 1812127763) (lf 1812127763)) (node (lf 12819243183) (lf 8855473100950141190230) (lf 12819243183) (lf 12819243183)) (node (lf 12765696389844702937114) (lf 93469494558756) (lf 12765696389844702937114) (lf 12765696389844702937114)) (lf 3440993)) (node (node (lf 84122707067016) (lf 8634085131775761973300) (lf 84122707067016) (lf 84122707067016)) (node (lf 1532077) (lf 107760394633284) (lf 1532077) (lf 1532077)) (node (lf 1892455) (lf 108864402407486) (lf 1892455) (lf 1892455)) (lf 94567329103916)) (node (node (lf 10625756950164884619280) (lf 8855392020763685584954) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 5973352517) (lf 6272568601973985820684) (lf 5973352517) (lf 5973352517)) (lf 1007699) (lf 810731503863889944))) (node (node (node (lf 42334217805837) (lf 1080949680529866780) (lf 42334217805837) (lf 42334217805837)) (node (lf 1400875) (lf 8634103159368411021388) (lf 1400875) (lf 1400875)) (node (lf 48933972254741) (lf 10067050518) (lf 48933972254741) (lf 48933972254741)) (lf 3309873)) (node (node (lf 86321931657349) (lf 8855392013067104190508) (lf 86321931657349) (lf 86321931657349)) (node (lf 132503030833297) (lf 1080983765390327898) (lf 132503030833297) (lf 132503030833297)) (node (lf 69825364418591) (lf 7305766428382346068006) (lf 69825364418591) (lf 69825364418591)) (lf 3457387)) (node (node (lf 6862900449933387776138) (lf 119858981978166) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 140200551866527) (lf 5682263782215928414216) (lf 140200551866527) (lf 140200551866527)) (node (lf 13355992209000575549514) (lf 13154058308) (lf 13355992209000575549514) (lf 13355992209000575549514)) (lf 14228217940)) (node (node (lf 2617548835) (lf 1035930176930496570) (lf 2617548835) (lf 2617548835)) (node (lf 129206375243971) (lf 7453250294686092181516) (lf 129206375243971) (lf 129206375243971)) (lf 139653413519542) (lf 131951596797976)))) (node (node (node (node (lf 1597603) (lf 9371927857734559154200) (lf 1597603) (lf 1597603)) (node (lf 125905692598437) (lf 131955623329876) (lf 125905692598437) (lf 125905692598437)) (node (lf 112713566560397) (lf 6125012668180596998164) (lf 112713566560397) (lf 112713566560397)) (lf 3514795)) (node (node (lf 1302663) (lf 126455112319016) (lf 1302663) (lf 1302663)) (node (lf 26941055131685) (lf 981901275053113428) (lf 26941055131685) (lf 26941055131685)) (node (lf 14967038151) (lf 936833390794637338) (lf 14967038151) (lf 14967038151)) (lf 3195211)) (node (node (lf 100615582834835) (lf 8043618184630142189620) (lf 100615582834835) (lf 100615582834835)) (node (lf 3691307031) (lf 1053968764695822438) (lf 3691307031) (lf 3691307031)) (node (lf 9371954918371161129118) (lf 107763548586026) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3375485)) (node (node (lf 1302559) (lf 1008906380142968886) (lf 1302559) (lf 1302559)) (node (lf 125908377182403) (lf 7305703361494888349704) (lf 125908377182403) (lf 125908377182403)) (lf 132507192058063) (lf 981901276328181844))) (node (node (node (lf 11074183301) (lf 100066027552796) (lf 11074183301) (lf 11074183301)) (node (lf 127004935774371) (lf 126458870415456) (lf 127004935774371) (lf 127004935774371)) (node (lf 16040714443) (lf 999880487445659668) (lf 16040714443) (lf 16040714443)) (lf 3293463)) (node (node (lf 11879456909) (lf 1144006672785539112) (lf 11879456909) (lf 11879456909)) (node (lf 792728653582860428) (lf 9371999948313946046548) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 66526963769429) (lf 107762877497376) (lf 66526963769429) (lf 66526963769429)) (lf 3359067)) (node (node (lf 2214797333) (lf 8633995059783214399540) (lf 2214797333) (lf 2214797333)) (node (lf 1405189057927249944) (lf 891797396467007514) (lf 1405189057927249944) (lf 1405189057927249944)) (node (lf 7181475939) (lf 999895880608448560) (lf 7181475939) (lf 7181475939)) (lf 819738704125280280)) (node (node (lf 14966579355) (lf 139650460008506) (lf 14966579355) (lf 14966579355)) (node (lf 127008023109831) (lf 909801897425715208) (lf 127008023109831) (lf 127008023109831)) (lf 1974385) (lf 92369177608216))) (node (node (node (lf 756683911430455428) (lf 954848890963263516) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 2751766537) (lf 7896161338824648720460) (lf 2751766537) (lf 2751766537)) (node (lf 132506252353681) (lf 6494019608349008805910) (lf 132506252353681) (lf 132506252353681)) (lf 3309863)) (node (node (lf 84672462880915) (lf 117659287601196) (lf 84672462880915) (lf 84672462880915)) (node (lf 16040452267) (lf 1053959968602800214) (lf 16040452267) (lf 16040452267)) (node (lf 14899962010) (lf 7231979450987862016036) (lf 14899962010) (lf 14899962010)) (lf 3391845)) (node (node (lf 50031738724379) (lf 9371972909123995729972) (lf 50031738724379) (lf 50031738724379)) (node (lf 1417373) (lf 13288562758) (lf 1417373) (lf 1417373)) (node (lf 1612349146651181126) (lf 114361960628286) (lf 1612349146651181126) (lf 1612349146651181126)) (lf 954862086377865268)) (node (node (lf 123705863954585) (lf 963872582892437562) (lf 123705863954585) (lf 123705863954585)) (node (lf 1477229061658427460) (lf 6272586616372495335436) (lf 1477229061658427460) (lf 1477229061658427460)) (lf 679987) (lf 102264782405656))) (node (node (node (lf 112711552868493) (lf 94569274638376) (lf 112711552868493) (lf 112711552868493)) (node (lf 90068884532267570048622602) (lf 8855473095452583051340) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 12544308434414017740820) (lf 7010483408616565243930) (lf 12544308434414017740820) (lf 12544308434414017740820)) (lf 3522869)) (node (node (lf 117110136316053) (lf 8634058105779951190060) (lf 117110136316053) (lf 117110136316053)) (node (lf 8855234388183685070992) (lf 1026943868396666976) (lf 8855234388183685070992) (lf 8855234388183685070992)) (node (lf 123710025195727) (lf 107763280150566) (lf 123710025195727) (lf 123710025195727)) (lf 3441009)) (node (node (lf 8043618172539877081226) (lf 128655075131446) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1144019321196232862) (lf 7010438362724686807048) (lf 1144019321196232862) (lf 1144019321196232862)) (node (lf 131407411765419) (lf 114362497499206) (lf 131407411765419) (lf 131407411765419)) (lf 15033491552)) (node (node (lf 11476967587) (lf 1080966173204283450) (lf 11476967587) (lf 11476967587)) (node (lf 129207314800843) (lf 792710506137124876) (lf 129207314800843) (lf 129207314800843)) (lf 1007707) (lf 8265060162915189489688))))))
set_option maxRecDepth 524288 in
private def p27772 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1ac636d86b08d4f1b6c353469d8db61a72325c6db0c951bc638186f68ddf1c0c37746a58e061a9234dc7030d351b8e38186e28c331cbc30c46e98e5e1bc2368c72f0dd11a4e34986d08d9b1be436646838df21a0a329c6f90ca5196638e86588c071cac30147258e52180a390c7210c051c7e38f86028e171c9c30147098e4a180a2f0c70b0bc11c1638485e08c331c142f040078c32001a30bc617000d38e606b80471c71396e0288e5a9c8717fc732460d8bf618326fdc0711bf537f60388dfc9bdf01c46f74dbb80a636ea201c073080502260368088810b01b4042424980a20922202c07308091026039840884a30144128424d80a20932125c0510495093e028824e853701c414d429380e20a4a14ac07105290a5e03882969b6701c46d9429980e20a621e1c053078504ae027812a8263013c0984133809e04ca041c06d010502060368080810f01b4043412f809e04ba096c04f025905e6037817882ef01bc0bb417d80de05f21e2c05307890f1e02983c68783014c1e04ddd871a37726d4c0511b5138d60da804f029638d2714c0bd00da0af40404665858a02dc174400586360012140c06903520d0c14081628cc3390c33041d18cca07421e4c053079119160dc852285031914140469189c6147a32dc5990c29191632d86448cbb032c2324005859a01240d480050cba38a2000c31f0001197632e870d0d21316618d831d18b139ee00e83b09cf301bc0df8e7080bf013402f4e7781b600826e7c0351b9d39d60da80aa9ce7047c06f4dbf806e36fa319c2df0b790236319808c9ce30334719c43701551b3e33281d68d3f1c7434f465f80e20b4c055440780e6101a17bc2f7015518c604686310231102e039840a8c6b014416a80aa8c5f10dc291436d86da102a313c02300f90db600980aa847718bc04642398c6a08ea002c34306d9000e31186728003011400086cf0cbe08e400280031c65000602286270c7e0002737c2d90b791a5e34986969cdb07fc1164e6b85b21722734c0bf05f5399e04982fa8c5b188c316427b868609ea732c46f09d21352380c0510e01398e0de8e6185ae0dfa72fc06904f5397639886878e461a1a332c63b0ca1196e37c8664857301b405f82b90cb5396e16a82489cb3180c38887230e41016e049809f00b5187e30f86b08e030b54380446988d214aa72bc7310d831c8c36047138e2a1c4a355c7230d551836277860c9cab0c2c1b48346833302f40cc472d8e5e1cb47064e53887202aa728c03300c1392e05d8e4a8c471c3431142eb8cde0baa342c72f0d0918ae38e862a9b6b17843018db50e09393e2f18e4d9c1a391e3018db50e5938c62f08e310db9196e01d808084fb01a402481fb1c8e09f432d86298e3a198203dc1a1030a023403d862f0e3618a2725c06d00620202724c43d0a45391e0fd823a9bcf00cc6f3400180ae000408b4e4580f20ba43158e438e3a19c202dc03300b539060398e3f886602aa71ec631011919de33b808c8c771c3431d4e23816e389a318c63b0e1a18c233bc6330c7a045a30dc61b0ced066603681991c45389602b808d1c4a188271dc6f90c8938e60d3811680bb013402e4e37809a016a321c71d0c8505ee037817a9c6b03640954e33822e015c31bc6370e361882718c72f0e0938ae0388e2a9bb701cc6ed4e2f83f2083e188802d041d38b639886f38e461bca31ac65f011a186c31a4e2b85ba0a5a714c1fb0471389e174808d0cde389638d862e9c4700e4040470183fa0922030c04d00c1187630e87009c43139c29b4e1f8c1636b66d685f89c3b003c70dc01f0459386601b8dc29c2f031417f417f80de05fa1bec4410a650dee1be80a506f5187e30f87189c2b057c0c546798e4619e2709c0cb03dd383e1db84968a5b180c2968e0f0e41384629486ab1c1f1c8c36a40f981f21212706c5fb0c19382e22385c89c1312c41db8d848e0f1c1c2f046ad8e2a1ab2703c6c70db61a32702c6a90d7f1cbc35f4e038d7e1cbc3874e0181920bea6ffc4970d521ad639786b48cf71c5433d4499896a045424c4dfd85ba0a4a6fdc2db052937e61fc84229bef17ec30485c10e5a1cbc37d4df58bf214a4234c7130e2a1b5a230c461012e11a26f9c5e7095611ac23c4df1801600741d54def83fe0ac41494ded80e610ec1c6840a9bd7036408341eb812e029c0f54de987a22ef26f3c04d0186054402e463d8df218f26f2c09d014600826f1c5e50a9a378630186e10e2a1c926efc5f1094e014c21d83c29bbb014c21d83c09bb710f42054dd9818606d40a781e89baf17242e882d903e7111405541ed83e6024c0f64dd591d20d5c4de4dd3886e119a6e8c0a503dd373e02680c504d2017a6e6c0c90601372e16c85ba9b93088c2aa4dc7894e17c46e24dbd80e60e2c6de4dc5886a147602983890785146628e80a70a31370e02680c700bd37060268435078536fe02680c700b936f620d8433080536ee21a83c09b7308ac10c80209b6f180c35f8db58e5e1c7a6d9c201052515ee2ff83e90af536c638886df8e461b7a335c6030cd61c0c3934daf8bfe0fa426c4dad8e1e36ae397872c9b53080416d82509b4f17fc274846f09a5369625884491b35368e25b84c7144d36866d0833112ea12cc4bc4da1912e12cc44d4d9f946212c452145f98bc617e26cec44b089e29ca6cdc3b707bd) (q (ReplayFast.packedGroup 6 0xa7c5fe4bed97da0a8466c4f7580e601b422c84249ee714fc2a44f7180e601bc28084e09edf0fa42bb4f6d84f215e27b5c46d08f53da623584af08f53d9e3008ef09ecb14fc13c83e90af91ace33f86b29ec7008c02b4f5d89ce1352031c0630f2d32962238c7f8e1618742e0468b8de21a2a613c70b17d31b8c2a34be18de215e25e7c27919111c5603980711d5d15b63008e9686cf01b403783670ad9018e7af80630ef9188661a818718090d9e5e78c27030e2fa2031c0990e2a12147ae876b01360de43b3806309821dda031c745002a0264095813500e201bc0af8f63191232446ec82cb06ce018a2b6cbe118fd018e04d807300da018c00b806f184632745f18b8506620c6c0138045015a015c643862104a23b3c11d8ca5085615b464c4f6380da01bc6118c8103122f8a38ac099002a1c540954f5988ce109238ac71501fe3d6a38ac099002a04cc7af877d1c6a03843b587670bc618043bb846d0e2a3d6477947158bda14d43cd84e706d21c527b0cc91196a06146024f5f80e601bc2714f5d8f2e0d747adc767065a1d727acc781097e1dda7abc61f08f53d56039806d08493d4e04e808f08cd3d4630e870a9e9f3bc423c4f4d8a0e14d27a5c5e30bf21c44610c6df0d4217542a44be1984206245f04bcf830606145e74f49830e2faa7a3c2db0402092a7a2c2d503fa098c1254f438bf6164c7a0c6a10e62182a74bc2791d2d18c606b86309e7f32cc0c28c8e9e7b032479dc1b701553ce60648f37837202aa79ac443078d3cce16982ad1e6307fc1494ba59e622e9412c8cf29e63095c1308b968e5b1cb43874f2f9b2e34242ae8d829e4f013c7934f2d8a7e152a795c61d0e2d3ca635686f49caf395c26a4f2780a6129a792c62d00f13c8e36c87249cbf01c416e80aa8c63011c318466185860ba43308e5e9e4306ec06e8132888311041e34f1188763c4271ec1a31c7a046a1a8c1bd06a20b741bc464986a237f2182c077083219240c642fd860a025417e4d1984f2163c68c4f1f88ca14da62dc31d18b53c7629e85489e3711ac254847a9e33158478bc6d10db9044606d817682170444005810a9e2b163c3054f1385be37ba788c38d07850ece2a386db0de90ea61d4800f07653c3e385861d0b893c3606080849e1700f420f8f0987160eaa783c6ab0dbe151c2ed84789e030fe426e8f010b013c161d084889e07088c18b4f018b16139c304466b8cd60aa277fc70b0de215f277ec21500413bee37486669df30fe42714ef78742154a77ac4590a753bce23d8ef18d621c92777c3f909b93bb632587249dd71aac2778ee98daa14a2773c39109053b96326818c9dc711b436186ad08f53b8616e837e8203040424442f785de0bda76fc5a501553b761c884228c8f1a143234edb8512160a76cc71f06121a141a44e599cb217e276bc309069133e60ff829498d3113420a4c5998d2316418f8cf89dab10dc22f80aa9da714fc2be4ed188da1362324c6a50c913b3e035842f04753b36005822c9d971bbc3824c49807a020a622c40708160e2c21441af835e069c76541af989231140d78c92989306b40d481b118913a9e0658ea69d9706ac0d48c6c9c6706e40658e329d9300c40414c6998b231a2287c50f09b93b1e0dd80dd02ed3b1618e81168c9f01e432781d29d8713f426e441182b604aa03ec0db036606440bb402b816600ac208807c9d8313740bd4ebf88de395424d4ebd85ae0c0275dc0c903d13ae621a83c29d6f11b42694eb588860f0a759c44107913ac629881f09d5f16642c24ead86b20dfa755c2d905f539d60278e749d5302a42314ea78a6207ba752c1c506f1058e1a181a902c53a8e16b81c51ce107ce0e281f29d43031402e4e9f8b3602aa74ec0d902653a6e30e87048c9f18ac3274e99806a017a74bce8d068907ce17181f29d2b11041e04e9386120d12748c63d000d3a3e21a84629d1b1a1438f4e8b803e0eb2744c38907913a1e221851c9d0b17b41bd4e8381b204aa740c19b010139fe2c28a1c9cfb184c17183809ccb37842a54e558d7a1782727c0bb00bd39360608421010938e602b86371c71391672386089c53030c0a880331c6d0a060c382809c3f1c946f4c6d90a51367e06584628e5f104c395c6a70e491ca61c984788e4f00d402e47238076066c71447218bea04b2140c0d5050108e60328e448093012411c471d8bf6393203dc0af00f51c6e019805c85030b2c140427b80d209ea38ac5fb1c9d1c366d18d9e8c4f0194313427d859209f2383c6011ca91c0e2fd8e1e8df30f746f44057808a015a2bec5fd0af915e62fe85788aef17f42bb44d78bfe135a269c5ff09a5152e2f2854a82c7019c0b1407d80ca01f20b2c06702c901e603280788773012c1dc4119808e046208dc0470235045e023811687db01ac1f646f7889a104a189c5e9062511f62f3847c8903179c240447f8bce11fa23dc5e708f518262fd8608868b18041a244d98bfe136226ac5ff09a90d263008348868f18041a344798bce11e2305c5fb0c1509fe034827e8a9b17942a645478bca151a2a4c5e50a911bb638a87068dc31c5437646b98e2a1ae236dc7150dc11a8639187208d2b1c8c35046818e1a1a0211dc71b0475185e38d86168d1f1a54347467f8d2a19fa336c6950cd9193634a864c8db31b6c36c46c78db61b1a35ec6db0d79) (ReplayFast.packedGroup 6 0x1cc4a1893d1f6e162c2e485710b9610cc0668635217305cc26f502785ca409a85bc6db1f5942d636d8c1aa16710fc05550b1886642be21f85c8a15b179c463895b127e0e64855c0770e4a1a9c20b50a98756154a853ca21214b417c49246e78dca1b9c33f86b12137426c18950a390a640968128838a1430cdc44d509f840a155284ec593125d426e2ef847ea133151c84bcdb10bf1425635884809e0f3c1c809493d927624f42c98fb6a1270cc44425091866e224a817c433205d423e0ba84dea11b10cc202508b8cfa19fc35886030bae11fa778cef1090142261cc8de8a10f13bc7c35085871a10ec2025083872e21326dac46f1b6942062fe853f20ff37842a44fb78bfa14fc7db507d8836120a7f9cff3094d41ee21985328fdf0ce43f7507989e61c7283bc0f11ce54046808884ca0eb12c456f4e7780e6120c242838b1ced2b1e2778ac682030e8c08050738dea1b6c7d750718bc617944ae506f80fa14d2836c4c7203541ae3ac90698f260cb43b14e079c0e0d22833c1bd06fd3ba63608ee8a0cb0cdc44c5063866e229a830c3390fd1417e1968972a0bb0cb44bb50578026415a82dc1db015541661228570a0af028c205505584aa1582829c47f20a31ac4372504d887e0b7c826504f8716153a826c29b003e102a825c32d145a1fd44bf8127094d412606584669e533ca423d4fd98a7a3f62823ceed031d411629e8c269dc712f47719038a087113c79150419b6e40e281fc5910c110b3655d8591156500061668000a07b163c2c98ab4a07713ac2778a8aa07311b47ce4e0388da3e7425f8e030bf13b4623c8497079614a2702c46d1da2381423c503780860eba81acb0909d62bca819c331114140c622c8c44a05f10fc2e74fed9fda056255cc58d157140b61db855e8afb1bb437a857ca0570e5c6f950298722111c2145027888e173a812c32d107d182e39a860aa0471bb437a50218bc6179c4a3501f8b22182a80ec1b3015538f60238e3ca03717ec72c5019913a0cdc5255017866e228280ac3971e59404e38885f8a02307343f8500f8bca3bfa806c4b11525402e5259009865a25ea803c2df0b95401606d810ea0070c9c2fb5001836607ba77fc5fd0a7e3bfa76cc6011db13ffe2f380e91dc93ff652b8ffb865a25fa5fec5fb0bfa259a327c0af0c9d10460e18410847302c411c400184b200025f6cbfd17d93e961ca8fa49977031c38d4cb9997232ea79ec2d71e7909ee165827a9fc306fc7f04fd5837e3f527e1c1b51f8539f60e28e7c9d4f06e47534627815a189a7e9c2dd1fa51dc630087709c9f00c47274db385b636ca7fcc405071612227fbc44505be02aa7fac5e90c021c2a154c20d055105b60b684de9fe717d471a4ff185aa093a740c0bd1d013fbe0fe824c8e03098c3804fed82623a740ad4feb8182021a7a4c43f05be15fc2db4c1b87323cb2310c62119211ee63dc84c10f752e265c48f4919012dee60d8b81026e2dea5bacc1b027a1be60a18b74859f0334064853883f707ec5e186f9178d07ee0fd82ce9fd32adc1cc8a809d8b008c7624ec98a9a3e542e141d18272035c0c280af03a102ee05d8ec89fcf00cc06c814d02113f960ff822e9e4b06fc0884dad9b5a18226fdc2011bf53b160568f2500ad07460d181d11d893f8e1bf85ef06f13f8621e84db0a3d3f7e1fb85808b6b07f412845b38b6602a42da4f198a7a3c742c88f189fbb00f40404c1d96f604ec60e4bbd84b6083c5de82e89fb712bc25a84bb154d3f661838db49faf11b423c4b8b8e2211b45c54f239e4614ba7eac4db02f13f4e1a58dee97171aac23c4b898312060c5f14b87970e2e2c1e58b889fa313e434986409c4b16442af461f8c3e17e265dcd6f07b6360a65cc3cf07aa35da0fdc3d507a6363a024c1fb00912ef632c867097072ef41e68bb6886332e41e98cba859f35fc1ee8d8280f710c41678067005201ea5bcc3e30d3a1c625bbc53d0a8d2dae0118e2496d30fe42c04631834e18c25b3cb6916f22d9c0c28b7696d32da45b5818717052da60c4818316d13f3e106854c9f9b14f472a4fcb88d6383a6f4c46b08f12df609e8b7c983705140a0813b18351cde7068de90e6d08c6118835b045d395672a8e0e8c6f11ac70785290d6a1b4a08dc6370235000609d80009f930a6c1ab82949f8f0e2c2014fc586b202027e1c14b02593f0602083ac9f7f0fc42874fbd832a04427ddc4390a653ee606585349f6f1c2c37885768d1b1a3436384d48d8b1bc43624fb5988a10927d9c7110dbe151a7d8c3971f5f14fc2a34fad872a151a72fc1b71cbd3eae2bb8e2d0c113ea61cb8f0688eb176c23a854a9e27161c78985809f4f0fe42134fa58a7a151c20986a70dc93c262a8854f00863c227d1c2850b053e8603b8f9f8e161a9420c43b38b1e14fc1d985769f3b13ac2694f9b8dba1ba42bb4f998e561bda73dc00b1cf53e5e01e80889f2b1b6c37f47718bf617f43b887150ed9333e18e8cce9f2715046da4f918722109a7c7c5e706163e361b4856c9f17112c2e047ad8a7a17946da47ab80e601bc27047a78f5a1e9c27787aa8f5b13a427987ac9f13113470f4f879e4614aa7c2c20d06253e0e6d5860a9f0301cc03885869eff0da468c4f7d8bc23dee35884789ef31ac42f04f778b16182a767c5970b950bae76782ea9dcb3b943014bfd8546))) (q (q (ReplayFast.packedGroup 6 0x3ca446248ff88b2101a462c181118a0f941558357128603a448990b10816101c00f801d001e0e2c119810f12be116452488ff041a0e5c615495fa162102c1c585fb01d237b41f28955149223fc2f3820d0e1230b4615867b0d5a0c4c2ef83cd08f523fe07488ff1dc624124aad0b112aa101a489c5e715ea2c5c48985ff041a1c2433d86ad072e426a4a1c5e707ca25445fe89671da21c7c35f903912be255a462c2ab1e52291c4a78357118a0aac7cd895f1285255629b90b108162554818494381d217f42f383e51ffa3edc384858b0d5a396c4a14ffd87ca17f42f38aff20822baa7cdca4706ae23147cd8b1c92bf42c44af4f9b91d6396e10683971cb51a8e2fe86a29e9f02f40404a47855623144228f29148d21162fe8844948f17f42f383e52012293438f86e9218617cc523494f8556253a4afc40b2062116429b8955801e3a024a7d0b1080d23162fe85e70d4617f42f382ab07ca231438f86bf1e52253c4af903912122552794d04f2162102a462c5fd0bce0f942048357209e231277fc6db1e393b465fe90ac9cb703a43738f2c918f4254372484f801a396a190c4ef0c110aae15588c70b160c842f68a1d0bd60f9450d8a130a820edc2bb86f50dc2157a190c2ab0642159e77e8930864317b42f388c70b160d642f785eb07ca17f419085671092213c41f846b0a823b422b3c5ed118e162c2f785eb01d2159c77f832d14a13bfe18385fd0bce15042bb86f50dda0cb4705c46b1461159e4c1897d12ea150423584ad1c150c862f688c70b1617bc2f583e50bfa179c4978919124e150423583b7095615dc37a86b90dc21bb424d83210acd3bf62f78ffc9da30c1c81185769c173ca42bb4c27860e1862551cfb72015231e30a834d09bd212e17c85d08eeb17f42f38935125612fc72c466d8a82164c81642ab8cda0aac4258073211e0fd451089250eea0cdc44a8c270aa10aae425866d06ae2a8c49288dd1432083450e845907ca14fc15588c70b912a8e1ab884b1446382c46e8ed1144228742f488d1098e2a8a768ca211cdf17a480d4e0b924a212e33689091095213673585d090970d6442685e707ca212c42888550bfa12f4392870b0db21bc442490c30be2213a60dce6f0ba11b6636c86bd0d6211ac2778ed0909b19b44848c1b1486213460d8e0b01d229742fd85e7097a3bf2705c9351837213460d80e91c1613042fd85e71dfb180c392867f0d623bee23d84810bbe0e4484f83129c17179c52c8a450bfa1c9419686b1130a3c6c2fa8a32984f089477e4c1b8bce24dc49584bf2035256e05281e89273179c7a7484d92b624e41ab8c1b06b221342fe85e7107220dc106870b0dc6420c7964c1b86b221ca4adc93912b60d64428495b92b624e41ab8359109a179c4688836909b0d64426495b9272256a155c53f1e5a0e4421485c90ba201d42c582e50aee3bec155495b86b224f441e49399272295c49e8a58927f0e5c24049398bfa0d5c33689390bce0f9449f8a4b1f6e1c242c586db0d5a256c074894292c3116429b495b841a40524a2c39708fd250e1cb8481097a172422c8906927f17f449c85e7127e1a8c804493f8bfa179c351866d127224242fe80e90bce28f438486ad1e3617d45144939927225944b3893d8bce130480d493997fa2114496490988b214ca477c4590b91239e17c82f10155238e84e8936908b179c351c7090db63ec2336c66d218a1a8c42288cd8bde25cc1968a20908b431449286a386b21a8c4228850918f162c7cd484587ca0d6442690c110891a8e33683570d46231c07483e5141a239c524807711dd231e1ab866d0d4617bc1f288c71199234e2c585c8919b17f42f387250d4e23348608a0e919b282447180772175231e19688cd218e4022351c5eb07ca234c49f88c712b625841cc80770a7a105c4a186a291a7248c613892c8cdb0d64469884711a6287486288d306ae19b247dc4470b16173a461c03b011119b61f288fb118617a41f285fd11f21c9435386030cda28641068fb70b1629a403b8415204e0aaa461c5fd118624e44a280770bca3edc392858b0d4e382c20a48fb91f623742fe85e30e4a1a9c301866d140a01dc20a8447143208347db82ab0b160b942e648fb8bc617f449c89450a7e236e85b870891a70d64469885106b2234c84288db209e1014219843f127a17f42f383e50e161bc442a90c3109d236e1ab88d307ca0d6447d85fd108a236c42648fb86b220da46dc3990bce1c943848eff0d4e1b6c20b82a31835234e862835711b642fc1f288d301d2179c1f28911150601dc4778b170bf642f2477c5e7041a0e64845841706261a942ec870a91a7179c4698a0d00ee29642fd87250d4e105c1cc8a4891a703a42f388ef1212244c1cc85fb0e4a0cb435888d3090212b42fa88faa17f179c1f28bfd127e42fc46348dba18a236a864c70b0de2430a49ec5510ae217342f9870091b724f41ab88daa183179c86048cd8bce233246dc3e511b617f48638a0900ee3ffc0ae84dea18f179c468c20d2101233646890c11199236e2f388db11c643061cc90c0927b24f4862d04f21621012861c5410b2615da860c5fd0e4a3edc353858b1c16104a49dc0cd05f5231649d88c5217f01dc85ec7250d4e42ee1c98416927b24b449e8c27873214fc2fe85e7184d250e36d8546927b24b41f290850bce) (ReplayFast.packedGroup 6 0x424a89bd137095a44dc26287eaa27312dc5195137942612ec3f45027a04e28c425787f887df109462283ef1bb51f2e26084cd0f9523ce47984ad098a1f32479c8f309761f2a89ac4c1096e23ca549c4c1096e2a4a899c4b714252a2e26084b7151544c62608a14a17711b48785027952e12e44054aa3a04e2a8c85d512f841a082c441512d87120f12895c53f0aed0db621f836ca25309cc393826c9ff73fec498512788da11ac5124f4d83c63d3230cc46f0c3140b62c6902ca24b08246f150f1a1e21c7a891c0970a4544867188f1ca10311b42378a969b5f16348404acd88b6114c0554821904212ec56646c58d8a36ba88fc4b309962042804d009125944761cd8488a237010c1d6801f045d177e2ef84d4a233163c840511782260c9a195c32b1269445610982210041444e49b832d13091bb618386eca16b417449450818bca1a8438f90810dfa1ba42e1829f221141ce83991089f0717942fe90b49b6317e46d88f728bc30c1c2f046fb9f061bea888c08d0d9a13e272bc46f09e6395c706436d80e60db2887c4e70e39443634e86e4a2171134791480d89d613bc4064bfd89d62ff2884c53f0af1426e2fe909a97c31c2c29f8be0a20f1b142bb5105841a3c72881c3e9082542d685a870891a3179446851018bca420287fc44b082543f604b8520a1f7029c23150f9876e360a87bc3310fb13ba677484d2a1eb10f420350f385ce170a76ec3e51db943c635f84d49dd712f47758df29c230e4c22484bd1c223f5a361c6c30d5a3f5a877c4ef207d126623784e9093143b61c98938a1d71b4437d50e98bf617f459450e7887a1012872c61f1be5438e1c98df29e572cc479585f8a1c307fc77250df897a0e4c22484790826437635286aea1b70e4c4224e3b9c76001a86cc46d1b5d435e006801f0755435601b826e92cb17f44b250d3844a1552868c4c32179424e8498918a19f131c55450cd897a267a865ce351b8d431e2638a16931b13044c650c5a1820ca64c183291149430619b832d11112dd65ba8b7aa17f0cdc3df50bd904a12f440550bb86561f5285bc337112942b621e85209eb301b4039808f013a3d6283ed0ad097a131c83e4fdba15a12f4263880b1fb62a5a856d0b7098242b285bca8d096e2a9a858c3c10ae142b62558ad0a0fb12c454b50758bc61a82836c5410b1a15e2825cf2102a53f6626684b7101d3ca604b851a8657409c19589829dfb17fc2fe8af286570cac3fc4ee585a60a52737c38b080938b62748ee91b4d2ff62778a24966316442e04af594860cb44bc4a7188860f024b2c5fb0bfe2bd2422c5ff1089105622680770829255e03b8b3092ab08346f149518a7a3c7436e86e31b561b4438b903f1c4a123c2fc49058bf6234e2248fa090d307347c344978716102220bc4970d721b0a155c039010105b60b6895502da2ff4155841712a225944ab90710bfe38b22b3c7111859105e1558bfd02da17a420b85eb0bde17b47fd8adf15e62c5458f89a708de17fc7ec441797fa296452b8a41098e39ba155cf2902db0aac0b684df1212234a0b6cbfd12622ff477e835717fa295c1f282ab17fa05b426f815d0ace17a420b908510d212cc265904a90d32ff47378a58882f2c2c5388869120a17ec20b49678866214682784048acf2ff42b38bfd055605b48478f7b148221441d18ee512ce2594838906c9dcb29648568485020e04d477285f1098e41d2772cf1114ae12cc825485185562ff40b684df20fa24c4244842900ea03840ae8a590bf617a47728850a15f16f42e6507da0fa0aaa856c5e92036295a84fc2f104d54276123836f064d2b1e2758ac6a13737847d7509590aa07343fd4c1b98361722845c2d50b95420e2a08b10a0b319ec82bc5dd0625410601c80bf010140c627984eb15a1409e19683390fb13ff622485289f83178c72c4fab89e62b327cdc67b0db60c4c466854a985708542a84bfd97fa0aac6158f7b8742120a768ca1100ee23aa615d0c517fb0aac1ab8bfd126a3b442f485fd11d2083438486db18553b465258bfd85562ff476885e30bfa1c2436d8ee389060e447d74ed18bfa396c4848a3c9cb7178c716c7090e2630b626385f898573b9c7964bfd85562c5e241848507163f0220bc72500ee192c353841695470ccc48c48d3a0f6101400f8013001e39da20bc417031a23361c880e1091120f637a86e10ac11dd6021803f807e1222155c775143a1dd455188cd05563ca441e82ab11fe2a8c58b85e907ca234a41ec77515460aac1f28b170a7e28545118a21142e13ac41e8a1b1f56162c3ba82ab1bda0cb419b897320b2225258bc77514312a8e3ba8924907b430c71689128eeb20f42b382ab12aa1dd24afc3971f62253e7bd86e4918b11b443ac46b15911dd63ba82ab1e512196106820b10fd1dd63ba82ab107a253c4af85ef0bce0f94432858b15452196205838b20ae01cc30a837506ee02ac22e85cf017e10a241ec2ab12aa0aac41e88c507ca21d41ac85fb0bce21a4820886490eb0d6443a4a47873224e251ac4bd072e11e24afc455215d234e4698fb6907b0aac41e895591fe0d5c4aa48ff886623fa4a1c397127120f61558f291079244e2c98608908b11b449c483d86ae231415583e5107a244c42285fd0bce410451e4913908a28d241ec5e7107a23ac4688a4c907b0d6441e48c58556)) (q (ReplayFast.packedGroup 6 0x3c348b64e7988da11fa1bfc10d20760bc473c81dd06fe15440ee8df104c61c8281dc2f105f237c404f903b0756006481c82690aa140c60ce806f2062067281dc1e3001200dc0208153033a048c818817e9cf314ec29a8e79033940e60f1853b02b214d40e18ed4a06305a4055845709fe14da43ac875127140a612085bc9edb07141bf4ee989ba138c28781bf0155033e02c80ce9d2f0164139498d931a433207bc35f01ed393610b8550821b010408647d5a06240ec57440f786ba03dc3ea80f9229d238e2fd8935141e28c438685e9089222262778e1e8fab03e43ea40f781ee0d742f9832881ef0d7407b46c38d86222419987be8d870cec87b40f79c9a0ca4361915106b2238c8a78a2103c614ec29a845f01ee380e2558a3081ef078c27e81270a12056407b805e91c7130485b46c383b639343618e0308b2238c8a781e30a75238e22c842508520e4485b84590faa17e40f187110a6e1aac2738fd711c60fe48324e038d860d640ed9199217e46c40f18e971442295c2fd8a511c06150476191809d2f076c4718e2189ce14d2701ca51235a28c42358df30d5e1aa434d86b51b36383c395c4471c411b0e19481db1c9a42847018a210e561b0c8d484ef0bea28c2361d16f07ca0fe451c846d09d61b0c8148ee88d871b0c81c472b9c06076c2fd90210e560d6452b870b0de2386e52888e9137a164c2a08f6c8e57380c51090a12042283c8d683590e560f9474b4e03a1420ca40ed8e1b1c06238c27785f522ed380e85b90a103b645bc1f283f91c0641968328928a37717d419451b9832a138a8dbc59d2336173a153c279054d46d627e91b3032614d2899c4c1226546ce27e84dea36321448d7d18d205d46b65108393141d27f630085fd13f927a62ff860113d146ae1cf8486a313165c2c15183a3063ccc8c451a98bf6295c5108a511226179c72350df9b66467a74bcd391d2d1cae22490df0826175c39550a980e642a28d3c4dd1a4f40bc4284cd59a82305c15282a119d6462c6934bef97de34345ff82a319b52fbe5f7829f054a2fe25f7cbef054233528d2c9251fae24a28d1c4370a41434652290d114214686047809b05f5467e2b885f11bb946760b584de85a70b4c14b50b18be242c28c6c0a92319466e16982d90b0546661ac9187a30e15428cbc2d30525465613c83449c37153c70d8550a1f7024c87d5193a2c645a42e541bb837604b28b7c55122de010c2a74e67814a399a70dc0431c360eaa8c8c94d231f0b5c17d40f7801603dc8a44eaba2d23aaa8c6c09705f5462e0ff8298a31334e48b38c1d8b3640bc2c04137983a050409b8b80a30f3c2469c4ecd80363b32854c38b0041416e1c5902f08053a5e2c091711317003400f90a8920317ec8108901131638444a989e71d2e2bca4c5d18709d6416c1b4898aa30f279c1b4899aa30b02a414940d381a604628c1c5830b0e166c8b3d04f08053846275871c920323c448088f922ce384274bc3091d2d2636263898ca1b729cc55390db15d1448e0499122a30340845078a39126a26f45108393061211b47be50218bd2408285fd14f0fab42fc3ea833b11093936726854ea15b42b4271517985c616f2735ce6b122d4556253907c9a7316042c381ff22e134ce8bc88e88e431c84193497792ee13ac4bc4a9ba2aa2a6a5d0cba11a660f3c69c4de582d63794840d0e709c521d684088749bcb137426f840502d637928bfd08110ea2a7a471c5f91b5a1c3c4718dab202e0cdc489889ea2fb165c2c051638ba2458c2e549ab93562ca45448afb18b30fa462c5179a2f228828bdc6e90af122364468888a2f3260c4de8f8f14ad104620881529fb3131c7ec5177924e45d619b8896a16f42dc492494d812a024c1bf4949929237cc4a651738bce3bc2735cb2904f2280a726c35f1c9a45cc05f8e6b05f545ce1af8e4d0ba145c62c3859d052545be2c38e6d0aa1027e02880a1013d45b68b485ce9c9b00f4726516b838605628b4c095012e16f28b3c90709d624028b2cd971aca181c6c951638872118a8b0c43708c522361b4888ca2bf0b84125515d9a4e35941a18ca2a2b7146427181690a42111421b85cca2b326f41b48982a1a31124297503b89de2b22407d03b101d42f686890bd09922a9a8abca45146613a451d48e391c624c28a2c9fb0b2627da850d0a11255418e08f8326a04f44dc81341db926e418c52e416782ce03b40ed819c81e70084079848497172e2c52150cfa28a1304867515594220e4c51151538ff6297419c89369db317a476c50cda19a26528a8d0c7144212f452150c78982431a8a2cac5097a2c3a8a1ca5d0982288a5c5c9e122852a6e52e8a2314762e2c2fc4a8d80ba09aa40dd1451489203e54684f315352036406881b09e6203a40fc81f09d220628a7c935114a0cd43fc432f9306229419787f8a29b26bc1b48972a0b727644f389c71c2227b24f0ca3909d6290a4edc9e11be6276a4c5c99b13162654708899e83c3078482d514b836e0dfa8a4c17f0339451e4b889731c2225da0f8c1f1033945165198a111476288c2748e10a287283c51c8e11144142fe19c90bea2830cdc45150a1a142290a860c449218144fe4958929124624942758e10813f013c04f837f064d44f649484f3124d44ee48c836912390ca68498328a1830e4c25e8d7086530ca449a5093a182) (ReplayFast.packedGroup 6 0x68a84ac30b068d31360df81768d9f070c098466183f20a7c33041a3803a0eb208bc1a302721b3c08b473f8636313216dc31f0e7d04ae10082db0491016e06c805b025506ee06e81ba9bd700cc6f5443b88760e341e448498fd60734424507ba12a2912838c38b21cd41ae28084dea0cb0364097505d85c2093a826c4ff20f61372825c971065a248a81dc2e10b6940e60218232a063088c2a85029887a100a7cac44b072a17047ca8546a0470e5c2608fc3a12e1532765cecb0abd05fe235817e9f2717ec7a04f578852119c1f984269e1b162c38147358dde1cd2778c40109b93ba6170826c9dbf010c8544be18bca2f8271fc1b300de032c71f4ead836605da003c385005e001a116c22d06aa37f2739c07105b602aa71cc581052d020e0608433083a020c00784029c4316642e5477f8b32160a34cc6ab0d31008e05680231c7111a6710877f0f2612cc3ac87790bea11a2710c7930eb238843bf8e730ef213bc3cc85ef20d139ce2fa90689c4301440278759065a1d8c2f783270f320d8c0674e1b8afe1012701c15f1c8534ce184834699ef15746d6473f863a33da234c77f009e013419683390e7e056479381c909ce131c23485f89a4f03a42404cd59eae17e2622c5990b0123fe47f8c44984315fc82649e98bf627a24fec5fb13f926ae2f4907092ef03647e149658bfa3e4a33bc0470ced18c603386309203179435048e38bca308240dc0411be204223d3c4bb0bf11e9602083aa8f430164055479b8196394a3b8c5a31dbd1d7e1f884dc8e5b0b6479c452b8a0214da0bfc93901ef0e442a740cf8e5a17e2042c35d06be0d640bf80f7010a033c22c8f750ba20be4299853b03ba375a067c0851ef6033a1e0c06d00e6109a067c35902fe033c2a7416b99722f1a086c10d012a0bc402e8274821b094483282f904d9033e07b8c2b010a0654067839d021a15441e0919d02d6138c20d83f1065617d42f98521078a024c39381fa8783033c19585f520fa033c19591530bea14646c9880d0faa0ce489e41f1867224ba0b3c5f506550436010810d00de01b4047809903e1033e0428f7b06b205fc067854e81db01bc03980990d221eaa067c085073a0e44810835901ee059c2a880cf00de01b40398099013602743b88425088e138c28f915101da038429583c10f2e0676196876681db01bc036819d0392027404c851f088e026c1c880ed078317d41e085f30b7a172c1318d930f4e25dc3d2452b9de21d7a076c79b0a561ec43b787690f423e3c3ab40cf81ee1544042839d06b230ac0b381950042033c076839111c6206c4b2907d039224024b2c19d02b6108413485d0920339cc810890112ca25248ab8f86920334cc295d0a51292240429586d50d5646947eb905c92ef41f4774490189d625dc1968928819f05ac2718f0b08360fc442680ce91c703b406e819302a9206e076812101bd078617085ca82cf02147bd8166832b0e94869416781ee02141ac8c2b0a9e15441d28d391e16106c1f9819502fe033e03990a902ce02ac0f082f9019d0656178859d0b9902161af80f7185602141d3816906b205fc0ca8f5f01e506561ac80f71856065414c8085074e05a40bf80f901e6026404d8ead0f2e206c2668742903701bc8ae876a832b460c2a8417f813e41aa0b4c39f0a9d021607b80850a9e15442f98391044a3c248be81690656078c2f8817f09c606548dc819704d2412a0bfc17f1dd60dfa0bfc17f12ca21d4510417f92ca4294893893882d30eac1c485f102fe138c26e816922b61484131859f0ae105fe40d913f11c5021607b90f7120205fc4d58085236a276e899837f9c062882042c359013e461c4ed835905f202142a78df120760dfa4d5c0f712020d640bf809f230e43dc4d58cd51a4e172c2e8916908ae40a48944d27985638842a781931be242a42714cd5920226ac07b835902fe027c8c390f72042078c7108d271e1a172c8d38ec30b16139c66a90e91462297452b8a2114a224d44de8e1b08d6150418490229c37386c52b4cd59b5a33544754e2198560be417880850a9e40c46f890a9237126ae0bf80f712020d648c390f71356276e78685cb0ba245a422b85bd22f20294120832704e644a408f814f029a45224d5d0f701ee24041ac817f0a9e37c417c8085013e0dfc07b890106b205fc87b82f90a9e021481d417f81ee24041ac918721ee0dec19581e313b6349c78685cb0ba2115c2de80a505c209cc0ca8e210a6a139c291817f029a3bac8d489aa9dd71304852417f82aa0674090817e832b0d648c38d2703c63b0c2718f21032a0552710c9db1202172c1ac91870b160cac0f18e2112ca40847228a9a93b703dc480832b20d60d642a882f104d2078c81c806302b124068cc89012325252657a892a920324047759152920303dc8cc83591202153c2fa907d07221544134820520423bac4fe86a10c061c2436a867f0d5a276c4a48309062603840ad81c921a13bae07b89010a9e43dc1d583890bea1544131826920fa153c1c881fb088e171c774cf2f143628fc7758a2a920303dc87b82f105f246641ac8c2b20d64544480854f1be20eac85480191dd217da195caa30655240654d913f1202436a89fd13f15ea0cb44bb9146a1ef03dc1128550874f0e9c869504ba0960672866c23d0405419602e827091c7238c5214f0d810a)))) (q (q (q (ReplayFast.packedGroup 6 0x17e42ea8fb2a43f057427141eb837207aa90ec5e71de53a7674e8484a1e3057c8784f378bce3cda90dc0e519a948662418e6f09b9485e21c8f3aa42b17d4909c4852196120a46dc5e511b548461e28d8291b714f446d4fc592c211640ef81e70ee218542e785ef05ae3f141bc520f807a3a027e2c96108b20d5c0b68d8d084a00f405e8fc4a41b14f42af407f80fe0fba905c2371a050236260808ca41312dc7e04b2d965a35f2903cbd108ca14ca0c5c0e9031521e657c815f10f1405e52b9017126148164998981065a296a8e3d1c71642164c59251c78b1e164458f5113a22629725b5cb2316561634594406580ca01140568b6a97af10e48e345a78b4e160239ac53d207e1cd47124bd58b0e160416f85ba8df71bec2e0472d8e5a17425cdcb9b17aa2f5a7f9c097012a15ac2dd4539890a13f4761838b1cde377c29c8e351fe617cc78850cb8a66432c29a520386120c4a900c5111ddd415e10686df0cf2415c2a44f779eee160a8ffc39722e54226254908894cf0e5c1ca8a6699b30bd42e54c5f896213a470f45df87f2453a1a3ce0d0e621a1c36085df068d313e0bb817d037e13725cdc07517aa313c1528c5e84bf336412f8b9aa3fb003400d810892b702544ad51fb817a021a71dc6010d4119861a1866082c7019c0fc8e3b02c547e621984029a7734ec2508d3ea0db09e483651f78e1217542a351f581fe12122bcc5790d160d12776ceed1c2947ce06d8178a3e31f545874b97972e096412a8b92a3df007c149829905be3f7a8f6c01b001608ba8f5c03500c147a622685c0a3030bc48c04e9f8b3a3a7a8f3c3990a8d430e1d18488a16703ec18b5047889631fa79bc0e51de5335e00e800f020d2fee039805105c242ca5bec073087a3cda14fccd718022fc414f8bfa965f36f487b853283d707ac2904565876e159241ed0c30a8220f2596cbb507b22eea164cb2d165e411a024c2c900910ed61da8b7c8cd701dc33551e58b1a17028f1c2791e294786256908885130a242c351df80420a448eec3f90b0d476e21184272177030404046f98bfe179c85d46678b1a15043334137826e04f40a486f89e770b8c79d51d98fb21fec1b487de99af335c68782a319b9335e15282a119ad475e16c85c7060147562d985bb087e161a8e9c4b3097e284a8e8c41b08c9473e02980ab00320f0a8e6c43f05b2470a729c0cd1ca50a6e2bf829aa397137c20551c986ae37ec1a94e5385b2394a8e3c5c708cd110e22183c8a38b07040994e75819239d28e1c04d018a02aa8e0c1fd04ca092a427c267109e017a024c069009139be20d8e6ea17b121407c811097830be42e880c704e92ed65e08bb507a635c25e0c3cb079e2f024f2c5fd13c9201685e84c1099a131c40247e78fce248c19c8a0ea37f0c2c2b6425d84ba33aa628c97b06d226da475c8cb11aa0da4475424fa37e093a5becb7d171a04ec6254b7d82922df25ecd15914b925e68ac914d097e25e41b489b48ac714f42b14bd597aa0a8c14f8bd897ab2f541508c50a37f16d413a51bd9442214c0748934a373237447084bf11d127962ff860113c9001e31e80069fd33fa458851b58c7218a413d51b18072043a8d6c041021d46a601b805e99a30e2c1d74b9799a2097c5cb51a783be14e28d2c1df0a6946763df889b039a20ca8bdc51f01da02aa442c88510ca2272883d19b1ebb16742e5494d869a25327adc3a9075e0e2c2124bf79e120ea25efcf5b0f2d2e262378f5c8e8b1d143aa478d8132023c0f7476d88d612b423d47458e8a1e343be87730ed609e4039806d00e201bc03b8bf717be0fa40af876c910f2e244434fb78f2e1d0c19c875c97cf0fa488384d281db02740764b918bca3eda333c2a704f245ec3334b7180ee10625b7c18717cd2db65b78b9116da0a7c5b84b9185420a8c5c84b9984ce172a1b9c07100de0dcc1a941d3830a074a5c7c30104e52dbe5b78b8f054a2e628ccc3430edd464e7888eb90849461e00e8c4d89c6313426e5183a12e3eba1d9c429084a0e441f283b2a2eb0fc427f84dc8c5b0e647d746278c5a189a718d17514613126718854688431084624483b83be142429a40e790be039c41d51818b4a172a413c2f1048209ca396c72d0b911e6e2d0879a903f16842e5480d901a207c413516d86120d2613c8348a2bb17ec1b48f409fe341747f885caa2b7112c7875157890a453e2718f2509b93a2e0068e8aa29300e40444f07843e1542396c4450e5902361c98f06804b011405a82c30119000e012825d000541de0ba9076a28f13ac3044df589d237d2869cfb10982425a7dcc4850082120a6ffcde908d637fa78ac36906160d12723c0db09bd37de2c88df69b1b11642114d0580e20b7c3cd4bdd8312060c5ee4cf395b220ac2578ab68c17294c4dc836912f90a6e16f829a8ba717f430586f10aee3c542e98e46984b10d41e34c1f983e095412d8cf2983f337412b8cd097a33ee42994bcd8bce1a822aecd051af615746c6488391062f32443cbd1184606146144883983e061461246759172221c1068882840f081c104895c804b009486946538ca619d21dac139028a051c5c0423b80960ed411d411981ae046289fc5a9051a160a89ed19b1ce143de21e8fc6a1b70a8416182e88007000c17450d384ba015a868c093014e1192737c4331cdd42960bb81a38016) (ReplayFast.packedGroup 6 0x59c0038535026a1494008848d06be0d6c14e800501060ad415e802f0352011403381a101a234940b18c60834333a462a816389a210b47e8811881a304d424681f904f6198c31d8119016b31d426885f51ad5019e6918ce718e607e48da8118808b12340938e35029e01145df8d2319ce098405a8660808b0b140d480d1008a02d40338c3f1a4a33a40fc8bbc80cf019c268842d222100be6b18d591a2a06ac268842d09f21b2c366863b004a04645d68dd918d500160b38007234a3c9c29a8bd102ba04d42928011091a0a740028d63035600bc63584a7023200b43208d590d260356268842d09f100be6028135024e38d40a78621175a098476240058bda059c00391a50a6a2f4409a8011091a0d6c14e8005016217d4017816301aa38d40a780d11ad609842688ec5030e30fa0b1c2c5023218fc30d832904a60ba206ac0c118e903465e280c189a235aa017c16701620b140d480070a6a019c09a835b06ae0a74017814f094a17c4194860b04a60ba4339866f0c463d8c11d8bba80cb084410e8020808f13d4032402f82ce001c8d28f2717a204d4008848d06b6129c0168c73222635ac31884f51b1100b6720838d1bda0a142c185a91d71009e03384d1085a444431880451701001660a8f270bea0ca48898d6b04a6181c2688c19181e34145fd8bf9000a2fca003c06b02ce04d4292848d06b60d5c14e85090a0e14142988027005e0684003802d17fe02dc0eb86510caa18ec30d811917b6049c1bd8329180a094c332402d86b60d5c14e82af019a2fe47308c05068600b448e83371ba900b61a180050ed6489a003c16700d614c4013802f03421414283850909ce04d4292801106be0d6c1ab829d00da020c15a82bd05761084060836b009a02ac1608e4f04a6001c8d88155024e0dec1078c2f1a7634b46868cdb1a6a0354016818300960e0c0b140078582068409a848d01a204841078c63008e001a107c0b705d2194c0eb402f80ce04d4008848d06be0d6c14e8beb01060ad415e82bb0842331c6568ca9195e32f40fc825b005e0e141b5820f236237ac0688c4b008e3a4408c420f80ce055461484a101aa083c66186570096185a1b5c15902b604848d8400780ce343466d8d3d1a6a318c0fc8007023108e648d8854804f14c428285070a1201ac0b38525004d074e6f891ac804f04d4008848d06be0d6c1ab802702aa05640268033018e043c00a80ab0bea251c08c863f0c360d5c160835b204227a414e90a7065235ac12982ed03a632bc05882e8804f0d6c810801106ae27a409a829d024e018c85383291ad611b40e98027030e3bca013c253009e0d7c1ad829d1d8a2e346f580c7185202ac01382c105da08e465741d388da06140d0864f004e3bca035c16700220d7c1ad8357053a48542518483084236f490a8531090a3c942f681d3188e320464e8be3015e127c0358135091a17d464c837b222610ac648831d1c7a0dac4b641d3890648542f685311b7a056470c8253018e1084282850909ce04d424681d317d62f6c60781190c7e190430d8697093e17d4606837b222610ac1c383b9180a4564332831d19ee2ffc3b392278c6a2fca0e9d2150a6217b409a8525091a17d44a381190c7619440e98cca928f0dec6358c4b22260614420891b86d220fa3ebc0ad1ec5059e1ad816681cf2f440f4853481c71f5c07380e501c6251a3ebc80b0f7603a43eb401186ae00441af91b31d8e13f476192270a6614d479384a70be238fc1c6895b1b82055a008c91b08e60d5c1af85f506b60cac2428483229e03f41c5801106b60ca478383ac923717d41ab85ed06b60a7481091130bf61c7c34292370e3a139c26f815d123648e491dc91d0e0e246291cc32d1a6625b248dc71f0d0a246c6998dd4a46f0d6c8108357222617ec350871122b225e42fc492199fa09f468b491b923625ac4908f9f9d1a1c1a008c35b214e0cac00883288a5f2f3436a85e70726112425e91730a5e06247cf523590721edc19c8852a2f7286c2c98a1ca1232c145848913161d40664919091141d3efe80c892c9cbb11642e8446988d224726efcec309fa377a3d0c4fd121111a61968dd48403139c3838e5d1c1900467df835f06ae436c7af835b090a11a424192271bbe0044108841f0a22144c8bd82bf04020a0c3d0826aa467068c6265231a096283a8bdc2ed05e645ea234cf5f090a489c23491d09bbf137c7638ddea45f36a412882e10b051ace3598312a45b1544915cf091e2531466288a4ca453031c1355227a36613f4837522586d2383290bc4dd1471475e3ea8afaa3a303c407e802083a706840e951878196485a36cc4ab0db1436e1fa918680d302c486d402580d20092758c1b91d61379600d8de48ddb17ec3764bd7819a2f5a427c0c5109d473603991cca23303348eb4deb829a37aa02dc14d00b539ce0288e72884303042104f7d8bce3df2886c5fb2231406e2f1901a9bcb002c6f24daf8bfa36ba376c5e90dd942e628b90b881a73f440694d6ba16a28e20e9c0af03a52ee616a8f388233069c08c4bb5886647425d9c4db1bb52ec616f857f19f12cb65968bb507aa0f441e68bb2965b2cb45d883db07ae2ee25d8cd6b07ba2ec2596cb2d1ad9398e1a68e629b4b44346d250898a7a422482891e6832f138c0cb8424a4471c7c3429094a4430e5c6ff4fb39f82)) (q (ReplayFast.packedGroup 6 0xeba132cd771b060f2c6c741a98956288208bc1fd006a09940d4805f012a17cc8e040d781ae02dc08b434782be395a1a1c58f0ba50ce66588c01030a3232177c5e50bce2aba174c2e9092a12446a942e99aaa124c6b142cb92ea28c41988896858b061441a42c385c20922160c46f14290afe4bd8a4b0662227215ec833107e0cc442942bb895a12fc45841b98a7606e429942878a8216345f34285895a3f0213fc0a7080509ee3fb8339126508ee22f85ce847317ec3008a02841f0a1c2c14201887e386a0fcc17501bd07de0388ff683af02540548f1e8363298c1cb8a74835f3eac58041ad82da13720d5c31f199d06a602f80950491069e18f8c6e834305c428984de833b12ac572418ba38e2daa0b3c4590ba2109405f812682cb0e6446391e682c7123c2488c66824f10947ee84228237154415b85d081a712ac6f9869907bd02ee2a08f7c816b14f47d64075850e4332035c05904d5011e258846f09d23952008c3b70dba1b94368869d241a23ec6cd4003808e000c521806b0022011c51c406b80ea3c1c0354075808e292c02380b514b60d7c0698853053a37540af8a210bfe17c40238a510a7a02ec14e8dd5061217a4392870b0e123b6432586e31f3609dc2a3820504160e44452848905ea038415f8075031904667739044816b0d7c02385f110a60a746ea815f14a217fc05d85e9089e3b6463f82770b16163405a40d38176011c1af835b053a034a06ac53d072e3df2069c4730bd2375442991bd017103462ff8601123d03062f2909a81770d6c0238934817311b40af86010df23bcc2938eec816b160c52b40b3889e31fa034c2b5057a154c7858586808f01a402385e3185a38ec38840838bde076a035c35b2375011e02380030bea2bd2034c357008e0cb42fa896c808f0d6c1ab891d00d20d6c00885f51ad6057c001894906ae131c2fc87110d0e48ec023406986b60d7c41c406781863a6202bc0e10909011e2f69112808b0da42758024806310d41be402b86ce1d22013c2770b05001e00e800f021d000e1ad8357053a000c2fa800680070d5c1af8011000600ac2fa8027065a0d5c1ad835f0022000c2f689e9090a0384241832b0ec6432c0ce90931ad620fc41d815f00623b5c13b80450c9a19fc70a818d2406072403a82050a760afc1768e70808b17a430140318bd23a32015c483090a17b44298a3914ba057c2fa90cb13064564100402786ae0d6c1af8011000624a448e883902be17b449b921509ce0d1c1b485f51231000e001835b124a28842fa905e80070d6c1af8011000600ac29a81c9053a17d42f684c1004d00be4c28331114d00b62d48580804f009c52e402b8a0e000c8a18003002200ac8988a38805700ac1ad902100220d5c28389e909ce0d7c016846d124a211c0af802f09ae0f943508ed90e6209dc304858b0aea39fa017c35b0a0e4084008835713d236da016c02b06b6408400883570a0e27a4273835f005a43c4423402d80560d6c810801106ae141c4f484e700060d7c26090f110a500ae1ab8003053a375426089ae8053057c236868d2129009e6ea8853126a28e4510898302be062c3238706804b057c1a340038bea00441af835b06ae0a746b58003000e057c851400788d225b2002c2391081000e1ad81670652094c1ab883b000a14ec008835f02f604d414e8c9f00060af415b82b1043a087c5f18c8b191202cc03486730ce2188c3158f6300562e1464a8151090a3d6a001c16706ae20ec742801106be05ec6488005193e0d6c194853b03ce14cc282829d1906000c64482af1ce6322c1358c8701720b140a881f7177a308a001c16706ae00441af883b02f6320c7428c91000a327c29d8135053a0b2c0fc800717c60aec64580b9177a000c61181511709001e0b3835710763a14008835f02f63244641835b000a327c19482531ad614cc273853b026a123405980290df2429c242815102962e146238057063a06b408d4005800a0d5c008835f02ce20ec0bd8ca2800b059c09a801106be0d6c0038bd10a6a3c9c8d28005005e17b40128127029e00b40138d3f1a5a34f45d181b1010639041948d6b22262ffc1608253008d00b60b38007004a049c002801106b6009c0608d3e804f059c0038025024e0d5c031802f0bda4694793835b1ca645948894025805e00140b38007234a3c9c5e8815d00d604d42928011091a0d7c1ad829d094e06bc21a802d004a0abc15d82b700620b0417682ef008a009c70c8427240d01160338d58804f05740d78045034207e405a811918ea2f6c5c080ad004d02d631c86410c521a4c13d80d51ac500c625384351e4e04d4292848d0156002400a810f1b26310463b8d8b09a210b4069402f86ae17d474240259a7e34f40178c62800b059c00391a51e4e14d45e8806b0a4a00441ab80050062129c012802d1b1500c60938e84804b00441ad80b5091a04d479384a7086a397c02282c307ca161c008835f06b60a740d381190c72190431e86290cb21a4c06a80bb01a218c401280b1178a30540a8803100be0af461f82531c5e0682068c42f07d6365413f918702be1d1a05dc1190c72190c0d380d702ca02ec2178d95230e002400a879f0ec2043c0748c3e8177046431c869f0c7a069c1618631004a02c45e28c15017610842068d75070a0fb2022cd2518c200be0d58162800b) (ReplayFast.packedGroup 6 0x23dc8f189d698fb11bc27990f098db00742024bdd98da288a565c4390b712b1e7b5876d159506be56381ae96df05cc271424f849e09ca0b7c37702de0d4a441c88317ba2dbc63e457d8a820fa42be47f38fe625f22dac97d065a24ba0f0c27504e607842da4c839c321552640c4df09ba3b1c84284a68f931f243ec4c758ae2421426e4c7387323df2637c333107d31b663688dc8f931fd43e491e30fbd31b64d791e31439319e0f380aa97a7176c2a54a019bc23cb22bec30b0af9260603b8bd28fe70ccc3f9418d82ba06323fbc98106661fda43cc8791401318e284921298c330bc4bd4bd381ca2f4a62ec6010bfa27e262ac5d708f1314e042836089b30c2c26c4c4b8b16172a623c17109c52a3e25b84c1151d30be19987f0985b02548b04c298982263a611c32d1259201e26684c1100d167e1aa837a877f167c1df8570849707f41254c15812e0c02607c2d904e52ffe3388e9697fb160c2c385ab080522ae30085fd13750896615822500410aee15d88aa97f341844924bf3888a14ca5e2c1df02a5046e22c811a8b9b19942e64023876a203460a8bc518ea008c6504beb97c60c9a5f4cc15194206146644be39e8e457c2c1478383761e0a5edc59b1f8d2efe125915f2115273e125915f1f450dc60918371064d272e4e584b3139d2ef68e98a27095a285a5ddc169074e1a4c010811f1773037c0aa815700b240025c7d0e702d92e3687d8e1290670cec4194b8580422e061ce854e96fb2ff451f4b6b82ae019c0aa4b3b88ba115405541ef812e029c0f7481388be17420f8c1f10fe520264098a9109762022409c4c5095a204a523c46b148d2bd61f490c895cf03a490e4acd8ce202ac22e85d094eb132c25988128cef19c4137447188e219da531c2770cd527be48d8126930b007c007822e8f0f18043c341af835e2b9a4a3c4df087a453a49bce390b0924a60aa81590066370a48fc489214a137a48dc09321f922b62cb85c8915722ac25988ac91f7048c193436f86de0dc405546439f72190a473c4b7099a1f023c5c1050f15211e242848307361a4a290c521037e138a3cfc69309091e6e0ef81588f1f3ee43c7479988b21e4e48486731de91e3e1d6848282fb010c86a40db81b605f23c5c0f5004116c62358f368b5f16c42d780aa8f0f17f44f7478381b2221a359c46b01d21acc23d4779847a084c1384771844242ca3b5c4c524351d8e20085808ec3057c7cf44d984f21362164c07705911d661f2921e8afb09e42be46c582be11bc36244d987d211bc0af8e0709b11d3628691a480ff142c03f46c58d8a3d9221ac48501fa10d23a3c4850e8341ac280906e8e7f03fc18b42f384f23b4a176c2ed05e602aa396d0d10a6d1c1e04a8dd08df318540db8fe28d9b025c05381e88a5b13a429646cb962e137234fc2711d4209b234ec27104da00dc750469984da470c13841f7817e021a009c01303ed0dae009836a8d2f004c5dc406580260192349c01323a11a3600991868d0f004c7e2467380261cb2338c01311cd19be0098b7c8ccb004c74f466380263902330c0131dbd197e0098f3a8cb3004c89e465780261e6a32ac0131c7d194e00987708c9f004c85440f3802603ca326c0131599191e00991148c87004c73b46418026197a31fc0131e7118f60098f3c8c77004c76a4639802638ca0f9c01303e518c60098ea28c53004c6eb4623802636e2055c0130155008600980208c431bcc375461b8a023bba30bc4a91271181e2cc8b688ba7196c2f784df06a21dfa2d4c5010cb617bc3bf835120d5149e29e912089c33b0427044f98a02413490342f781c20c5a03fc0131eea116428682f70b9e166403f877089eb049c27a8080817b1164484853b07de02f4740812709eb003c6ed44d788b213462cc85c8894b3b7489544a18a7a36d2234c3f90b0e0d3c77c43a387360e8c234449581123e5c01c8488892302247cb803b0aa5123678484dc88e7004c778802088d3004c1d68ef902ea477a21ac0130a022f44835904d090613742998e772432106c23282910efd10b60f78fec8857045459d44218a0214d2181c39b09050ba60668634825b036409642db820e121210dc541205906ae0d5873f18a507662eb8cd483ab11ac90e41a789d243c2045c1d901160752051c3cf198102861cb853d205641442a340918bfe1c22028c2e918d9013e29e8be8809b0b6c63340138146069c00980910142014402682730602087c3c1820504361d643c99069009e17cc3c3421b834e0144026801301220284181821b171d0c0e00980a101220144026826b06b60c02027c0130f1e1d64028804f1e3a1b741968dab0ec60c9c1b1901f0bde1e620d3c01301420244028804d0e9a0c0c5d240a380a201341388b970e99027e18e831b18b9014e0d38cfc80271e4c0518051009a004c02987870be617c43b190690ef20cc43ac84b70e9a40c485882710f06165c1028db10f15014e3c98053009e013404f87790bea1d8c83483330eb21d041ae81591e4e3a9c0fd409f8f26014402784b7084217bc1938799013e0d8c381858b0b261e2c1a5858288430edc02980510ec6340c1db8053009e0c7c63843ed88d63df21f5c2e918d50f7e2f290448773062c6b4438d872a3f0a1c3c3b71b0d0e160ba8360870735a46ad85751a2d0df60fe855086d701bc80e43678aa2))) (q (q (ReplayFast.packedGroup 6 0xeba5cacb9504ae09645d14b95972a09846784b9f973e0c7c18d8c6a973f316c67d4b9d9e6a0e3a5c1cabd07262a0a3e4c2ef0f923f043928adf157a2c2436c8b28805321cc55e89fb00522bca5a1cd77178e05ac1ec8c251b1d2b3e00e800f02112ace1ec8dbb1b1d2a962308f5319450ab615690e0949315042c68eca915723e4455890c944b2e741e58b9e941b32e45c149bb8f8a12e445949978f8a22cc4458997022a31c24cbc8b3076e22ea2bacd871af615d4690499395c62bdc2798b2a8df720c42c786fa904b209426484b1102d209641284b915a1248e2c7858d15b5233e54b81151329231e4e8827911e922ae1cb88c71f61228642f880b154e07345a19042902309e447c47ed87263e823e4c7c9097a12ac56747c9a01a2a923d0c5e70e161b8c1cb85470bb624e23a9c44b0726034a0b2c53d02c9157e48484591b1a06e4724448f8a82164c489848f0abd1d1e26684b710211bce3f684bb1449129636f86f3094a3eba1f7c45907de24222bcc7f50716138a29cc57912fe17f42f186a10e2217e429c8579098225ca316c85109b914e63e491f50f9215e43168d2501f217f42f187a11ef6120c1c88539065220fc91890b507d23c1c85587531a0510d621a87468f4315e42fe920912e906660cc808108b614ea316c57912f634943e488ab11421e842bc85e306ba18b42f6835b09ea1a8c4678997221a264a316c5e30bfa1c2c37187a10af218b2455c7a11981228680487a121a6429a316c9710c5a25ca3d0c7c923ea402477380c08d1712cc7e045798af21a2c3d09031206521fe07f8f048af31a2c5248923141a1e843e48ab323ea287443f8355115626ec5e68fc10e620cc425688a1145a15e427a85ed149e295452c8369203d2ace3458a4115661e82506c68b141a1e84673808d14392f7638887130dbe30a2559c3551156396a50ac5470bb611fa491c35b0f4121fe1ae87a19ff61a2e66387a10f9247d469d85fd142a21fc198892d0d1521fe4918d3b0f92331c43f87a123ea13d4559468b912a17b42bc8bdd0d1632ba559c5fd152928561aa87a092470d743d0c87f198e17f43d08d3b12463dec69a492d89823f02491c5ed065a48146119113221a23023d0c87f198e34ec3d08f7b125a348c55990928f4334ec43f8cc70f9224b449184f59dea11643d0890903ce13d41f749239a46120c1c88922925b21fc3e480f91a0a348a491c9491846131c8c1487f998e349469d892306ba32042fe85e3066224b48188899057a21fc44983e901ee42aa496c5e31a4a331c3e4892323ea0d742fe87090db60cc47e08c810bda24b42bc84c114322854511917b1721248e49185fd1a6b3bac7e049238f92248c19683290eba340a491c92309060e4469a4d3f82be381269ec331112524b615f88950c5a224a491c5fd0bc60cb43848925124624b436d862c990313f41aa8c809a77000c6634d358182308a692cca922a21f2465484c723ea2522691cca9129212fc8534d0d9dea066464a4d0583c63bd2679c6710b9d336e047809b0601331e6828cdb19e640c489985fd0bf21c441988cc69a0b339c6794d03985633de0b4879e99e717f41969209124d33a65c0816711de397421f86710816077c281896099b7336c660ccc10e2244cc2fc42c1a24e0b0266dccdb19cf47d43e44cdb98460cb449385fd096e33562fc8ccf92021c42651cb811547188c2a847f5a102137a3e4c7c90fb213343fa47c999461fd4551835513ae17b43e44881822a2202663cbcd112933062fe9074910b376c0b6486590ca221410488c08feb1fd4654897e956730ac22c8f75032a059c72e88ef1702213417c843f004202ac0d0840a8feb32a43fa4a65956602d45324cb1a0f6332a50aca0507d22852657c8dd143e286c83689ae995b113c8f24ca98bfa3f0216ac2d504a121862a0886099470d6c5514ca198de1eda64fc3b71a411f1e1aa87c6993b404451e407f8a0201fa64cc4b31be9318e2fa8c62992b11642144c8b8a12469a065c0cb1d61317e00e8de485df178c1774c5d8c0243c2614c5e523ed309e2ff8c5e907b164c41e422d83fe08b25f0c5fd17c1270625b91829013202467948618bd2309a42ec5b514a119667c086588edb21743b68860902b133425b8814930f355c5d783cf1a99251e8a78405014e04444a3457986b615e23f0c04107611f361cb83950ff91e4e053891e8af340c42f983550f9a15e42f589c123ea1f8422c8f750f251f8645585e30d421c442fc85e30e161b8c2608c5d18521f844c34c5d8bc61c7c3428bdc938327044558a958bc61a848639012938347d43e64991872e261a3f0c08d072a3ebc4c847db872e0e544e047cd86aa17c42f58c870bc6133425b88150fb647643e691bf0fc123de8a68a228af317cc2bc4819896e2a522bcc3550af2206447b91f518ba2aee8998fc091ef15e42f1835518ba2aec2f6871f1f821a1426088f6957747d440cc5f3103123de47b899290331fdc2bcc5f30bd617c42bc88190bf62aec7e0481986aa2062644c4b709822a6240ccc87096e13048fa8a988af317c42f58355190e12dc26688190fc21f6c3e68811102a0c2c1b482790b1e14fc2bc4c8793fa3f0255dd1f52265275e25b84cd0fd51fd619987f485830b0450947c98bc627f438f868506661f243fd4821a23e208247bcabb1586) (ReplayFast.packedGroup 6 0xeae62885f91f822f7430083951359051e1aa837b028e14e45ec87ff0aa217c41d547ff8a7211842d9818b141a35820a3c1470aa20eae070835506f60eac83e84810edf0ea46aa8a9d1a950eae1aa835d01fe07b441290650edd051e230835506f60d6c6c485f1028e0eec3ff855300820eac86b838b1ac51ffe1d48bac87773c4467583bb17a9051e2f88d8906aa0d7407f810503da11841bd869f1abe32dc6d487ff20f6051c2c18bb71e1a07326c4c0e106b60d741aa88eb0be2154424080ff020a1a7c0448da90b060a7c7f982d89aff20b440188291f06202a6bdcabd158a3d0c55b4d2d94ca34b2637c33312e12ca66888cdf0546300a4fbccbb0a75208e5ec89fd008a1ed67a08b9116511dbe1bd882323b235922dcc5b90edd1ece1da8c6e870701cc038837b0f622f641c1476f80e20dec3d887570ede1ed43d98bd91a3126964d289f69a2b41f46a58ab91a2926964878b1f16463e3c4d24ab9872e2042558d14514052aae0608b1e90232af440889d891eb27445588aab1a3223d2166cab9207a0b326bac39715792eb66ab8bad1abd2d564f98b1d134624345aa8aae88eb1c2c8b989390dc611d26b4d1ef15b5358e5ea80a9160116ee04a80970b75357611c8c159bc6292a16cc2d90601303e60a82e1181d30562dd8c15049d356e2318d9f00b2056a696cc5117b223dc1cb8fc290df17944374abf946625d41b489b095732b0c55c8abe992701640f3815893d717ec72249a193d62682554c57115434464139426584ca324c6b983d11add2a665548a991c5a2a82649c3d7079a35fa1c7c401071d0f4e5d78d5f07a6355a648cac10b1e2b1206bcc91196a31ac6968b9f01ad27c64f489f0986f1b6c5bb4b83831616cc6bc4b03a0fa14643ea8d62890331445ec88f714ca0e5c30f8480953b30dc6498aae931f3d0456240458a722f64022485b93a2216c5588a9d0ec2263a532cbd9098223da2b6c53921d230dc060856c948f057c42f48c79a62182a437c5e71696231c555452f8bca1c2436d8cf11e3a14fc4378b0314ca14bc53e42d584ea0b54138456d957a2a0c5238ade808b27cc4d18b15061615b2014c23905de00a438489f10db640545538ac5132a2a7c4ec804510bd2cce6a58b831a29272661b88d99e3a3cb458f48438bf618045998843139201dc46c4d59875211846ce8d491a262e0e5c18c371926231a6aaca950bf6433c5a9487d8b0e21f42c04c9387260e5c53c4c37872a0e5c5344c078eae09e43b74b559f1e2c522b6c9f30ada2432433c7d50a322d546498c37180e061c431887b20f2219a6a9d11d18b631341fd8ff880571e340154d5180b2458a69dc9e91f812d065728ac50b6221ea417c82d0fca20bc3e88d19106125be0f6896e898b2edc0e6c1cd148500165ec88f7098a00145ec88f701ca34d24b7c5e5193a2d02215c1ed0bf6180483d8a33085625ba69ac1d91f81345e68b8d2f05423022698c53d19e134962cb85f6906f3d845f78836975b0f2c6a64b7f8a4614d2502c39714091b1629c837b0d8a2f6409ec13d18d604ec5d6413d827a05245bf4d239aba2eb41e98d5298e3434423280a9052631c2690c5230a6d342658b914e96a320143e887e50fba20b45a891be9a07378c6284cfb8a721fe2678c5e520fd33ae1e18eb51e2202a449b4ce7a31245f42cb90de998f193c63bd1710b0131be5cf87d898b7007453d4c13a3b220325e1c0a501260c025dbcc6f10a50f3e5d683cf1aa5203628c880d1ac52076052830104e91eee1e3918518b51b1641687bb102e20743f2882910061b143e84bab918a48725d4c5ab0c292d9e200914e93c717e47e087110bfe180447189e293cf17fc30089e6963717fc30089e29627436c076802096030a4c4c84a7b88023132404c80914f52bf64f49173152e2b1442f8a9f18fa2762577d12b210615da56dc3f70b0d2ab685684de8df71bec417450f87fe143a542ca810cd621c253dcaed1ed62ada53bc44d1e1d27fe7e0901b13eb18044fa49f1950a2c724f5cb7d15de13a456d49a196fa2c1a4cecd990fab1f548f891d709d22b924c4c915164a27fc4d48ac11f1e2caa485cd0904ae3502476c9c5131229dc4768f8f14f51e3e3c7890a920726744f58afd12063dfc580478f93422c6c5568b131f1e27c21c4c48307121e3a542c86d15d627cc3b089a280532ca44d39035005121ce43989a691072d9c12c8882941b36745428449161920064008c1291f310dc232416b941a05aa3dcc7b917520f3c1ec8d508f7335245d383d31a89130e3dc84c3099a217a3dec3d907a634c21edc7bd11f20f6c1eb8bc291f32edc1ee8d728f971f2c47c84c30fa129c62118f11165922ae4558910852f0a5c10147bd9aee363c1ec8bc6854b36ec53885c884bb305c6a08ceb178e31dc152825d0f792ace6bb816b15662f1a565c57104060b7c5654ba997520f2c5d54823999604e463b480187ba0f4c60647ff9002208c22587fe98b7377462d49bb9bba3cd42c0487393ca2ca458a887313f626ec5794cc1902e20742798830937717943b048e791ce26ea65cc82516852006224844f100120967ec88249903154c327858698e3119421c85898cc6162262dcf350b11308e6ce8a85158243045864bcd9fca160a4c8d1d50b0522064c8898890fb0b7c14947bd90fa22043de4ba38082)) (q (ReplayFast.packedGroup 6 0x2742dc4243805a14e42a8824305360c5c1d4839105de0d741aa8ba321b621cc06089f085370c5c14d85510272090c1aa802d0a722f641ad837b06ba0cfc7258de7084e2a746a38c03141e103c6a480c711f214d219fc55106b60d541ae830d04a611942b6813501f642ec2138a9d174e300c3eb86250d060cfa2b6c0e10aa247f414c856d0072109c54e8b290f9622aa2b6d1fd0532042406c813d028e20ba232c0e10aa2108c54e8275174e352482082d307ba2ca4455429b862e0d6c1ae829b00e60f94121855102720d54016853901c200cc6f3853b197610cc06380ef08ca17c46ee876121b6008411f8aca85370c5c03983e50486154409c8355005a14e45ec837b06b60d7407085dd053603bc07d85f11bba15b43b090db004208fc10182d304d51d8617789fd10e627c4807872510221ac446289448adb0bbc29c8bd906f62a746a28ba7008a0f542b6429b8866111c29c8bd906f62b3c846840b08b61d84832829a8ec346cc40e8fbc8bbb1ee48428275208210a2121c551005a04e41ae84830bba090c18b86fb81fe379c4fb4243862e0d5429c8bd906b60dec1ae85f1020a03fc832914f0d8a066409e8425088e090a2eec0731cde0e2c18b85dd1bce14ea2eed1f50f1606e429d823f1d7609aa14dc13d04871bec416402d82720d541bd835b1f0240c4433802d040a0c5411088c70be2377469684111ad20fcc32383af175a116c1e78243053515ae55482438486045c055811d17890a6e1aa837b2062219c0168213044217c41ad88c71bba0d741028d2d062a10446b483af175a42ec2b9855704a615ac134919f0536345c490456b86aa0dec8188867005a08842f8835b118e37741028d2d062a10446b483af15522eb21e7d027100e1c9c1e74411840a34b46ee837b07522eb421984650cba031c0ad83a906f61f34403402d805a0c5a1a2c4110a6d09f662888f717b2299406bc3971f6500b6818886706aa04e47c0852506f60d6c1ae80e1090200b46b48ba304fa03bc07d8021227e08fc3c9826b1c963f9c6f38fa70852036c32680d71076276a13ecabf04fa090c3c9827484fb2afc3ff886e805b0d741aa81392062219c070848105de0dec1ad83a911ea03ec04488430ec2300c016823f040609dc2f88d4b22661c2c39286030dc61ac4347827d0a8e29e44368077121909f62ed847f0bba0d144ec402d811217c40168db30ad6160a016c5730aae094c67a827d052602540168c711bba2eb213ecb2904fa34423b0c35d06aa0dec1ad903101c2120407d8089108603bc1778f81153a1d8400f88570e121c4c42d8ddf151e17e242dc85b098234ea42bc39514091d862f8802118b61d845478d3a8ec30e543ed83971102215c535876114c123d6818886707520d54070848106f61f342f88807a04e352a3e6ca9d0f9a201c4ff47cd8f9a0e54637486790ce1212476c0a512b63482463c02d1e62161a433c35523ea0d6c18a810510ce08fc34f46458a66191429d486f8f262afc1354867828e160c6d98293232e025454641478ad61a7a09cc35b0272088c0a3835504260a644fe8539040a0dec5ec886710de2d5438587bb0dc63dcc6ba47bb93fa378a3b7c9f304f224321d5c9fd140201120a3c3ab02720884111821306b60d741aa814710ce1dbc3c7cd69075d1dbe102876f07760dec5d690bb1eae025406680c7049d1dbe628860b11ee3c741cb8d030dca17ec2eb86b1146a2912297c3f91dde311c8d189ee828f088c109835506f60d6c2f8887d07f227a43e4907d028e34ec58143ab827208841118213062a08141aa837b06b60d7423088c3075627f414c876f0b661eec43383a90a5e1e3c48188f5089e23b41c98d4890cf04e43e4c31509091eee4638c508edf0d6c1aa82990a720dec1ae8bd91312121c24b83ad0346313c6a985f110cd0eae1ad8139044611841108213062a08141aa837b075610b42448d2d175a0eee1dd87ba885b068c3278d628757088c1108213062a0d541bd85f107561dbc24381a30c9e161c0168dee885714e41bd842c827304e418b414798a229943d088f682730d541bd8139131e1f240a385390b6641f40c58bd91acd051e3e4898f0272051c7ac835506b60d745da80ef01f610ac72580591eae35a40108c2b174510ae0a3813906aa0d741ad898f0f922ed4077842b04d62f0c8cd81331b9a05625dac1ed20ca3f6c8fe85df176a0ed4019805d012a2c025dac37b18252d4e7258cbb00ba2afc2128093012e246c1cd811123952afe7258cbb0851263e09c835506f61a8c3e4813906aa0d6c1dd8551131d10ae6d4842a931f04e4070814706aa0dec1ad835d0902263c55f8c0f07a609d44c38581019a2ed24c7c8051ac91f2609c835506f603fc082869f1b5210ac351c5390b6610b65ec83b88857160c1708990827303840a3835506f60d6c1ae85510be210ac83e82ef09022d4c09c853916aa1f243518c91131d04e683e855101c2120409c842d157f392c02c8f57101b35a45d1442d901a10b47f680c904e920365e1827482730dec0f690650bbe32d46358139101910ae1aa837b06ba03fc0f6882520ca10ac65a8c6b027220348a783f919f510ae5ec91d908563f023c9d041060203342144147828e0c5a24bc49720e21e4c7fc49899ab226223b7d07d0edd0eae5ec8abf096e0eaa3ffd19b04d5) (ReplayFast.packedGroup 6 0x3c0c1bd827d00562d540228317040a084c110918b0052436c58983af1a2a06841c185cb0ba2168459d404d86aa0d741ad802d027e012c781827d008a00141bd8ce707860c5c109822106860f045d690bb08ba109c1fb8021130e373c2e58665023a055475391551ac9012e81881ef06aa0d6c09f80e1067e0bbc11f813f05de0d540f78005028601646f3814d06b60d74725802d01c20c5419f80fb008a10341bd83c306862eb42138fa701b6441c33181c709ce012c2e5857f106e1c74867404b975a099c2e3804b1aca26341e6804c83df0d6c1ae81431c960d54016813f01c20c5419f800501f601141bd8ce7206214e41778b5503de0d9c2f890db160507be4fe842707ca17c43da8d150b160b4c2e54143862a050c0f78c2b05a907be0a1835506b600b409f80e1067e001407d837b05de07bc11fc53913fa2d546bd8709134a0e5c61b41ef87860d0c4c3414386aa0d741ad802d027e038418a833f000a03ec077804506f6339c1388539047e2c4c2f88b02808b00140a18059005a01148b18269062d050e1aa835d06b600b40228f03027e09f41d4800506f6050c14d815b02ae261c0f78707171a39d41e190ae85370ea41bd8ce70a720a6a022c35d027e0014016835506f60d6c070831501f602242a883a905de0efc02c83cf067e210c02283c3175a118c05484330b3624da1e7c3a906f6339c8b1853905a62f6454e8b33165246e21dfc3bf06ba0d6c00280fb0112038409f802d06aa0dec1d482ef067e210c4c383c3008b14e40228a9d009d0f0e7888ceb003e31da1dfc13f005a0d541bd835b19ce40c429c83a905372f640a4ca9d1a99051e59d81268287018c3c68152827f47d4002403d81fe122a012cdcf1aa1001601680251e060a6c01e845906b6050c0028ef5241e10941c583af04420c5a01ec35506b6051c0a180251e060524002837b06ba07b440283cf186a32d409f87b70312301401e8342853700140a3802d0776050c1d490d704460b520a1c025090904f64618bc1010d00166e4813d004a051c016835506f60d6c1ae80050292050c22c8d8d1e222eb20a1c149000a0a6c725837b1aca353461c8c090f96130c23b814300ee1ff214dc14906f6261c14d8f1100620f0c00f8c770a72104414c8205077d0a6e0fb8feb0112173c3dc800f1d69052647b8c51072e103a002c37b03da00144028c351a9632d409f8c9d072e1fa209ec48b004b0d740a4802d028e0c54020810d09020a6c37d802d028e0c540a48041021a0a6c1ad835d06aa01041c8837b081e129c00b801f1d16116429d81991212464c1d584251a4638d44ad86cd0c7e139c09e85cf0f6e45a42bf91dd004a2db45f683dd1a2500963e387d3004a1f3a253c0f500820e4432785f7081e0dec6318e83027a31dc29c882d018220a2086cc2b02190a6e0a4835d053612065678ba2853705240208147005a0d741aa829b1b7e0174049809705f20444741851d0b9e45a469284a70d22147c2bf91dd1a110a6e0a4835500820c540a3802d06f60d6c1ae8bc105aa09d434e8081003e3a2c6d4919303f62f5c20d8583229e14e45ec896f0536278438e404f8e16013c555440f8c162f648ec8c5116ee133484b4149862a00b40a48033178201720a4c31506ba120c8fe82d5028f00b41aa835b06ba339c0a383cf0292103c18b8465844608841d483af08570e2c0b3440f86ba0c540208acf06cd05261aa835d06b600b46738147079e14e45ec837b0292103c18b826910261c9a207cdc906b60d546738317040a104422c840f0845104654e84111afd0efe64a8a9d077e10465d38141186505266e4835b06aa339c1ae831517821c6c8fe829901c227f413a9041192a2a741df8ba71a2205248b98810879f14e45ec837b03da20145a884c519690efe3e8882910060e5459443bb806e36fc425805c828f120c0a384848707098c1df8670828f0d6c016835519ce14e41ae8315008203d48188bc10d3a051c02e823f0706008432785f10736453c83286c4875706e40f4853a867f23dc5ec833f097e25e4522433f91ee34d45ec4005800a476214dc53914b904e68cd8300805b00b41aa8139067d090e01883c68273090c09c82210446084c016835506b60eec1a1820506f634b414d43438f1e0ea219fc5b30855090e3e4813880f745ac7f6404b9a8a353c66f8c03191e33d4659804b00f504e6016835506f6090c351855102720d6c1aa83a9101a0c5a121c02d06aa0dec3518243005a0d6c1aa8dc9062e0cfc675801f07750cfe1bd80e109020a6e6a68d57079a3592121c02d06aa0dec3518139862e03fc082802d06b61a7c6d485830b760174607402d805a14e41ad835d06aa090c102822304420d0c177829b02720e441d790db075621ca09cc35506ba0d6c0168243040a088c1a1829b044204e48ed429b85de14e454e87bb008904e6121822306860bbc1aa802d06b614e41f28139022e17c46ee85710b16208a09cc24306aa0d6c09c802d05360d74102822306860f9419f837b0a722f642078433062a0f3c2f884111bba436c22d856b0c8d0cfe177853910e627c419f8ab9201d0f3e1aa837b027200b429c8bd90486103c1a18223062a17c42088ddd08b60f3a207cbad210a37b46ee842909fa1c8c29b43438f92090a19fc53917b21eec58a8b1906862c7214dc5390136))))) (q (q (q (q (ReplayFast.packedGroup 6 0x12242b08dbd0b01158638a86070346155a166c56122660b322b0c1390a720d54239c0050b321724109847309a6147663b83cd879a1dfa269c45908aa1dfc262cf311bfa0294247c51b0cb511ce109860708e6100463b44738b5216642e487150c8e03bc2e985151ab50cce8fc8c76859b04e400285390b320d5416685830b0236cc14683d900d71c542e983ff0a2e19c403580aa859b0d5400287150b320c5c07d80ef0b0600846d98dfd232e47bc2c085cf04d60f94223814d173e25ec4be8fa512e104e619985f502721f2419984c502720d74166831706aa041407a848f08e63f6434f86fb048209d45e183012246039a247c483189a12bc32743d781ea12121d9cb670f150b368fa8139866617cc19984c509a60d5419985f5098a04e454782cd040a15aa166c4c5027211cc1ae8561151e2ef44fe87710bc60c5c0708a9319120b340cc83b3098220621d9c58f194a0eca166cc8915262a3c2d9848f07520b342c783d71af10b36166853f0a7a293a247c9fd0bc61a84384871f0dd61cc435686bf0a3a15b42b7848f145d15be2f187090d5a2bc43b68add18fa27e22b6cb2715f22b0c43c90d9150d0b364fe85e319121c2463f86db059a163c2c891e714f9158609c8561066617d42628205151e15ae8808a928ac30ccc23985f502721dc41ae84c5062e03bc2b48f5f0ac115a611e826d05a70b4c10145618042313486d83e5151e27f42f187090db62a4c6448faf1722163c533451d94fe2b5c8f08ab482730d5419984c50272134e2fa9136827304e410982050a3a0ccc23984c50bea2c040548bd507ca27a42f187090e3e1b6c35f8a8f15160b0478e84d314a613cc5154139866611cc2a48b01047a09c4136805902711526120919b04d9147619984730a3a0c54109835d0a923e042abca7b0c8d152608f8157022e2c04193851f85c60b742c1451d866617d41ae8771098a0c5c0778f81189a0fe41ff8401004208f4101828d177a481c281869889fb3f9c13544f58bda41f2262c3550989133689183aa898b11cc2fc87110bc61a8480d8601137d130e3c584af847a1a7a256c1ed1e9632745a38fc0894f177c1fc8317042621f224bc5f91f821c5c2ea860103b21bbc2b089d288ef11145ea44738bde0cca218c5e30dbe1a842ea86010bfa1e1c2a489d5040a0bdc0ec442b995e28721dfcf6d20ce137a199c35506ba001429c83bf0bd6178c215842f08620f3c2f691f50de61fcc38f8477066630bc23987eb0a7a186223bc97509761f62239c33306161f7a218c43108cb17b40024431a26610aa217c0050c36103a215c0050a720efc21583d90223186c088442b877e3f0429c80050c020f3c30d83a916b21f6c4e8839313890ef62eb86010779103e27c800480fb108418b807d20d50efe1ae80050bd60d541df8005081e2a54208c5390c020f3c9008411136e17e41fc8bdd072237e47d390bb001a21f2208c9cb095a12fc4ee440f86aa0efc00285ed07bb178c1ee86010d421c445de85f887bb26e44d789b1135a26dc84489b4877f47d41aa83bf000a17ac1eac3d90bc60f54300870b0dc631843f98ee716ed0f667e083cf8bfe18044d943bf8a720d541df83f9090a040e081914e877f0d747af853906aa001462d85ed079e0efc07f84891d16068c1d680370c8e0b521dfc355079e0efc410848307220f5430083df14ea28fa1eac9b509961f7a1e7c5eb00090efe1aa85e30fee32842fc87110e261b7c34a83bf1c7630a41c88489229e0f944da89ad082a23521e6c5991c4217248cb801f23f10efe2f187110d4218044db41118a02316c26f85eb077e044403e90d10a550efe244891f1d160eb40528bc304a205f21dec8410fbe1dac4d743838bfe3f021b3c501211e11ca19fc3a9197605aa152cb1722ad0a6e8b4823a84fb17ec2ff8afa847f3c4426e849f088107363fc81cd10a5028e5c3843107b2028a0f7c5fb0ff2214c5218a31039a421a0f0c2031901068652b8daf11d1067e2c58b6882930e6482991e682872b944188ac5095e04fe5a08830827b12bc2d8411d87ba0f546c88dc51b0d02b60548250809b36ec0b5404b98462a746b84045892e48ca018c80116e500168188004805b11642148cd1024d001602280050bed00a679a8c250b910016022835506ba0d6c0168005027e00a413e837b1076012c1d4803100b2013429c8148809b0f0c5d68457009a172c7c08664809b0bc432085c70b1100c61d4898707b60784018845f05e2473a025c4f51eea116429d890903ce1414024c66519e501161aa835d06b600b409f802904fa0bbc1bd8ce70a7227f40248e4b008a11948c58dcf192a172c54e858b1a223d04735404586aa0d741bd802d000a04fc014835b04fa339c29c80450092392c18b8de71dea14d454e83a91e4a300c6a58f3f10c612ac42f404986aa0dec0168005027e00a41ae835b04fa011467385390aae094c02584652316261c6ee82a50ade363400c83bd04e62a7409e85690ce2300c5d38d111a8e33d46a7819f015a10bc024404b86aa0dec0168005027e00a413e831706b60d7418a80fb04e215bc4c383a908560d9a022c35b06aa339c29c835d09ea2a741d48d4c805304fc1ad835500963c0c177827d009a14e44fe8b550e121b6c0148d7b134a00ae1cb8b7680530d541ad804d027e0d7429c802d0096) (ReplayFast.packedGroup 6 0x3d432385ef02221dfc6d485608223044416443ada062059462d8317091208841d6416587fa03843128acf09fa00540b241498bfe18042eb8b1b138605244e646258bde0ff418a801507fa0d6c4749149020a189416a869f04ce36a414f4625803e2ff46d4869e87fb17bc1ad83170c4a088c1fe46259186005436243fd8c4a0ff2362c6450ff11a663ee87e506161a622bec9e711d2260c5288a0f144226f41608a3914ae179c2be46a394623da4510469d9bc2236234cc8031056205c405853d08d631ca348cc2502d51a0e1d48677a04e2a746bb466188421404366906b09ba19266368eac879b0f3462244d991d2214c4c18a0f146226f451c84d914ad19164748853141e260451042c983da0b22137c1ed0bca32745a24087918607dc7258087011209bc04a800d04a118fe4748853141e28e44de815f00ee2f921fec27f0912161c1d683fd1f8d189613f848903463a2c16646198bca1c2c3718a0f1f5a02d429f8b1e8c1718042fe89fa8343296c52581a114a1158e48880c11219157e0978fdb16f504c63678131036a1cb22abc17b036606fc39640b98172290a164c2c911d113f63d28dc882cb292c8138a51141e0594510429b9b9207843d290d707160a6a164c853141e0734164427f801e13f42ab85810b0609fc30a4557801e00342d685ab0526100c2c3427f9bfa0b741bc801f04fd00561ad80148a3b0ff42d58580835f139c4f5405d8082409c8fe85df10fa2c0420d841f07e60254052895b11da01740d744fd8c1e40a42c04497880643dc5d442cd8c9e0a6e14985ad0b0100568188015027317ac2f98004802b0d5400a40cf8ef20082016c0090b61009617c8126802b0b342fa8139019e0054166802d06ba009414d91f51fb10a6e22c91f50bde0a6c1d5445da13e0a5a218c3030f1500b609c80cf086241f477a913703c6079c3b88081005902fe05f802d05370be414d40bf810202fc14d44438a56102a218c0150bf210c438840cf859a17d401280cf23ea00543a384830722030440a43d7876e158a067c2cd0bea005428e89fd004a2a3c26084b714be236c54840258a3a321c00ac355019e00541108213004a0f5c199cf810b1100960678025002a04e41e1813904420d0c132816b08ba1c9a0f5c4591bf2157a067c355019d06be09691f30045033e00a8213019e06bc09c40cf859a17d41aa8139002a084c0f580cf004a0ccc13985d1018e44a2199c269204e2d0a067c355002a033c09c8213035f0c5424481a3035d00968fa80250a3a0b3400a813906aa08841098333062a06f62d88589023e037c193894d037a192419fc6650b050cce110824104c6045c18a81558ba216c459d812302ad009616685f5002a08841098139004a0d5407f84890197068c6634025802a0c5428e82cd06ba0054109813906aa032c2ce859b019e07ac1e18333067e01640128155024637645bf41559f02055432f8326867f2a84596433386ba3e041df90630aad07ae73d81af8cc231da067c355002a04e408b83c3075205aa065c583027200541aa80c39e66172a00ac2cd0bea005406782cd06aa0c5c061810501ea3e0425785888047146401140c3802a033c1ae8355062e14742ef89e9204e3f0200ac2cd0bea0052051d1f90b9100561668317002a041406784af062e005407a81051f0204e41aa833f0041005606782cd06ba0d5418b813923fa2b3c27e87e1002a00cc05185b90b05028e2e484431659005618b835506ba033c8fe8acf0a3a04e400a833313d217242cd86450add0056166831706ba033c084801506aa47f427e91490a3a04e472380a30b06032c273858b22322f0414f866511e6140c6d68cb081470b3418b835d019e04241aa8e47159e3acc27387e123fa13f428e85830b16409c6d680a3075614ec0618b2c814707ac48d907b00ba028a067c2cd062e03841ae83550a3a04e43b880ff01de10042fa84970b6216246b4823d04060a342ee8447167642ec22c8123068641f419384270bf20d8c1f287110d56182c067880f127e06ba305cac7153117762ee8c21075e108a2eec5cf20820d0c21445b180320ebc1e045899ad2008224bc51d06aa04e4166831706ba1dc407f80ef080227a424b8017003e08f42c491f90b6216022c4c5dd0b0216242cd81f28bbb40a42c444978a3a0d5409c82cd062e0d743b880ff01de3e0424b45b9a23209d224bc4fd0b06166c20089e9092e07cc2c485b1a23209b22c4c5330add07ce891852303e623ea2b7d07d1f81125e2cd858b229227a411a849722320a7c89a8fc0892f0384322907d092d13f66d98dfd232e13f419344019f02453c20083ff004208f4101828d077e0c9c7f381230ced15b601084010b0d15ae2c180710ec6008228ec5ef059b0d54166433f98ee0e2c24142cd827214e4166833f0ad600142cc85c9042614742f684d28a3b15ac109851d000915ae18a80050c0e16a42f685990b921c541ae85d30aae1b3c06f84db1d5e30b471c433f859a04e400285390b320d5418b835d067e04142c18db30d3d15862cc87150b02160c1aa8b670ba60ffc3c58517051a19c405592290b9d0cfe2f68acf23fa14e419f846509022afc16a44658b320ccc2e791970efd0cfe56787150b32181c2e985170a2a3acc338833f0b9d0b3609c80050a72166423282cd06aa03fc1ae83170b92)) (q (ReplayFast.packedGroup 6 0x462c1d7860b1a3a11d4408423b8476038408a8015006e40c417780b8847700dc08a80151e06288400a88c51496279c83e8942806f47d401b4115801601f47ba84590a66143428586710c1e173a086cddb0816258405485a30df100de005811521b601f411d83ab1fb600540868a4b14420e5c00a803703da073465e4037875e0034110803705a90eae03e800b090a0454081823f0906106c1dd81fa822b01f40868015022908ee03e800b01ce116405e83ab0b320be411d410d8016088c0ca810c80fb0d6c03e40b993ce1c2405c8724882712f48b9407d8bda01f418a807d040a0054818841302cb19841778164882701f41028015206212241c88661182901f603e831701c21cfc2099031002a189432286618c0226f2322c2ef0e121ab45188a431e362882312c00b002a186c0d040b98d5a1b1c2b0863f0c3202e4312463f90be218c78d886a8c4b2b2478d8ae88c332a5c54f8e03154d15864ec89df1e3627b2209c015082640c45258a5114620284510451f85de279c38486ad149628c48158a20882740c403e80ff0e7e081400a89e709120e4460a440f918a11fa1fdc5e713b22adc54b8a9f076e291c59f42f785de0b264f38165949637840a2407d8bde17b403e41459e3a294209dccf10a7a294203ec01500fa07b40e6814480fb005403e80e7022901f62f6800b04463bdc00a807d14b604ec474800b04463bdc00a81ed204e0594305831701c2228430585e70e3e1ba40ea8ad913be41b456f41658446177c18b413b802a409c11182f7027501f600582231dee005403e89e702ca295c3fc898314a226f4510912701ca1a8c18585410bce3de20b2c00b04463bdc6e4831723fa21f4917841b0a76256c6e68de704d505164128cca822b1fe451884b913ce292c3fc898314a228c44de8a390bca14f408a83b706163afa09dc1ed14b6279c5d588a081cf140421080e70366137a072c8530ff20394510400b86ba002a094c18b0b662f2409d814518f225dc666400b86aa002a065c51f077d01ae76381291559002e005806b011317d4002406b80160054164835b02ca1dc404480cb00d62a74177856101de103c1fd82052316104c62643fb881e05942b080ef002a032c0058005059201ac3b88619048208f454e83a917060c948a78f5f00420fec2de85c917322a741d48b830b962f04338879b08c518660058005002a0b240b280cb00d62a741d4840f170615848a78f5f0c320c9c7638fe70246137c135843d0ce118661df82e305ae172a207c165002a002c16480cb00d608e420781650ac203bc00580050592032c3b8835b080215240c383bf04e215ae7f383268ac3005400582c902ca032c035856089fb0b8c2e54413847210ec34e841280d71dc41118f0301de01aa065c2c9001603fc06541658016005411c84fd204e05941d48a9d0ad6038456783c51ada45cc2baca97076e2ada2b5c4fd001600540b2856184720c5c207c205081d05960b284fd859213f48188d08882729e4436890d15aa2c442098077076e2fd227ec2c90016032e18b80cb0912088c02242c9801600142fa82c9001600542b0822309f9158600a82c90016154427ec56109f9133626685328ac3292c4f485e50abe1a84375839515022a0c3368a6c89fb13f4525455f9512236c59144fd93d2013e2f2804e88e741f457e42c98592036c1ad9149002a18fa216c59b0b910b260058317002a40c4164820513d2292c54e8de2881f0bbc3858d5d0dc63fa478e8a4a875b179473242c98016032c18a800b000a0d6c16480cb020a03fc07a84af198e120a166c4f313d50b2600580cb0537041400280ff06b60a6c1098187160202548cd9128853700141ad869f030f08f41208b0081970d6c81883170426088424480cb085905262ea8148810f2f44055400b8bda002c00a90311496182c30c406b8aa6453c86b864e80170d6c2f781870016021c07780fb0536166423985830ad636a4146806b0b010a6e0c3800b010e03bc07f80fb002a13e402582231b92435c917829a83470c2c2934187802a002c04380fb01fe03bc0c380db22920ea40c2ca9d18160b2464b8185197e054434883da830f37241d690d70599021e2f78087030e3c0c0d182ef002a182c1ad83a9153a103c83e8317040a462c68e881108ea104e3b78b14881f002c04381871e0600540d18a9d0752103c1ad85011ee20c5c102918b09ba0f9421d84fd13921b943538a0f0826111c29585c903ce077c32944fd962a27cc4868ad5162209e41db8d1a881f005404381871e06068c207804a8347011424441878ac2021e2f780872062068c0058015030e012a217ca4b14a2283c5188a43211228820c4cad9156e12a4582404b875241f4230804a810f002c0c3842f0016068c818835b002a021a0c3c35b08e60c5a043ca9d0752021c61d8c0b059206240c38cbf192e077c0bd42c990e2218c42f80a110d9068e781835b062e084c11084890346193c088c5870b0216b4798400b8bde002c00a84fd06b603848a482c880170d6c08880150c1613f40f684851fb63c0c52586990c8a392c044800b0abd13f627e81110cc113f62f784fc8ac30d6c00a84d889fb00541ad811109b10ff61db8574875b37245fe838b0b0d04460888165002a1a0a0b2c2231b92206c18b411182ca0d6c00a8c5b1ebe40c41d680e12292) (ReplayFast.packedGroup 6 0x23e27c84850a3e019e1e78aba80470c5c01b8005043208ac011806708b2059c0a180bf0a0214ac1f8808f09bd02fe05f810c8287116400e838b192a393c740834480cf12140de8067025f14e426c408f83ce21341b54067800a121411582190b3211942c1801d045a050c32d8095014a46dc74c81330a62054a011c005062e3fbc17e812f02f6061c5c08ba51c96019c74c808f012a024c04b845b0886008a0c3c17b090a061c0dec5010919061e29c857c82f700142428f13037a3c4c17e8fef030e071c2a78ba5083e019c74c8a5b11d2024c173817b06720af20e3c4852455061e24283cf05960cc41428972825f00140c38485062e3c4c09781bd8c363c22097c3171e260f9400284850a9e0e440de88b3115e12ac09741bd879e482416541b982561dfa0d7c2bb116e22cc25488ae834f3b1c27141a39d4e19ca0aac5990b0616040a183ff02a906868d78404830f14e44524155812a118c8db41439e62262c149413f876e482a09cc5991c4217248c68e67019a463c24741318b3223bc1e6412f916a22bc41a8d3f111d04a64f38a3914962294474898314a228c44de846f0bca08240d140e78bfe180446b408993ce28e45108853146226f452182c10bce069a037cead20d500de002806f006e039c2428088822f446c244411587f23c4a044cfdb065e0ef47e0406f80de005c004806d011e0264031824d03d238dc5ba873b11061ce2026c2e70ccd00de18b804d006e0222067c5990432160c067851d09890226002806b000a08140448fdb13c60cba044c0050111042644382bc81cb2ff4814822d1842185201bc005006e01ac00283c323d632e40fd8dbd188900de002810901ca00dc0354109a3562612072c2051e0a09bc1ea82c8806f00147f780e523da04bc01b80351fca2ff201bc2fd03da0ed45d287c3006e1fe434587c081cb00141158f1317fa121c1168496809b0014035804d000a0c5c4c28d690a3a459c789404d809a0014035c539065d01768138ab2809b0174002831700d603941178035008600ec13f804d085103960028317011308ac04440cf88ca02fe269877f236e3cc2044cf130a9e10ec6de806103f501ae002800d03fe161c2c1860f00d6409c0308ab280d736f4299405d800a0c5c02e806b00fb08bc021848a80d70c5c311848707420f34098855701bd017600283171fde0814006801b03fe0864097877f0b0e0bf421d8061174a239c4cb848907223f0c15f40058272001201ccba10f7a289201bc5ff0c021f8a002c3550009008e3268424802b3f6c3928bab0d7a26544058a97154e126454f400b8bce2cf4467880a800b0d7401b80050bea01ac18a806b01c201740118039006e00141ad80150472002c2a882ef011241f4384871f0d5a1afc2b0863f00fa03bc07d80bf162608f4101810908b902fe5d5861880fb08e4177807c81130d6c005808901f602fa035c05d0046002c01c8037000a0d6c00a8239062e3c0c109822105de02fc83e80cf01ca2c4c0358bb881cb1c7c6d587d52122387c22385c922d20204093843f1f69033e11c82ef017e01f60f7813e80bb01f418a807d0046002c01c8037000a0d6c00a855105de017407780fb080216c406d8589003e08f4101828d0bba116485d80cf167641f428c87d51fce379c0e38be906c61c7443d405d804600e42a8803700fa0d6c00580150bbe02240f6907d00b902262408d0c80fb008c0058039006e00141ad8015062e3c0c1098221068616c42c4807d037a0904131811702a901f60f5852f204e14643ea80e5187d008e01180370111008e3e4807d006e00141ad803900160c6418b810501fe0454094869f04820c9401190db1ebe1e2a011c25301b6050c2e48459217607b44128022828745a42de85b9024e029c1b64129847a117208ac0ff020a1bec5a9407d806e00141ad800b090a03d408280ff0666084c257405d8a321f540e68cc8809f098c72e4039806e00142fa807d062a045401c8037000a005402e835b0ad20a6411c8a4b031616cc0278ab91a5500e601b8005022a01f400a805d06b6002c0a190db007203bc07d81290f2e0082094c23d05a6080c13581099c5615aa01cc18b0b6608e48fe9027053204fc5b28ced1a52042401c8033183204a415187d0821304240d78e46828700dc08a807d01c2005402e835b0472036c2a98391225a0fec384871f0d5a1ba4207842a822b01f418a800b00fa041407f8037000a045486d8f5f0985045603e80db006e0014005810501fe005402e818b0b660d6c34f8ca7047a36cc695832307724664218407d80ba0d6c00a83170446068202ec037000a17d40058037000a0d6c00a807d0536017408a80ef01f63e040c38d690c8e15241a1879304d9045617780e10472177c52d87090e3e050c3568dab101240fc3518cc080bb00dc03e829b001600141ad8319002a094c1118dc913763e041c883a500ba061c07781e10b120a3408a85df01c2036c1fd8472822b061c08a80a717aa106c0dc41158c9a3b8419389770a7501f61ad800b094e01f400a83170446081417b407d806e0c5c24482230722081400a8d5c806f0d6c2f785ed05aa038400a807d001608ec303860b022a00dc83e9031144247fc52543ab8a2e05c426f42d5802a045401b807d001608ec3038f0314420bbc52590db20fa0c5c1cb82050442))) (q (q (ReplayFast.packedGroup 6 0x28242a88349079a0a6400585e3149a17ec35087111452406c3d38a8f0e7e1fc21e6c3cd053215441a483db87b60f762f78a4c87b70f3c51443d98bf627d21e6c5510692402214cc3cd05321cfc2a88349079a00141eac89d06761fc21e6c551069217d480442998aa20d2414c8a18876b000c1b041bd89e606f21a4c3490bde0ed41e68a0714220f3e25b901a879b17d41a443cb8fde24aa1ddc3b71ad90ed61a483bb0bea17bc1da8a32878720cc3db43bd873211fa1ddc3490be617d42fd88db076a28aa1dcc05901550d261a483b38262424a1a4c00524620d241a2c34512910d261a4800524620ecc88985ed075e0ed625b82ee8767001490292310bc617ec35087250dfa1a9c29c839504fd0ebe493832d12e90db659883cb1c490d2600292310a720d2488985a90bd642d442e85ff11b50d260029231065614e42f185fb069245f42cb919f1d9e22b488383e51782213c223866306da429c1cc872e86db077c631807b23490d26002885d0bf6236c9184345898e0bba1a1c5fb0e110ce629e86db0dc2415478e433780ee0fa460843338a7a08343008cf086470e546f142f7841a255a177c3951f650b9e2378c5c85ab17f457a42d38bca3122167cf750d0d07662f28526808f17fc02341bd88de2f9a022c1bd008a0762164c3ff02d90b060fb8feb0ba10af626090e4857712dc131429ba2460b3a14cc4c1072607ba142c64f09b909fe7c5816521fd09be44f8337125d08b62fd85fd0459098e7e0901b0bfa296212ed01b03b509363ae83370ea108ee1db8c0c845b12dc570422b82ea15e2111c58717b6160a110cca9202d084e8a0893283df178c809817b8d5605ea0f5cb631f8107a6147833e83c3455c24284830716251a0ecc1bd0911071e85e8aac82d71c5c30e87110d2a05aa0deccd7128d06e61fc8b6905122f5422280a709c1069e5b4860f1ddd068631387d6833306fc055418783be079c332415782b6055c0da8132830b0fe45b48bd50b7610e4093417b98aa1a820b5c6f723d205961f2858b0b0105562608128829346342e7414380160014453800b06761fea09cc4c11fad04c60058131000a1b0c8fa893d025104c6002802e825f165c2e59107127622b2094c895066225ca02ec05d1149045e43f8744822b440452b410d9f020222084c0931e5104160f6919d1995002e2f7800a820747ec7f5853a81f73c4475a858481eb05ac75c83da80170d5400540e58d860cba02ec05d14b5033e1f980aa817f03bc07d80208173283c52b83e91471023e5d288a4811316b42d580aa80df0c2c1a4400b86ba002a035c0351749002e2f6800a80bb0b9c474404d88da288201bc27707ca161a005c5eb0015008e13c8be080170d6c005401582be22d2005c00b009a008c0708015148628c44de8a210bce3d9c78d4015977a3f0430081d9135d002e011800501fe0cbc011804d0016040c00a80370a72181c58b403781fe07b48328005062a3bdc2a988251ca20e7c0d081b90ba618443d9401581fe001400a832f01fe09bc00282fd020614e41fc803700ba08146d084ac80bb00140678c1e806f07b48ce80371146226c4498b472215005600280ff00d63d7c1d982190aa1002e00a800b009a02240028138802b002c0268023000a03fc09c806a8017013401180e100ba002c1778015011e02e200ac2ef029215bc05c400b80ba0134011800b01de005403780898a720222037cf811ad22a8a00ac05d009a022402e85390aa23c24088400b80ba013401180e120ca3f6c03789e700160052037c05d009a3f6c1ec405d809a008c00280ff00ba0f54197405d8046013407a80ff000a394455281fb137601aa026c0230e82008c02e80ff01c20014026853913ca2884165806789560752026c0050046013402e80ff00ce03ec1a1806f1c9e42ec538406f8046017407d80ff000a01340338d69078a0d0c214845b00be05aa033c0db22920ea4033818480bb008c18a804d004600140378acf0902394402e406f8046001403780bf1cba23bc0b3918d2082166447f40bf800a0bf40358023020a01bc0cc8023000a394405f8b97019f04ac82e8582817f394483288e704b901be002806f079a01aa037c023000a01ac17e90651ca201bc21d81fb086647e432e801f076a093460f87be80df394417e90650b0e160409585ab1e6a307c0fd865d076a1efa026c023062a154201bc037099612cc3e04037916212ec3e14023862e008c01b804d040a01bc0b2808f800a10446d08fc080df0f74217404d800a47b41028063009a1224626839107f214e43058c14809b0814026812880c7001408b404d857e36847a5403780460c5c01b800504560134242806f20fa2dac0318ec7011e137c05f81a3021102fe7278e8102b5023e83e918b000a0af429c8a3911d226f452b815f179d01be2cc80cf16d20552026c023062e081401b800500de21fc04788a50112045452d88e914a226f40268a56811f14e408a8da107b101be0378317006e00142428b6b1e12069a037c317000a08ac0978f13245a46ac0724023862e001401191ed011e02fc22c810d00de14aa086c131017902fe18b8023011e00144c291ed017e16a40d08c4c817f0c5c011808f026204ba047c005130a3fbc17e808f017e121430d8539114a2e9472590371d32116c21440bf840a121428f913313c5) (ReplayFast.packedGroup 6 0xcec39e402d8056002400b814d0a860344117824d0e7e00b414c40d18a8605340158009002e001411980d10bea01b43aa807105323dd466d8bef096e1dea068c00500561e047af8567029a00ac2f2846306e60342177c95512610ace1068062846b0834116cde3119a018a10ec0cd0156115c17f40638bca0fea015c5f500c6001410e833b0056050c2fd889709763f0210ec02b00c617d40a183cf0fd5018e2fa802b13ae018a0dcc6df20ae23347e74063a03606e2015c5f50056018c89985f90e22053410e822d04123d2a116cfa911b9087600580051f82406c30083551121018e8fa802b80c6053489985f30bf21c4436f86ab043a00ac497421d845a0e5c10e854c805700ac492422d9436441446e421d843a151a031c22d01f2018c0a6823504f711644238ef51212079c093866f090a0d840a5909c846b368c2fc8ee717b908b611a9177029a12dc1168f4a846b053407c8063046a211c11e85f304f60ac410285ef1dce102a158c23f090909ee11e814d090a10d42418391047e08140ff854d23ba1b7437186df0da21c5c37e85f9227212dc5158a2f145a47941e8853d1c4908fe13682711bd6016475e8326846b368c2f985f90e2217947a582350bde118a11ac14d047e09ec106892f125608d4493427b91ca237c4708235876e2d7c345422d8a862192110c44f1931018e031822c843b176c106831108fa2372031c14d0a86018c0a682990a8607c61a4848280c71cfc07f8062829b0d6c0a641e59c9e3a640638428829b000c0a641a1847a0844136414d829a06842f58464834306840a681f10a7a275c0f2814d217e0bd472e87e7072a42620f2c14d13ae07c429e827b0bf21c4438b86df0dde18745bb836d037317bc8a941a18be605340d083cb0bf21c4435581e517f240ac0dc41e5879607c40d085f90e221b7c29e8fad0fce0c0c1e28d83076e06e61af81ed1092332a0d0c4c7079505362f98003029a09bc8bb81a1005212dc87c414d86be06e40d082f51cba0a64102845b0372068417a8e5d0532174422b85cb0a860d5c15282b10bde16f48bc8827048212140a6832683430d7c0d09177096e17e438886ab03ca09bc1db8221060648420f2c299040a08d20d0c135053a094c0f2840d043a01b403983c1084a0e44223877b096e305c2fc81a116f108760f2821d226617bc2fc87170dde18741598fb30a8a0e5c5118a1b06da287a159d023144610ac50f421d8bde0c0c1e2879f047a084403a826d0b660b942418391043a12dc4e08f2f149d08765168faf0dbe1bf451789230b85079614c8211043a0794116c299040a44cc42b8fc283cb0a6410285e5090a120c07883910c9e153437186db0e2e17bc2fc81e5051208b438441e58bca150c15281e50e1506e600182b30372093417a85d1088e3d7c3c0877b19321df2159c1b91b463d642174221a05642da0dcc1b9214245dc25985f90e221aac2f28221056642dc78d8f4b062238ec1ab891c856706e4850917709660acc2fc870f1b5617bc0ed83210c1a162c1b1820f1fbe1a4c8618021023e2faa159c2ef203106e60dc8bbd0bf21c442f28b630d4106e61af81b8846b17e438886df1e3a0e3450541b99b4617bc2fc87110dbe06e47718da30bf21c5c3778439145a08d41eb8a4e837317bc21881b905ea0acc77c83f91dde0d5c62781711236468c2e642b3886206e417a82b304da08f442342b38bde368c2fc87110d821b7c218820504220acc0328693023e037c244815d0722152c2ed853d14a62df426a8a36837317bc2188da30886120c1c891830372296452a83cd149d110e6d185ef088510e66d185f908721c3a232d15313ae406a231c1e50d4111760f9896088b744cc7a5444383ca33521fbc39b1fbe0fdc5ce44398d6a36ac6d18a59148228b4527860d09de0edc1b1911709390ace56d839b07ee0acc21342b18562120c82d85868863368c217c299040a3d2a215ca1b12a2284a20fc399143510462418203072209dc839440b9bc607962fd85ff14750776064836a809307740f2819b084a01cc1f98048880311dc2c043fb8e12416467843cd8bf21c5c30e86ef0e221b7c29e836d16ed0d9e28a875e82ab3f7c2c18291004100f60aa802f00160fec4a484c702aa00bc005803d07f625241e692050a7217b41d7868b0bf23ecc2ff871707220d9a1e6c00b0a72181c1e64367a16a18741b343fb82aa00bc00584010bda0fea200c03d0a720554017861b00160f361c190b4805f00bc002911282ab0f3400286c323ea17ec66781550bf10f3680d83cd07f712dc1d743cd879a17ec24183910be20f7c42e43cd9dd6406a0d1cef5034624221d1c2571e31067e0cf870286cf37e4223819f0b810ad622c83f9084a0ad48ee43238a7a011a073c3a31bf103462f286a111c6034410680e682cb451c0b28f9c807b00f41918005068b34f44b84139872e04e201ec3230016001414c82050d8600bc2fd8de307220e6401e81288647412c1a2832d0646444c14c820506ce17ac2da853d19e218041ab896c86cf40941a28299065a0c8c88988c3079a232a1a2c34506461d7484991130a720a6410283fb043a08442f585b50a7a33c42ff86011ad60d9c48e43fba04a0c8c14c9113118623041e6c0770bd608142da853d166e33c21a4ce8b20710c8e2fd8299040a0c8a14cc5510692)) (q (ReplayFast.packedGroup 6 0x3ce8a98a510bca296c079810308961f9a03ad1530bca296c2c78b9113d60f9427384f3242d0116474835f008a19b422c807481c70024002802b14ae29448a98a3114b616cc0718009000a00ac52d8a510b2628c405a81450fce45d41e38386828b164c29e8f94823311641fc82b5032e0d82080c02b000a454c004810101c728e427980e2820300ac00291530b2214f40798f950fcd03ce8a98eef09ce038e1db8734816b02d407985f500563f6c0048005146228841ac810b01c62ce40ea40f3801200ac0a280b58bea00ac00280090be603cc05a800d00360d6416d40f38bde040205aca3114a2290c07987e7072a369405a40f3946229441db882501e60c0c0f683c5039a330a080c0090be6294411c85e5023103ce181810101e505164028a21137a18043d0402b805600243cb402b8bde00aa03ac4a50dd500b61cb802d00ea0512015c1e106ae17d40158009144206841cb80758bca071c2fd819d00ea245a108c4ab07d907862f781e083e3179482281c712c50786004802b144208e42fa800503c2252c25587a083c300240158a21072e08e40e3c5e51bc61c2418886db0d5a28520d8c46b0956257a0d0c005126906162358ae6829b17ec4444075841a01d20a3c60111b505162fd896a80cb0194656411d807642ea081c5fb0b2231fa07ec6b310f5033e8de81d4810f0e5c510407588ea17542eb894f0a950196875821a80c712f423584ef1c1d01662a1841f036100ae0328005005603e402c88471dea08f413d82f5042209ac0a8848480b30194015800901f217bc2a185f500c60d5c17a82a5010e0164120824500ea469427385cb0b1608e42f289eb0abd016617a854304e60164242408788ae2fcc2e740638012019401580630a8603e408180050bde1794242848306920bdc043826702a214ec29a844709ce0e440678c4b13d5033e43d89171f422a22043c08704ea0be433884570c5214ca043c1230f3501d6291808680c7150c002848500b2120c1a4827080b317d42f780f9000a01640a88deb0a6a14ec19381c508ae033c291402b801200ac03185ef0606211c0a285f5047a08441af80050be616cc0c583c51b0e365c13884851bd6104463d849315bd018e2f7800900ca00ac2f985e50a860d7c24280fd01e201d403184830722193c08e814704fa1c94350904501821a9c37e8a81164209fc58f414784820a943658b6f09fe02ac1928c92823b00142a1826d04e6081402c8deb064e033c13e8de2819f0a9436584ff06dd01d6745848280c70b942a185e509060e44327806304fa4114540915b1641018e15286cb16de13fc176402b80ca002403a85ef01f217cc423823d090a038400282b1040a033c13980591bd6120c1938391005609f4031402ba2ea06141b7802a819f211c00280f9047a17cc15882050bea0b945e18269019e0a6c18082d90152466c241852303160e446cc8ec91325033e8ba81850906372c0c58d97023a2f2a03ac5ef001201942f9848501f200142a180cf054a120c58b86cb00ea0d245b784ff047e09d412083b8819f09f400b4075800a120c365834909fe08fc19282670d2e0562032c5ef019e051c24285f300ea01942fa80f101fa03e4004814d0faa43a42f28a5714a21c7c6d5891314b9053617a8357000a2c4c108823d04d637ac101832705060efa0a3c5ef019e12142f9807500ca17d407880fd01f200242d9818b06ae051c5898211047a0684157820280cb17d41fb806480eb17d406780f9090a17cc004807506ae17940a6807506ae078203ac0650bea17941ab8c5b053e071c4f388da80cb03c4349806500e905360e383950299071e5368a7310b2271c53784e905cd053630585e5208a29420a3c519133905161088074819f17bc0f880f9000a00242f285f30bea05140a6851904fa121407080fd019e1c2c37181c702da476c14c80fd23b60e6c349823d040609c41b8828b00b2051a0e3c27d0bca1c2433d87d505fe24d49018a03156227aa067c48501e203f40a281f10be617d40e381550b36033c1fb8692819f08f41b88bff067e199414780cf0b01071e07c82ee829b07c40a2800901f217cc2fa8005090a03f400981c7035a053448d839b07ea0aac21341c78bca43a438586e301e203f42fa8b13047a120c1c888d9038e0814052829685ff24d410688e8829b001483b81ad0042246c11e8371155a468c5d9812680273bbc5b491dd1df2246c0df8012828b07c400480f90be617d400282ff028a03842f2827d00c61c7c1028dab029a241c48b891511fa43bc4874145801203e40f882ff0be617d400285190bca09f43ea870b18861b8c0a282050622053446442ff8be6061400290e906410bbe002836083e317bc0f8402b8182150c015856280c7179438586e31e3a018c4b14017805a005c2f2870b0dc600b478e82ef072a23c214fc29f16090bde2fd887b12d6245c17b8a8883e300242f98543000a07c400282ff06433b9c01642ff8bf62d244b5820d122d00b62f2802d208a243a177c20d0a8a3eb44a0429f95da2a0456c8449184d0a6610280050a860e4481c85f303fe161c46c414d8a321f54677820d12d625a44ac8963089e37da068ceef07f21002016c5e512aa41144b1402b8c160bba00bc395150100260a6802b005a034414c85430012005c117806d00e2468414f42998e96) (ReplayFast.packedGroup 6 0x245258085246a454c51c84eb04fa17a443487f880c30bf402e8035969e2d347874017802e00d42fa8da3203617bc522405fa0362b4c5838fc1076e17f45ae89bb161500d65218017806a17bc2f985f5098e178c22785bf0bf21c5c30e85c10b16005c80d8fc104c6294c51989bb16d20edc2308b5a806b17bc01a40458b1a295a021c009149500d62f98035007f17a449a403594a229742278102805b14a470f86d70bf6175c35c8b231c1e2b92015cf5121e5005e22780171466309c51d4023a25a153a00bc44f0bf6040c4d08e1e802b08cc81c803e801300243cb85f50be600ac1ad801500560c5400a802b06ba002c00b8009006a01f401185cb057200b2011c017002a00ac0058045006a002403e8043004602544528eab1d322e92016c543002e00ac0058045002a47b41aa8035001201f401180a904720d744c282050bca12140168c4d080a32541c8869c805b01f4102802d08b23ed2021c1fd177d00d6015801500c2011400b8009006a441c005835500be08e41028def090a01d401d8043192a00b203ac543130a08145e68587030e166c03a91dd005901d622e8402806b002400b802b00160d7400a835500be15cc2a191ed040a017417e807518622e947258035180208c47f28bcd03ea264468782e3014a34bc0bb82811919017e0fe8be2802b0184022802b0016005c00490b306b6005403e8023012a02fc452805f172d02fe1238bbe8047008c2e585bd088a3eea011d18d1276306a00ac06100560c5c077835b21661cfc1aa835d008a002c00b80090a86039c079801514f6032c62683ff07f202fc19383b1051a25dc09180ab0a6a14ec54e80cd0c76017469b401581b6045400f828d002a008c8a483b10232061c2cd81f3153a14cc6058cbf192e24ec60f82c4823324dc2e5918d0805008e011890903e6448c17d85ca802b017417e8c1f191a20d400a888e822b16246fe919705260c9c05280a905be25dc29185cb03ad03ce015804500c2039c859831701de0d6c1aa800b0b06161c101843b0c9e10fc0108589071e07cc079809505c6167419389771e3d03ce58081870a69039e0158061062e0d6c39f835d008a002c00b80090a863d1c5f18583003e091c8ea8ba301ce452454e81191a3e302c15188e881cf32548208e5c80d71f14035883480c317cc2fa806100560d6c004801711d22294104811480fb017417e805880c300ac1ad8009002e00ac0308315114a394403e8b97002e0024015800b06aa0c5472888e9114a08241238b9304c233747338e01232239a47de812d195633845f88c8503a2315a03ecbe3172d01860158009062e0814030811480d722cc09e88ae80c3002400b802b06b60c5c2a191ed040a0d54022800b00ea0184035807d001a07f45e6859d01ce4464813890a81cf039c8a58f6d0a6d039e3908327036a070c29b407d845e00ec0218c950ced01ae17e80e7045e2f8c035406180560c5c00b854306b647b41aa800b00fa00340fe8061174a399c8c8872081cf00340fe8bcd174a16ec71b40758472039a022c02b06b617cc0158009008a081407940458bea00ac03a80090e7e0c5c070800b06aa08e400b88a511d208242f9804480eb17d403a40f380160d5411c813a81cf34c445d407580560d74015800b00121794073823900e9039e1aa802a80eb1fe45218a5d1462073425a908680b316cc0c58d42808b179467887090bb614f43568ab7031211ea015c0090f2e17bc00489350012005c073805901f228840ed85fb0056011480c402b80b201d40738d050055039e004801703b603cc51085fb01cd03ce079802b00ea002400b885303b617ec2f2854306ae1e642fa82a51c6228e463e89bc8057002400b81db0056296a073c397038d00ae00480e7005604062f98a5081e7002400b88e910a6076c2fd810101e6288208cca9d0752338a043c6650b9101d600489350bde021c1af808706ae002400b8853010e428408c814500ea000c7184075937a01d451041458012005c08c81db0bf608b208cc20b1149021e00489350bde005c0ed81010bf60024474808712a9040600b81db001223a42fd823481e703a41594075861201d2073c01700122292071c835115e06bc0c288b2816b17ec2ec8b0f15ca2b1443d807589521aca02cc017217d01161cc81c68057164419c86ff0b86096c1d14017800a00ac7db8016805b378c678853d00b1008e04b83f308a6049a00bc0230bda002401580170be600148a9800514420e5c2fd81f0804717bc0048005005617cc5288a31002e28848a9802314ae3ec478b866c804700ac0029153001217cc5288a31002e28840118a3909e6409c1db92208047002401580b5000a005c51080230be6454c2fd8a5111b600b415a87e6804717bc03a40178bea17bc0118009000a00ac51880b50bca454c2f98a5100ea005c52b8593008a00148a98593000a06b427386090e661b84336401786ae150c1ac801708b2039c2664017800a454c2fd801680eb17cc0048a3101c6002452d810114a1008e05a802b001217cc2f78005146229442f2915301e6295c2c98023008b0b3451c4023800a295c03a91530b2626f42a18023008903ce0029153146229444de80f3147213cc08c81470fce1164266845900923bd208cd1530bca296c2c889ea81e7001452889bd0c0203cc46d81190fcd)))) (q (q (q (ReplayFast.packedGroup 6 0x10c6208bc702821efa027c8a51106214a011c0010026002c0118485062e0d540028b6b0246047c7638623155a153c005907d073a2a6c80d8b8a8047000400984851fb607b418b821906aa002c1ad800523d6008c5df8105172a399c15c91910e420c9c3c183c310a5008e8f582fd004604145ca808b0495004e00480010026002c1aa83d914962a3c7e040439a8209845e34013800247d4002800907aa292a000c5f30bea17bc000804f008603bc03180e70956036c1db80091f7e004c0ed805900d240641c98dff0e56034a034c3b701ce12ac4b084e71f961aec377866d202e01a40658c9480b3013c02184ab01b60edc02c90190726034c6ff844709ce14ca02cc059009e079c0ef804303b612ac06d84591212139c7e586bb0dde19b480b91b70cca19bc2c040018086018c07380db01de00247df80c50a9e0e4404184ab0001018e004805900863efc0098e4d19ed00062c8846b076e37a46ff80d30d5e1aa427b84510d361bbc6d586b507c2159480f80010935013e009835f0026000c2f9804f0086038c07780db0bde039c23590a103b6018c36c86b70e321aac2fc91bd08f5013e2f985ef009e004c7268043009e428407781db09de036c1db80e300263dec80c84491ffa1cdc36b86d306c61ae46d5849d1226044c80b89cf064d03be8bb8a3081cf42dc51040e3a142368c2588a30807f178c01f40db84de2942062c21314b5022e04a80a908ce022c1324061889e18da02cc043217d013e02180091f7d010e009800300263c1c00483dd001228a402784b70085013e2fd89ab1cb2010a01ac4e90c6d00c62ff852c802717d42f78013006245dc25b825c806300c400980350bde30ac67b8039a266406c51180f703dd00d6009800907b500c62f7801322a6406c2fa89d6802717bc2fa8013009e00d40ed8a310bf600c407c90192042288439286b121c500c60278043002602142f98a5b03b628c42fd805d00fa3dec8108a21095600c42238f0e8063017417e80310722211451c805907f245ba01ac04f217d004e2f785f3002500c62aa81e50071004e2fa804f0026010c85f8a3110a623a401880350a76111c22c901900c228841c990e321ba2dc2030c45708be116422389290a6a048c31d8523090a120c070836107220e7c18281e902ba1fd201dce67231a148a01ac53b088e018452d4031809e004c02190bf03b617ec42988e9006a00c42238459203200ec81087ed144100ee0f381df08ae02ac298836106de07a490c803b23920c9c0a58484807747cc24240318086004c02790bf006a079c0ef8a3110a623a401d91fb203201dc2e8918d231e18d41938dd902960f1c0188485035100ee0f381df024e03148c6918f0c6a190401d8326818b079c09381df0b9e40bc32f8bfb030e0c9c319803b823e0d842998fd506a500d617e805d14b600ec2238034807723a402e82fd03ce214c01d91fb203201dc600403b8076008c214808ba35207ea040c0c5235100ee040803b0aa1013e2fa85ef0be6010c04580db0026008c04280e3009e2884073894b128225ac23584ab0bf643b2073d0211442021407388fd15ca29b443185fb072601dc074872521563ffc35883e502ba138c20740e7944202142a8820501ce17ec2ec819d01f9039e255817e809f33a40b388ef0aa2061c2cd83f9009e1172071ca3114a2409c87c408b8be6022c49a40cb872237fa045c5ef01c6036c0098a5b14a228c4810808b01950346220843b09b9022e292902101ce078c03e8181026a094c18c833d14ba0edc34085910ca20b340458a3901a23312073ca2113b62974429846b0bf62b9a071c5ef01b640848a98a3114b628845288591059a28e42fd846b204e0edc07190ed0fcd038e071807d8876309403e40e39b0a034606885b281b7010c06d85f3004628c42f78f7b185605a43cf8a51076e23a43fc84b90fce021491a82c100ee303206dc9350be617bc0218f7b0bd2032e5288a5d14b6283c2fd80ca819f443c29a40cb8b22411a05ace4b03ee230c13a405f8bfe13a47c4401380be17b400480b5002628f402f85eb1b46008c5138d83076e28fa02fc5f5002602d46d185f300bd02fe6158195170902d600984c703d501f689684228027290c2f789350bea004c03e8043010a094c4298335063204042f481db1c621c342fd8795076e13bc3508f8713d61c7435b81cf03960b442ca8e0f08e2127203ac03b1e9d004e49a85ef0025005e2308d7c802717a400b8009002622f445c808500ea17d445f85fb01c501d62fa8009117222fc459802d1ef622a2016c4b108920532009c075005a17d42f98043002e02fc04288e920fa004c8748a31019e2882009c023010a41f42f485510026153c1028f0903a602d42c38277150a032c431866b14d9032e1db91bd187902fe2f48b2b15c62b042fd86d90e4900b62fa8043005a209407c80ca805b01d40218f7b0bd2005c05f8085074e05a4615802109060e4406d9077047200b427384dd07ca039c47e8a6d11a6218a073c23911d213bc43d90ab151100b62f98a0f089200b206dc8e922a61f9c4829234817f17a45958ae3141a053203ac9350bde01d203ec01714b501d6452801700ea010c03e84b1017e021406585f520f9032e6158bba817f17d4571407d94ba28e427585f50a32364a03ac01714b601d426487f880eb) (ReplayFast.packedGroup 6 0x9cc0a780e7004a14e452881df1212194c67b902100920132047c5c70a723a64081808e8193297411b8a57017220f2061cf0701c5022e4b384dc809b25044b5812312a5012622c8a5d14ae14c452885410b2628e405c80490aee17d437a8983242601343764087800248c2024ca57147228c40de8a0e804b022c72e80cb018603240458459236e3e0470080050b920124043802506c206dc0d9857f06a5032e08d808a81873bd4045409786b6038a045c0c31d9e025c710808a8187030c2a8854f01b63f4c3bf85830446398c26f80011cf9030e8be85810aa2373c2e3859b012e153c74481fa812f3e0404b80c301da032c2c082890b36171c8b786711916020a065c0ed2336030c7c0810f236605cc2878357019619c410e410fa2ce115c21640ed81863074076881322ce3e048d98173069e0cfa076cecf0002030c04b8f810b0e1604144828f102619942e8854f22de093c2848dbf024a371a061c5ed010a0ed404bc3550aa2089c69c85f50bda0dec06d407383ce020a00dc0c30b05003e1aa835901c611a408e809700360d5c1aa80ed001e2ecc1f88073021307fc09a4097823a0d5c0768f5f00360d540078167004a1154087877523b6025c1c881090bea14e4089411d86aa06b2087d037023a109a076c0ed0f56423c05f40ed86ae006c10a81351ebe02fc0ba84e306a60fc40e2867109fa2b3200dc55100364774076835501c503b61ab810f06b203b48c090b9004a3d7c59d4025804a1742076c10f06ae0d640b380ed025a0be4178812716de2cea096c35706b2043c0b380ed0b9617445b78ee91675044e52b80c11495043e00d835507e205b426d807382da01cc1a981c50ce2043c08985ca821f2b34338881e812f145c038d1811599006e1a78357025a0fe409a828b003637ec1f88071027604dc087835511de46cc2818e5d0c66473433885f3070204cc29c8097172e06ac44541378a2e2cec30785c8821f04b41fc813b07e2043c2e48c1b0b16139c1aa85f3135627ac889410f86ae0d6409683f907ea04ec2738135051637ec1f88071083a106c59d86390a260d5409b85f3216226ac29c858b0906006c006810f20fa27ac443887a826f37ec0388633026e172a09dc35502d904de31881c30a26400a09ac2951dca401a096c34f09c50396000898281070394041404388da010a091c2d51261047e000920482330edc4314117a31a399c320400f803e003c1194115807a0afa089c4450c2645e2084c5210a31041e2678dbc806700cc0a88e29000a041a082c4cf1f8d040e1be82c2820300048538005025103f62558fca81f70da470840f380020afa077c5e91c75039e029876881cb001404a40df8002429a01cc03907d5029e00085390f2d028e0009008813f00041d78a3080a7027c02940978cea025c103912f1191025e45c82071219020603980a3209e02042048403012e029c04340818146174482780db0136037c7f08551010217cc38080e50b2e467a072c405087e31d2040c0811e1103761148217004102062a880df01b6026c7f0904f014601cc3ba80dd211e188c01082250a9e05b40ff808101f607ea06ec5511e8a037c06d809b1fc2028c03985c9109a10fc2de854f1d0e373c4268f330eea03942b68e4702e2037405580c9064e054c5ba91d907a5039615b821918a5038e000832881bf137c26d8551014621342e482b7176201cc04d80db0a9e0e2c07182b7000a0c5431182fb01be128c48d40e3856e026c04280c481b7028c03985d10b92213421f854f1f8e032c26f86730a75032e26d81dd0a6d03161a98360814700042a880a3042a086419440a392ce153c2198fc717ee028c32184de814701cc05180c5220e18ea062c4330a9e3f1c5fb84850716154404d80850146196426d91a30b9608041a983150769028e219854f1f8e140c87d409b8136196c2cc843d0a9e17242e58fc70a2e196204dd04f01350276000800b0651026e20290e7087e185204ac00101c9022e00085f680d701ac622408380020caa036c0010a7101ae2bf80a280d30d64031c1ff05263ccc7ae918a80a3014419740598bd21c2a028c0050655010e388870f0d8236ac0b2403982c60142009c0951d5100260848dd2800317d42f980630072000400480130f0a0d6c7c0835d06aa3d7c08b40398bea17cc00080090f0a008c7838f8100d600e41b980590033027400c83c900e21ebc3d18043193d00e6000809d00121e147c0809b0b7a00e4034406b8002004c01180090f0a3c1c7c0809d013603e41b083730b7a01a415d877a80d3027400c83c900e601c43d887af07fa1e8a031c0010f2e0166039806d22661dec3bb85f90e221c5c355869b21c61dcc7aa8427088e0e446cd87888087301c3d84023849a1e5a009c001002600143a1879706761d42009cfb7000317d42f9800106ba008c00083150aa2004a011c00100260d6c18b80230086018c461821919ee0d54005824300b244cc005901b14a628cc42a8ed10475016667b837f00b1018e18b800516d6047c651405999ee08e45108f090a9e0e446f88c4d10e9013e61283c71e6a0522021c02300020d6c242804303460004813804f2036050a027c001000a0c5c8f587f9026e0004002800b06aa08e4035831723d6409c46181bb064a013c5ca895b0d9a39d2021c35b000a0bf418b902723d6)) (q (ReplayFast.packedGroup 6 0x153c2e480a700363884112841b086607e433881c10101029e2a78dbd0b91025e00580de80f7001406f40638266389a02ec1331c45016e0a9805080a70c3404f404f82120d6c12980530002016c0738331009e04ac031859f06aa0924170858314b629745ec89bd11d2346452b405b82120004029806306aa039c19881fd062e2f6402981fd00b604241ad80630002094c2cf80cb009e039c198805d04bd016e084835b06ba018c000805304a6167c065812b01ce0cc4725805b11d22e6c18e8bed0196094c00080530256342c12d8cd280c7094c04e4053809e039c031825704aa0c6c04b80a700a601ec6e78d2e80a7013c031825501ce0c6c04b80a704a6000408680531d990436065806304ae039c18f8c65046e0cc400091c50be22942065c04f012e094c17e40a784a6307c5cb8ce105ae385a04bc253012d018e12980e30016039c198800106aa0dec5ec8cfc809f039c1988051021247d402780e70662292c0848a21072e002c073833114ba17ec1ad912511d1014e005859e809f039c19880a7126a0d6c2a880e7066223a43cb800b0286094c000804f0be23fbc031862302420d541bd805280c7002c52e85fb0032290c0b48b810a9e2884507810d0722179c2248fa110a5013e073833111d2002c52e82530002013c1aa812f06f62f644de806314ae0c2c7c682791695013e12980cb01ce0cc40008fef14a2094c027813e8287039c198805081cf039c084c25301c5039e0a185fb04a6020c072835d00021d9c0848551043233dc49680e68287094c07280e3001600ba053c253014d05062cc801a827b002c050413b8c1e160209bc437033104d63bf8c450696026a099c795000204cc3b2875b066200143a741338f2a00041968764825b13a46d3846f076e12c420b40d7826604b406f8073097e035a099c00106ba00f2096c0010253020c07c803c824f03e40414125801601ca091c5411d3632b205ac0a3016a257208ec5530237087c071411596ae0842056c3c5078e007c0564113800a032a087cc5f06c104360058084804b00945c7410980020452081c001068903d600083ae81db10f416440e7800204a206dc0010b69032e00082ca8193000488940c58002412a05cc001216902d6000900a805f0004017405180020142053c001218902860008d6a812b179c0bd408f8bfe31f2045c3e51f3101ee5d7825919f9006e00d855080eb15047b7407380022522019c5e90e49001e2f5842100e6001c0c8906a800f01cc3a080730016140472380331ee242e426e906b0a662f4432a83750c2a02247379219000e03d2039c00100ea01cc0db800b0b52140426e906b02da0de4054808302da0b3c0f1864880e701d428086150b461694835807306d501d603a807b00e6140430a906b03663dc4044853909ba2fec2f68f2107ca162c0298a5112fe26a44cc821b0c422bba03dcf710a0201ec346853280f741ac1a885ed001601d424285830a72294406f809f0142292a03ac50109ba140403a861520d6020c03d834d0df101ee0f1800b06ea030c1b04075803210fc03a85b70106079c0ef810c80eb002c061843f20d616b417080191e922144005850103260d84847807500f639bc2a7407580ea483c2a9407b8016140421483a5050a080c10a80e2809314fc1d64025801e2212011c46f03b100862308b34803b0edc56f40198092006426e85010032012426e84ff0a063d7c76180250002008400e8c4d0aa20d541ab8e1d0ce217442e5863b0b4217da010c0190092137427f850309c63d7c0128023000a3c1c33885d10b9618ec17083851856153c0be80208047008c00c80491d861374000808b08be023c03d8082811f3a64641408b804614ea024d04f011500960428019004a0124011852b0a02115c316408b8092008c01290e7211a14da036c22501c5013629c80b880770c1c10840198032008c29a40198076009402490f5009a022c00c8f070a1a460405a806d0ba2032431d406d8076012401290f5009a022c00c8f07016a142c28680c90ce1006628691810bd6008c012835906be14ec31d806d0031022e042803b185600947838135009a0014011853b0c5e06fc0e280c4809b17d401d804d0b96022c2c5850718560014273808f010633dc52e902113d5023e0128538811701242838085004a00ec783804d0ba23fac87a80c8809b00ec01280490a0e021478385050a1243d433881f7019100ee04b804d014e008c04a80e3001600ec04585d1038624a2045d1230c5e18a2026c0250be2141c2828c1b08be029c0018507010a142401285f10a0a008c2a88e99009a172c04582e9011d01362a89179009a0c540ad8094814f0094053408f8092009487a849f0ae2294405c855c8117009403640499dea008e01280230a62029c3394023804a2424299896701160124047868d0046078c04140238aa21c8c01280c9043e0d6c01140c980da1d5c3a487b10f3a0cdc3d4408f8a66009402484570b96029c31e404980020122026c109011d012604181df03c6009448485330116115c2a88539009218542e582ad1b9e0adc02691a1011e086418a8cf7019237c42a740c98a72055c2f88a51114a0324072408f818a3b340bc404d8f2e19c2024c083004a14cc29c81df00921e5c32b40498aa200945e889090a66022c041808f185600142e385392076) (ReplayFast.packedGroup 6 0x11e2b98538803b14e41d98131007a3e04023855100a6007408f802f00a204041c9844b09820af4795809f0be2036a029c21519ee020a023c03d1ef600f400e8047005d012e2638072808f24f4080403d808e00f4093804701ae012c003803d0a7201a42608397009e00bc04685f90e221b7c0288359033e2234002913b1f9e0d7c4754051810e0014081404b808e00d402580690982187c09c404b8252011e051800501e501162c58582806b00d4050403b87322f4c1de4035800a013c44c4029907e03a448c401d803a002c03980df097e17e407b87110d5612fc036800b023e3f5c0b58de90172021c90080f4802f005c04d8009003b025c003800b0982007200bc017012e13040058009000e005c00ec3830171005e00e85510012007400c8029013a087c00380170bda45fc2f58a51012e002c810854f1e120e440888359006a03a423f86ad0122028201ac86310ee216408c87528053014400480171f0200a430785ab0b5a00d401d8536806b002400b80290b5a3e043a6864c8053002400e8017000e16040148dbd0a9d00a62f68053002e16041f28583001217ac5288097000e00d416e80290c2900d600b858107e63e0400480350077077c6334035802e16041f28009000e17ac52880970a6e00a627380fd0d6e1b0475b8a38803b00a42f58a51012e17bc2f683b7006a2a741d48df31ade2d643578f35015a1b8c6bc8cff16ee156400e40358bda025c2f58a51005201f425590f8803b268c01d8ad4802f17b42f585ef0012025c003853922fe005c00e8a51008e3bf400580b5072e0b4c183897f0362266200ec5390016252c040895c802f005c00480190037002c08f4017813617bc4c183070012001c2f6917f0bd629440059021002e259456f40178bd6294402280090bd617b418380071dfa45fc528800b20420edc03d8eca8013002408084f5001217e4388801700360e4c04a401b8016031200bc00901ae002c05180090bde005c29c800b00da047a00bc1250bde002429c81a7001617b407a82210279002627a800b204217bc2f585ed14a2027404d8009002e0d9c0d3801b060e00d40258065003a17f42a0805b15a211ac38286ef0435016e2f58a510b1a17f4059401d8b7e3d7c5288b0915be2c54068801d089e01840698d7d09ce0e44233904909ba137c2a980c707ea3c841128e4700b50196025801b0012005c0d3809b14ae17f42f58a510bda002c053846b013d012e01a8009002e069c2f58a510bda285c0328a96806b002c06f809d0012005c02581a700e22c942fe803480e3027400480170096069c007860b0069012e7af81a706ce17ac5288541008e2c9405f83ab00e100d604d801b060e002400b81a709ea17b401a8adf07da0e442a78397162900d604d801b0bd6294400590210bda0c1c7058964802f005c00dc5ef1305005e5218097002e00a404e85eb14a200d42a7801b0722012c03dc54114ad00d6014809b060e17ac52884f5006a14f41d48a9d0229012e235809b060e13d47be85fd14ad00d6014809b002e0c1c2f58a5109ea002c81085ed006a16642c0843b07522a741dd403588d629444b28b14802f17b402580290bd6294401a8ac1002e01960328abc802f00d45348ac1089a13d42f585ed0aea26ec00b4035805203dc01a807b09ea11ac04d83070bd629442f785ed01763df48968461141a435c6be922f0ab6341a05dc4f508c228345b0407b806a13d401480f708d6026c18385eb0bda29442308a0d225a35f45b080bb003900d627a802901ee11ac5ab8938805317b4005809e801317b404d85eb14a213d42f78009005201ec01a8a1715fe06c4584407ba2fe035454b40358bd629440048029008e00d42f78995134606c44d340478a7a150458a403581360c1c01480091dfa17b48bf85eb14a2002c81085e10d62011c54f902b15d500a600485ed1dfa45fc04d809d0bd6294427a800b204217bc01a80cb0a9e00a403d839108f21aa487c899910c22b7a01acefd22fe00d4568899f16120edc1838a48806b3bf48bf803513322b7c1838122806b113c0328abd006a2bca065cb25161a26a45718af70a820c1c0234009813a17ac52884f50bda002406589bb00362b8c57b8b0d076e13a409683e50276360200dcf070035032e00485ed013617ac528800b204217bc06c8b0d13522b8c58c80cb15ed036606c85ed22fe026c2f58a5109ea17bc2cc877f0b0236a41f2843b01aa0edc0768b5d1a0236144cf80e715fd03564cc8ac915aa0c1c2ff80d481db0edc0968e0916ba3404575899b01cf15641cb83071ef9036604d85eb14a2002c81085ef0bda285c54b8995153e2abc065c307064500262f685eb09ea032c50b8a97153e13a42df85751376113c6c080091af9032e2f6800b013e13d42f58a51024a28e42748060814f0c1c3d6409b801624d2040c1b1126101b62cc801b1db60502035cb2f090501a606f8005009e2252020c01b1ef601042f585ef0a7229442f68019001601cc04f804d025a0282020c1690aa2153c7bd801b00163d7c036822b021d006e00d8c45209e1dfc2a783a10bde01ac3bf8c4501360d4416e84df026a3a9200dc54f1f0216640058c45209e1dfc06580410aa201a473682250216401400d8e21014e036477c80ed0ce209a40ac81b70101032e622904f013a16646228f810aa2))) (q (q (ReplayFast.packedGroup 6 0x15ec04340238b1a0212001c1250052000c0108047005e1804005806d0bd602ec05e83090bda0834011809e8007002c01489ab008e049401780210c02020418485eb000602ec250809e80530494005802901c63e0404180010bda01b400b8cf7041e1d3474e8c93011100a6092802106820a7401785510a9e044408281070152142c2d586f90a6d00860058031005e01cc00d80210062026c00580a506b200ec39286b10d4e192c053809700da027c0308077082a0f9401a8057031a00a201ac0df015a3c6a018c03100c20d6404d40318002029404d8097004200d401d80bd003600fc03687250d8e1a9c046803d006e00c4721804703060aca01fc44d011900ee005803e806b002c0408071001601cc053805d0076002c05280210bd21c94363809d0136025c041800700ea1d3474e811f013e324c23780a10bd602ac05d8375006a18540ae8b8880eb00842f487250d6201d202ec0210bd21c9435880a700ba01d603f80a50136025c049405d813a0084052809b012e020c2f480a70e161bc43a68e9d1926028403a403b8a16002c05280210bd21c943258017090a14d407081c900da063c03b8086806b0dd401d808905c200d462c807a80770dd430a835309ce0a3c143807a806f00dc02e84148043026c00580810bfe00bc005807306b20184052806d014a029c1ac80bf008e01dc2ff802f0bb2001c048803b089a125401040bf814e01dc2ff802f06b20294003849101221134010401b800e006a053c00b010d02961ab809a812f0d6404b4099860e0c342f485fb0e1201b4056867b1f0900ee186806d015a01a4106839906261b9c33e86b1007500362f487090cf60c4c102800c812f000403685ed012e0c34064809700e201162f4830d068619ec0208307015a0112035c5ff0bfa01ac02a807a808b0c4c102820d0089025e1aa8080809301ec05380488083010404b8ee7000617b406580471bc60204106806c812f12140418483073e03c407f85510002025c5ef8224812f03fc071409380d2276c39440858bd602ea01bc70b0aa21a941028415006e19aa037c39300dd01d62c585af011202ec03a807a80130014004407f88da025a01ac43f006901be25e884480bb0fa403d404d872e011a022c551008d010e13b804522b901068fa8082806b133c203402989c600d2012c4e50069007e1fc8034802b013c02e40139f020552008c6012445003e0038084801b154c1c884128013013c02d4007800e0004008400786ae001c00684d100f617f40048041001626ac023848501c200a4040400d8002003c03f807b001617ac1ab8007001201045ef83591fe24604128800d003e42ec0128013000e43ec7c8806e8027001c59d8e8b0025003e1ab8043009a003c1bb8093014a02642e38615026e0d4c08b801519f209c200ac00f06ee171c30a80990126029409b8353022e001c0048041009a002c148801504e1013600783770bda024c05280990bd6001c00580430b8e185400484e7026e145c1a98041006a045c134804d188a36f4009404d8bfe26ac02380bb1f92007c6e08073013e11bc04084b1076e3f341878ce480873884007800b00f6010c026804701630204468806c80df0304023404d814a026404e8c2b017e0a540b74043801e001c87d401389060022007c007008602a42d283750bda185428d800f0025010e0218e21188a03343314043809a01bc066804280df01ec0378b3b000e17ac05d800b0ca6198c8b08e8f0aba06b401a83e9010d0136003806f167617ac00580c70ca6198c8b08e8f0bde02ec2ae81ad009901be1b9800b17bd010e139809c80230044003800b0012049c1b04011802201ec04e82f51c410046038809b017a010c00885eb0176027412985bf00da028c00b8047041a150406780351dfe083413c83090cd21a2437a82a9054e01bc8ca910905e602c40b0836505d5033e10683091f361a2437a806f0eb20bca05ec00b0101010e0088041002d0046001809d1e0e002c04f809b00e217f402385eb01761504185804300160bd4003807301be12c424183910022151a03fc5eb1b521dfa035c5110069001e003806b00fe02f4046406b8b32005c26b800700d502f606780bd00f5033e00c8047072a030205ec017081a001c2cc806b80d6160203fc9091dea0fbc03f819b0179032e2fd80c880971cc4706401d803a012a014c01d0051031600e80e48177007452840b9803a283205ac01d153902ce00e8bd8815b00748de40a7803a43a2051c01d0f21028600e8796813700744de4095803a290a048c01d14b5023600e8a0e8103007449a407b803a295a038c01d130501b600e88e880cb007452e4061803a214a02dc01d114901567778034803b000400e405389ba00d2028c4df0069012e04181e306b2012c18680c90002011c5ec85e5019d012e186808301f2037c0f180471e9a027c000874d0a763fb4223805509560e5c6f986af0d360f8a023c0f3000a02d2021c397042100f6089809e805f001c01a40298e121b6c1598ee312210076098803d003a0064025803d003a0ecc78380290082406c0174029802e00bc03485fb007a04c400e83b31e0e005c0428029008e24c400c85510bf21c3c6d582051256178c02180351e023c242c380511072298c4604029807a007400b8085065a04c42fc87110cf21aac03480291df5) (ReplayFast.packedGroup 5 0x1e023800f0bd6004400980050006010403e829d0176002c0038083013e0edc1af808100c20034017874d02be42f464d4013801e026a008c00f013602f42f580bb008e0ccc036400d8bca001402080a301221c3404d80950c0203bc227804f0daa1bf429485c518fe3c8c27884ed016e0032007c08306ae011c0078003000a17ac05d848509063ee4078839100260f7c30785ff00a9003e0058047016201ea006c2c700c50016007809100020044002802100d2018418680ad002e003403285fb00da01c403380450079003603685e9000201c4183801500661c24358867b0626081410680470aa600341c880951cf200ba00ac0030bfe0054017801f007a02542d384a91e3602ec35986af040a083434d80470aa60e442278d9a802f005c30080a4802f008400080710bd20014301868f002e01941ab809b00863c52002c01700f601a4032858f000a009401180110bfa02b41ab809700ce00f2002c07b00ca163c03485e70bfa001402d802706ae00ac03640278b1e026c8ae80c4804b179c7c9401180020d64007801b0136005c05985e9012201c403286010e3e3e4c342858b0b1e3c54013807a801f004400c804700120204012809b000e01942fd800f20421a8438f87310d0a000405980e31d2609dc7c9858b00523ddc02440298032011c1068cd900d9004606280092042001c0328025013602542fd86a10e620da407d8011244a05742738050804b001c03285fb00120204034800f06ae025c01e846b004a006430b8094804b011c1ac80990189003e0048069001e01b4061804c80470004059400f8012020414e800700ca17ec03483912042003c05686030cfe008c04d8097007a276c0ea40238046480a007c069072e003c0234023840a08342aa804680430024040401b86ba020200ac06b0007002c04080030036029c01086010bd229dc00580210006180405385e90e3e1a147fa86a50046010400d8001013e12c402f910b1f12139c27884ed014601c4029805107ca05746348d331db20a841b280148047002c04080210016408400185250c0a006c00380b9004601ec04380df0c021c7c34287090d5a1c2c352806f097a0e4c8858f8922e6349c7cc84191bd2069405784e701d60f941f384fb0d920094315815d22da01e2011c00b010e002c8108003003600841a086010046154406f811b0726022c08840238006149400380b908c20ea405a8d728007001c005811f0052000c092807b0062011c053802f07d2008c5c840318016021c017800b004201ec01d86010e16046c35285530722112c88140298006002c039806d017a01ec017802104f2002c7fa86f10046)) (q (ReplayFast.packedGroup 3 0xe240064011805a0252003c001000a010400783570022001c0298ddd0019001e000800f06ae001a008c001001e0d5c002804100223a54006c00d0135001e00380470bca0014020803d00c20194047809a80230c0c002400f8012011c03680070192020410685fb045a0012005c1270009000600d8359003a002c1af830d000e00140208001013e01b403980b3001d002e186800a801f011c002860d03721cc2006c0050082001c004809f019200041a080b3001a0d1c030400d8002001c1a0837b016600140208009013e003427380511d8e00e2006c001000e02cc00480c90096001c00480c90bf62404023400b8192) (ReplayFast.packedGroup 2 0x50800306b6020c00284850006000400280f1000e0e7c06e8550800f000408e80038012000c003808c800702042f48005008200f4000840d0006019400580190021002e036800d00160182006c091081a000c03285fb0102001402c86a508963b9c5b8400780023dec0024001800e001400783570002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27772 : (runProg 6 (evenMask 217) (s27772,get4 s27772 0) p27772).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H3_R1_H1_R1.H3 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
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
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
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
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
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
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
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
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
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
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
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
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1062 := (m.upC 20 1 [22, 16, 52] (by decide))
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
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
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
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2944 := (m.upC 56 0 [60, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2954 := (m.upC 56 1 [58, 60] (by decide))
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3980 := (m.poolC true [11, 19] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4454 := (m.poolC true [31, 52] [2] 1 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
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
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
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
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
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
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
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
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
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
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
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
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6047 := (m.poolC false [5, 17] [60] 0 0 (by decide))
  have Z6067 := (m.poolC false [5, 30] [60] 0 0 (by decide))
  have Z6083 := (m.poolC false [5, 39] [60] 0 0 (by decide))
  have Z6095 := (m.poolC false [5, 51] [60] 0 0 (by decide))
  have Z6155 := (m.poolC false [9, 43] [60] 0 0 (by decide))
  have Z6175 := (m.poolC false [10, 15] [60] 0 0 (by decide))
  have Z6217 := (m.poolC false [10, 43] [57] 0 0 (by decide))
  have Z6265 := (m.poolC false [12, 34] [57] 0 0 (by decide))
  have Z6313 := (m.poolC false [15, 30] [57] 0 0 (by decide))
  have Z6333 := (m.poolC false [15, 43] [57] 0 0 (by decide))
  have Z6341 := (m.poolC false [15, 51] [57] 0 0 (by decide))
  have Z6343 := (m.poolC false [15, 51] [60] 0 0 (by decide))
  have Z6395 := (m.poolC false [17, 51] [60] 0 0 (by decide))
  have Z6457 := (m.poolC false [20, 30] [57] 0 0 (by decide))
  have Z6525 := (m.poolC false [23, 51] [57] 0 0 (by decide))
  have Z6527 := (m.poolC false [23, 51] [60] 0 0 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6587 := (m.poolC false [30, 43] [60] 0 0 (by decide))
  have Z6589 := (m.poolC false [30, 46] [57] 0 0 (by decide))
  have Z6615 := (m.poolC false [33, 43] [60] 0 0 (by decide))
  have Z6623 := (m.poolC false [33, 51] [60] 0 0 (by decide))
  have Z6635 := (m.poolC false [34, 39] [60] 0 0 (by decide))
  have Z6639 := (m.poolC false [34, 43] [60] 0 0 (by decide))
  have Z6647 := (m.poolC false [34, 51] [60] 0 0 (by decide))
  have Z6675 := (m.poolC false [39, 43] [60] 0 0 (by decide))
  have Z6695 := (m.poolC false [43, 51] [60] 0 0 (by decide))
  have Z6697 := (m.poolC false [43, 54] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 30, 46] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [12, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [12, 34, 51] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 30, 33] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [20, 43, 46] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [30, 33, 36] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h32 h36 h46 h52 h54 h64 h94 h96 h100 h108 h116 h123
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u30 := (R u94 Z1500 94)
  have u57 := Z2931
  have u121 := Z2932
  have u122 := (R u123 (R u121 Z2949 121) 123)
  have u125 := (R u123 (R u121 Z2954 121) 123)
  have u113 := (R u123 (R u121 Z2955 121) 123)
  have u105 := (R u123 (R u121 Z2956 121) 123)
  have u89 := (R u123 (R u121 Z2957 121) 123)
  have u59 := (R u123 Z3018 123)
  have u62 := Z3177
  have u126 := Z3178
  have u128 := (R u126 (R u94 Z3203 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u110 := (R u126 (R u94 Z3209 94) 126)
  have u124 := (R (R (R (R (R Z3123 u92 92) u108 108) u116 116) u122 122) u128 128)
  have good : Claims4 f s27772 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4856,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z849 65),Z5585,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1914,(R (R Z6990 u52 52) u116 116),Z1914,Z1914⟩,(R u62 (R u57 Z3131 57) 62)⟩,⟨⟨Z294,Z5064,Z294,Z294⟩,⟨Z1049,(R Z5745 u124 124),Z1049,Z1049⟩,⟨(R Z2162 u46 46),(R Z7303 u108 108),(R Z2162 u46 46),(R Z2162 u46 46)⟩,Z3583⟩,⟨⟨Z484,(R Z5290 u124 124),Z484,Z484⟩,⟨(R Z1232 u96 96),Z5842,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2430,(R Z7614 u108 108),Z2430,Z2430⟩,Z3829⟩,⟨⟨Z652,(R (R Z5440 u32 32) u96 96),Z652,Z652⟩,⟨(R Z1604 u96 96),(R Z6760 u108 108),(R Z1604 u96 96),(R Z1604 u96 96)⟩,⟨(R (R (R Z2766 u113 113) u118 118) u125 125),(R Z7827 u108 108),(R (R (R Z2766 u113 113) u118 118) u125 125),(R (R (R Z2766 u113 113) u118 118) u125 125)⟩,(R (R Z4444 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4883,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z904,(R (R (R Z5615 u32 32) u96 96) u124 124),Z904,Z904⟩,⟨Z1963,Z7059,Z1963,Z1963⟩,Z3351⟩,⟨⟨(R u71 Z328 71),(R (R Z5123 u32 32) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1079,Z5767,Z1079,Z1079⟩,⟨Z2233,(R Z7392 u108 108),Z2233,Z2233⟩,Z3672⟩,⟨⟨Z523,(R Z5338 u124 124),Z523,Z523⟩,⟨Z1355,(R Z5866 u124 124),Z1355,Z1355⟩,⟨Z2452,(R (R Z7671 u52 52) u116 116),Z2452,Z2452⟩,Z3874⟩,⟨⟨(R u7 Z707 7),Z5496,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1755,Z6834,Z1755,Z1755⟩,Z2858,(R Z4584 u124 124)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z4966 u32 32) u96 96),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z948,(R (R Z5634 u32 32) u96 96),Z948,Z948⟩,⟨(R u71 Z2021 71),(R (R (R Z7168 u52 52) u108 108) u116 116),(R u71 Z2021 71),(R u71 Z2021 71)⟩,Z3430⟩,⟨⟨(R u71 Z364 71),(R (R Z5195 u32 32) u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1129,(R Z5786 u124 124),Z1129,Z1129⟩,⟨(R u36 Z2256 36),Z7469,(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3735⟩,⟨⟨(R u28 Z560 28),(R Z5371 u124 124),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1447,Z6313,Z1447,Z1447⟩,⟨(R u57 Z2518 57),(R (R (R Z7728 u52 52) u108 108) u116 116),(R u57 Z2518 57),(R u57 Z2518 57)⟩,(R (R Z3998 u32 32) u96 96)⟩,⟨⟨(R u71 Z748 71),Z5532,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R Z1813 u100 100),(R Z6874 u108 108),(R Z1813 u100 100),(R Z1813 u100 100)⟩,(R (R (R Z2899 u52 52) u54 54) u64 64),Z4759⟩⟩,⟨⟨⟨(R Z191 u100 100),Z5025,(R Z191 u100 100),(R Z191 u100 100)⟩,⟨(R u28 Z987 28),Z5709,(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R Z2077 u100 100),(R Z7234 u108 108),(R Z2077 u100 100),(R Z2077 u100 100)⟩,Z3519⟩,⟨⟨Z440,(R (R Z5240 u32 32) u96 96),Z440,Z440⟩,⟨(R u71 Z1174 71),Z5813,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R (R Z2345 u110 110) u125 125),(R (R Z7537 u52 52) u116 116),(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3778⟩,⟨⟨Z615,Z5408,Z615,Z615⟩,⟨(R (R u94 Z1547 94) u96 96),(R Z6675 u108 108),(R (R u94 Z1547 94) u96 96),(R (R u94 Z1547 94) u96 96)⟩,⟨(R (R Z2635 u52 52) u59 59),Z7790,(R (R Z2635 u52 52) u59 59),(R (R Z2635 u52 52) u59 59)⟩,Z4284⟩,⟨⟨Z795,Z5558,Z795,Z795⟩,⟨(R (R u36 Z1842 36) u52 52),Z6923,(R (R u36 Z1842 36) u52 52),(R (R u36 Z1842 36) u52 52)⟩,(R (R u57 Z2948 57) u59 59),Z4817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z4863,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z877,(R (R Z5602 u32 32) u96 96),Z877,Z877⟩,⟨Z1922,(R (R Z7007 u52 52) u116 116),Z1922,Z1922⟩,(R (R Z3232 u59 59) u64 64)⟩,⟨⟨Z298,(R (R Z5089 u32 32) u96 96),Z298,Z298⟩,⟨Z1058,(R Z5752 u124 124),Z1058,Z1058⟩,⟨(R (R (R Z2187 u105 105) u110 110) u122 122),(R Z7339 u108 108),(R (R (R Z2187 u105 105) u110 110) u122 122),(R (R (R Z2187 u105 105) u110 110) u122 122)⟩,Z3593⟩,⟨⟨Z488,Z5299,Z488,Z488⟩,⟨(R u57 Z1242 57),(R Z5848 u124 124),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2434,(R (R (R Z7628 u52 52) u108 108) u116 116),Z2434,Z2434⟩,Z3839⟩,⟨⟨Z663,Z5458,Z663,Z663⟩,⟨(R u65 Z1689 65),Z6786,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2771 u113 113) u125 125),(R Z7837 u108 108),(R (R Z2771 u113 113) u125 125),(R (R Z2771 u113 113) u125 125)⟩,(R (R Z4452 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R Z4892 u124 124),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z909,(R (R Z5619 u32 32) u96 96),Z909,Z909⟩,⟨(R (R Z1976 u110 110) u118 118),(R Z7078 u108 108),(R (R Z1976 u110 110) u118 118),(R (R Z1976 u110 110) u118 118)⟩,Z3372⟩,⟨⟨(R u71 Z332 71),(R Z5146 u124 124),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5773,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2243,(R Z7407 u108 108),Z2243,Z2243⟩,Z3707⟩,⟨⟨Z531,(R (R Z5344 u32 32) u96 96),Z531,Z531⟩,⟨(R u28 Z1396 28),(R Z5871 u124 124),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z7684 u108 108),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3878⟩,⟨⟨(R u7 Z719 7),(R Z5506 u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1759 u100 100),Z6849,(R Z1759 u100 100),(R Z1759 u100 100)⟩,Z2864,(R Z4644 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z4982 u32 32) u96 96),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z964,(R (R Z5639 u32 32) u96 96),Z964,Z964⟩,⟨(R u36 Z2041 36),Z7185,(R u36 Z2041 36),(R u36 Z2041 36)⟩,Z3455⟩,⟨⟨(R u71 Z368 71),(R Z5206 u124 124),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u7 Z1141 7),(R Z5794 u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2260 36),(R Z7483 u108 108),(R u36 Z2260 36),(R u36 Z2260 36)⟩,Z3752⟩,⟨⟨(R u28 Z566 28),Z5381,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R Z1472 u30 30),(R (R Z6395 u52 52) u116 116),(R Z1472 u30 30),(R Z1472 u30 30)⟩,⟨(R (R Z2582 u52 52) u54 54),Z7771,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩,(R Z4116 u124 124)⟩,⟨⟨Z758,Z5541,Z758,Z758⟩,⟨Z1817,(R Z6880 u108 108),Z1817,Z1817⟩,(R (R (R Z2925 u116 116) u118 118) u128 128),(R (R Z4771 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5038,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1008,(R Z5715 u124 124),Z1008,Z1008⟩,⟨(R Z2082 u100 100),Z7259,(R Z2082 u100 100),(R Z2082 u100 100)⟩,Z3530⟩,⟨⟨Z459,(R (R (R Z5245 u32 32) u96 96) u124 124),Z459,Z459⟩,⟨(R Z1203 u32 32),(R Z5821 u124 124),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2402,(R Z7561 u108 108),Z2402,Z2402⟩,Z3784⟩,⟨⟨Z629,(R Z5415 u124 124),Z629,Z629⟩,⟨Z1566,Z6715,Z1566,Z1566⟩,⟨(R u123 Z2656 123),(R (R Z7796 u52 52) u116 116),(R u123 Z2656 123),(R u123 Z2656 123)⟩,(R Z4364 u124 124)⟩,⟨⟨(R Z805 u96 96),Z5565,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨Z1879,Z6937,Z1879,Z1879⟩,(R u62 (R u57 Z2972 57) 62),(R (R Z4828 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4870,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z891,(R (R Z5607 u32 32) u96 96),Z891,Z891⟩,⟨Z1937,(R (R Z7025 u52 52) u116 116),Z1937,Z1937⟩,(R u123 Z3256 123)⟩,⟨⟨(R u71 Z319 71),Z5114,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1067,Z5756,Z1067,Z1067⟩,⟨Z2196,(R Z7366 u108 108),Z2196,Z2196⟩,Z3609⟩,⟨⟨Z492,(R Z5308 u124 124),Z492,Z492⟩,⟨(R u28 Z1302 28),(R Z5855 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2439,Z7652,Z2439,Z2439⟩,Z3859⟩,⟨⟨Z679,Z5469,Z679,Z679⟩,⟨Z1712,Z6795,Z1712,Z1712⟩,⟨Z2830,(R (R Z7848 u52 52) u116 116),Z2830,Z2830⟩,(R (R (R Z4461 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z4903 u124 124),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z914,(R (R (R Z5623 u32 32) u96 96) u124 124),Z914,Z914⟩,⟨(R u7 Z1996 7),(R (R Z7126 u52 52) u116 116),(R u7 Z1996 7),(R u7 Z1996 7)⟩,Z3385⟩,⟨⟨(R u7 Z337 7),Z5158,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u94 Z1107 94),Z5778,(R u94 Z1107 94),(R u94 Z1107 94)⟩,⟨(R u36 Z2247 36),(R (R Z7442 u52 52) u116 116),(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3713⟩,⟨⟨Z544,(R (R Z5348 u32 32) u96 96),Z544,Z544⟩,⟨(R u28 Z1403 28),Z6047,(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2489,Z7705,Z2489,Z2489⟩,Z3882⟩,⟨⟨(R u7 Z725 7),(R (R Z5512 u32 32) u96 96),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z6856,Z1763,Z1763⟩,Z2869,(R Z4716 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R Z4987 u32 32) u96 96),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,(R (R (R Z5645 u32 32) u96 96) u124 124),Z969,Z969⟩,⟨(R u36 Z2049 36),Z7204,(R u36 Z2049 36),(R u36 Z2049 36)⟩,Z3471⟩,⟨⟨Z387,Z5216,Z387,Z387⟩,⟨(R u7 Z1149 7),(R Z5800 u124 124),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2310,(R (R Z7499 u52 52) u116 116),Z2310,Z2310⟩,Z3757⟩,⟨⟨Z583,Z5393,Z583,Z583⟩,⟨Z1487,(R Z6585 u108 108),Z1487,Z1487⟩,⟨(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),Z7777,(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2608 u113 113) u116 116) u118 118) u122 122)⟩,(R (R Z4140 u32 32) u96 96)⟩,⟨⟨(R Z779 u32 32),Z5545,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u36 Z1823 36),(R Z6897 u108 108),(R u36 Z1823 36),(R u36 Z1823 36)⟩,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4782 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R Z5049 u124 124),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R Z1020 u92 92) u116 116),Z5734,(R (R Z1020 u92 92) u116 116),(R (R Z1020 u92 92) u116 116)⟩,⟨(R u57 Z2099 57),(R (R Z7276 u52 52) u116 116),(R u57 Z2099 57),(R u57 Z2099 57)⟩,Z3546⟩,⟨⟨Z470,(R Z5266 u124 124),Z470,Z470⟩,⟨Z1215,Z5832,Z1215,Z1215⟩,⟨Z2408,(R Z7584 u108 108),Z2408,Z2408⟩,Z3801⟩,⟨⟨Z638,(R (R Z5432 u32 32) u96 96),Z638,Z638⟩,⟨Z1591,Z6720,Z1591,Z1591⟩,⟨(R (R Z2662 u113 113) u116 116),(R Z7808 u108 108),(R (R Z2662 u113 113) u116 116),(R (R Z2662 u113 113) u116 116)⟩,Z4420⟩,⟨⟨(R Z809 u96 96),Z5574,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1899,(R (R Z6957 u52 52) u116 116),Z1899,Z1899⟩,(R u123 (R u121 Z3058 121) 123),(R (R Z4832 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4875,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z899,(R (R Z5611 u32 32) u96 96),Z899,Z899⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z7033 u108 108),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,Z3323⟩,⟨⟨(R u71 Z324 71),(R (R Z5119 u32 32) u96 96),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1074,Z5760,Z1074,Z1074⟩,⟨(R Z2212 u59 59),(R Z7379 u108 108),(R Z2212 u59 59),(R Z2212 u59 59)⟩,Z3653⟩,⟨⟨Z515,(R (R Z5314 u32 32) u96 96),Z515,Z515⟩,⟨Z1341,(R Z5860 u124 124),Z1341,Z1341⟩,⟨Z2448,Z7659,Z2448,Z2448⟩,Z3863⟩,⟨⟨Z689,(R Z5479 u124 124),Z689,Z689⟩,⟨Z1729,Z6818,Z1729,Z1729⟩,⟨Z2853,(R (R Z7852 u52 52) u116 116),Z2853,Z2853⟩,(R (R Z4466 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z4939 u32 32) u96 96),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z938,(R (R (R Z5630 u32 32) u96 96) u124 124),Z938,Z938⟩,⟨(R u71 Z2013 71),(R (R Z7143 u52 52) u116 116),(R u71 Z2013 71),(R u71 Z2013 71)⟩,Z3424⟩,⟨⟨(R u7 Z344 7),(R Z5181 u124 124),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1114,Z5782,Z1114,Z1114⟩,⟨(R u36 Z2251 36),Z7461,(R u36 Z2251 36),(R u36 Z2251 36)⟩,Z3719⟩,⟨⟨(R u28 Z552 28),Z5363,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u28 Z1410 28),(R Z6155 u108 108),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R (R Z2505 u108 108) u128 128),Z7713,(R (R Z2505 u108 108) u128 128),(R (R Z2505 u108 108) u128 128)⟩,Z3976⟩,⟨⟨(R u71 Z740 71),(R (R Z5516 u32 32) u96 96),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1791,Z6864,Z1791,Z1791⟩,Z2875,Z4741⟩⟩,⟨⟨⟨Z184,(R Z5010 u124 124),Z184,Z184⟩,⟨(R u28 Z978 28),(R (R Z5649 u32 32) u96 96),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z2070,Z7221,Z2070,Z2070⟩,Z3489⟩,⟨⟨(R u65 Z415 65),Z5234,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R u71 Z1165 71),(R Z5809 u124 124),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R Z2320 u46 46),Z7513,(R Z2320 u46 46),(R Z2320 u46 46)⟩,Z3762⟩,⟨⟨(R (R Z597 u92 92) u108 108),(R Z5401 u124 124),(R (R Z597 u92 92) u108 108),(R (R Z597 u92 92) u108 108)⟩,⟨(R u126 (R u94 Z1536 94) 126),(R (R Z6623 u52 52) u116 116),(R u126 (R u94 Z1536 94) 126),(R u126 (R u94 Z1536 94) 126)⟩,⟨Z2626,(R Z7783 u108 108),Z2626,Z2626⟩,(R (R Z4262 u32 32) u96 96)⟩,⟨⟨(R Z784 u32 32),(R Z5549 u124 124),(R Z784 u32 32),(R Z784 u32 32)⟩,⟨(R u36 Z1831 36),Z6906,(R u36 Z1831 36),(R u36 Z1831 36)⟩,(R u57 Z2944 57),(R (R Z4800 u32 32) u96 96)⟩⟩,⟨⟨⟨Z268,Z5055,Z268,Z268⟩,⟨Z1032,(R Z5741 u124 124),Z1032,Z1032⟩,⟨(R Z2157 u46 46),(R Z7289 u108 108),(R Z2157 u46 46),(R Z2157 u46 46)⟩,Z3564⟩,⟨⟨Z479,(R Z5275 u124 124),Z479,Z479⟩,⟨Z1227,Z5836,Z1227,Z1227⟩,⟨Z2423,Z7599,Z2423,Z2423⟩,Z3823⟩,⟨⟨Z647,(R (R Z5436 u32 32) u96 96),Z647,Z647⟩,⟨(R Z1600 u96 96),Z6733,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R Z2741 u54 54),(R (R Z7817 u52 52) u116 116),(R Z2741 u54 54),(R Z2741 u54 54)⟩,(R (R Z4434 u32 32) u96 96)⟩,⟨⟨(R u1 Z817 1),Z5581,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1905,(R Z6978 u108 108),Z1905,Z1905⟩,(R (R (R Z3092 u52 52) u59 59) u64 64),(R (R (R Z4836 u32 32) u96 96) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4857 u124 124),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R Z859 u89 89) u113 113),(R Z5586 u124 124),(R (R Z859 u89 89) u113 113),(R (R Z859 u89 89) u113 113)⟩,⟨Z1919,Z7001,Z1919,Z1919⟩,(R (R u62 (R (R (R Z3194 u30 30) u46 46) u54 54) 62) u64 64)⟩,⟨⟨Z295,(R Z5071 u124 124),Z295,Z295⟩,⟨Z1050,(R Z5748 u124 124),Z1050,Z1050⟩,⟨(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R Z7316 u108 108),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2183 u105 105) u108 108) u110 110) u122 122)⟩,Z3585⟩,⟨⟨Z485,Z5292,Z485,Z485⟩,⟨(R Z1233 u96 96),Z5843,(R Z1233 u96 96),(R Z1233 u96 96)⟩,⟨Z2431,(R (R Z7616 u52 52) u116 116),Z2431,Z2431⟩,Z3830⟩,⟨⟨Z653,(R (R (R Z5441 u32 32) u96 96) u124 124),Z653,Z653⟩,⟨(R u1 Z1663 1),Z6764,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z7828 u52 52) u108 108) u116 116),(R (R (R Z2767 u113 113) u118 118) u125 125),(R (R (R Z2767 u113 113) u118 118) u125 125)⟩,(R (R Z4446 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4886,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z905,(R (R Z5616 u32 32) u96 96),Z905,Z905⟩,⟨(R (R Z1971 u110 110) u118 118),(R Z7064 u108 108),(R (R Z1971 u110 110) u118 118),(R (R Z1971 u110 110) u118 118)⟩,Z3353⟩,⟨⟨(R u71 Z329 71),(R (R Z5124 u32 32) u96 96),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1082,Z5768,Z1082,Z1082⟩,⟨(R u123 Z2234 123),(R (R (R Z7393 u52 52) u108 108) u116 116),(R u123 Z2234 123),(R u123 Z2234 123)⟩,Z3674⟩,⟨⟨Z525,(R (R Z5341 u32 32) u96 96),Z525,Z525⟩,⟨(R u123 Z1385 123),(R Z5868 u124 124),(R u123 Z1385 123),(R u123 Z1385 123)⟩,⟨Z2453,(R Z7674 u108 108),Z2453,Z2453⟩,Z3875⟩,⟨⟨(R u7 Z710 7),(R Z5497 u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1756,(R Z6835 u108 108),Z1756,Z1756⟩,Z2859,(R Z4616 u124 124)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4978,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z950,(R (R (R Z5636 u32 32) u96 96) u124 124),Z950,Z950⟩,⟨(R u71 Z2022 71),(R (R Z7170 u52 52) u116 116),(R u71 Z2022 71),(R u71 Z2022 71)⟩,Z3443⟩,⟨⟨(R u71 Z365 71),Z5198,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u7 Z1132 7),Z5787,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u36 Z2257 36),(R Z7470 u108 108),(R u36 Z2257 36),(R u36 Z2257 36)⟩,Z3737⟩,⟨⟨(R u28 Z562 28),Z5372,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨Z1461,(R Z6333 u108 108),Z1461,Z1461⟩,⟨Z2560,(R (R Z7732 u52 52) u116 116),Z2560,Z2560⟩,(R (R Z4000 u32 32) u96 96)⟩,⟨⟨(R u71 Z749 71),Z5534,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R Z1814 u100 100),(R (R Z6876 u52 52) u116 116),(R Z1814 u100 100),(R Z1814 u100 100)⟩,(R (R (R Z2900 u52 52) u54 54) u64 64),Z4761⟩⟩,⟨⟨⟨Z194,(R Z5027 u124 124),Z194,Z194⟩,⟨Z997,Z5712,Z997,Z997⟩,⟨(R Z2078 u100 100),(R Z7244 u108 108),(R Z2078 u100 100),(R Z2078 u100 100)⟩,Z3521⟩,⟨⟨Z452,(R (R Z5241 u32 32) u96 96),Z452,Z452⟩,⟨(R u71 Z1175 71),(R Z5814 u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R Z7544 u52 52) u116 116),(R (R (R Z2346 u105 105) u110 110) u125 125),(R (R (R Z2346 u105 105) u110 110) u125 125)⟩,Z3780⟩,⟨⟨Z620,(R Z5410 u124 124),Z620,Z620⟩,⟨Z1553,(R (R (R Z6695 u52 52) u108 108) u116 116),Z1553,Z1553⟩,⟨(R (R Z2637 u52 52) u59 59),(R Z7791 u108 108),(R (R Z2637 u52 52) u59 59),(R (R Z2637 u52 52) u59 59)⟩,(R (R Z4318 u32 32) u96 96)⟩,⟨⟨Z797,Z5560,Z797,Z797⟩,⟨(R (R u36 Z1844 36) u52 52),(R Z6928 u108 108),(R (R u36 Z1844 36) u52 52),(R (R u36 Z1844 36) u52 52)⟩,(R u62 (R u57 Z2966 57) 62),Z4818⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4866 u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z879,(R (R Z5603 u32 32) u96 96),Z879,Z879⟩,⟨Z1923,(R (R Z7014 u52 52) u116 116),Z1923,Z1923⟩,(R (R Z3233 u59 59) u64 64)⟩,⟨⟨(R u7 Z304 7),(R Z5100 u124 124),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1060,Z5753,Z1060,Z1060⟩,⟨(R (R (R Z2188 u108 108) u110 110) u122 122),(R Z7349 u108 108),(R (R (R Z2188 u108 108) u110 110) u122 122),(R (R (R Z2188 u108 108) u110 110) u122 122)⟩,Z3594⟩,⟨⟨Z489,Z5300,Z489,Z489⟩,⟨(R u57 Z1248 57),Z5849,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2435,Z7634,Z2435,Z2435⟩,Z3840⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R Z5462 u124 124),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨(R u65 Z1692 65),Z6788,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2825,(R (R (R Z7838 u52 52) u108 108) u116 116),Z2825,Z2825⟩,(R (R Z4454 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4896 u124 124),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z910,(R (R Z5620 u32 32) u96 96),Z910,Z910⟩,⟨(R u7 Z1990 7),Z7087,(R u7 Z1990 7),(R u7 Z1990 7)⟩,Z3373⟩,⟨⟨(R u71 Z333 71),Z5148,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5775,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u36 Z2244 36),(R (R Z7409 u52 52) u116 116),(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3708⟩,⟨⟨Z540,(R (R Z5345 u32 32) u96 96),Z540,Z540⟩,⟨(R u28 Z1397 28),(R Z5872 u124 124),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨(R (R Z2477 u46 46) u64 64),(R (R Z7687 u52 52) u116 116),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3879⟩,⟨⟨(R u7 Z720 7),(R Z5508 u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R Z1760 u100 100),Z6851,(R Z1760 u100 100),(R Z1760 u100 100)⟩,Z2865,Z4648⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z4984 u32 32) u96 96),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z966,(R (R (R Z5641 u32 32) u96 96) u124 124),Z966,Z966⟩,⟨(R u36 Z2042 36),(R Z7198 u108 108),(R u36 Z2042 36),(R u36 Z2042 36)⟩,Z3456⟩,⟨⟨(R u71 Z369 71),(R (R Z5209 u32 32) u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u7 Z1143 7),Z5795,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2261,(R (R (R Z7484 u52 52) u108 108) u116 116),Z2261,Z2261⟩,Z3753⟩,⟨⟨Z573,(R Z5388 u124 124),Z573,Z573⟩,⟨(R u94 Z1475 94),Z6457,(R u94 Z1475 94),(R u94 Z1475 94)⟩,⟨(R Z2585 u54 54),(R Z7772 u108 108),(R Z2585 u54 54),(R Z2585 u54 54)⟩,Z4124⟩,⟨⟨Z762,Z5542,Z762,Z762⟩,⟨(R u36 Z1819 36),(R (R Z6883 u52 52) u116 116),(R u36 Z1819 36),(R u36 Z1819 36)⟩,(R (R (R Z2926 u116 116) u118 118) u128 128),Z4774⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5040 u124 124),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z1017 u92 92),Z5716,(R Z1017 u92 92),(R Z1017 u92 92)⟩,⟨(R u57 Z2086 57),(R Z7261 u108 108),(R u57 Z2086 57),(R u57 Z2086 57)⟩,Z3531⟩,⟨⟨Z460,(R (R Z5246 u32 32) u96 96),Z460,Z460⟩,⟨(R Z1207 u32 32),(R Z5826 u124 124),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2404,(R (R (R Z7562 u52 52) u108 108) u116 116),Z2404,Z2404⟩,Z3786⟩,⟨⟨Z632,(R Z5417 u124 124),Z632,Z632⟩,⟨Z1568,Z6716,Z1568,Z1568⟩,⟨(R u123 Z2657 123),Z7798,(R u123 Z2657 123),(R u123 Z2657 123)⟩,(R (R Z4372 u32 32) u96 96)⟩,⟨⟨Z806,Z5566,Z806,Z806⟩,⟨Z1885,(R Z6942 u108 108),Z1885,Z1885⟩,(R u123 (R u121 Z3055 121) 123),(R (R Z4829 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4871,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z892,(R (R Z5608 u32 32) u96 96),Z892,Z892⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z7027 u108 108),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,Z3257⟩,⟨⟨(R u71 Z320 71),(R (R Z5116 u32 32) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1070,Z5757,Z1070,Z1070⟩,⟨Z2198,Z7367,Z2198,Z2198⟩,Z3613⟩,⟨⟨Z493,Z5309,Z493,Z493⟩,⟨(R Z1313 u30 30),Z5857,(R Z1313 u30 30),(R Z1313 u30 30)⟩,⟨Z2440,Z7655,Z2440,Z2440⟩,Z3860⟩,⟨⟨(R u94 Z681 94),Z5470,(R u94 Z681 94),(R u94 Z681 94)⟩,⟨(R u36 Z1723 36),(R (R Z6804 u52 52) u116 116),(R u36 Z1723 36),(R u36 Z1723 36)⟩,⟨Z2836,(R (R (R Z7849 u52 52) u108 108) u116 116),Z2836,Z2836⟩,(R (R (R Z4462 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4908 u32 32) u96 96),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z915,(R (R Z5624 u32 32) u96 96),Z915,Z915⟩,⟨(R u71 Z2007 71),Z7137,(R u71 Z2007 71),(R u71 Z2007 71)⟩,Z3386⟩,⟨⟨(R u7 Z338 7),(R Z5163 u124 124),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1108,Z5779,Z1108,Z1108⟩,⟨Z2248,Z7453,Z2248,Z2248⟩,Z3715⟩,⟨⟨Z545,(R (R Z5349 u32 32) u96 96),Z545,Z545⟩,⟨(R u28 Z1404 28),Z6067,(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z7707,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩,Z3883⟩,⟨⟨(R u71 Z733 71),(R (R Z5513 u32 32) u96 96),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R Z1764 u100 100),Z6858,(R Z1764 u100 100),(R Z1764 u100 100)⟩,Z2872,(R Z4724 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R (R Z4989 u32 32) u96 96) u124 124),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z970,(R (R Z5646 u32 32) u96 96),Z970,Z970⟩,⟨Z2058,Z7206,Z2058,Z2058⟩,Z3472⟩,⟨⟨(R u1 Z389 1),Z5218,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u71 Z1158 71),Z5801,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2316 u46 46),Z7503,(R Z2316 u46 46),(R Z2316 u46 46)⟩,Z3758⟩,⟨⟨(R Z593 u92 92),(R Z5395 u124 124),(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R (R Z1499 u89 89) u125 125),(R Z6587 u108 108),(R (R Z1499 u89 89) u125 125),(R (R Z1499 u89 89) u125 125)⟩,⟨(R (R (R Z2611 u113 113) u118 118) u122 122),(R Z7778 u108 108),(R (R (R Z2611 u113 113) u118 118) u122 122),(R (R (R Z2611 u113 113) u118 118) u122 122)⟩,Z4196⟩,⟨⟨Z780,Z5546,Z780,Z780⟩,⟨(R u36 Z1825 36),(R (R Z6899 u52 52) u116 116),(R u36 Z1825 36),(R u36 Z1825 36)⟩,(R u57 Z2935 57),Z4783⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z5052 u124 124),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R Z1021 u92 92) u116 116),(R Z5736 u124 124),(R (R Z1021 u92 92) u116 116),(R (R Z1021 u92 92) u116 116)⟩,⟨Z2136,(R Z7279 u108 108),Z2136,Z2136⟩,Z3547⟩,⟨⟨Z473,Z5268,Z473,Z473⟩,⟨Z1220,(R Z5833 u124 124),Z1220,Z1220⟩,⟨Z2413,(R (R Z7586 u52 52) u116 116),Z2413,Z2413⟩,Z3803⟩,⟨⟨Z641,(R (R Z5433 u32 32) u96 96),Z641,Z641⟩,⟨Z1592,(R Z6727 u108 108),Z1592,Z1592⟩,⟨Z2719,(R (R Z7810 u52 52) u116 116),Z2719,Z2719⟩,(R (R Z4428 u32 32) u96 96)⟩,⟨⟨(R Z810 u96 96),(R Z5575 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1900,(R Z6967 u108 108),Z1900,Z1900⟩,(R u123 (R u121 Z3059 121) 123),(R (R Z4833 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4876,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z901,(R (R Z5612 u32 32) u96 96),Z901,Z901⟩,⟨Z1951,Z7038,Z1951,Z1951⟩,Z3326⟩,⟨⟨(R u71 Z325 71),(R (R Z5120 u32 32) u96 96),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1075,Z5761,Z1075,Z1075⟩,⟨(R Z2213 u59 59),(R (R Z7381 u52 52) u116 116),(R Z2213 u59 59),(R Z2213 u59 59)⟩,Z3656⟩,⟨⟨Z518,(R Z5325 u124 124),Z518,Z518⟩,⟨(R u28 Z1346 28),Z5861,(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2449,Z7660,Z2449,Z2449⟩,Z3866⟩,⟨⟨(R u94 Z692 94),(R Z5486 u124 124),(R u94 Z692 94),(R u94 Z692 94)⟩,⟨Z1743,Z6830,Z1743,Z1743⟩,Z2854,(R (R Z4468 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4950 u124 124),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z940,(R (R Z5631 u32 32) u96 96),Z940,Z940⟩,⟨(R u71 Z2016 71),(R (R Z7150 u52 52) u116 116),(R u71 Z2016 71),(R u71 Z2016 71)⟩,Z3425⟩,⟨⟨(R u71 Z361 71),(R Z5185 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u94 Z1116 94),Z5783,(R u94 Z1116 94),(R u94 Z1116 94)⟩,⟨Z2252,Z7463,Z2252,Z2252⟩,Z3721⟩,⟨⟨(R u28 Z554 28),Z5367,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1414 28),Z6175,(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),(R Z7714 u108 108),(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩,Z3980⟩,⟨⟨(R u71 Z742 71),(R (R Z5517 u32 32) u96 96),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1802,(R Z6865 u108 108),Z1802,Z1802⟩,Z2876,(R Z4749 u124 124)⟩⟩,⟨⟨⟨Z188,Z5015,Z188,Z188⟩,⟨(R u28 Z981 28),(R (R (R Z5650 u32 32) u96 96) u124 124),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z2071,(R Z7223 u108 108),Z2071,Z2071⟩,Z3500⟩,⟨⟨(R u65 Z418 65),(R (R Z5236 u32 32) u96 96),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u71 Z1167 71),Z5810,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2336,(R Z7518 u108 108),Z2336,Z2336⟩,Z3763⟩,⟨⟨(R (R Z598 u92 92) u108 108),Z5404,(R (R Z598 u92 92) u108 108),(R (R Z598 u92 92) u108 108)⟩,⟨(R u126 (R u94 Z1544 94) 126),Z6635,(R u126 (R u94 Z1544 94) 126),(R u126 (R u94 Z1544 94) 126)⟩,⟨Z2629,(R (R Z7785 u52 52) u116 116),Z2629,Z2629⟩,(R (R Z4263 u32 32) u96 96)⟩,⟨⟨Z785,Z5550,Z785,Z785⟩,⟨(R u36 Z1833 36),(R Z6913 u108 108),(R u36 Z1833 36),(R u36 Z1833 36)⟩,(R u57 Z2945 57),Z4804⟩⟩,⟨⟨⟨Z269,(R Z5056 u124 124),Z269,Z269⟩,⟨Z1044,Z5742,Z1044,Z1044⟩,⟨(R Z2159 u46 46),(R (R Z7292 u52 52) u116 116),(R Z2159 u46 46),(R Z2159 u46 46)⟩,Z3566⟩,⟨⟨Z480,Z5281,Z480,Z480⟩,⟨(R Z1229 u96 96),(R Z5837 u124 124),(R Z1229 u96 96),(R Z1229 u96 96)⟩,⟨Z2427,(R Z7601 u108 108),Z2427,Z2427⟩,Z3826⟩,⟨⟨Z649,(R (R Z5437 u32 32) u96 96),Z649,Z649⟩,⟨(R Z1601 u96 96),(R Z6744 u108 108),(R Z1601 u96 96),(R Z1601 u96 96)⟩,⟨(R Z2743 u54 54),(R (R Z7821 u52 52) u116 116),(R Z2743 u54 54),(R Z2743 u54 54)⟩,(R (R Z4436 u32 32) u96 96)⟩,⟨⟨(R u1 Z823 1),(R Z5582 u124 124),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1908,(R (R Z6980 u52 52) u116 116),Z1908,Z1908⟩,(R u62 (R u57 Z3125 57) 62),(R (R Z4837 u32 32) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4861,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z864,(R (R Z5598 u32 32) u96 96),Z864,Z864⟩,⟨Z1920,(R Z7005 u108 108),Z1920,Z1920⟩,Z3211⟩,⟨⟨Z296,(R (R Z5075 u32 32) u96 96),Z296,Z296⟩,⟨Z1053,(R Z5750 u124 124),Z1053,Z1053⟩,⟨(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R Z7318 u52 52) u116 116),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122),(R (R (R (R Z2185 u105 105) u108 108) u110 110) u122 122)⟩,Z3589⟩,⟨⟨Z486,Z5294,Z486,Z486⟩,⟨(R Z1234 u96 96),(R Z5845 u124 124),(R Z1234 u96 96),(R Z1234 u96 96)⟩,⟨Z2432,(R (R Z7621 u52 52) u116 116),Z2432,Z2432⟩,Z3833⟩,⟨⟨Z654,(R (R Z5442 u32 32) u96 96),Z654,Z654⟩,⟨(R u1 Z1666 1),(R Z6775 u108 108),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R (R Z2769 u118 118) u125 125),(R Z7829 u108 108),(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩,(R (R Z4448 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4887 u124 124),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z906,(R (R Z5617 u32 32) u96 96),Z906,Z906⟩,⟨(R (R Z1974 u110 110) u118 118),Z7069,(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,Z3355⟩,⟨⟨(R u71 Z330 71),(R (R (R Z5125 u32 32) u96 96) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1088,Z5770,Z1088,Z1088⟩,⟨(R u123 Z2235 123),(R Z7394 u108 108),(R u123 Z2235 123),(R u123 Z2235 123)⟩,Z3675⟩,⟨⟨Z526,(R (R Z5342 u32 32) u96 96),Z526,Z526⟩,⟨(R u123 Z1387 123),(R Z5869 u124 124),(R u123 Z1387 123),(R u123 Z1387 123)⟩,⟨Z2454,(R Z7682 u108 108),Z2454,Z2454⟩,Z3876⟩,⟨⟨(R u7 Z714 7),(R Z5501 u124 124),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1757,(R (R Z6837 u52 52) u116 116),Z1757,Z1757⟩,Z2860,Z4620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z4980 u32 32) u96 96),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z952,(R (R Z5637 u32 32) u96 96),Z952,Z952⟩,⟨(R u71 Z2023 71),Z7179,(R u71 Z2023 71),(R u71 Z2023 71)⟩,Z3446⟩,⟨⟨(R u71 Z366 71),Z5202,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u7 Z1137 7),(R Z5788 u124 124),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2258,Z7473,Z2258,Z2258⟩,Z3738⟩,⟨⟨(R u28 Z563 28),Z5376,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R Z1469 u30 30),(R (R Z6341 u52 52) u116 116),(R Z1469 u30 30),(R Z1469 u30 30)⟩,⟨Z2570,Z7769,Z2570,Z2570⟩,(R (R Z4072 u32 32) u96 96)⟩,⟨⟨(R u71 Z751 71),Z5536,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1815 u100 100),(R Z6878 u108 108),(R Z1815 u100 100),(R Z1815 u100 100)⟩,(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z4766 u124 124)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5032,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z999,Z5713,Z999,Z999⟩,⟨(R Z2079 u100 100),(R (R Z7246 u52 52) u116 116),(R Z2079 u100 100),(R Z2079 u100 100)⟩,Z3522⟩,⟨⟨Z453,(R (R Z5242 u32 32) u96 96),Z453,Z453⟩,⟨Z1182,(R Z5816 u124 124),Z1182,Z1182⟩,⟨(R (R Z2347 u105 105) u125 125),(R (R Z7550 u52 52) u116 116),(R (R Z2347 u105 105) u125 125),(R (R Z2347 u105 105) u125 125)⟩,Z3782⟩,⟨⟨Z621,(R Z5413 u124 124),Z621,Z621⟩,⟨Z1564,(R Z6697 u108 108),Z1564,Z1564⟩,⟨(R (R Z2638 u52 52) u59 59),(R (R (R Z7792 u52 52) u108 108) u116 116),(R (R Z2638 u52 52) u59 59),(R (R Z2638 u52 52) u59 59)⟩,(R (R Z4319 u32 32) u96 96)⟩,⟨⟨Z799,Z5562,Z799,Z799⟩,⟨Z1871,(R (R Z6930 u52 52) u116 116),Z1871,Z1871⟩,(R u62 (R u57 Z2970 57) 62),(R Z4824 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4868,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z882,(R (R Z5604 u32 32) u96 96),Z882,Z882⟩,⟨Z1924,(R Z7018 u108 108),Z1924,Z1924⟩,(R (R Z3234 u59 59) u64 64)⟩,⟨⟨(R u7 Z317 7),(R (R Z5102 u32 32) u96 96),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1062,Z5754,Z1062,Z1062⟩,⟨Z2189,(R (R Z7351 u52 52) u116 116),Z2189,Z2189⟩,Z3595⟩,⟨⟨Z490,(R Z5301 u124 124),Z490,Z490⟩,⟨Z1288,(R Z5850 u124 124),Z1288,Z1288⟩,⟨Z2437,(R Z7639 u108 108),Z2437,Z2437⟩,Z3854⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5466,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1698 65),(R Z6789 u108 108),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2826,(R (R Z7842 u52 52) u116 116),Z2826,Z2826⟩,(R (R Z4456 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R Z4899 u124 124),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z911,(R (R Z5621 u32 32) u96 96),Z911,Z911⟩,⟨(R u7 Z1992 7),Z7088,(R u7 Z1992 7),(R u7 Z1992 7)⟩,Z3375⟩,⟨⟨(R u7 Z335 7),Z5150,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1103,Z5776,Z1103,Z1103⟩,⟨Z2245,(R Z7430 u108 108),Z2245,Z2245⟩,Z3710⟩,⟨⟨Z541,(R (R Z5346 u32 32) u96 96),Z541,Z541⟩,⟨(R u28 Z1398 28),Z6041,(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R (R Z2478 u46 46) u64 64),(R Z7701 u108 108),(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3880⟩,⟨⟨(R u7 Z722 7),(R (R Z5510 u32 32) u96 96),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R Z1761 u100 100),(R Z6852 u108 108),(R Z1761 u100 100),(R Z1761 u100 100)⟩,Z2866,Z4672⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z4985 u32 32) u96 96),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z967,(R (R Z5642 u32 32) u96 96),Z967,Z967⟩,⟨Z2044,Z7202,Z2044,Z2044⟩,Z3458⟩,⟨⟨(R u71 Z370 71),Z5211,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u7 Z1146 7),Z5796,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2262 36),(R Z7485 u108 108),(R u36 Z2262 36),(R u36 Z2262 36)⟩,Z3754⟩,⟨⟨Z574,Z5389,Z574,Z574⟩,⟨(R u94 Z1476 94),(R (R Z6525 u52 52) u116 116),(R u94 Z1476 94),(R u94 Z1476 94)⟩,⟨(R (R Z2586 u52 52) u54 54),(R (R Z7774 u52 52) u116 116),(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩,(R (R Z4138 u32 32) u96 96)⟩,⟨⟨Z771,Z5543,Z771,Z771⟩,⟨(R u36 Z1820 36),Z6888,(R u36 Z1820 36),(R u36 Z1820 36)⟩,(R (R Z2927 u116 116) u118 118),Z4775⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5045 u124 124),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1018 u92 92) u116 116),(R Z5723 u124 124),(R (R Z1018 u92 92) u116 116),(R (R Z1018 u92 92) u116 116)⟩,⟨(R u57 Z2089 57),Z7262,(R u57 Z2089 57),(R u57 Z2089 57)⟩,Z3534⟩,⟨⟨Z467,Z5262,Z467,Z467⟩,⟨Z1209,(R Z5830 u124 124),Z1209,Z1209⟩,⟨Z2406,(R Z7563 u108 108),Z2406,Z2406⟩,Z3787⟩,⟨⟨Z635,(R (R Z5418 u32 32) u96 96),Z635,Z635⟩,⟨(R Z1574 u32 32),Z6717,(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨Z2658,(R Z7799 u108 108),Z2658,Z2658⟩,Z4408⟩,⟨⟨(R Z807 u96 96),(R Z5570 u124 124),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨Z1893,Z6950,Z1893,Z1893⟩,(R u123 (R u121 Z3056 121) 123),(R (R Z4830 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4872,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z894,(R (R Z5609 u32 32) u96 96),Z894,Z894⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z7031 u108 108),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u71 Z321 71),(R (R Z5117 u32 32) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1072,Z5758,Z1072,Z1072⟩,⟨Z2207,(R Z7373 u108 108),Z2207,Z2207⟩,Z3620⟩,⟨⟨Z503,(R Z5310 u124 124),Z503,Z503⟩,⟨(R u94 Z1331 94),(R Z5858 u124 124),(R u94 Z1331 94),(R u94 Z1331 94)⟩,⟨Z2441,(R Z7656 u108 108),Z2441,Z2441⟩,Z3861⟩,⟨⟨(R u94 Z684 94),(R Z5471 u124 124),(R u94 Z684 94),(R u94 Z684 94)⟩,⟨(R u36 Z1724 36),(R Z6814 u108 108),(R u36 Z1724 36),(R u36 Z1724 36)⟩,⟨Z2842,(R Z7850 u108 108),Z2842,Z2842⟩,(R (R (R Z4463 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R Z4919 u124 124),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z917,(R (R Z5626 u32 32) u96 96),Z917,Z917⟩,⟨(R u71 Z2010 71),(R Z7141 u108 108),(R u71 Z2010 71),(R u71 Z2010 71)⟩,Z3388⟩,⟨⟨(R u7 Z340 7),(R Z5170 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u94 Z1110 94),Z5780,(R u94 Z1110 94),(R u94 Z1110 94)⟩,⟨Z2249,(R Z7457 u108 108),Z2249,Z2249⟩,Z3716⟩,⟨⟨Z546,(R (R (R Z5350 u32 32) u96 96) u124 124),Z546,Z546⟩,⟨(R u28 Z1408 28),Z6083,(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),(R Z7708 u108 108),(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩,Z3884⟩,⟨⟨(R u71 Z736 71),(R (R Z5514 u32 32) u96 96),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u36 Z1771 36),(R Z6859 u108 108),(R u36 Z1771 36),(R u36 Z1771 36)⟩,Z2873,(R Z4732 u124 124)⟩⟩,⟨⟨⟨Z141,(R (R Z4990 u32 32) u96 96),Z141,Z141⟩,⟨(R u28 Z972 28),(R (R Z5647 u32 32) u96 96),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z2059,(R Z7211 u108 108),Z2059,Z2059⟩,Z3473⟩,⟨⟨(R u1 Z392 1),(R (R Z5222 u32 32) u96 96),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u71 Z1161 71),(R Z5805 u124 124),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R Z2318 u46 46),(R Z7508 u108 108),(R Z2318 u46 46),(R Z2318 u46 46)⟩,Z3759⟩,⟨⟨(R (R Z595 u92 92) u108 108),Z5397,(R (R Z595 u92 92) u108 108),(R (R Z595 u92 92) u108 108)⟩,⟨(R u126 (R u94 Z1533 94) 126),Z6589,(R u126 (R u94 Z1533 94) 126),(R u126 (R u94 Z1533 94) 126)⟩,⟨(R (R (R Z2612 u116 116) u118 118) u122 122),Z7779,(R (R (R Z2612 u116 116) u118 118) u122 122),(R (R (R Z2612 u116 116) u118 118) u122 122)⟩,(R (R Z4204 u32 32) u96 96)⟩,⟨⟨(R Z781 u32 32),Z5547,(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u36 Z1827 36),Z6903,(R u36 Z1827 36),(R u36 Z1827 36)⟩,(R u57 Z2942 57),(R (R Z4786 u32 32) u96 96)⟩⟩,⟨⟨⟨Z247,Z5053,Z247,Z247⟩,⟨(R (R Z1022 u92 92) u116 116),Z5738,(R (R Z1022 u92 92) u116 116),(R (R Z1022 u92 92) u116 116)⟩,⟨Z2145,(R Z7287 u108 108),Z2145,Z2145⟩,Z3548⟩,⟨⟨Z476,Z5271,Z476,Z476⟩,⟨Z1221,Z5834,Z1221,Z1221⟩,⟨Z2415,Z7597,Z2415,Z2415⟩,Z3805⟩,⟨⟨Z644,(R (R Z5434 u32 32) u96 96),Z644,Z644⟩,⟨Z1594,Z6731,Z1594,Z1594⟩,⟨Z2735,(R Z7812 u108 108),Z2735,Z2735⟩,(R (R Z4430 u32 32) u96 96)⟩,⟨⟨Z811,Z5576,Z811,Z811⟩,⟨Z1902,Z6975,Z1902,Z1902⟩,(R u123 (R u121 Z3060 121) 123),(R (R Z4834 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z4881 u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,(R (R Z5613 u32 32) u96 96),Z902,Z902⟩,⟨Z1954,(R Z7049 u108 108),Z1954,Z1954⟩,Z3335⟩,⟨⟨(R u71 Z326 71),(R (R Z5121 u32 32) u96 96),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1076,Z5762,Z1076,Z1076⟩,⟨(R Z2214 u59 59),(R Z7384 u108 108),(R Z2214 u59 59),(R Z2214 u59 59)⟩,Z3658⟩,⟨⟨Z520,(R (R Z5327 u32 32) u96 96),Z520,Z520⟩,⟨(R u28 Z1347 28),(R Z5862 u124 124),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2450,(R Z7663 u108 108),Z2450,Z2450⟩,Z3868⟩,⟨⟨(R Z700 u110 110),Z5488,(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1744,Z6831,Z1744,Z1744⟩,Z2855,(R Z4548 u124 124)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4951,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z945,(R (R Z5632 u32 32) u96 96),Z945,Z945⟩,⟨(R u71 Z2018 71),(R Z7154 u108 108),(R u71 Z2018 71),(R u71 Z2018 71)⟩,Z3427⟩,⟨⟨(R u71 Z362 71),(R Z5190 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u94 Z1119 94),(R Z5784 u124 124),(R u94 Z1119 94),(R u94 Z1119 94)⟩,⟨(R u36 Z2253 36),(R Z7464 u108 108),(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3722⟩,⟨⟨(R u28 Z556 28),Z5368,(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R (R u28 Z1419 28) u32 32),(R Z6217 u108 108),(R (R u28 Z1419 28) u32 32),(R (R u28 Z1419 28) u32 32)⟩,⟨(R u57 Z2509 57),(R Z7719 u108 108),(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3984⟩,⟨⟨(R u71 Z745 71),(R (R (R Z5519 u32 32) u96 96) u124 124),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1803,(R (R Z6867 u52 52) u116 116),Z1803,Z1803⟩,Z2877,Z4751⟩⟩,⟨⟨⟨(R Z189 u100 100),Z5017,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z982,(R (R (R Z5652 u32 32) u96 96) u124 124),Z982,Z982⟩,⟨Z2072,(R (R Z7225 u52 52) u116 116),Z2072,Z2072⟩,Z3501⟩,⟨⟨(R u65 Z424 65),(R (R Z5237 u32 32) u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u71 Z1169 71),Z5811,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R Z7520 u52 52) u116 116),(R (R (R Z2342 u105 105) u110 110) u125 125),(R (R (R Z2342 u105 105) u110 110) u125 125)⟩,Z3775⟩,⟨⟨Z599,(R Z5406 u124 124),Z599,Z599⟩,⟨(R u126 (R u94 Z1545 94) 126),(R Z6639 u108 108),(R u126 (R u94 Z1545 94) 126),(R u126 (R u94 Z1545 94) 126)⟩,⟨Z2632,(R Z7787 u108 108),Z2632,Z2632⟩,(R (R Z4264 u32 32) u96 96)⟩,⟨⟨Z788,Z5552,Z788,Z788⟩,⟨(R u36 Z1836 36),Z6919,(R u36 Z1836 36),(R u36 Z1836 36)⟩,(R u57 Z2946 57),(R Z4811 u124 124)⟩⟩,⟨⟨⟨Z270,Z5058,Z270,Z270⟩,⟨Z1046,Z5743,Z1046,Z1046⟩,⟨Z2160,Z7294,Z2160,Z2160⟩,Z3569⟩,⟨⟨Z481,(R Z5283 u124 124),Z481,Z481⟩,⟨(R Z1230 u96 96),Z5839,(R Z1230 u96 96),(R Z1230 u96 96)⟩,⟨Z2428,(R (R Z7603 u52 52) u116 116),Z2428,Z2428⟩,Z3827⟩,⟨⟨Z650,(R (R Z5438 u32 32) u96 96),Z650,Z650⟩,⟨(R Z1602 u96 96),Z6749,(R Z1602 u96 96),(R Z1602 u96 96)⟩,⟨(R Z2744 u54 54),(R Z7823 u108 108),(R Z2744 u54 54),(R Z2744 u54 54)⟩,(R (R Z4440 u32 32) u96 96)⟩,⟨⟨(R u65 Z840 65),Z5583,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1909,Z6983,Z1909,Z1909⟩,(R u62 (R u57 Z3129 57) 62),Z4849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4862,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z875,(R (R Z5599 u32 32) u96 96),Z875,Z875⟩,⟨Z1921,Z7006,Z1921,Z1921⟩,Z3231⟩,⟨⟨Z297,(R Z5086 u124 124),Z297,Z297⟩,⟨Z1056,Z5751,Z1056,Z1056⟩,⟨(R (R (R Z2186 u105 105) u108 108) u122 122),(R Z7328 u108 108),(R (R (R Z2186 u105 105) u108 108) u122 122),(R (R (R Z2186 u105 105) u108 108) u122 122)⟩,Z3591⟩,⟨⟨Z487,(R Z5296 u124 124),Z487,Z487⟩,⟨(R u57 Z1239 57),Z5846,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2433,(R Z7623 u108 108),Z2433,Z2433⟩,Z3837⟩,⟨⟨Z657,Z5454,Z657,Z657⟩,⟨(R u1 Z1672 1),Z6785,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R Z7832 u52 52) u116 116),(R (R (R Z2770 u113 113) u118 118) u125 125),(R (R (R Z2770 u113 113) u118 118) u125 125)⟩,(R (R Z4450 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4888,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z908,(R (R Z5618 u32 32) u96 96),Z908,Z908⟩,⟨(R (R Z1975 u110 110) u118 118),Z7073,(R (R Z1975 u110 110) u118 118),(R (R Z1975 u110 110) u118 118)⟩,Z3357⟩,⟨⟨(R u71 Z331 71),(R (R Z5126 u32 32) u96 96),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z5772 u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R (R Z2237 u105 105) u108 108),(R (R Z7397 u52 52) u116 116),(R (R Z2237 u105 105) u108 108),(R (R Z2237 u105 105) u108 108)⟩,Z3677⟩,⟨⟨Z529,(R (R Z5343 u32 32) u96 96),Z529,Z529⟩,⟨(R (R Z1388 u89 89) u92 92),Z5870,(R (R Z1388 u89 89) u92 92),(R (R Z1388 u89 89) u92 92)⟩,⟨Z2461,(R (R (R Z7683 u52 52) u108 108) u116 116),Z2461,Z2461⟩,Z3877⟩,⟨⟨(R u7 Z716 7),(R Z5504 u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1758,Z6848,Z1758,Z1758⟩,Z2862,Z4624⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z4981 u32 32) u96 96),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z954,(R (R Z5638 u32 32) u96 96),Z954,Z954⟩,⟨Z2030,(R Z7184 u108 108),Z2030,Z2030⟩,Z3451⟩,⟨⟨(R u71 Z367 71),Z5204,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u7 Z1139 7),Z5790,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u36 Z2259 36),(R Z7475 u108 108),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3739⟩,⟨⟨(R u28 Z565 28),(R Z5380 u124 124),(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R Z1470 u30 30),(R (R Z6343 u52 52) u116 116),(R Z1470 u30 30),(R Z1470 u30 30)⟩,⟨(R (R Z2581 u52 52) u54 54),Z7770,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩,Z4108⟩,⟨⟨Z754,(R Z5540 u124 124),Z754,Z754⟩,⟨(R Z1816 u100 100),(R (R (R Z6879 u52 52) u108 108) u116 116),(R Z1816 u100 100),(R Z1816 u100 100)⟩,Z2914,Z4770⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5034 u124 124),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1002,Z5714,Z1002,Z1002⟩,⟨(R Z2081 u100 100),Z7258,(R Z2081 u100 100),(R Z2081 u100 100)⟩,Z3527⟩,⟨⟨Z456,(R (R Z5243 u32 32) u96 96),Z456,Z456⟩,⟨Z1195,Z5817,Z1195,Z1195⟩,⟨Z2401,(R Z7553 u108 108),Z2401,Z2401⟩,Z3783⟩,⟨⟨Z626,Z5414,Z626,Z626⟩,⟨Z1565,Z6713,Z1565,Z1565⟩,⟨(R Z2639 u59 59),(R Z7793 u108 108),(R Z2639 u59 59),(R Z2639 u59 59)⟩,(R (R Z4320 u32 32) u96 96)⟩,⟨⟨Z802,(R Z5564 u124 124),Z802,Z802⟩,⟨Z1874,Z6933,Z1874,Z1874⟩,(R u62 (R u57 Z2971 57) 62),(R (R Z4827 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4869,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z885,(R (R (R Z5606 u32 32) u96 96) u124 124),Z885,Z885⟩,⟨Z1928,(R Z7023 u108 108),Z1928,Z1928⟩,(R u123 Z3254 123)⟩,⟨⟨(R u71 Z318 71),(R Z5113 u124 124),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1064,Z5755,Z1064,Z1064⟩,⟨Z2194,Z7362,Z2194,Z2194⟩,Z3596⟩,⟨⟨Z491,(R Z5305 u124 124),Z491,Z491⟩,⟨(R u28 Z1290 28),(R Z5852 u124 124),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2438,(R (R Z7641 u52 52) u116 116),Z2438,Z2438⟩,Z3858⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z5467,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R (R Z1706 u105 105) u113 113),Z6794,(R (R Z1706 u105 105) u113 113),(R (R Z1706 u105 105) u113 113)⟩,⟨Z2827,(R (R (R Z7844 u52 52) u108 108) u116 116),Z2827,Z2827⟩,(R (R Z4458 u32 32) u96 96)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4901 u124 124),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z913,(R (R Z5622 u32 32) u96 96),Z913,Z913⟩,⟨(R u7 Z1993 7),(R Z7124 u108 108),(R u7 Z1993 7),(R u7 Z1993 7)⟩,Z3382⟩,⟨⟨(R u7 Z336 7),(R Z5155 u124 124),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u94 Z1104 94),(R Z5777 u124 124),(R u94 Z1104 94),(R u94 Z1104 94)⟩,⟨Z2246,(R Z7440 u108 108),Z2246,Z2246⟩,Z3712⟩,⟨⟨Z543,(R (R Z5347 u32 32) u96 96),Z543,Z543⟩,⟨(R u28 Z1402 28),Z6043,(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨(R (R Z2480 u46 46) u64 64),(R (R Z7703 u52 52) u116 116),(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3881⟩,⟨⟨(R u7 Z723 7),(R (R Z5511 u32 32) u96 96),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R Z1762 u100 100),(R (R Z6854 u52 52) u116 116),(R Z1762 u100 100),(R Z1762 u100 100)⟩,Z2868,(R Z4704 u124 124)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z4986 u32 32) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z968,(R (R Z5643 u32 32) u96 96),Z968,Z968⟩,⟨(R u36 Z2047 36),Z7203,(R u36 Z2047 36),(R u36 Z2047 36)⟩,Z3470⟩,⟨⟨Z386,Z5212,Z386,Z386⟩,⟨(R u7 Z1148 7),Z5798,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2295,Z7492,Z2295,Z2295⟩,Z3756⟩,⟨⟨Z577,Z5391,Z577,Z577⟩,⟨(R u94 Z1481 94),(R (R Z6527 u52 52) u116 116),(R u94 Z1481 94),(R u94 Z1481 94)⟩,⟨(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),Z7775,(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122),(R (R (R (R Z2607 u113 113) u116 116) u118 118) u122 122)⟩,(R (R Z4139 u32 32) u96 96)⟩,⟨⟨Z773,Z5544,Z773,Z773⟩,⟨(R u36 Z1822 36),Z6892,(R u36 Z1822 36),(R u36 Z1822 36)⟩,(R (R Z2928 u118 118) u128 128),Z4776⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5047,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z1019 u116 116),(R Z5730 u124 124),(R Z1019 u116 116),(R Z1019 u116 116)⟩,⟨(R u57 Z2095 57),(R (R Z7263 u52 52) u116 116),(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3545⟩,⟨⟨Z469,Z5264,Z469,Z469⟩,⟨Z1212,Z5831,Z1212,Z1212⟩,⟨Z2407,(R (R Z7564 u52 52) u116 116),Z2407,Z2407⟩,Z3789⟩,⟨⟨Z637,Z5430,Z637,Z637⟩,⟨Z1590,Z6719,Z1590,Z1590⟩,⟨(R u123 Z2659 123),(R (R Z7801 u52 52) u116 116),(R u123 Z2659 123),(R u123 Z2659 123)⟩,(R Z4416 u124 124)⟩,⟨⟨(R Z808 u96 96),Z5573,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨Z1898,(R Z6955 u108 108),Z1898,Z1898⟩,(R u123 (R u121 Z3057 121) 123),(R (R Z4831 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4874 u124 124),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z897,(R (R Z5610 u32 32) u96 96),Z897,Z897⟩,⟨(R (R Z1949 u46 46) u54 54),(R (R (R Z7032 u52 52) u108 108) u116 116),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,Z3317⟩,⟨⟨(R u71 Z322 71),(R (R Z5118 u32 32) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1073,(R Z5759 u124 124),Z1073,Z1073⟩,⟨(R Z2210 u59 59),(R (R Z7375 u52 52) u116 116),(R Z2210 u59 59),(R Z2210 u59 59)⟩,Z3651⟩,⟨⟨Z514,(R Z5312 u124 124),Z514,Z514⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z5859,(R (R (R Z1338 u89 89) u92 92) u122 122),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩,⟨Z2443,(R (R Z7658 u52 52) u116 116),Z2443,Z2443⟩,Z3862⟩,⟨⟨(R u94 Z686 94),Z5472,(R u94 Z686 94),(R u94 Z686 94)⟩,⟨(R u36 Z1726 36),(R (R Z6816 u52 52) u116 116),(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨Z2852,(R (R (R Z7851 u52 52) u108 108) u116 116),Z2852,Z2852⟩,(R (R (R Z4464 u32 32) u96 96) u124 124)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z4924 u32 32) u96 96),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z926,(R (R Z5627 u32 32) u96 96),Z926,Z926⟩,⟨(R u71 Z2012 71),Z7142,(R u71 Z2012 71),(R u71 Z2012 71)⟩,Z3422⟩,⟨⟨(R u7 Z342 7),(R Z5176 u124 124),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u94 Z1113 94),(R Z5781 u124 124),(R u94 Z1113 94),(R u94 Z1113 94)⟩,⟨(R u36 Z2250 36),(R (R Z7459 u52 52) u116 116),(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3718⟩,⟨⟨(R u28 Z549 28),(R (R Z5351 u32 32) u96 96),(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u28 Z1409 28),(R (R Z6095 u52 52) u116 116),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨(R (R Z2504 u110 110) u128 128),(R (R Z7710 u52 52) u116 116),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3885⟩,⟨⟨(R u71 Z739 71),(R (R Z5515 u32 32) u96 96),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u36 Z1773 36),(R (R Z6861 u52 52) u116 116),(R u36 Z1773 36),(R u36 Z1773 36)⟩,Z2874,(R (R Z4738 u32 32) u96 96)⟩⟩,⟨⟨⟨Z162,Z5002,Z162,Z162⟩,⟨(R u28 Z975 28),(R (R (R Z5648 u32 32) u96 96) u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z2064,(R (R Z7213 u52 52) u116 116),Z2064,Z2064⟩,Z3488⟩,⟨⟨(R u1 Z398 1),Z5227,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u71 Z1163 71),Z5808,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R Z2319 u46 46),(R (R Z7510 u52 52) u116 116),(R Z2319 u46 46),(R Z2319 u46 46)⟩,Z3760⟩,⟨⟨(R (R Z596 u92 92) u108 108),Z5399,(R (R Z596 u92 92) u108 108),(R (R Z596 u92 92) u108 108)⟩,⟨(R u126 (R u94 Z1535 94) 126),(R Z6615 u108 108),(R u126 (R u94 Z1535 94) 126),(R u126 (R u94 Z1535 94) 126)⟩,⟨Z2613,(R (R Z7780 u52 52) u116 116),Z2613,Z2613⟩,(R Z4248 u124 124)⟩,⟨⟨(R Z783 u32 32),Z5548,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u36 Z1829 36),Z6905,(R u36 Z1829 36),(R u36 Z1829 36)⟩,(R u57 Z2943 57),(R Z4797 u124 124)⟩⟩,⟨⟨⟨Z267,(R Z5054 u124 124),Z267,Z267⟩,⟨Z1023,Z5739,Z1023,Z1023⟩,⟨Z2151,(R (R (R Z7288 u52 52) u108 108) u116 116),Z2151,Z2151⟩,Z3550⟩,⟨⟨Z477,Z5274,Z477,Z477⟩,⟨Z1224,(R Z5835 u124 124),Z1224,Z1224⟩,⟨Z2420,Z7598,Z2420,Z2420⟩,Z3806⟩,⟨⟨Z646,(R (R Z5435 u32 32) u96 96),Z646,Z646⟩,⟨Z1595,Z6732,Z1595,Z1595⟩,⟨(R Z2740 u54 54),(R (R (R Z7813 u52 52) u108 108) u116 116),(R Z2740 u54 54),(R Z2740 u54 54)⟩,(R (R Z4432 u32 32) u96 96)⟩,⟨⟨(R u1 Z814 1),(R Z5579 u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1903,Z6976,Z1903,Z1903⟩,(R (R u123 Z3069 123) u124 124),(R (R Z4835 u32 32) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4882,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,(R (R Z5614 u32 32) u96 96),Z903,Z903⟩,⟨Z1957,Z7055,Z1957,Z1957⟩,Z3337⟩,⟨⟨(R u71 Z327 71),(R (R Z5122 u32 32) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1077,(R Z5766 u124 124),Z1077,Z1077⟩,⟨(R u123 Z2232 123),(R Z7388 u108 108),(R u123 Z2232 123),(R u123 Z2232 123)⟩,Z3663⟩,⟨⟨Z522,Z5332,Z522,Z522⟩,⟨(R u28 Z1349 28),(R Z5864 u124 124),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2451,(R (R Z7665 u52 52) u116 116),Z2451,Z2451⟩,Z3873⟩,⟨⟨Z705,(R Z5492 u124 124),Z705,Z705⟩,⟨Z1746,Z6832,Z1746,Z1746⟩,Z2857,Z4560⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z4953 u32 32) u96 96),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z947,(R (R Z5633 u32 32) u96 96),Z947,Z947⟩,⟨(R u71 Z2019 71),(R Z7167 u108 108),(R u71 Z2019 71),(R u71 Z2019 71)⟩,Z3428⟩,⟨⟨(R u71 Z363 71),(R Z5192 u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1125 u118 118),Z5785,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z2254,(R (R Z7466 u52 52) u116 116),Z2254,Z2254⟩,Z3733⟩,⟨⟨(R u28 Z558 28),Z5369,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R (R u28 Z1420 28) u32 32),Z6265,(R (R u28 Z1420 28) u32 32),(R (R u28 Z1420 28) u32 32)⟩,⟨(R u57 Z2512 57),(R Z7727 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3990⟩,⟨⟨(R u71 Z746 71),(R (R Z5520 u32 32) u96 96),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1808,(R Z6870 u108 108),Z1808,Z1808⟩,Z2878,(R (R Z4755 u32 32) u96 96)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5019 u124 124),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u28 Z984 28),Z5708,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨Z2076,Z7227,Z2076,Z2076⟩,Z3505⟩,⟨⟨(R (R Z436 u89 89) u105 105),(R (R Z5238 u32 32) u96 96),(R (R Z436 u89 89) u105 105),(R (R Z436 u89 89) u105 105)⟩,⟨(R u71 Z1171 71),(R Z5812 u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R (R Z2344 u105 105) u110 110) u125 125),Z7531,(R (R (R Z2344 u105 105) u110 110) u125 125),(R (R (R Z2344 u105 105) u110 110) u125 125)⟩,Z3776⟩,⟨⟨Z609,Z5407,Z609,Z609⟩,⟨(R u126 (R u94 Z1546 94) 126),(R (R Z6647 u52 52) u116 116),(R u126 (R u94 Z1546 94) 126),(R u126 (R u94 Z1546 94) 126)⟩,⟨(R (R Z2634 u52 52) u59 59),(R (R Z7789 u52 52) u116 116),(R (R Z2634 u52 52) u59 59),(R (R Z2634 u52 52) u59 59)⟩,Z4276⟩,⟨⟨Z791,(R Z5557 u124 124),Z791,Z791⟩,⟨(R (R u36 Z1839 36) u52 52),Z6920,(R (R u36 Z1839 36) u52 52),(R (R u36 Z1839 36) u52 52)⟩,(R u57 Z2947 57),(R (R Z4813 u32 32) u96 96)⟩⟩,⟨⟨⟨Z289,(R (R Z5060 u32 32) u96 96),Z289,Z289⟩,⟨Z1047,Z5744,Z1047,Z1047⟩,⟨(R Z2161 u46 46),Z7298,(R Z2161 u46 46),(R Z2161 u46 46)⟩,Z3570⟩,⟨⟨Z482,Z5288,Z482,Z482⟩,⟨Z1231,(R Z5841 u124 124),Z1231,Z1231⟩,⟨Z2429,(R (R Z7610 u52 52) u116 116),Z2429,Z2429⟩,Z3828⟩,⟨⟨Z651,(R (R Z5439 u32 32) u96 96),Z651,Z651⟩,⟨(R Z1603 u96 96),Z6755,(R Z1603 u96 96),(R Z1603 u96 96)⟩,⟨Z2761,(R (R Z7825 u52 52) u116 116),Z2761,Z2761⟩,(R (R Z4442 u32 32) u96 96)⟩,⟨⟨(R u65 Z843 65),(R Z5584 u124 124),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1911,(R Z6988 u108 108),Z1911,Z1911⟩,(R u62 (R u57 Z3130 57) 62),Z4852⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27772 ok27772)
