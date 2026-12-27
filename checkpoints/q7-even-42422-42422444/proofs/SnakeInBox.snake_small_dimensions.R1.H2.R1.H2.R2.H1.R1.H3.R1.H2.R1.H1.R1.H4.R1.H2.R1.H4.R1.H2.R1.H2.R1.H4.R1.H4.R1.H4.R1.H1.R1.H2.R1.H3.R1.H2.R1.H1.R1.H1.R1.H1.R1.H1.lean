import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s40253 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3293463) (lf 792708304429301768) (lf 90117)) (node (lf 2214846491) (lf 15435874315) (lf 7969876249829001691198) (lf 2214846491)) (node (lf 15235375299) (lf 1026938369496236072) (lf 15235375299) (lf 15235375299)) (node (lf 123710025162911) (lf 1008918473831350348) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 10268844169) (lf 3195211) (lf 7453178237092054122508) (lf 10268844169)) (node (lf 125906229502117) (lf 7822194189957278826520) (lf 125906229502117) (lf 125906229502117)) (node (lf 99740291233317385788735498) (lf 1080958476085968940) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 131407143297191) (lf 131949851967578) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 14026940553) (lf 3252619) (lf 130852218683414) (lf 14026940553)) (node (lf 130303739125925) (lf 7822194192156302082076) (lf 130303739125925) (lf 130303739125925)) (node (lf 15101206673) (lf 125356540198966) (lf 15101206673) (lf 15101206673)) (node (lf 1007715) (lf 1130494775867523092) (lf 1007715) (lf 1007715))) (node (node (lf 18143619751945) (lf 131950455947304) (lf 7453250305681208459296) (lf 18143619751945)) (node (lf 135802505322663) (lf 9150593952646429409308) (lf 135802505322663) (lf 135802505322663)) (node (lf 66526426865689) (lf 131955086458956) (lf 66526426865689) (lf 66526426865689)) (node (lf 2105595) (lf 1130514568285077542) (lf 2105595) (lf 2105595)))) (node (node (node (lf 1138823) (lf 3227941) (lf 7969732104954111623176) (lf 1138823)) (node (lf 999903581619609754) (lf 112159514902604) (lf 1071975471858253894) (lf 999903581619609754)) (node (lf 13758931077) (lf 8456585256) (lf 13758931077) (lf 13758931077)) (node (lf 12986944728738600517712) (lf 8412679184486756958292) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 81000834017446539126980612) (lf 3359063) (lf 7305676342096147333132) (lf 81000834017446539126980612)) (node (lf 88859811084653856798556166) (lf 117657945423896) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 114912724082885) (lf 12080332852) (lf 114912724082885) (lf 114912724082885)) (node (lf 58830516477995) (lf 136347898544234) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 14161240211) (lf 3359103) (lf 936839987327189014) (lf 14161240211)) (node (lf 3288719399) (lf 819740900128636956) (lf 3288719399) (lf 3288719399)) (node (lf 48933972369429) (lf 954863185017077814) (lf 48933972369429) (lf 48933972369429)) (node (lf 2056403) (lf 138001460477974) (lf 2056403) (lf 2056403))) (node (node (lf 118757994471572) (lf 1080958476085461003) (lf 7453250307880231714852) (lf 118757994471572)) (node (lf 8120508441) (lf 98962086723624) (lf 8120508441) (lf 8120508441)) (node (lf 123709622493337) (lf 14362165334) (lf 123709622493337) (lf 123709622493337)) (node (lf 1720444884832141406) (lf 1130514568956166192) (lf 1720444884832141406) (lf 1720444884832141406)))) (node (node (node (lf 1409392645) (lf 3522861) (lf 8191246156226359771144) (lf 1409392645)) (node (lf 123705863905425) (lf 7114276875) (lf 123705863905425) (lf 123705863905425)) (node (lf 15503777987) (lf 94565114003500) (lf 15503777987) (lf 15503777987)) (node (lf 7181475939) (lf 1117009263874359380) (lf 7181475939) (lf 7181475939))) (node (node (lf 647179) (lf 3375457) (lf 7969903243938975268876) (lf 647179)) (node (lf 3288670245) (lf 8486457120597125791768) (lf 3288670245) (lf 3288670245)) (node (lf 5436465223) (lf 9150539922645040398388) (lf 5436465223) (lf 5436465223)) (node (lf 7315497005) (lf 1130507969201946632) (lf 7315497005) (lf 7315497005))) (node (node (lf 86321931657349) (lf 918817896196046872) (lf 972886377069330454) (lf 86321931657349)) (node (lf 16107577488) (lf 10469851164) (lf 16107577488) (lf 16107577488)) (node (lf 9003002017000365523092) (lf 15435874362) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8121147495) (lf 1130517866014703642) (lf 8121147495) (lf 8121147495))) (node (node (lf 711654513434574986) (lf 12214255627) (lf 7305766428382346068006) (lf 711654513434574986)) (node (lf 4094074909) (lf 123151745237032) (lf 4094074909) (lf 4094074909)) (node (lf 104576584825607806998102042) (lf 15033417824) (lf 104576584825607806998102042) (lf 104576584825607806998102042)) (node (lf 3318163) (lf 1130517868833275972) (lf 3318163) (lf 3318163)))) (node (node (node (lf 7231862348606289805445) (lf 3522875) (lf 8191020978444014092300) (lf 7231862348606289805445)) (node (lf 12013854883) (lf 702645108646051864) (lf 12013854883) (lf 12013854883)) (node (lf 14027366537) (lf 9150503889449974857772) (lf 14027366537) (lf 14027366537)) (node (lf 15369543845) (lf 1035945570495938646) (lf 15369543845) (lf 15369543845))) (node (node (lf 1140957193) (lf 3391851) (lf 7969714097152671875092) (lf 1140957193)) (node (lf 1417261) (lf 9150620972045170425880) (lf 1417261) (lf 1417261)) (node (lf 1712209) (lf 1080962874132480052) (lf 1712209) (lf 1712209)) (node (lf 202317723697200) (lf 1130494775330652172) (lf 202317723697200) (lf 202317723697200))) (node (node (lf 84022336846697872777953286) (lf 94567328481320) (lf 7231889373497756303386) (lf 84022336846697872777953286)) (node (lf 4094074901) (lf 954848890023739420) (lf 4094074901) (lf 4094074901)) (node (lf 135804653068487) (lf 7114276922) (lf 135804653068487) (lf 135804653068487)) (node (lf 1693419988264583256) (lf 1130494776941264932) (lf 1693419988264583256) (lf 1693419988264583256))) (node (node (lf 103914654638235) (lf 136348770959418) (lf 1071965574374408234) (lf 103914654638235)) (node (lf 1564830) (lf 112156226453544) (lf 1564830) (lf 1564830)) (node (lf 14832803997) (lf 954875277229064268) (lf 14832803997) (lf 14832803997)) (node (lf 3293453) (lf 5460866824533992112136) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 155659) (lf 3244315) (lf 999873890375352328) (lf 155659)) (node (lf 2080595991) (lf 16107233392) (lf 7969930293024530235454) (lf 2080595991)) (node (lf 55531042086981) (lf 136347495645224) (lf 55531042086981) (lf 55531042086981)) (node (lf 123160269275294) (lf 1026932872340865100) (lf 123160269275294) (lf 123160269275294))) (node (node (lf 221195) (lf 3490125) (lf 6272613637970259607564) (lf 221195)) (node (lf 1026919682631049378) (lf 8855211858086892765208) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 113263389532298) (lf 819754092120686644) (lf 113263389532298) (lf 113263389532298)) (node (lf 1892581) (lf 1035951068054077536) (lf 1892581) (lf 1892581))) (node (node (lf 7674638256168252833928) (lf 3449251) (lf 936836688792256534) (lf 7674638256168252833928)) (node (lf 130304007577765) (lf 9150359765465805717532) (lf 130304007577765) (lf 130304007577765)) (node (lf 6107603027) (lf 136351656640566) (lf 6107603027) (lf 6107603027)) (node (lf 679987) (lf 1130511268542185492) (lf 679987) (lf 679987))) (node (node (lf 48929945329673) (lf 810742500255236140) (lf 7674701306558673305632) (lf 48929945329673)) (node (lf 135252212596902) (lf 85770363551772) (lf 135252212596902) (lf 135252212596902)) (node (lf 12691900407449987481624) (lf 14227816532) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2105589) (lf 138004682555430) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1204363) (lf 3309863) (lf 7969741112153366380552) (lf 1204363)) (node (lf 53328528777241) (lf 116554273030155) (lf 1071975472126689354) (lf 53328528777241)) (node (lf 125908377247941) (lf 810742496966901804) (lf 125908377247941) (lf 125908377247941)) (node (lf 123710025179297) (lf 1026937269984641108) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 95118293049477) (lf 3359067) (lf 8191120057635816423436) (lf 95118293049477)) (node (lf 127005875298467) (lf 126454038577176) (lf 127005875298467) (lf 127005875298467)) (node (lf 130305886871693) (lf 12080463924) (lf 130305886871693) (lf 130305886871693)) (node (lf 109412288167125515646877738) (lf 138001997799494) (lf 109412288167125515646877738) (lf 109412288167125515646877738))) (node (node (lf 46731190542357) (lf 3473791) (lf 855780690384781334) (lf 46731190542357)) (node (lf 4228243495) (lf 918820090991296540) (lf 4228243495) (lf 4228243495)) (node (lf 51132995510293) (lf 1008906378532306998) (lf 51132995510293) (lf 51132995510293)) (node (lf 1728691) (lf 138003205521430) (lf 1728691) (lf 1728691))) (node (node (lf 1269787) (lf 12080021515) (lf 7453277329477995986980) (lf 1269787)) (node (lf 33539064422427) (lf 98964502642728) (lf 33539064422427) (lf 33539064422427)) (node (lf 16711950553) (lf 15033172058) (lf 16711950553) (lf 16711950553)) (node (lf 17249018081) (lf 1130525564072607792) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630683653) (lf 3309873) (lf 5682263784414951669772) (lf 4630683653)) (node (lf 1008894837821472912) (lf 123152416636939) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 127008023044291) (lf 117659287601196) (lf 127008023044291) (lf 127008023044291)) (node (lf 15369789603) (lf 1080981565830021206) (lf 15369789603) (lf 15369789603))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 8191327223218675843084) (lf 81605370723245044590002182)) (node (lf 1400875) (lf 963853889181499416) (lf 1400875) (lf 1400875)) (node (lf 6375989319) (lf 963869283418030132) (lf 6375989319) (lf 6375989319)) (node (lf 15906676941) (lf 1130522262853320712) (lf 15906676941) (lf 15906676941))) (node (node (lf 117108257235077) (lf 1008889888743620632) (lf 130855843004438) (lf 117108257235077)) (node (lf 3959873587) (lf 7822338307344378200092) (lf 3959873587) (lf 3959873587)) (node (lf 48934106587207) (lf 1032250) (lf 48934106587207) (lf 48934106587207)) (node (lf 8523800663) (lf 138004682457114) (lf 8523800663) (lf 8523800663))) (node (node (lf 1286173) (lf 100064886997046) (lf 7969885243834116915238) (lf 1286173)) (node (lf 12684992669) (lf 14227767336) (lf 12684992669) (lf 12684992669)) (node (lf 6241869901) (lf 136354743648356) (lf 6241869901) (lf 6241869901)) (node (lf 3514795) (lf 1130517868967493702) (lf 3514795) (lf 3514795)))) (node (node (node (lf 581639) (lf 3309887) (lf 738667307118805004) (lf 581639)) (node (lf 8338730055520019054755) (lf 83566776352792) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 1777873) (lf 9150539918246993887276) (lf 1777873) (lf 1777873)) (node (lf 1612353544697692230) (lf 1117010363788755030) (lf 1612353544697692230) (lf 1612353544697692230))) (node (node (lf 2214731785) (lf 3539307) (lf 7010555462912068419604) (lf 2214731785)) (node (lf 33538124898341) (lf 1116976278928293912) (lf 33538124898341) (lf 33538124898341)) (node (lf 101553901350691461298487312) (lf 12214288438) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 16175194289) (lf 1130500272888872972) (lf 16175194289) (lf 16175194289))) (node (node (lf 84023517546408279781031942) (lf 327691) (lf 7969849208440028119066) (lf 84023517546408279781031942)) (node (lf 103915996881045) (lf 963856088204754972) (lf 103915996881045) (lf 103915996881045)) (node (lf 1108004270019068102) (lf 123153758814266) (lf 1108004270019068102) (lf 1108004270019068102)) (node (lf 2056315) (lf 1130507971080994852) (lf 2056315) (lf 2056315))) (node (node (lf 121506572230797) (lf 14227767307) (lf 1071975469979205674) (lf 121506572230797)) (node (lf 5033730115) (lf 1080976068271767592) (lf 5033730115) (lf 5033730115)) (node (lf 53332690034775) (lf 8855392030659290234956) (lf 53332690034775) (lf 53332690034775)) (node (lf 3244303) (lf 6272523563778688778248) (lf 3244303) (lf 3244303))))) (node (node (node (node (lf 548883) (lf 3440925) (lf 7969687068957837836296) (lf 548883)) (node (lf 6375596055) (lf 16644104312) (lf 1071965576119238724) (lf 6375596055)) (node (lf 13758931139) (lf 123153758814248) (lf 13758931139) (lf 13758931139)) (node (lf 53332690051161) (lf 9150621000632472748108) (lf 53332690051161) (lf 53332690051161))) (node (node (lf 1269899) (lf 3260753) (lf 7010501415318493364236) (lf 1269899)) (node (lf 1026919682631049348) (lf 810731502924365848) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 44535388921925) (lf 12080070708) (lf 44535388921925) (lf 44535388921925)) (node (lf 16712081637) (lf 1117015861346893920) (lf 16712081637) (lf 16712081637))) (node (node (lf 1812127763) (lf 3219847) (lf 747687700647411734) (lf 1812127763)) (node (lf 130303739076749) (lf 810733700873879580) (lf 130303739076749) (lf 130303739076749)) (node (lf 14430150867) (lf 918834385582129206) (lf 14430150867) (lf 14430150867)) (node (lf 2007267) (lf 1130525562193559572) (lf 2007267) (lf 2007267))) (node (node (lf 5972959257) (lf 11543863340) (lf 1071967772726607904) (lf 5972959257)) (node (lf 3691421721) (lf 918828887084204072) (lf 3691421721) (lf 3691421721)) (node (lf 119311441764505) (lf 14227947604) (lf 119311441764505) (lf 119311441764505)) (node (lf 2007277) (lf 1130512369530224682) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597587) (lf 3260715) (lf 7453250292487068925960) (lf 1597587)) (node (lf 10625756950164884652048) (lf 1080980468130512980) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 8412670172895966150788) (lf 7527091331768779194412) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9445746397716005191888) (lf 8486511196778003169364) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 7526974222789667537028) (lf 3490139) (lf 7453277316283856453644) (lf 7526974222789667537028)) (node (lf 126456052375686) (lf 10201579544) (lf 126456052375686) (lf 126456052375686)) (node (lf 8707854109071898132676) (lf 7822338320538517733428) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 7315742821) (lf 1130484879457419272) (lf 7315742821) (lf 7315742821))) (node (node (lf 83418980732527781374738436) (lf 83565568262155) (lf 972881979022753814) (lf 83418980732527781374738436)) (node (lf 11215841098488869093392) (lf 1116978477548388380) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 102762974726248130400518164) (lf 9150593966940080570422) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 958549) (lf 1130493676758532122) (lf 958549) (lf 958549))) (node (node (lf 50031738740763) (lf 98965375369268) (lf 1071953479343669284) (lf 50031738740763)) (node (lf 94905178124558541550665770) (lf 954863182198259752) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9150593986187843240088) (lf 16107044954) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 3187075) (lf 1130512370872401982) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074084997) (lf 3473717) (lf 6272559594774731063308) (lf 11074084997)) (node (lf 2885984291) (lf 1117018061242564708) (lf 2885984291) (lf 2885984291)) (node (lf 1630405) (lf 126455380754476) (lf 1630405) (lf 1630405)) (node (lf 1876069) (lf 8486511197877514797142) (lf 1876069) (lf 1876069))) (node (node (lf 1695889) (lf 3424613) (lf 855765297221779476) (lf 1695889)) (node (lf 58827831894059) (lf 963853891597418520) (lf 58827831894059) (lf 58827831894059)) (node (lf 16040730831) (lf 98963160776756) (lf 16040730831) (lf 16040730831)) (node (lf 16108085478) (lf 666609718919331852) (lf 16108085478) (lf 16108085478))) (node (node (lf 117110136283269) (lf 774704900767711243) (lf 6051252716781923729434) (lf 117110136283269)) (node (lf 12282388643) (lf 8486421093999130017820) (lf 12282388643) (lf 12282388643)) (node (lf 52232641470535) (lf 112158642372666) (lf 52232641470535) (lf 52232641470535)) (node (lf 16712130791) (lf 1130500274231050272) (lf 16712130791) (lf 16712130791))) (node (node (lf 15944730714125) (lf 475143) (lf 7010555475006696325162) (lf 15944730714125)) (node (lf 69823216705567) (lf 15301640232) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 136354877866086) (lf 6510321693) (lf 6510321693)) (node (lf 3227913) (lf 1130522267282505802) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3195205) (lf 882782497342144524) (lf 1122313)) (node (lf 55528894308389) (lf 1008889885857480728) (lf 55528894308389) (lf 55528894308389)) (node (lf 972891882010476680) (lf 9150548925446248644652) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 15504007335) (lf 1080987063388209242) (lf 15504007335) (lf 15504007335))) (node (node (lf 5436088337) (lf 3441009) (lf 7969885233938512265236) (lf 5436088337)) (node (lf 90673421238059478307651620) (lf 918820090991149084) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 132506252353743) (lf 1008906378532044854) (lf 132506252353743) (lf 132506252353743)) (node (lf 17248952529) (lf 1130514566540247052) (lf 17248952529) (lf 17248952529))) (node (node (lf 1677910037) (lf 116557292929064) (lf 1071965573300666394) (lf 1677910037)) (node (lf 9002857884217955877012) (lf 1026906483659063324) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348821) (lf 136347898544186) (lf 53332287348821) (lf 53332287348821)) (node (lf 1007675) (lf 1130517866685792292) (lf 1007675) (lf 1007675))) (node (node (lf 103914386137229) (lf 737291) (lf 7969885249331675054128) (lf 103914386137229)) (node (lf 13356277955) (lf 116554273030184) (lf 13356277955) (lf 13356277955)) (node (lf 69825498701911) (lf 963882477557563468) (lf 69825498701911) (lf 69825498701911)) (node (lf 3178773) (lf 666607513118081032) (lf 3178773) (lf 3178773))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 6125057697579801018376) (lf 1138821)) (node (lf 14966595743) (lf 1032203) (lf 1071967775276744774) (lf 14966595743)) (node (lf 125907840311491) (lf 1117019159478976552) (lf 125907840311491) (lf 125907840311491)) (node (lf 53332555800657) (lf 9150666036628746534988) (lf 53332555800657) (lf 53332555800657))) (node (node (lf 24740152582149) (lf 3424597) (lf 7231871351402665394188) (lf 24740152582149)) (node (lf 56628003282983) (lf 954846689523875864) (lf 56628003282983) (lf 56628003282983)) (node (lf 59928551710733) (lf 1116991671687921716) (lf 59928551710733) (lf 59928551710733)) (node (lf 136355549855972) (lf 1117018060370149476) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 10403094675) (lf 3441021) (lf 792724797103849494) (lf 10403094675)) (node (lf 8707709976289488486540) (lf 9150395794262824747036) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 14430134419) (lf 954863182601158710) (lf 14430134419) (lf 14430134419)) (node (lf 2023651) (lf 137999715434518) (lf 2023651) (lf 2023651))) (node (node (lf 119307280490633) (lf 94567328858156) (lf 6494001601647080685604) (lf 119307280490633)) (node (lf 8120623129) (lf 1026915279751708712) (lf 8120623129) (lf 8120623129)) (node (lf 16711885015) (lf 14362034262) (lf 16711885015) (lf 16711885015)) (node (lf 1941693) (lf 1130525563669954602) (lf 1941693) (lf 1941693)))) (node (node (node (lf 872488965) (lf 3391789) (lf 8191147077034557440008) (lf 872488965)) (node (lf 123705863954585) (lf 117654858416139) (lf 123705863954585) (lf 123705863954585)) (node (lf 12027736550504384708614) (lf 8855256905078282829868) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 9445746397715736690848) (lf 1008922873220038740) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 139275) (lf 3277151) (lf 7969849200743446724620) (lf 139275)) (node (lf 22542605918217) (lf 9150503878454858579992) (lf 22542605918217) (lf 22542605918217)) (node (lf 8707854107422429315212) (lf 7896161325630509187124) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 7584194637) (lf 1130493675550572552) (lf 7584194637) (lf 7584194637))) (node (node (lf 117108257235091) (lf 10200743943) (lf 909834881834975254) (lf 117108257235091)) (node (lf 132503030833297) (lf 10469720092) (lf 132503030833297) (lf 132503030833297)) (node (lf 121510330671253) (lf 14362001466) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007253) (lf 1130507970409906202) (lf 2007253) (lf 2007253))) (node (node (lf 85232590957989897477251082) (lf 100059450884103) (lf 7969786164642314584102) (lf 85232590957989897477251082)) (node (lf 4094124085) (lf 1116992771199516712) (lf 4094124085) (lf 4094124085)) (node (lf 104576584825608357357961290) (lf 126458870415456) (lf 104576584825608357357961290) (lf 104576584825608357357961290)) (node (lf 3252619) (lf 1130522266477199422) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221601413) (lf 3359035) (lf 7305577262904345001996) (lf 13221601413)) (node (lf 11476967587) (lf 136348770959466) (lf 11476967587) (lf 11476967587)) (node (lf 1777863) (lf 11543756844) (lf 1777863) (lf 1777863)) (node (lf 13134604253569890156580) (lf 1008923972731666518) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 1695879) (lf 3408231) (lf 7453178241490100633620) (lf 1695879)) (node (lf 90068884532267569981440010) (lf 83571340165144) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14966972615) (lf 1008905281033994292) (lf 14966972615) (lf 14966972615)) (node (lf 16040902862) (lf 720652914045222924) (lf 16040902862) (lf 16040902862))) (node (node (lf 7822230218758660702340) (lf 10469212171) (lf 1071944682579427354) (lf 7822230218758660702340)) (node (lf 4094074931) (lf 918820094346887196) (lf 4094074931) (lf 4094074931)) (node (lf 103367511432038939215151174) (lf 117656200593466) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 16577781943) (lf 1130517866417356832) (lf 16577781943) (lf 16577781943))) (node (node (lf 85837127663780156267462668) (lf 112159514787898) (lf 7969849217236121141290) (lf 85837127663780156267462668)) (node (lf 11732696719070564040734) (lf 16643981352) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15101305045) (lf 1032298) (lf 15101305045) (lf 15101305045)) (node (lf 3178765) (lf 138004682899536) (lf 3178765) (lf 3178765)))) (node (node (node (lf 9740061023700435124228) (lf 3260743) (lf 972854491231731724) (lf 9740061023700435124228)) (node (lf 99517413499043) (lf 1116976278524985368) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979623499) (lf 8412724198492798189612) (lf 58829979623499) (lf 58829979623499)) (node (lf 15503777959) (lf 125352782102618) (lf 15503777959) (lf 15503777959))) (node (node (lf 11879456909) (lf 3391859) (lf 8191327227616722354196) (lf 11879456909)) (node (lf 97318390292645) (lf 1116978477548240924) (lf 97318390292645) (lf 97318390292645)) (node (lf 132506252353741) (lf 116560447045686) (lf 132506252353741) (lf 132506252353741)) (node (lf 958563) (lf 137998641578004) (lf 958563) (lf 958563))) (node (node (lf 48930482233367) (lf 125353386082344) (lf 1071975468905463834) (lf 48930482233367)) (node (lf 4228309015) (lf 8412724189696705167388) (lf 4228309015) (lf 4228309015)) (node (lf 53332287348761) (lf 123158993305676) (lf 53332287348761) (lf 53332287348761)) (node (lf 893021) (lf 792724801734443046) (lf 893021) (lf 893021))) (node (node (lf 8117414157133615939724) (lf 15301927012) (lf 1071971072335282224) (lf 8117414157133615939724)) (node (lf 13624729795) (lf 1080980466318344232) (lf 13624729795) (lf 13624729795)) (node (lf 69825364451359) (lf 1080976068271882316) (lf 69825364451359) (lf 69825364451359)) (node (lf 3162391) (lf 7969660047360073564168) (lf 3162391) (lf 3162391)))))) (node (node (node (node (node (lf 155653) (lf 3326231) (lf 855758700152012808) (lf 155653)) (node (lf 2214846487) (lf 15436177510) (lf 7969885257028256448574) (lf 2214846487)) (node (lf 8338874188302428700867) (lf 1117010363385823272) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 123160269340878) (lf 8855446073854818779212) (lf 123160269340878) (lf 123160269340878))) (node (node (lf 684626317392527492) (lf 3260747) (lf 7969687071156861091852) (lf 684626317392527492)) (node (lf 125905692565637) (lf 7895981166252251250712) (lf 125905692565637) (lf 125905692565637)) (node (lf 113813212455107) (lf 1116987273641803820) (lf 113813212455107) (lf 113813212455107)) (node (lf 9076870067985174806694) (lf 136347898544218) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 11879587985) (lf 3375481) (lf 747685501624123414) (lf 11879587985)) (node (lf 103915460059277) (lf 7895981168451274506268) (lf 103915460059277) (lf 103915460059277)) (node (lf 8855446076609906966672) (lf 126456051843126) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1007699) (lf 1130496974890811412) (lf 1007699) (lf 1007699))) (node (node (lf 2214797333) (lf 131948911853579) (lf 7305703374689027883040) (lf 2214797333)) (node (lf 104465887019174) (lf 1008892086894460956) (lf 104465887019174) (lf 104465887019174)) (node (lf 66526963769369) (lf 136353133035596) (lf 66526963769369) (lf 66526963769369)) (node (lf 2056429) (lf 1130517866820010022) (lf 2056429) (lf 2056429)))) (node (node (node (lf 1204359) (lf 3162407) (lf 6494001586253917896712) (lf 1204359)) (node (lf 1318945) (lf 1008918473160097803) (lf 1071978770393186374) (lf 1318945)) (node (lf 15369674949) (lf 136347898544168) (lf 15369674949) (lf 15369674949)) (node (lf 12986944728738600517664) (lf 8486466160781729382484) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 81000834017453136398098442) (lf 3490135) (lf 7453250294686092181516) (lf 81000834017453136398098442)) (node (lf 88859811120682653817520134) (lf 10201284632) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 114912724082829) (lf 123157382692916) (lf 114912724082829) (lf 114912724082829)) (node (lf 13355992207901063921738) (lf 137997837049864) (lf 13355992207901063921738) (lf 13355992207901063921738))) (node (node (lf 945853788618653843) (lf 3383707) (lf 972868784883023894) (lf 945853788618653843)) (node (lf 4228259887) (lf 8264961085922410414108) (lf 4228259887) (lf 4228259887)) (node (lf 46734814781461) (lf 963870381855916086) (lf 46734814781461) (lf 46734814781461)) (node (lf 2056371) (lf 138001997414422) (lf 2056371) (lf 2056371))) (node (node (lf 118757524668552) (lf 1116987274916986924) (lf 7969759141945038684196) (lf 118757524668552)) (node (lf 1405189058061565976) (lf 1008905279020367912) (lf 1405189058061565976) (lf 1405189058061565976)) (node (lf 16711885013) (lf 131955757547606) (lf 16711885013) (lf 16711885013)) (node (lf 1720444884832141374) (lf 936845487368699952) (lf 1720444884832141374) (lf 1720444884832141374)))) (node (node (node (lf 2483134469) (lf 3178801) (lf 7969930263337716285448) (lf 2483134469)) (node (lf 725166411895472272) (lf 131948912263179) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 14430101703) (lf 1116987273641410604) (lf 14430101703) (lf 14430101703)) (node (lf 7181492323) (lf 9150666041026793046100) (lf 7181492323) (lf 7181492323))) (node (node (lf 385055) (lf 3408225) (lf 8191264172823892541452) (lf 385055)) (node (lf 26940786647049) (lf 954846691000483864) (lf 26940786647049) (lf 26940786647049)) (node (lf 6376005711) (lf 954862085505450036) (lf 6376005711) (lf 6376005711)) (node (lf 16175177957) (lf 1130512367248523272) (lf 16175177957) (lf 16175177957))) (node (node (lf 99516339658901) (lf 954846692946640920) (lf 936859778536783894) (lf 99516339658901)) (node (lf 1466419) (lf 131951865233436) (lf 1466419) (lf 1466419)) (node (lf 9003002018649834291348) (lf 868410) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 8121147479) (lf 1130522264061280282) (lf 8121147479) (lf 8121147479))) (node (node (lf 86871888846986) (lf 12214951990) (lf 7969849215037097885734) (lf 86871888846986)) (node (lf 4094009373) (lf 136347495383080) (lf 4094009373) (lf 4094009373)) (node (lf 1810525) (lf 126459138850916) (lf 1810525) (lf 1810525)) (node (lf 3350935) (lf 1130525565414785092) (lf 3350935) (lf 3350935)))) (node (node (node (lf 73735) (lf 3211583) (lf 1071938084570038284) (lf 73735)) (node (lf 15235080355) (lf 85772107743256) (lf 15235080355) (lf 15235080355)) (node (lf 1777861) (lf 8265096202707324796972) (lf 1777861) (lf 1777861)) (node (lf 9003074083391570215076) (lf 1117010363385987158) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 2214731789) (lf 3441003) (lf 7010510426915794632724) (lf 2214731789)) (node (lf 26941055131685) (lf 1080947480969691160) (lf 26941055131685) (lf 26941055131685)) (node (lf 62128917192781) (lf 1116991671688314932) (lf 62128917192781) (lf 62128917192781)) (node (lf 1657386792527724592) (lf 1130496974353940492) (lf 1657386792527724592) (lf 1657386792527724592))) (node (node (lf 84023517438318590189256710) (lf 98965375057960) (lf 7453250302382673575962) (lf 84023517438318590189256710)) (node (lf 3557072917) (lf 8855392004271011168284) (lf 3557072917) (lf 3557072917)) (node (lf 9076798002144061571270) (lf 131948912263226) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 17249018103) (lf 1130496975964553252) (lf 17249018103) (lf 17249018103))) (node (node (lf 86322065875085) (lf 13690830859) (lf 7674755355251759988778) (lf 86322065875085)) (node (lf 12819284126) (lf 1008918473160097832) (lf 12819284126) (lf 12819284126)) (node (lf 14832738461) (lf 8265096220299510841420) (lf 14832738461) (lf 14832738461)) (node (lf 3326221) (lf 5682227753418909384712) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 286731) (lf 3277083) (lf 5903651732698609958920) (lf 286731)) (node (lf 4228112411) (lf 16107044875) (lf 8191291221909447508030) (lf 4228112411)) (node (lf 55531042021381) (lf 1026943867054456872) (lf 55531042021381) (lf 55531042021381)) (node (lf 1008928926440472734) (lf 8855464088253328293964) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 352267) (lf 3178833) (lf 7453205258689818394636) (lf 352267)) (node (lf 1026915284114751620) (lf 774702707247513624) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 112163810721930) (lf 100067638165556) (lf 112163810721930) (lf 112163810721930)) (node (lf 16712081639) (lf 1117015860944126048) (lf 16712081639) (lf 16712081639))) (node (node (lf 1204243) (lf 3473785) (lf 972865486348091414) (lf 1204243)) (node (lf 103915728511117) (lf 98966515908636) (lf 103915728511117) (lf 103915728511117)) (node (lf 5704933395) (lf 12214845494) (lf 5704933395) (lf 5704933395)) (node (lf 111830139851395718072385586) (lf 1130512368053829652) (lf 111830139851395718072385586) (lf 111830139851395718072385586))) (node (node (lf 5972893717) (lf 94561892663303) (lf 7969849211738563002400) (lf 5972893717)) (node (lf 135252682399910) (lf 9150666010240467468316) (lf 135252682399910) (lf 135252682399910)) (node (lf 123709622509781) (lf 123159530176596) (lf 123709622509781) (lf 123709622509781)) (node (lf 2105581) (lf 1130500274902138922) (lf 2105581) (lf 2105581)))) (node (node (node (lf 1335435) (lf 3162411) (lf 8191102041038283653128) (lf 1335435)) (node (lf 53328528777233) (lf 116557561413716) (lf 1071975472529342544) (lf 53328528777233)) (node (lf 117111747289221) (lf 8264952087519248678956) (lf 117111747289221) (lf 117111747289221)) (node (lf 123710025113761) (lf 1080980466318393428) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 112711552835717) (lf 3391835) (lf 1071950179198124044) (lf 112711552835717)) (node (lf 100066766635142) (lf 10201415704) (lf 100066766635142) (lf 100066766635142)) (node (lf 114912724033677) (lf 131953475846196) (lf 114912724033677) (lf 114912724033677)) (node (lf 13355992207350703931434) (lf 138002668888144) (lf 13355992207350703931434) (lf 13355992207350703931434))) (node (node (lf 46732801155093) (lf 3506559) (lf 972874282441244694) (lf 46732801155093)) (node (lf 1450033) (lf 954848888547131420) (lf 1450033) (lf 1450033)) (node (lf 102762974726248130400632900) (lf 1026920777310224438) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 9224480056518695862450) (lf 138003608223766) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 50029859676187) (lf 12080734260) (lf 7674638258362913259556) (lf 50029859676187)) (node (lf 34638576115755) (lf 100059450884136) (lf 34638576115755) (lf 34638576115755)) (node (lf 15101272217) (lf 15301640282) (lf 15101272217) (lf 15101272217)) (node (lf 17248952545) (lf 130853695823920) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 4630814725) (lf 3326257) (lf 5903624713299868942348) (lf 4630814725)) (node (lf 1008894837687255184) (lf 1117015862219309152) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 8486466157489704943750) (lf 11543461932) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 15504007363) (lf 1117010363385856086) (lf 15504007363) (lf 15504007363))) (node (node (lf 1187979) (lf 3539297) (lf 1071975467965939724) (lf 1187979)) (node (lf 32438747504683) (lf 8265105198911463276568) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448523) (lf 963869284760207412) (lf 14027448523) (lf 14027448523)) (node (lf 15906676909) (lf 1130525561388253192) (lf 15906676909) (lf 15906676909))) (node (node (lf 117110136316053) (lf 1026904287253135384) (lf 999917870841004054) (lf 117110136316053)) (node (lf 12282405043) (lf 918820091930968092) (lf 12282405043) (lf 12282405043)) (node (lf 52232775721031) (lf 112156226453562) (lf 52232775721031) (lf 52232775721031)) (node (lf 8523800631) (lf 1130493677161185312) (lf 8523800631) (lf 8523800631))) (node (node (lf 18143888236565) (lf 1008906381418037302) (lf 7969930279830390702118) (lf 18143888236565)) (node (lf 1564735) (lf 14362001448) (lf 1564735) (lf 1564735)) (node (lf 6241869853) (lf 15301853284) (lf 6241869853) (lf 6241869853)) (node (lf 3383707) (lf 1130525565549002822) (lf 3383707) (lf 3383707)))) (node (node (node (lf 1122439) (lf 3350935) (lf 765688905285681164) (lf 1122439)) (node (lf 1351717) (lf 10200875032) (lf 1351717) (lf 1351717)) (node (lf 14564335753) (lf 954857687458938924) (lf 14564335753) (lf 14564335753)) (node (lf 1612353544697692198) (lf 1026943867054456922) (lf 1612353544697692198) (lf 1612353544697692198))) (node (node (lf 3288473609) (lf 3285391) (lf 7969786154746709934100) (lf 3288473609)) (node (lf 24741897609229) (lf 810733698323644444) (lf 24741897609229) (lf 24741897609229)) (node (lf 12396716473473078771728) (lf 918834384642457654) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 132507191877809) (lf 1130507969470382092) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1253401) (lf 1138728) (lf 8191210137324945391642) (lf 1253401)) (node (lf 1098981675319574692) (lf 8265105201110486532124) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 1108007568621101254) (lf 1117018059967332410) (lf 1108007568621101254) (lf 1108007568621101254)) (node (lf 1040507) (lf 1130511269615927332) (lf 1040507) (lf 1040507))) (node (node (lf 88521223348365) (lf 14228217940) (lf 7231979457584931782704) (lf 88521223348365)) (node (lf 5570601027) (lf 1117004865827602472) (lf 5570601027) (lf 5570601027)) (node (lf 53332690034767) (lf 9150539935839179931724) (lf 53332690034767) (lf 53332690034767)) (node (lf 3260687) (lf 6493884492663606050824) (lf 3260687) (lf 3260687))))) (node (node (node (node (lf 548899) (lf 3490077) (lf 7010483398720960593928) (lf 548899)) (node (lf 6375858207) (lf 16643981323) (lf 7969903274725300846660) (lf 6375858207)) (node (lf 14295802051) (lf 125351439925288) (lf 14295802051) (lf 14295802051)) (node (lf 53332690018385) (lf 1035940072937799756) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1400971) (lf 3342673) (lf 7453223273088327909388) (lf 1400971)) (node (lf 1368103) (lf 9150395792063801491480) (lf 1368103) (lf 1368103)) (node (lf 51132727140427) (lf 954862082686664756) (lf 51132727140427) (lf 51132727140427)) (node (lf 1974501) (lf 1080989262411546724) (lf 1974501) (lf 1974501))) (node (node (lf 5570224147) (lf 3375485) (lf 765702099425329174) (lf 5570224147)) (node (lf 6936768500368374268044) (lf 8264952078723155656732) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 14295916739) (lf 8265060179407863906358) (lf 14295916739) (lf 14295916739)) (node (lf 2007251) (lf 138004682407956) (lf 2007251) (lf 2007251))) (node (node (lf 5972893705) (lf 954857684640038923) (lf 1071971071261540384) (lf 5972893705)) (node (lf 8120623157) (lf 963864884028997672) (lf 8120623157) (lf 8120623157)) (node (lf 15101272279) (lf 131955623329876) (lf 15101272279) (lf 15101272279)) (node (lf 2007261) (lf 1130514568553513002) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597603) (lf 3309867) (lf 7969759126551875895304) (lf 1597603)) (node (lf 10625756950164884619280) (lf 1008923970718318603) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1630279) (lf 7822239236948668891180) (lf 1630279) (lf 1630279)) (node (lf 8302034753247350751392) (lf 1008922871877861460) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 7527046280383705464964) (lf 3539291) (lf 7969786150348663422988) (lf 7527046280383705464964)) (node (lf 1035927981061849222) (lf 7822338305145354944536) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 8117504253868195217548) (lf 8412634130898297126964) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7315742797) (lf 137997836271624) (lf 7315742797) (lf 7315742797))) (node (node (lf 83418980840616371656237060) (lf 810731504870522904) (lf 999903577189629974) (lf 83418980840616371656237060)) (node (lf 91882494582086001678942224) (lf 112160655638556) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 119311307530389) (lf 1026920777712959542) (lf 119311307530389) (lf 119311307530389)) (node (lf 958517) (lf 1130494776270176282) (lf 958517) (lf 958517))) (node (node (lf 50031738707987) (lf 1008905281906409524) (lf 7969849213937586257956) (lf 50031738707987)) (node (lf 94905178124558541550665754) (lf 963870381587218472) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 52233044189259) (lf 16643981402) (lf 52233044189259) (lf 52233044189259)) (node (lf 3195139) (lf 1130514569895690302) (lf 3195139) (lf 3195139)))) (node (node (node (lf 13221568645) (lf 3522869) (lf 6493920523659648335884) (lf 13221568645)) (node (lf 2886000675) (lf 131948912394251) (lf 2886000675) (lf 2886000675)) (node (lf 13356277897) (lf 11543593004) (lf 13356277897) (lf 13356277897)) (node (lf 59930162520101) (lf 1008923971389489238) (lf 59930162520101) (lf 59930162520101))) (node (node (lf 1302667) (lf 3457381) (lf 972858889278242836) (lf 1302667)) (node (lf 90067113590792198824411146) (lf 1008889885857890328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13893198023) (lf 98964502954036) (lf 13893198023) (lf 13893198023)) (node (lf 131957436235982) (lf 1130484879725854732) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 6641530511650192507012) (lf 810733703893778460) (lf 7010483408616565243930) (lf 6641530511650192507012)) (node (lf 12282388627) (lf 918820093004709916) (lf 12282388627) (lf 12282388627)) (node (lf 47834326425623) (lf 1117009263874179130) (lf 47834326425623) (lf 47834326425623)) (node (lf 16712130775) (lf 1130507970812559392) (lf 16712130775) (lf 16712130775))) (node (node (lf 51129237069837) (lf 1105978) (lf 7453277332776530870314) (lf 51129237069837)) (node (lf 69823216672815) (lf 15435874344) (lf 69823216672815) (lf 69823216672815)) (node (lf 6241820749) (lf 15436071014) (lf 6241820749) (lf 6241820749)) (node (lf 3260681) (lf 1130525565817438282) (lf 3260681) (lf 3260681)))) (node (node (node (lf 22541666230281) (lf 3162439) (lf 891789696731103244) (lf 22541666230281)) (node (lf 55528894341157) (lf 1035911484024356888) (lf 55528894341157) (lf 55528894341157)) (node (lf 1663051) (lf 963864886713696300) (lf 1663051) (lf 1663051)) (node (lf 16040911047) (lf 1117015860944044122) (lf 16040911047) (lf 16040911047))) (node (node (lf 5436219409) (lf 3457393) (lf 7674755343157132083220) (lf 5436219409)) (node (lf 90673421238059478307651596) (lf 954848888546983964) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15101206733) (lf 100062672142390) (lf 15101206733) (lf 15101206733)) (node (lf 16174948529) (lf 1130517865075179532) (lf 16174948529) (lf 16174948529))) (node (node (lf 48929945346069) (lf 116557561364520) (lf 7969903251635556663322) (lf 48929945346069)) (node (lf 1098981675319459988) (lf 85769021243420) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 66526426882133) (lf 116561923440716) (lf 66526426882133) (lf 66526426882133)) (node (lf 1007709) (lf 1130525563267301412) (lf 1007709) (lf 1007709))) (node (node (lf 6936696433977169445004) (lf 1138778) (lf 1071965574777061424) (lf 6936696433977169445004)) (node (lf 13624713411) (lf 1008922871206674472) (lf 13624713411) (lf 13624713411)) (node (lf 69825498701855) (lf 9150548943038434689100) (lf 69825498701855) (lf 69825498701855)) (node (lf 3195157) (lf 5682263782215928414216) (lf 3195157) (lf 3195157))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 6272631650169745866760) (lf 1204357)) (node (lf 12819095707) (lf 1138814) (lf 7969930297422576746566) (lf 12819095707)) (node (lf 125908377182403) (lf 126452293746728) (lf 125908377182403) (lf 125908377182403)) (node (lf 53332555800609) (lf 1117004866230616140) (lf 53332555800609) (lf 53332555800609))) (node (node (lf 42334217805837) (lf 3473749) (lf 7453232280287582666764) (lf 42334217805837)) (node (lf 56628540153895) (lf 83568923983896) (lf 56628540153895) (lf 56628540153895)) (node (lf 44535388872717) (lf 112162266251316) (lf 44535388872717) (lf 44535388872717)) (node (lf 59930565173323) (lf 1117019159479009382) (lf 59930565173323) (lf 59930565173323))) (node (node (lf 12013707411) (lf 3473789) (lf 855775192826560534) (lf 12013707411)) (node (lf 8707709974640019669132) (lf 100066027552796) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 963886882651390098) (lf 8265096208204882935862) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023635) (lf 137999849668630) (lf 2023635) (lf 2023635))) (node (node (lf 119307817394313) (lf 1008900880973791243) (lf 7010510435711887654948) (lf 119307817394313)) (node (lf 3557105689) (lf 1080958476085461032) (lf 3557105689) (lf 3557105689)) (node (lf 14564384921) (lf 123159664394326) (lf 14564384921) (lf 14564384921)) (node (lf 1810621) (lf 138004682588202) (lf 1810621) (lf 1810621)))) (node (node (node (lf 1409359877) (lf 3440941) (lf 1071953477464621064) (lf 1409359877)) (node (lf 88521223381137) (lf 1080981567373705302) (lf 88521223381137) (lf 88521223381137)) (node (lf 12027736550504854511622) (lf 11543199788) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9445746396616225063072) (lf 1035944469642133588) (lf 9445746396616225063072) (lf 9445746396616225063072))) (node (node (lf 647185) (lf 3293535) (lf 7453367388276404027404) (lf 647185)) (node (lf 3288670247) (lf 918817895323631640) (lf 3288670247) (lf 3288670247)) (node (lf 8707854109071898083468) (lf 8265096207105371308084) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 7584194605) (lf 1130494775062216712) (lf 7584194605) (lf 7584194605))) (node (node (lf 99516339626131) (lf 10201653272) (lf 936856480001851414) (lf 99516339626131)) (node (lf 11879678096) (lf 123155772080156) (lf 11879678096) (lf 11879678096)) (node (lf 9003002018649834406084) (lf 737338) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 2007221) (lf 1130511268944838682) (lf 2007221) (lf 2007221))) (node (node (lf 85232590957989897410068490) (lf 100064886734902) (lf 8191147093527231856678) (lf 85232590957989897410068490)) (node (lf 4094124077) (lf 100064014286888) (lf 4094124077) (lf 4094124077)) (node (lf 104576584825608357357961242) (lf 15033253984) (lf 104576584825608357357961242) (lf 104576584825608357357961242)) (node (lf 3260675) (lf 1130525565012131902) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074183301) (lf 3391803) (lf 7453151215494289850380) (lf 11074183301)) (node (lf 12013838499) (lf 9329164394) (lf 12013838499) (lf 12013838499)) (node (lf 14564253833) (lf 8412634126500250615852) (lf 14564253833) (lf 14564253833)) (node (lf 107598678076771388835266596) (lf 1026938371241181270) (lf 107598678076771388835266596) (lf 107598678076771388835266596))) (node (node (lf 1695903) (lf 3424615) (lf 7969687075554907602964) (lf 1695903)) (node (lf 11544125578) (lf 9150593950447406153752) (lf 11544125578) (lf 11544125578)) (node (lf 16040714439) (lf 1026919678201331764) (lf 16040714439) (lf 16040714439)) (node (lf 1974385) (lf 720652914447876108) (lf 1974385) (lf 1974385))) (node (node (lf 7822230220957683957892) (lf 10470121500) (lf 6272631660065350516762) (lf 7822230220957683957892)) (node (lf 3557187621) (lf 8265096193911231774748) (lf 3557187621) (lf 3557187621)) (node (lf 103367511432038939215151126) (lf 123151745499194) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 16577650871) (lf 1130522264463933472) (lf 16577650871) (lf 16577650871))) (node (node (lf 85837127663781805736230924) (lf 9060433978) (lf 1071961176327831594) (lf 85837127663781805736230924)) (node (lf 96114251522628260181950494) (lf 1032232) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 15101305037) (lf 136355548954736) (lf 15101305037) (lf 15101305037)) (node (lf 3195149) (lf 1130525566756962392) (lf 3195149) (lf 3195149)))) (node (node (node (lf 9740061028098481635332) (lf 3293511) (lf 6051225687487578062860) (lf 9740061028098481635332)) (node (lf 125905692565667) (lf 83571339755544) (lf 125905692565667) (lf 125905692565667)) (node (lf 58829979639883) (lf 1026915280154820652) (lf 58829979639883) (lf 58829979639883)) (node (lf 131407143526599) (lf 126452293746778) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 14026940557) (lf 3424627) (lf 1071975468502810644) (lf 14026940557)) (node (lf 97318390292621) (lf 85770363011100) (lf 97318390292621) (lf 97318390292621)) (node (lf 123709085556881) (lf 117659958689846) (lf 123709085556881) (lf 123709085556881)) (node (lf 1007735) (lf 1130488178797658132) (lf 1007735) (lf 1007735))) (node (node (lf 1677910025) (lf 125353654517800) (lf 6493992592248802672672) (lf 1677910025)) (node (lf 3691307031) (lf 8486511165991677591580) (lf 3691307031) (lf 3691307031)) (node (lf 66526426882073) (lf 125358016593996) (lf 66526426882073) (lf 66526426882073)) (node (lf 892989) (lf 1130500274633703462) (lf 892989) (lf 892989))) (node (node (lf 8117414155484147122316) (lf 15301640203) (lf 8191327243009885143088) (lf 8117414155484147122316)) (node (lf 14161600707) (lf 1117009263874179112) (lf 14161600707) (lf 14161600707)) (node (lf 105784551419033653416149022) (lf 1117004865827717196) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3211543) (lf 693629111150755848) (lf 3211543) (lf 3211543)))))) (node (node (node (node (node (lf 286725) (lf 3162395) (lf 936823494652641288) (lf 286725)) (node (lf 4228128799) (lf 868363) (lf 8191246185913173721150) (lf 4228128799)) (node (lf 1613893) (lf 117656200593448) (lf 1613893) (lf 1613893)) (node (lf 1008928926440472734) (lf 9150593979034708475980) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 1138699) (lf 3375437) (lf 1071941383104970764) (lf 1138699)) (node (lf 125906229436549) (lf 8264916047727113371672) (lf 125906229436549) (lf 125906229436549)) (node (lf 927853687049044106) (lf 9150666019036560490540) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16175128805) (lf 1026943868799320160) (lf 16175128805) (lf 16175128805))) (node (node (lf 14027071633) (lf 3408249) (lf 855771894291628054) (lf 14027071633)) (node (lf 130303739125901) (lf 774704903854850076) (lf 130303739125901) (lf 130303739125901)) (node (lf 1728595) (lf 12214681654) (lf 1728595) (lf 1728595)) (node (lf 811091) (lf 1130500273425743892) (lf 811091) (lf 811091))) (node (node (lf 48930482233365) (lf 136348770959400) (lf 7969786161343779700768) (lf 48930482233365)) (node (lf 1107989974220161190) (lf 9150611967044938924060) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 12691792317210438565912) (lf 13691240524) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 2056413) (lf 1130522264866586662) (lf 2056413) (lf 2056413)))) (node (node (node (lf 1335431) (lf 3227943) (lf 7010510420318724866056) (lf 1335431)) (node (lf 18144022470681) (lf 1080976070084001868) (lf 1071971074080112714) (lf 18144022470681)) (node (lf 14295801989) (lf 98967589650476) (lf 14295801989) (lf 14295801989)) (node (lf 12986944727638820388896) (lf 9150548947436481200212) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 95118293082253) (lf 3277145) (lf 7674611223571009454092) (lf 95118293082253)) (node (lf 88859811120685952419553286) (lf 123155503644696) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 130305886871749) (lf 125356405981236) (lf 130305886871749) (lf 130305886871749)) (node (lf 13355992207901063921706) (lf 137999045009434) (lf 13355992207901063921706) (lf 13355992207901063921706))) (node (node (lf 1220629) (lf 3408255) (lf 130853024088086) (lf 1220629)) (node (lf 3154468903) (lf 8412535038512355262492) (lf 3154468903) (lf 3154468903)) (node (lf 51133264076821) (lf 8265105215404137693238) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 138002265882646) (lf 1859795) (lf 1859795))) (node (node (lf 118757994471560) (lf 98965375107124) (lf 7010555471708161441828) (lf 118757994471560)) (node (lf 11511308763640348606488) (lf 1026919677798285352) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 14564368537) (lf 136353804124246) (lf 14564368537) (lf 14564368537)) (node (lf 14093884496544902398014) (lf 1130517867491098672) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4630618117) (lf 3244337) (lf 8191327221019652587528) (lf 4630618117)) (node (lf 1008894837821505688) (lf 136348770959450) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 15503843527) (lf 112161729380396) (lf 15503843527) (lf 15503843527)) (node (lf 15504023779) (lf 1026938369496268886) (lf 15504023779) (lf 15504023779))) (node (node (lf 647199) (lf 3440993) (lf 1071967771384430604) (lf 647199)) (node (lf 2751766537) (lf 9150539907251877609496) (lf 2751766537) (lf 2751766537)) (node (lf 5302214727) (lf 963869282344288308) (lf 5302214727) (lf 5302214727)) (node (lf 16175177933) (lf 1130514566271811592) (lf 16175177933) (lf 16175177933))) (node (node (lf 117108525703317) (lf 954846689523597323) (lf 972888576092618774) (lf 117108525703317)) (node (lf 3691421747) (lf 136349911810076) (lf 3691421747) (lf 3691421747)) (node (lf 1761367) (lf 16107044922) (lf 1761367) (lf 1761367)) (node (lf 8121147447) (lf 999883787524096026) (lf 8121147447) (lf 8121147447))) (node (node (lf 85772310036618) (lf 918834388870463542) (lf 8191210143922015158310) (lf 85772310036618)) (node (lf 12685058221) (lf 8456192040) (lf 12685058221) (lf 12685058221)) (node (lf 6510321755) (lf 15301689444) (lf 6510321755) (lf 6510321755)) (node (lf 3449251) (lf 138004682801220) (lf 3449251) (lf 3449251)))) (node (node (node (lf 188423) (lf 3244351) (lf 693631310174011404) (lf 188423)) (node (lf 12013887651) (lf 9150287705672744402968) (lf 12013887651) (lf 12013887651)) (node (lf 14564237449) (lf 954857686116761644) (lf 14564237449) (lf 14564237449)) (node (lf 1892455) (lf 117656200757334) (lf 1892455) (lf 1892455))) (node (node (lf 3288473613) (lf 3457387) (lf 7969741118750436147220) (lf 3288473613)) (node (lf 33538393350187) (lf 1116976278525526040) (lf 33538393350187) (lf 33538393350187)) (node (lf 12396644407632502292496) (lf 98964503085108) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 16175194349) (lf 792710508083281932) (lf 16175194349) (lf 16175194349))) (node (node (lf 84023517546404981246148614) (lf 327687) (lf 7969759136447480545306) (lf 84023517546404981246148614)) (node (lf 93091568025196665124454420) (lf 9150539909450900865052) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 999917878962176198) (lf 136347495645242) (lf 999917878962176198) (lf 999917878962176198)) (node (lf 141303956299993) (lf 792723702625468452) (lf 141303956299993) (lf 141303956299993))) (node (node (lf 103914386186389) (lf 13691347020) (lf 7969903260431649685546) (lf 103914386186389)) (node (lf 1597507) (lf 1026932871938015272) (lf 1597507) (lf 1597507)) (node (lf 1008927826794610844) (lf 8486457149184428113996) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3162383) (lf 5903588682303826657288) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 548875) (lf 3375389) (lf 6272586614173472079880) (lf 548875)) (node (lf 6375596059) (lf 16107266160) (lf 8191327250706466537534) (lf 6375596059)) (node (lf 11953868503918561476612) (lf 123152416636968) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 122609909481630) (lf 9150611993433217990732) (lf 122609909481630) (lf 122609909481630))) (node (node (lf 614411) (lf 3211601) (lf 7969714092754625363980) (lf 614411)) (node (lf 1026919682161262724) (lf 810731499703140376) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 113263322349706) (lf 819754094268170292) (lf 113263322349706) (lf 113263322349706)) (node (lf 1974503) (lf 123153758896224) (lf 1974503) (lf 1974503))) (node (node (lf 1543675923) (lf 3506553) (lf 999887084514967574) (lf 1543675923)) (node (lf 130304007577741) (lf 7527082315773431414812) (lf 130304007577741) (lf 130304007577741)) (node (lf 6107619411) (lf 7822338321638029361206) (lf 6107619411) (lf 6107619411)) (node (lf 2023669) (lf 1130514567077117972) (lf 2023669) (lf 2023669))) (node (node (lf 2214797321) (lf 94567328596012) (lf 8191210140623480274976) (lf 2214797321)) (node (lf 1107989974220161190) (lf 1116978477951549468) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564384981) (lf 125358553464916) (lf 14564384981) (lf 14564384981)) (node (lf 2105565) (lf 1130507971483648042) (lf 2105565) (lf 2105565)))) (node (node (node (lf 1597579) (lf 3195179) (lf 1071947979906400264) (lf 1597579)) (node (lf 10625473221738958618640) (lf 116555346771979) (lf 1071978771601145944) (lf 10625473221738958618640)) (node (lf 125907840311429) (lf 9150395803058917769260) (lf 125907840311429) (lf 125907840311429)) (node (lf 123709622460577) (lf 1117009263874228308) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 112711552966797) (lf 3440987) (lf 7010555458514021908492) (lf 112711552966797)) (node (lf 126455045701766) (lf 131951596797976) (lf 126455045701766) (lf 126455045701766)) (node (lf 130306155323533) (lf 136351522422836) (lf 130306155323533) (lf 130306155323533)) (node (lf 1941613) (lf 16846274677) (lf 1941613) (lf 1941613))) (node (node (lf 46732801187861) (lf 3539327) (lf 882809985133166614) (lf 46732801187861)) (node (lf 62125695688745) (lf 85767947239452) (lf 62125695688745) (lf 62125695688745)) (node (lf 102762974726248130400632852) (lf 100064014581814) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 991349) (lf 16846274582) (lf 991349) (lf 991349))) (node (node (lf 50029725442067) (lf 954862086109429812) (lf 7969786163542802956324) (lf 50029725442067)) (node (lf 34638576050203) (lf 12214255656) (lf 34638576050203) (lf 34638576050203)) (node (lf 136904298930329) (lf 15435874394) (lf 136904298930329) (lf 136904298930329)) (node (lf 141303889133792) (lf 138004682637360) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 9463472261) (lf 3391797) (lf 6051198665889813790732) (lf 9463472261)) (node (lf 1335331) (lf 125351439925259) (lf 1335331) (lf 1335331)) (node (lf 14027382981) (lf 123156845821996) (lf 14027382981) (lf 14027382981)) (node (lf 15504007331) (lf 117656200626262) (lf 15504007331) (lf 15504007331))) (node (node (lf 1187975) (lf 3375461) (lf 720657306387398676) (lf 1187975)) (node (lf 58827026571307) (lf 8486466127796380549144) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027448519) (lf 1008905279020679220) (lf 14027448519) (lf 14027448519)) (node (lf 15906480301) (lf 138004682309640) (lf 15906480301) (lf 15906480301))) (node (node (lf 99516339626117) (lf 83569997447179) (lf 130856379940886) (lf 99516339626117)) (node (lf 12148170915) (lf 8265060165114212745244) (lf 12148170915) (lf 12148170915)) (node (lf 52232775720983) (lf 112157300195386) (lf 52232775720983) (lf 52232775720983)) (node (lf 7986798679) (lf 1130494776672829472) (lf 7986798679) (lf 7986798679))) (node (node (lf 18143888236557) (lf 100064887128118) (lf 8191327237512327004198) (lf 18143888236557)) (node (lf 69823216705591) (lf 737320) (lf 69823216705591) (lf 69823216705591)) (node (lf 6510321749) (lf 15435907174) (lf 6510321749) (lf 6510321749)) (node (lf 3178761) (lf 138004682817606) (lf 3178761) (lf 3178761)))) (node (node (node (lf 1368199) (lf 3547567) (lf 792710503452557324) (lf 1368199)) (node (lf 29140078370853) (lf 954846689523728408) (lf 29140078370853) (lf 29140078370853)) (node (lf 1712265) (lf 963864884297777196) (lf 1712265) (lf 1712265)) (node (lf 13208400238163494748198) (lf 1035951066443415642) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 5435957257) (lf 3375473) (lf 7969849205141493235732) (lf 5435957257)) (node (lf 33538393350181) (lf 85765799608348) (lf 33538393350181) (lf 33538393350181)) (node (lf 14027448525) (lf 963870381587251254) (lf 14027448525) (lf 14027448525)) (node (lf 16175177937) (lf 1130511268005314572) (lf 16175177937) (lf 16175177937))) (node (node (lf 18143619768341) (lf 112159246352424) (lf 7453367395972985421850) (lf 18143619768341)) (node (lf 1098981675319574676) (lf 963856090620674076) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 1108007568553951430) (lf 125352782102586) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 1007723) (lf 1130512369127571492) (lf 1007723) (lf 1007723))) (node (node (lf 103914654638221) (lf 14362402902) (lf 7305766433879904206896) (lf 103914654638221)) (node (lf 5033746499) (lf 112158642372648) (lf 5033746499) (lf 5033746499)) (node (lf 69825498701915) (lf 954875279644983372) (lf 69825498701915) (lf 69825498701915)) (node (lf 3293455) (lf 7453115184498247565320) (lf 3293455) (lf 3293455))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3522845) (lf 7674566185375712411656) (lf 77978150488493595035746308)) (node (lf 10805829787) (lf 16644137080) (lf 1071971073677459524) (lf 10805829787)) (node (lf 15369543875) (lf 1080989262411497512) (lf 15369543875) (lf 15369543875)) (node (lf 53332690018337) (lf 1080976068272013388) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1663115) (lf 3375445) (lf 7969732107153134878732) (lf 1663115)) (node (lf 30239321546787) (lf 100065759117336) (lf 30239321546787) (lf 30239321546787)) (node (lf 44535388921869) (lf 98962086772788) (lf 44535388921869) (lf 44535388921869)) (node (lf 2040037) (lf 1117018059967381604) (lf 2040037) (lf 2040037))) (node (node (lf 3422773267) (lf 3391869) (lf 792723697592205334) (lf 3422773267)) (node (lf 8707709976289488486564) (lf 8412526031313100505116) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 14295916691) (lf 8412634131997808754742) (lf 14295916691) (lf 14295916691)) (node (lf 2007219) (lf 137999044263958) (lf 2007219) (lf 2007219))) (node (node (lf 88520954912905) (lf 94564040146951) (lf 8191327234213792120864) (lf 88520954912905)) (node (lf 3691323417) (lf 94564040146984) (lf 3691323417) (lf 3691323417)) (node (lf 136904298930391) (lf 136353669906516) (lf 136904298930391) (lf 136904298930391)) (node (lf 2007229) (lf 1130517867088445482) (lf 2007229) (lf 2007229)))) (node (node (node (lf 7158066364012550996100) (lf 3326251) (lf 7010555456314998652936) (lf 7158066364012550996100)) (node (lf 88521357631641) (lf 1026938371845161046) (lf 88521357631641) (lf 88521357631641)) (node (lf 12027664488512300269574) (lf 8412535047308448284716) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9445746397716005191840) (lf 8855446078252865290324) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 7527046286980976582794) (lf 3211615) (lf 1071953477733056524) (lf 7527046286980976582794)) (node (lf 26940786663461) (lf 8265060162915189489688) (lf 26940786663461) (lf 26940786663461)) (node (lf 8707800064226900869260) (lf 8855355988668131672116) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 7315742765) (lf 1130488177992351752) (lf 7315742765) (lf 7315742765))) (node (node (lf 86321931657363) (lf 819738704125280280) (lf 130854634897430) (lf 86321931657363)) (node (lf 11216124826914795126800) (lf 116558702215196) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 117112149942421) (lf 13690830906) (lf 117112149942421) (lf 117112149942421)) (node (lf 2040053) (lf 1130496975293464602) (lf 2040053) (lf 2040053))) (node (node (lf 85231410240267290920763402) (lf 1026919680415924276) (lf 7969930278730879074340) (lf 85231410240267290920763402)) (node (lf 94905178115550791936065562) (lf 100061598367784) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 52232909905995) (lf 1032282) (lf 52232909905995) (lf 52232909905995)) (node (lf 3219847) (lf 1130517868430622782) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000375941) (lf 3178809) (lf 7010429357724455305228) (lf 10000375941)) (node (lf 3422904355) (lf 131950724382826) (lf 3422904355) (lf 3422904355)) (node (lf 14564335815) (lf 131952938975276) (lf 14564335815) (lf 14564335815)) (node (lf 13134604257418382426180) (lf 8855446079352376918102) (lf 13134604257418382426180) (lf 13134604257418382426180))) (node (node (lf 1695883) (lf 3506533) (lf 6051225691885624573972) (lf 1695883)) (node (lf 90068884478223274941366282) (lf 83569997987864) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14966972619) (lf 8412724202890844700724) (lf 14966972619) (lf 14966972619)) (node (lf 16108085454) (lf 137998104707084) (lf 16108085454) (lf 16108085454))) (node (node (lf 7822122132367603810436) (lf 810733704162213916) (lf 7453205266386399789082) (lf 7822122132367603810436)) (node (lf 819754100241744018) (lf 8855355975473992138780) (lf 819754100241744018) (lf 819754100241744018)) (node (lf 65427317907527) (lf 117653784674362) (lf 65427317907527) (lf 65427317907527)) (node (lf 16712130743) (lf 1130512368859136032) (lf 16712130743) (lf 16712130743))) (node (node (lf 18143888187405) (lf 475147) (lf 7969786166841337839658) (lf 18143888187405)) (node (lf 11732412989545260630046) (lf 868392) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 6241820701) (lf 16107044970) (lf 6241820701) (lf 6241820701)) (node (lf 3293449) (lf 138004682850378) (lf 3293449) (lf 3293449)))) (node (node (node (lf 79790579942186610048679940) (lf 3211591) (lf 909804095509020684) (lf 79790579942186610048679940)) (node (lf 88253503491431971867082756) (lf 83569997578264) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 50033081294923) (lf 94565114265644) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 123153758814298) (lf 16040911015) (lf 16040911015))) (node (node (lf 9731940489) (lf 3482023) (lf 7969903248337021779988) (lf 9731940489)) (node (lf 90673421238057828838834188) (lf 85767947091996) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 16174948557) (lf 100064014319670) (lf 16174948557) (lf 16174948557)) (node (lf 9445818464107209818288) (lf 1130525561656688652) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 18143619768329) (lf 117656804573224) (lf 1071971070858887194) (lf 18143619768329)) (node (lf 1499191) (lf 1116978477548650524) (lf 1499191) (lf 1499191)) (node (lf 48934106603545) (lf 117661435084876) (lf 48934106603545) (lf 48934106603545)) (node (lf 1007677) (lf 138004682539044) (lf 1007677) (lf 1007677))) (node (node (lf 8117288054694580748428) (lf 15033491552) (lf 8191264192615101841456) (lf 8117288054694580748428)) (node (lf 14161584323) (lf 1026937269984591912) (lf 14161584323) (lf 14161584323)) (node (lf 69825364451415) (lf 1008918473160212556) (lf 69825364451415) (lf 69825364451415)) (node (lf 3227925) (lf 5903624711100845686792) (lf 3227925) (lf 3227925))))) (node (node (node (node (lf 1335429) (lf 3277089) (lf 6493992579054663139336) (lf 1335429)) (node (lf 14966579355) (lf 954875276826345483) (lf 1071971073811677254) (lf 14966579355)) (node (lf 14295867589) (lf 131948912394280) (lf 14295867589) (lf 14295867589)) (node (lf 53332555735073) (lf 963886874530332756) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 80999653353768227677749252) (lf 3490133) (lf 7010528436916257636364) (lf 80999653353768227677749252)) (node (lf 56628540203047) (lf 112160387203096) (lf 56628540203047) (lf 56628540203047)) (node (lf 100344827939109294114947084) (lf 116560312827956) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 59930565173291) (lf 1117019159881777254) (lf 59930565173291) (lf 59930565173291))) (node (node (lf 14161191059) (lf 3506557) (lf 882796790993436694) (lf 14161191059)) (node (lf 8707709976289488437388) (lf 7527091322972686172188) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 1744981) (lf 8412670160794827784246) (lf 1744981) (lf 1744981)) (node (lf 2023603) (lf 138000118136854) (lf 2023603) (lf 2023603))) (node (node (lf 87971199090824) (lf 1026915279751708683) (lf 7674593222366639472676) (lf 87971199090824)) (node (lf 8120606761) (lf 12080021544) (lf 8120606761) (lf 8120606761)) (node (lf 136903762043033) (lf 125358687682646) (lf 136903762043033) (lf 136903762043033)) (node (lf 9445858999802391134396) (lf 1130507971886301232) (lf 9445858999802391134396) (lf 9445858999802391134396)))) (node (node (node (lf 2483101701) (lf 3457325) (lf 7969849198544423469064) (lf 2483101701)) (node (lf 123705863938201) (lf 117656804900950) (lf 123705863938201) (lf 123705863938201)) (node (lf 98531217821735768159698950) (lf 918828887084318764) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1859683) (lf 9150621005030519259220) (lf 1859683) (lf 1859683))) (node (node (lf 253963) (lf 3318163) (lf 7453376395475658784780) (lf 253963)) (node (lf 26940786663433) (lf 7896161310237346398232) (lf 26940786663433) (lf 26940786663433)) (node (lf 1695823) (lf 8412670159695316156468) (lf 1695823) (lf 1695823)) (node (lf 7315693645) (lf 1130496974085505032) (lf 7315693645) (lf 7315693645))) (node (node (lf 117108525670547) (lf 10200743947) (lf 972885277557686294) (lf 117108525670547)) (node (lf 16107577516) (lf 125354795368476) (lf 16107577516) (lf 16107577516)) (node (lf 9003002018649834406036) (lf 15033172026) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 2023543) (lf 1130512368456482842) (lf 2023543) (lf 2023543))) (node (node (lf 87421711769747) (lf 12214255623) (lf 1071953479477887014) (lf 87421711769747)) (node (lf 4094124061) (lf 475176) (lf 4094124061) (lf 4094124061)) (node (lf 104576584825608357357895706) (lf 131956428636256) (lf 104576584825608357357895706) (lf 104576584825608357357895706)) (node (lf 3285391) (lf 138004682752062) (lf 3285391) (lf 3285391)))) (node (node (node (lf 13221666949) (lf 3440955) (lf 7674512144379207122956) (lf 13221666949)) (node (lf 15235063971) (lf 1117024658312331376) (lf 15235063971) (lf 15235063971)) (node (lf 1630345) (lf 918828889097732140) (lf 1630345) (lf 1630345)) (node (lf 13134604257418382180388) (lf 1035945569153761366) (lf 13134604257418382180388) (lf 13134604257418382180388))) (node (node (lf 927828394321723526) (lf 3457383) (lf 6051252713483388846100) (lf 927828394321723526)) (node (lf 94569476931722) (lf 1008889887871205400) (lf 94569476931722) (lf 94569476931722)) (node (lf 16040845519) (lf 8855464075059188760628) (lf 16040845519) (lf 16040845519)) (node (lf 62129722499121) (lf 1130491476795719692) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 7822230220957885309060) (lf 954848891969896476) (lf 6493992588950267789338) (lf 7822230220957885309060)) (node (lf 3557187605) (lf 8412670146501176623132) (lf 3557187605) (lf 3557187605)) (node (lf 122610110881991) (lf 125351037190202) (lf 122610110881991) (lf 122610110881991)) (node (lf 2039929) (lf 1130525562998865952) (lf 2039929) (lf 2039929))) (node (node (lf 88521223397525) (lf 9328869434) (lf 7453367404769078444074) (lf 88521223397525)) (node (lf 12819284126) (lf 954875276826345512) (lf 12819284126) (lf 12819284126)) (node (lf 15101304989) (lf 16107159664) (lf 15101304989) (lf 15101304989)) (node (lf 3244301) (lf 138004682965080) (lf 3244301) (lf 3244301)))) (node (node (node (lf 9740061028098951421958) (lf 3342663) (lf 6272586616372495335436) (lf 9740061028098951421958)) (node (lf 125906229436579) (lf 6641602569237720039448) (lf 125906229436579) (lf 125906229436579)) (node (lf 58829979607107) (lf 8855464070661142249516) (lf 58829979607107) (lf 58829979607107)) (node (lf 127008828350631) (lf 136347495776346) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 10805715081) (lf 3473779) (lf 855768595756695574) (lf 10805715081)) (node (lf 130304007577771) (lf 6641602571436743295004) (lf 130304007577771) (lf 130304007577771)) (node (lf 132505178579089) (lf 12214550582) (lf 132505178579089) (lf 132505178579089)) (node (lf 974947) (lf 1130491477332590612) (lf 974947) (lf 974947))) (node (node (lf 48929945346057) (lf 126452897726504) (lf 7010510433512864399392) (lf 48929945346057)) (node (lf 34638307581975) (lf 1008892085552283676) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 126457528238156) (lf 66526963769429) (lf 66526963769429)) (node (lf 761917) (lf 1130507971215212582) (lf 761917) (lf 761917))) (node (node (lf 8117414157133615890572) (lf 15301959780) (lf 1071975470381858864) (lf 8117414157133615890572)) (node (lf 15235342531) (lf 116556688949288) (lf 15235342531) (lf 15235342531)) (node (lf 105785658228184424395685918) (lf 112158642487372) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3227927) (lf 720650709317632008) (lf 3227927) (lf 3227927)))))) (node (node (node (node (node (lf 548869) (lf 3195163) (lf 972852292208476168) (lf 548869)) (node (lf 6375612447) (lf 1138794) (lf 7969903271426765963326) (lf 6375612447)) (node (lf 55531042021443) (lf 123151745499176) (lf 55531042021443) (lf 55531042021443)) (node (lf 123160269340830) (lf 1008918475173527628) (lf 123160269340830) (lf 123160269340830))) (node (node (lf 106507) (lf 3457357) (lf 6051252709085342334988) (lf 106507)) (node (lf 810742502000967812) (lf 774702705905336344) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 927853687049044106) (lf 1116987274044571692) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 16711999717) (lf 9150621011627589025888) (lf 16711999717) (lf 16711999717))) (node (node (lf 14027202705) (lf 3424633) (lf 891800691847462934) (lf 14027202705)) (node (lf 97318390243469) (lf 8264916049926136627228) (lf 97318390243469) (lf 97318390243469)) (node (lf 5839167571) (lf 131953610063926) (lf 5839167571) (lf 5839167571)) (node (lf 811059) (lf 1130507970007253012) (lf 811059) (lf 811059))) (node (node (lf 1677893641) (lf 9060728872) (lf 1071953479075233824) (lf 1677893641)) (node (lf 135252682399922) (lf 1026906485403975708) (lf 135252682399922) (lf 135252682399922)) (node (lf 12691900407449987498008) (lf 117661971955796) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2056381) (lf 1130525563401519142) (lf 2056381) (lf 2056381)))) (node (node (node (lf 1597575) (lf 3260711) (lf 7674593206973476683784) (lf 1597575)) (node (lf 18143888220177) (lf 1117004867103031372) (lf 8191327257303536304202) (lf 18143888220177)) (node (lf 15369543813) (lf 7822230229749414133804) (lf 15369543813) (lf 15369543813)) (node (lf 123710025179345) (lf 1008922871206723668) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 112711552868493) (lf 3342681) (lf 7969759128750899150860) (lf 112711552868493)) (node (lf 88859811120685952352403462) (lf 125354526933016) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 112713566560397) (lf 126455917625396) (lf 112713566560397) (lf 112713566560397)) (node (lf 13355992207901063725098) (lf 138001460928574) (lf 13355992207901063725098) (lf 13355992207901063725098))) (node (node (lf 29139004497941) (lf 3441023) (lf 792726996127137814) (lf 29139004497941)) (node (lf 4228243499) (lf 10469457948) (lf 4228243499) (lf 4228243499)) (node (lf 48933972254741) (lf 963870384271835190) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 138002668584982) (lf 1859763) (lf 1859763))) (node (node (lf 972865490711117960) (lf 12080701492) (lf 7231916400593078714404) (lf 972865490711117960)) (node (lf 34638710399019) (lf 1116991671687872552) (lf 34638710399019) (lf 34638710399019)) (node (lf 136903762026649) (lf 14362329174) (lf 136903762026649) (lf 136903762026649)) (node (lf 17249018097) (lf 999895882152001584) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483200005) (lf 3260721) (lf 666609712141336588) (lf 2483200005)) (node (lf 1008894837821505680) (lf 1026943867054456843) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 15503909063) (lf 116559775957036) (lf 15503909063) (lf 15503909063)) (node (lf 15369789635) (lf 1035945568885227606) (lf 15369789635) (lf 15369789635))) (node (node (lf 647215) (lf 3490145) (lf 7969930265536739541004) (lf 647215)) (node (lf 3288670217) (lf 954846692342661144) (lf 3288670217) (lf 3288670217)) (node (lf 6375989323) (lf 8265105214304626065460) (lf 6375989323) (lf 6375989323)) (node (lf 16175177901) (lf 1130517864806744072) (lf 16175177901) (lf 16175177901))) (node (node (lf 99516071190661) (lf 954846693215076376) (lf 972891874627551254) (lf 99516071190661)) (node (lf 3959857203) (lf 10470015004) (lf 3959857203) (lf 3959857203)) (node (lf 52232775721043) (lf 16643981370) (lf 52232775721043) (lf 52232775721043)) (node (lf 8523800679) (lf 1130525562596212762) (lf 8523800679) (lf 8523800679))) (node (node (lf 86871821664394) (lf 963870384875814966) (lf 1071961176059396134) (lf 86871821664394)) (node (lf 12685058205) (lf 13690830888) (lf 12685058205) (lf 12685058205)) (node (lf 6241869909) (lf 131956697071716) (lf 6241869909) (lf 6241869909)) (node (lf 3482023) (lf 1130514570432561222) (lf 3482023) (lf 3482023)))) (node (node (node (lf 319495) (lf 3277119) (lf 720652908340887564) (lf 319495)) (node (lf 15235113123) (lf 774702701744554008) (lf 15235113123) (lf 15235113123)) (node (lf 1613961) (lf 8855392013067104190508) (lf 1613961) (lf 1613961)) (node (lf 56631493189671) (lf 1080981566769725526) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 5435957261) (lf 3506539) (lf 7453250299084138692628) (lf 5435957261)) (node (lf 26941055131661) (lf 83571340296216) (lf 26941055131661) (lf 26941055131661)) (node (lf 12396716465226540220432) (lf 9150666023434607001652) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 16175194321) (lf 792710508485935116) (lf 16175194321) (lf 16175194321))) (node (node (lf 84023517546408279848181766) (lf 1105960) (lf 7305703371390492999706) (lf 84023517546408279848181766)) (node (lf 99517816152213) (lf 954848891365916700) (lf 99517816152213) (lf 99517816152213)) (node (lf 1108007568621101266) (lf 8456454202) (lf 1108007568621101266) (lf 1108007568621101266)) (node (lf 1153058410315284696) (lf 1130500274499485732) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 121506572230805) (lf 14228185172) (lf 8191264189316566958122) (lf 121506572230805)) (node (lf 4765294659) (lf 112157300195368) (lf 4765294659) (lf 4765294659)) (node (lf 1826911) (lf 954875278302806092) (lf 1826911) (lf 1826911)) (node (lf 3211535) (lf 6051162634893771505672) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 286739) (lf 3391773) (lf 7453178234893030866952) (lf 286739)) (node (lf 4228112407) (lf 16643981319) (lf 1071978769856315454) (lf 4228112407)) (node (lf 11953940561512599404548) (lf 1117015860944044072) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 1843297) (lf 1035940071595622476) (lf 1843297) (lf 1843297))) (node (node (lf 1155211) (lf 3244369) (lf 6272631652368769122316) (lf 1155211)) (node (lf 8412526040113556504708) (lf 98966247473176) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1679437) (lf 9150404814656219037748) (lf 1679437) (lf 1679437)) (node (lf 2040039) (lf 1080987064327864416) (lf 2040039) (lf 2040039))) (node (node (lf 1812111379) (lf 3187075) (lf 130852621385750) (lf 1812111379)) (node (lf 103915460010125) (lf 7822230220953321111580) (lf 103915460010125) (lf 103915460010125)) (node (lf 6107586579) (lf 7896125297933001785398) (lf 6107586579) (lf 6107586579)) (node (lf 2056437) (lf 1130517865612050452) (lf 2056437) (lf 2056437))) (node (node (lf 48930482233353) (lf 11543085067) (lf 1071961175656742944) (lf 48930482233353)) (node (lf 3691421737) (lf 11543085096) (lf 3691421737) (lf 3691421737)) (node (lf 136903762043093) (lf 126458065109076) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105533) (lf 1130511270018580522) (lf 2105533) (lf 2105533)))) (node (node (node (lf 1335443) (lf 3244331) (lf 6494019600652427411464) (lf 1335443)) (node (lf 87046200935750735069642768) (lf 1080980466318344203) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 125908377182341) (lf 100067101294636) (lf 125908377182341) (lf 125908377182341)) (node (lf 141302345441441) (lf 8412724220483030745172) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 6346382602072256233604) (lf 3473755) (lf 7305703363693911605260) (lf 6346382602072256233604)) (node (lf 1035927981061849222) (lf 136349643374616) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 130305886822541) (lf 12080627764) (lf 130305886822541) (lf 130305886822541)) (node (lf 7584194667) (lf 1130480481410842632) (lf 7584194667) (lf 7584194667))) (node (node (lf 83417800140907063963435012) (lf 702645113813434392) (lf 891817184522125334) (lf 83417800140907063963435012)) (node (lf 62125695672361) (lf 85769020981276) (lf 62125695672361) (lf 62125695672361)) (node (lf 102762974726246480931749908) (lf 8412724203990356328502) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 958565) (lf 1130491477735243802) (lf 958565) (lf 958565))) (node (node (lf 50031738724379) (lf 963869285632622644) (lf 8191147092427720228900) (lf 50031738724379)) (node (lf 32439015923739) (lf 918834384642424872) (lf 32439015923739) (lf 32439015923739)) (node (lf 16711884953) (lf 868442) (lf 16711884953) (lf 16711884953)) (node (lf 3162371) (lf 1130511271360757822) (lf 3162371) (lf 3162371)))) (node (node (node (lf 10000343173) (lf 3424565) (lf 6124985642184786214924) (lf 10000343173)) (node (lf 2617548835) (lf 1080989262411497483) (lf 2617548835) (lf 2617548835)) (node (lf 14564253893) (lf 125355869110316) (lf 14564253893) (lf 14564253893)) (node (lf 1035953273856082082) (lf 8412724221582542372950) (lf 1035953273856082082) (lf 1035953273856082082))) (node (node (lf 1302673) (lf 3391845) (lf 747678904554274836) (lf 1302673)) (node (lf 58827831877675) (lf 9150548914451132366872) (lf 58827831877675) (lf 58827831877675)) (node (lf 14966989007) (lf 1026919677798596660) (lf 14966989007) (lf 14966989007)) (node (lf 131957436235982) (lf 1103463281961631756) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136348821) (lf 83572212711448) (lf 130856782643222) (lf 117110136348821)) (node (lf 12148170899) (lf 8412634117704157593628) (lf 12148170899) (lf 12148170899)) (node (lf 48934106488855) (lf 1117004865827602490) (lf 48934106488855) (lf 48934106488855)) (node (lf 7986798647) (lf 1130496975696117792) (lf 7986798647) (lf 7986798647))) (node (node (lf 33537319477275) (lf 1116992772475125814) (lf 1071978768245702694) (lf 33537319477275)) (node (lf 69823216705583) (lf 15033172008) (lf 69823216705583) (lf 69823216705583)) (node (lf 6510321741) (lf 131956831289446) (lf 6510321741) (lf 6510321741)) (node (lf 3211529) (lf 1130517869235929162) (lf 3211529) (lf 3211529)))) (node (node (node (lf 1630343) (lf 3178821) (lf 855760899175268364) (lf 1630343)) (node (lf 55528357437477) (lf 963853888912687128) (lf 55528357437477) (lf 55528357437477)) (node (lf 1777801) (lf 8265105209906579554348) (lf 1777801) (lf 1777801)) (node (lf 15504007367) (lf 123152416637018) (lf 15504007367) (lf 15504007367))) (node (node (lf 3288604689) (lf 3408241) (lf 7969876226739257507860) (lf 3288604689)) (node (lf 26941055082509) (lf 10469310492) (lf 26941055082509) (lf 26941055082509)) (node (lf 15101206735) (lf 100061598400566) (lf 15101206735) (lf 15101206735)) (node (lf 16175177905) (lf 1130512367516958732) (lf 16175177905) (lf 16175177905))) (node (node (lf 13745439023113) (lf 112159514787880) (lf 1071964473789022234) (lf 13745439023113)) (node (lf 1098977826827436180) (lf 1008892084881145884) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1777753) (lf 8456585274) (lf 1777753) (lf 1777753)) (node (lf 1007707) (lf 1130514568150859812) (lf 1007707) (lf 1007707))) (node (node (lf 121506840682637) (lf 14362001419) (lf 7969849220534656024624) (lf 121506840682637)) (node (lf 5570650179) (lf 963886874261880872) (lf 5570650179) (lf 5570650179)) (node (lf 53332690034719) (lf 963882476483821644) (lf 53332690034719) (lf 53332690034719)) (node (lf 3326223) (lf 7969624018563054534664) (lf 3326223) (lf 3326223))))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 7969714090555602108424) (lf 1106053)) (node (lf 12819112095) (lf 1106046) (lf 1071975471724036164) (lf 12819112095)) (node (lf 117111747289283) (lf 125352782102568) (lf 117111747289283) (lf 117111747289283)) (node (lf 53332689952801) (lf 1117004865827848268) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1155085) (lf 3391829) (lf 7010510422517748121612) (lf 1155085)) (node (lf 56627600613411) (lf 10201022488) (lf 56627600613411) (lf 56627600613411)) (node (lf 42336231399437) (lf 1026919677798334516) (lf 42336231399437) (lf 42336231399437)) (node (lf 2040049) (lf 9150666049822886068324) (lf 2040049) (lf 2040049))) (node (node (lf 5570256915) (lf 3416479) (lf 855774093314916374) (lf 5570256915)) (node (lf 8707655931444491223180) (lf 8855247889082935050268) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 14430134467) (lf 8855355989767643299894) (lf 14430134467) (lf 14430134467)) (node (lf 2056439) (lf 137999446966294) (lf 2056439) (lf 2056439))) (node (node (lf 119307817394325) (lf 94564040146955) (lf 1071975469308117024) (lf 119307817394325)) (node (lf 8120623145) (lf 1008900880973791272) (lf 8120623145) (lf 8120623145)) (node (lf 123709622509721) (lf 14228111444) (lf 123709622509721) (lf 123709622509721)) (node (lf 1941725) (lf 1130522265135022122) (lf 1941725) (lf 1941725)))) (node (node (node (lf 1089541) (lf 3375405) (lf 7969786148149640167432) (lf 1089541)) (node (lf 123705863954589) (lf 1035945571099918422) (lf 123705863954589) (lf 123705863954589)) (node (lf 12027736546106338197510) (lf 819749697295401004) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9445746397716005126304) (lf 9150593983432754987092) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7527046286980775231620) (lf 3244383) (lf 7453340366678639755276) (lf 7527046286980775231620)) (node (lf 2751782949) (lf 918817893981454360) (lf 2751782949) (lf 2751782949)) (node (lf 8707854109071898132620) (lf 9150503893848021368884) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 7584194661) (lf 1130491476527284232) (lf 7584194661) (lf 7584194661))) (node (node (lf 99516071190675) (lf 819738698689216523) (lf 891820483057057814) (lf 99516071190675)) (node (lf 11216124826914795094032) (lf 117658213859356) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 121510599237781) (lf 14227767354) (lf 121510599237781) (lf 121510599237781)) (node (lf 2007269) (lf 1130500273828397082) (lf 2007269) (lf 2007269))) (node (node (lf 85232590831888008332066826) (lf 1116991672963498036) (lf 7010555472807673069606) (lf 85232590831888008332066826)) (node (lf 1548349) (lf 1008906378532012072) (lf 1548349) (lf 1548349)) (node (lf 52232909840411) (lf 125359358771296) (lf 52232909840411) (lf 52232909840411)) (node (lf 3227907) (lf 972881980969123902) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074117765) (lf 3227961) (lf 7231790286609372577804) (lf 11074117765)) (node (lf 11208532131) (lf 136347495776267) (lf 11208532131) (lf 11208532131)) (node (lf 1712327) (lf 136350985551916) (lf 1712327) (lf 1712327)) (node (lf 13134604257418382426148) (lf 9150593984532266614870) (lf 13134604257418382426148) (lf 13134604257418382426148))) (node (node (lf 1302663) (lf 3359079) (lf 6272586620770541846548) (lf 1302663)) (node (lf 90068884532267570048622602) (lf 1116976278525394968) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 16040714443) (lf 1008905279691817012) (lf 16040714443) (lf 16040714443)) (node (lf 131957436235982) (lf 1130488178260787212) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 7822230220957885309074) (lf 819740903416971292) (lf 7969714100451206758426) (lf 7822230220957885309074)) (node (lf 1482805) (lf 9150503880653881835548) (lf 1482805) (lf 1482805)) (node (lf 52232641372183) (lf 1008923970718318650) (lf 52232641372183) (lf 52232641372183)) (node (lf 16577781975) (lf 1130514567882424352) (lf 16577781975) (lf 16577781975))) (node (node (lf 85837127663781805736280084) (lf 1138746) (lf 1071953479746322474) (lf 85837127663781805736280084)) (node (lf 11732696719070832476190) (lf 16107044904) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 6241755165) (lf 16643981418) (lf 6241755165) (lf 6241755165)) (node (lf 3326217) (lf 1130525566220091472) (lf 3326217) (lf 3326217)))) (node (node (node (lf 9739988966106397196292) (lf 3227975) (lf 936825693675896844) (lf 9739988966106397196292)) (node (lf 88255274378863047984037892) (lf 1080947480969150488) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 58829040083011) (lf 1116987273641672748) (lf 58829040083011) (lf 58829040083011)) (node (lf 16577781927) (lf 1117018059967332442) (lf 16577781927) (lf 16577781927))) (node (node (lf 10805715085) (lf 3359091) (lf 7969930269934786052116) (lf 10805715085)) (node (lf 90673421238059478307602444) (lf 1008892084880736284) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 14027432081) (lf 112162400469046) (lf 14027432081) (lf 14027432081)) (node (lf 974965) (lf 138004682342412) (lf 974965) (lf 974965))) (node (node (lf 2214797335) (lf 123154362794024) (lf 8191327230915257237530) (lf 2214797335)) (node (lf 4228309031) (lf 85770363420700) (lf 4228309031) (lf 4228309031)) (node (lf 66526963769431) (lf 13690945612) (lf 66526963769431) (lf 66526963769431)) (node (lf 958525) (lf 1130496976098770982) (lf 958525) (lf 958525))) (node (node (lf 8117414157133615939732) (lf 15033171979) (lf 7969930285327948841008) (lf 8117414157133615939732)) (node (lf 15235326147) (lf 116555346772008) (lf 15235326147) (lf 15235326147)) (node (lf 69825364451407) (lf 1035940071327088716) (lf 69825364451407) (lf 69825364451407)) (node (lf 3326229) (lf 7010429355525432049672) (lf 3326229) (lf 3326229))))) (node (node (node (node (lf 1597573) (lf 3195173) (lf 7674584199774221926408) (lf 1597573)) (node (lf 14966841503) (lf 954875280517398604) (lf 8191327255104513048646) (lf 14966841503)) (node (lf 15369609413) (lf 136347495776296) (lf 15369609413) (lf 15369609413)) (node (lf 53332287299617) (lf 8265105231896812109908) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 81000833945388945089052676) (lf 3539285) (lf 7231889365801174908940) (lf 81000833945388945089052676)) (node (lf 88858040197222780681601030) (lf 116558433779736) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 100344827939107644646129676) (lf 117659824472116) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 59930564976683) (lf 1117024657037197418) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 12013756563) (lf 3539325) (lf 891803990382395414) (lf 12013756563)) (node (lf 3288719403) (lf 7822239228152575868956) (lf 3288719403) (lf 3288719403)) (node (lf 48933972369477) (lf 8855392018564662329398) (lf 48933972369477) (lf 48933972369477)) (node (lf 2056419) (lf 138000520839190) (lf 2056419) (lf 2056419))) (node (node (lf 972865490711117960) (lf 94565113888779) (lf 7010528450110397169700) (lf 972865490711117960)) (node (lf 8120606745) (lf 918833285130780712) (lf 8120606745) (lf 8120606745)) (node (lf 15101272277) (lf 126458199326806) (lf 15101272277) (lf 15101272277)) (node (lf 69826975096895) (lf 1130512369932877872) (lf 69826975096895) (lf 69826975096895)))) (node (node (node (lf 4630585349) (lf 3506477) (lf 1071961174046130184) (lf 4630585349)) (node (lf 123705863938193) (lf 123151745499147) (lf 123705863938193) (lf 123705863938193)) (node (lf 14430036163) (lf 94564040261676) (lf 14430036163) (lf 14430036163)) (node (lf 6913040483) (lf 1080980466318524500) (lf 6913040483) (lf 6913040483))) (node (node (lf 385035) (lf 3342687) (lf 1071965572361142284) (lf 385035)) (node (lf 2751782921) (lf 8265096191712208519192) (lf 2751782921) (lf 2751782921)) (node (lf 5436465227) (lf 8855392017465150701620) (lf 5436465227) (lf 5436465227)) (node (lf 7315693613) (lf 1130500272620437512) (lf 7315693613) (lf 7315693613))) (node (node (lf 117110136283283) (lf 10201686040) (lf 909835981346619414) (lf 117110136283283)) (node (lf 131953275011216) (lf 126454307012636) (lf 131953275011216) (lf 131953275011216)) (node (lf 9002984002601856041108) (lf 15301640250) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 8523817079) (lf 1130514567479771162) (lf 8523817079) (lf 8523817079))) (node (node (lf 711654513434574986) (lf 12214919222) (lf 7231979452087373643814) (lf 711654513434574986)) (node (lf 4094074925) (lf 6040272936) (lf 4094074925) (lf 4094074925)) (node (lf 104576584816600607743361050) (lf 136354475212896) (lf 104576584816600607743361050) (lf 104576584816600607743361050)) (node (lf 3293443) (lf 1130512371275055172) (lf 3293443) (lf 3293443)))) (node (node (node (lf 13221798021) (lf 3506491) (lf 7969660049559096819724) (lf 13221798021)) (node (lf 11476983971) (lf 6346382606463792283672) (lf 11476983971) (lf 11476983971)) (node (lf 1712325) (lf 8855355984270085161004) (lf 1712325) (lf 1712325)) (node (lf 15906676901) (lf 9150621006130030886998) (lf 15906676901) (lf 15906676901))) (node (node (lf 1187857) (lf 3359083) (lf 7010483405318030360596) (lf 1187857)) (node (lf 11476942986) (lf 1026904285038542872) (lf 11476942986) (lf 11476942986)) (node (lf 8781650092566125297862) (lf 9150611980239078457396) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 202317723697232) (lf 1130493675819008012) (lf 202317723697232) (lf 202317723697232))) (node (node (lf 47832447000599) (lf 1116978478823964700) (lf 7010510430214329516058) (lf 47832447000599)) (node (lf 4094074917) (lf 8486457122796149047324) (lf 4094074917) (lf 4094074917)) (node (lf 122609976631495) (lf 126450683035706) (lf 122609976631495) (lf 122609976631495)) (node (lf 8121147481) (lf 138004682506272) (lf 8121147481) (lf 8121147481))) (node (node (lf 88521223397517) (lf 9329000506) (lf 7969885246033140170794) (lf 88521223397517)) (node (lf 1564854) (lf 963882476215304232) (lf 1564854) (lf 1564854)) (node (lf 14832804045) (lf 16644030584) (lf 14832804045) (lf 14832804045)) (node (lf 3260685) (lf 138004683014238) (lf 3260685) (lf 3260685)))) (node (node (node (lf 10268778629) (lf 3162443) (lf 7305604284502109274124) (lf 10268778629)) (node (lf 99517413499013) (lf 94568200896536) (lf 99517413499013) (lf 99517413499013)) (node (lf 99739700883462732043010058) (lf 9150611975841031946284) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 135805726941383) (lf 8456585306) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 11879456905) (lf 3539315) (lf 972862187813158934) (lf 11879456905)) (node (lf 95119232770189) (lf 94568469331996) (lf 95119232770189) (lf 95119232770189)) (node (lf 16175079633) (lf 123157516910646) (lf 16175079633) (lf 16175079633)) (node (lf 974931) (lf 1130493676355878932) (lf 974931) (lf 974931))) (node (node (lf 5972893719) (lf 9329000488) (lf 7969741125347505913888) (lf 5972893719)) (node (lf 105015642841255) (lf 8855446047466539712540) (lf 105015642841255) (lf 105015642841255)) (node (lf 53332287332377) (lf 13691076684) (lf 53332287332377) (lf 53332287332377)) (node (lf 14020074998952721350716) (lf 1130512369261789222) (lf 14020074998952721350716) (lf 14020074998952721350716))) (node (node (lf 1302559) (lf 15436144742) (lf 1071978768916791344) (lf 1302559)) (node (lf 14161633475) (lf 1008923970718318632) (lf 14161633475) (lf 14161633475)) (node (lf 123710025162959) (lf 8486511192379956658252) (lf 123710025162959) (lf 123710025162959)) (node (lf 3277079) (lf 747672307484508168) (lf 3277079) (lf 3277079)))))))
set_option maxRecDepth 524288 in
private def p40253 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x119c22e846f1fb249743318fcd1fba187c79685690a9e331c1388e4ea60f085c1c483e2a60b201416582ff060e3e6c7d6808b063e0f840ff821f042e3f7c7968f5f258e019407780c90fd21ee441293051f120aec969837507bd4c161f081ff100a0b2c17f8f9b01160c1c7d6831f043e3f7c9638f2d00ca085c7af80ef01921fa43dc87fd04363d2408880d704ae0aac1ba817702c126664cc8822a5b32c149688fd9258e4b62981c20902c14c060ef92f0a5fb1a2414652ef921e208a5c4c06b01052016402880b81a60f82402cef705964bf41668f5f01c6021c3c387850f0620147cd831b10160f8406b821f04363f7c7968f4903f207345c4816b02ea05b49804b898222019496392d525de03241928f8905560dd40b087f90ff61ec43da8817100e08bc0db81b50bda0b445c453019e263b3402d928a90170f8477b82cb059a3d7c01792ed1e9207344028f9b0f0e1e0c18d82571f120c94033803301c64b5404380db043e12347ef8f2d1faa4b1c08885b710154bfe4888806900b3bdc16592fd059a3d7c07192d5010e0b8417c82df1eea00bc019804325da3d240e6809d0fb21ec440283e101b6087c2468fdf1e5a3f5408885b7036d4bf63c3878306320c7497bc09325ed4bee06783e0a5f30c7497bc25905bd498e2479289094e128c7e68fc51fb201a426083e711063f7c26a86090c1a183c2a292629adf243c4394883898201a410680c90fca1fa43d887b9111621dc27285e90869202e0db80c9100e1ef648887e685970b2c166c21707c10b2e3de92e51f36022c7af92d507c2033c069821f04363f7c7968f49258e05dc96581110596038c07480f11dee3b347ec804d0166123c25184ab1faa3f142db83e9036e11fc40588eb11050b2e088806501164bbc06482cb059a35bc0da8d61100a17b43d88817045d4bbe088806525dd4bd6045831f01de08b406492f398ea205a978c09103854b2e96581cd011e3bda961c7230e2e01b41c492c2a5df1f943f387e90f621ed43dc8817100e1ff411781b70bd2058a976c21b256d4bae3ff92e991d6209a639c16100ea2c0e3fc8999921e1f324cac22d025e206448887f28f7b0f843de8b0318e51ef64cc899525ae4b947cd87210e2e033c10f821b042e3f7c7968f4902221ef47ea92891f9a15b42ab8c6ca5674acc1ef52e7924623da639c7210e2e087c10d8fdf1e5a3d242db8fd525123f342b6855718e54b9604982daa5c703c47ec52e18946122293ac09524e94b7e4008253053e31be3e0882896071e1c3c287810e421c5c06780d301b6087c10d82171fbe3d247af85f50bda16dc9658fd5251212242b68b0318de07e42518636a5bb4a242b648e1922e238296dc82901921f043f652d9a4b23f7a148c2091e590a26144801d05214b5e0ff83e0a5ab080c79652d384a60a7a968c331259f0324966c84318eb243c3f24b0581e60cc442187b10fca032425f84c125891ef67a48f5f25964b1c04487870f0a16dc63a8c3f05a22c140db81f903ee201c405805501661ed43de848f0fce220c23f80c907d203c47e284ab1fb14b2e0e481cb039a3c4c77b92c980aa02ba963c4c9098e4b167e692891fa94b0e06b83e2a583033c1f152bf80da4af612b82aa91e701b412b82ac8f8f1f1c47952bb8e7e1e8c95cd23d0ec11f2e00f8033050d1f1649089270f961f1447688db0dc20aec33552b78122071a95ac4d90c194ace391871707114ac636c80db07c14abe39c841d0bbe14ea956c7390b1e1d9a955c26104c61caa3e4c7c912194aa62e882290c454a9e0d781d6a54b1cfc427484d922e2132951c3c702864a8639d834b06d94a7e10f83e0a53b1d5494a529b8e961e9294cc23b028a07da94bc7390a2216442f081450a79213e3b587a484bb1dfc12e884ea52b1cd43b348fb91f61c2a408c8111133242444c529386da016c14552919162232442f48a9924622a2450c103067521be49188a08f5f2424427450f805e00c432743eb8efe244c48c87cb0f8a22a446b88d10b72195432b86ff07d6012c335824f0a12143c206801510de243c3d7528f8ed61e8436f8921124623b2946c621118b241c48488c4a51701ac07f8082890b0fe42425289812a134c1fc848ca50f208c4878842a50b21e4941c8eb0ffd4a0610c8608a4ff035406c8034a4fb1adc93dc72f0cba49e63bf88d104bb242448c425b84b609743955277812a3b2c93ac4d5091949ce3a98602a4e3137406e526f823a146a936c5db096d49ae267926984321812933c4bf09d149962ed84ba8497033406b8246848b092c0678244a4c710d4272926190e6497e487888a8ad704dc13c8034890b025426984848acb15ac38d8564a4bb1e043c2863aa4b73b142db8eca8c0f11342b244a1812a0fcc25046038c0e036c3015259843218ac2678608894312842658484a4af0a1413e8034a4ab178c1e4879ca4a717243b784790d6649462dc877f1152493e4918912a49b2414467c917119d492e3bf883d11ea246a924c7210e261b34923c5db0f394916394871b04360e1a2fbc76f0bee1e82921c681246549062e285baa47f13bc28080dca47b240c91dc9231241070609081c0a4732d0c1de8d44a46f0f0c62a52358a26145401a523384be0aca918c5c50ede17a428685b8a45f48bc1cb8cfb0aee33fa917cbcb0aee2f3a3b0c72d0ec1) (ReplayFast.packedGroup 6 0x3d5a987c92510b7245c42d52b180c603a4101822d02c23d0e98a881a9df71e1c04881c30f0a4adc08c81fd012e4e4477c8e8d83023c5a729c87f14b61c8c38b83871523086c1f0487f97aa21fc79b930f1ca62a4477d937d1e91394e43f8f3715223bec5ea8e53032a4c3a729c87f15223bec52d8bd51ca63a3475a81991e2a4ef46d04e8d97aa21fc1638f369ca73cdc9878f370e461c5c3908199271e0e1c2b482cb0d024ac243fca911df6296c391871710fe01ac02780ff01060664729838690ff3ad443f8f4295cf21ac3f1487fa78e018c52d8375059a3cbc1f093c301d207fc10f8f151e8e05d403b87cd121e1fe443f816702c2155c00480111e7a4a2479f84c7090217d42f48ae70b563a327a1ca5b0e461c5c1c34e539e861e1438b87810e420b3479783e1043e3c547a385670c6a394a9e3d3c727894f2641988bd0fc14f1e7a187850f02041c0818f411e5e18ec30f8dbaa78b0d043748f48a78700e401e8ed727833cc49dfc0f9060e0cea9decf430f0a1e042a2854d0a9e3d1c79e860308ae18ea548ca91024a296c5ea87870f0a4ef41ce93bf278207dc6eb8b410b4e04b46c85343811e03e41839342a7831c8c38b82cd070d4efe38787170f021d9c6eb53bd824a1c8c3c3870f06da32a29ddc5ab0b36180a548c1250f0e1c3c39193bb06da2a429ddcbd507362aaa548ca91030e062c75a846f1e851efe45e87bea773036c9dbc6d51e594ed63bf8905122e24529d9c7170e4215b2226c0c9089a01da9d8c01b009a07f40e2531b91d61faa7adcf5b1e2e063c7594f5b82fa05e475b4e7f9e523d6c0ba8ec89ca7153430a8e529ccb033c06b931a99cb21dc671c3ed0869335e2c9863494b74eac52d4cd18dd61b523e4c7c9113933263c38785019e085466b833a94b7341452d83df1e72281c5ea87870e1e1c8c1ca8cc9155633441b64cd7860e07f2668c13702860712664cbd50e1e1c5c3b48781072e0e541c78a9119a2338c3b3859d0b5a332466b850d0bea1e9492089251157245c4554a5b97aa296c1cb8ea094b7296c73f8bd50f0e1c3c39187170f020e541c7876715ce33942ce85ad06da39943018e8d026e050c2f481c51e8d241e4848906a75f1fb406448a3914623244954897922e225a9d6c2df1f194eae9cd8d42a753019c969829f265e3cd29cdd39b1a094e9e3c0878309f21bd29d2d32d0cca0cdc36d86ce8f4b1d242f887a4a747024416d53a184360f8a9cfc24d05b94e7601f8078a7370f346ec5399842a4c029cac09127294e5e048803900763bac78393958232078c0e2539386920f341d952d581ee4b529c8c17502de3bf49808ed29243248c49092a48fe71fcc48887cea7170b2c9c583e0a71f0aec799525ba4b63ad29c6c2bb1f0d4e2e06d86d90cea4aca9c4c4d101b94e1e1f68014a6fb013c9be53638992131c9b1538585863d829c1c0f526154e0608c92eca593033c06992c8a6ff4dfc9c08ed303963b5a9c0c1d5039a3bea9bfcefd1e5e074476e537d80d6020c068937b8db21a3436a53798da21b6436d84bd06694d569aa8f1504023c5a3dec2d501921ef4416537781ea020a9bacf9325123e429b9c48926b2123c01c809ea6e32404412536f9e3a3c0c75e936d82de05829b5c0eb01ca3aba75cc2b5057a3ae29b4c81b26cf24043e8535380ce0af49a9536582ea08b29b1cf8125123dfa9b0c06501924c4c0b4535f8a8a155c3068f86a6bb03cc0644859924621629adc0db07c54d6604a928909123bbc2518fc8a6af03bc0758eb6a6ab080c1048f2ea6a700ec03a53078e461c5c983535192221f6a967d2cf0665493e385877f249e23da9a7d34b0f494d3639692a526971dfc9278920a69348ec46653478cae4b9e38592e711994d1607d934380ae02ba9a0c201039a032404f933f8fca243c3ec533d80b202ca985c08f009a02ba970c7870f0a013402781fa8f87132c97047c190fa03243e187ee8f63208c41487b10f821f3443d930aa6771fa4064530ba61601e299cc0c9086e1fa499bc90110ed4cd617f82daa667019c0348f7ea6631354306532f849a0b7a996c25305414cae1f68436a5c3023c970443d87da155c21e5329805e0b7a993d3011ea14c967d092891f3d4c8e0bd8804a6434a247e5531f9e7a4a2479f47b980ca03ac163817b01921f943f487b10f721f343fe931d80ea000c0b04335866a032298dc04f01054c6604a84cb01b94c5e98980c8a6234c44064531592021ff2989c7fd12021fa2988c7eb2506058219ac7ed066a21263e08848a61f0b1c75a530d84120834795530b800e10da982c08901163cd296ac08f03d64b2263ac90f0ff12f0604781c9039602bc02a8efe900b01d4064844d98ea1f32165c7870f060b2c402808f260a4acc22683150f6b097c16f444d87be0b2c40293051eea0bec7cd825106ea3cb403282cd1ebe4b540bb930b02c21fec3da87b30116023c5e08fd926121134025803d1f8a1184766444d802a0f942458fd507d20fb47e2844d1f994c26128808b0956128c7e28fd500960fa400a4bc186ea3cb403282cd1ebe4b540bb930b02c21ff43dc87e926120b2c40282fb1f36022c3c2878109c203c41f0821f1fbe18dc9638617019230341688bc0a617042c08892ed1e914c2639187870e1e4c141b582cd1ebe3dd43c187210e3e1c5c1628ecd08da)) (q (ReplayFast.packedGroup 6 0x1c40749357281a3d42746c21500e2506c746821b283650740e4941926c64fcc0d48e53042a07fc03180c90fca1fa43f593fd121e240447593cd102e1ff443382e7059e059c7a88f9d045e17c41ed541d864e0c7c7ce541b839250649f981a91ca6085410e821b03fe036c03187850e2e1e04390941b281a4ff4064832705a23d4c7de86d90daa1bac34086371f6a15b47d886170aae355a9fed36327e6085410d81ff00c61c8c38b87e50fd21fac487890111d6205c3fe816102ce0434a0e93fd045e17c41c38d2ca83b3b749ca8efca81b085406d80e901da50347ac541b839208549e682e1038550669ea936327e6085410e821b03fe018c7dd8f5d1f3203a40458327283203249b9c7e50fd2243c48088170ffa4dcaa0cd3d5043a3e6404593f3042a3d740ba80db01a6505c7e99289091a3f2c01883f3098207147e18fd71fbe072401f87c30daa3bd437593cd05ce3ea29b1d3f3043a086c9b183791f75505e06d84c51f963f7ca07c6810db14d8e9f98295042a086c0ff80db01a6018ca0793d91efa3d340ba9363282650547bb93a305be0b84017803304b207142468f6103923e04046941712221f6c04e8ee105f63dec19182c325a1505e40c822ca82b0a54a09936327e608547a6817504363df49ec81ff00c6022c193844ca82700e401d8ee1272a3c02a08c063007e01daa07c21b281e33247de540f86f24fcaa06ccd11ebd502e0758336a8130de47d9540789ea1222a02c3791f19500e1bc8fbca803199421b53f78cca0ab29f9c2951e36332479653ef8c2e13aa664c0db0fc319d436c4295842a087410d81ff01b6018c14a87e11e2e3c8479580e906524fc466493f301921fa44808825265e0ae478c93e51e3a094c15393b98cca1b64796532f81a64b4c14f932f1e39332610d87e11e420ca410a8f1701d20a54391871705260e340318f1f057a270466447e1842a01c49dc87e11d1b03a49ab8f508fc34ee414a8215043a07fc06d80630fc20af415c8f511ece4fa447587ff103a4dca3f0c295042a08740ff80db01a6018c9fb832918e63a340ba8efd1eba4e5408c8edd038a021c0e4931d105222f43f0531d81a64b4c14f932f1e9d31ce031931d117a20a414f800f000a31ca9dcc295042a08740ff80d300c64fbc9fb832928024ee47ae8175263a22f441492d3053e4cbc7cc531d80c61f54400931ca8034fbc9fb8329052a08540ff806301d2038476e939505f63bf47a7816f021a4b4c9758160a7734fbc9fb8329052a07fc06d8063277223ac3f58827053e0a94005866501921b6496353b9852a50049fe821501b64ee2a00c29504361c8c38b8293071a33f29fbc29504361c8c38b8293071a085410e81ff01a6018c9cb8f531f7603a40ba80750f9a1f443e9890f120223ac3fc881b27fa05840b38d2d021617c49fb53fd903a1ffc0ff80d300c605d40b08167021617a49fbc1c5039208ba9f7c0cf0682085415c93f727de4ff49ffc6e91ee94ff69f293fd0dd23e6a9fed3e501b61b547cd53fb91d6219a9fccf4f27ca3d2a9fbc0cf01d203840768f4b1dba3d64183833f8de60cfa9f7c295042a08740ff80db00c64fa447587ff103a4dcc9dcd3dd1ebd4dce0ff80d300c605d40b0822d02164fba14ac21b052a0df49b982bd27723e72979c0c925e608ca9dcc0cf06821ba47de4295842a086c0318f171e4203a4194829527d60af466489d5079a2862664c21d1e564fc40ff80c90fca243c42183370db64ee214ac21d1e564fc410d8f210652085478b80e903fe036c069806327e603243f2890f0fb2332476a8039052a3a3477c8119038a072404f848f09123c9424a84779e4e3344796429599923b5401c821d1e564fc410d8f210652085478b80e903fe018c9f980c90fce24443d987e5121e1f343ec81a91ca6033c0698075052a11dc0e281c9013a4fd6170833a88ef085478b80db01a600c40858119091a005477c8f2508ee075404f4cc9843a3cac9f8821b1e420ca410a8f1701d207fc03193f301921f9448787cd272a3be401d818100ea0ae478c8cc926854fce04580871e3a0bec76a53f1898e132479292891e454dce10a821b01a6018c1be93971ea603a40ba80750f9a1f3c48789110fca1fe43ed9373017e0c841928f9d1f1a4e8c17d82df05c23bac017809d27df07240e25373843608547a9817501d208747dd81ff00c64dcc783810d02c6155c7d892891f6602349f6c4c701914dce10d82151ea603a410e8fbb03fe036c0698063272a046477581c5010e072406484c7098613249b98fb2a7d73e741be8f1e9993332478c53e9864a094c04587eb104e032415386650db24f9e9638fde90671fb416988bd10654bde37486d09ecf3d9c97b8f8aa7c74f8c7a453e584b23d6a9f1c3ad1f354f86435887ca7bf1ba41a042fb811e0bec16d53dd8dd21b5299fd33f01914f6e3f380c8a4bf0324272925f0fc94f6607480e11e9a4e6477053d7821a3c6a9eac0930f693d6e04982f905b93a360b78e8c9cff3d6c73f53d380b6095c14353d1875a06d29e6c06301c24f329e7c03900763bfc76993431e094f3604e807726ce1f729e5c11102c14f1e1d682d2a787171428685e90b754ef62f48e84a6fb022c169531ba63603220e1c0910f0e1e1419d80cf01f2070c95b811903f91f863f687e10192130c26384c926e6) (q (ReplayFast.packedGroup 6 0x4b6c150447785460f6479593f11e36209c14a8f15011207fc06d8063064a3cb436c86d50cca11dc1508829117a1fb40648cf581d603b478f86eb1e4d11de15e8cf11e3d0f661518f1b07b20af423b8f1e99e3036c9ee43d985463c6c413821f1e420ca406d806307b24ee4150482781a6093412982df1e390f6603182a3043e3c8414a8f151e36086478b80e907b20ca406d8823121e210c41393eb066e1b6c9db4827854611de06d93dd1e590f66044832903fe036c069932f1052208c41288bd121e24043f6884310ca03241ea83ad1e3a0b7c16d803305c212341988f251e3e12fc23b42a38e461c5c15192dd1a5a0f2c1be838d057e33d494392e901c2209c1be832903fe018c1ec8fa91dea05ec17d93cb25be3e621ecc11106fa0ca406d80d300c633c41d683d9054a0a7c332824d0db20b7c7cd43d983fe20a441288bd12022004432816907b217d49e252e986fa0afc19481ff02f631ca943c2a325ba34b41be87230e2e0f2c1c682bf0652018c075928725d23f7c413c37d057e33d49e288271a094ba6031832906fa0afc075928719ea022414a81ff01a64c7467892d927c60b8416d528781b61b6436a86650db64a1c1524cf586520a5406d80d319ea4ea44148823117a243c3f687d510863d2436a86db25d2502c79b52e981b61b5414a81ff00c61bac7a080ed09860324000807899e333c46774d2da5ba0afc14a92e91e720a8c7a992dd0e461c5c1c693f91a5a4fca943d287066d4ba615193f927e64b7414a93071e5e0afc97453f98432087c7a94d2d86f634b247cc91711f21c2a696d3ad022202240ff806327f20a7c41488bd0fda20049e5816902fa155c7dc8fb125123ecc26385b7019234b407685f11f6a18b469453f981b6034c3c2878306420c947ce8f8d1f7a0b7c17d86d500663bac375848d1f6a12dc7d98495175d4ba608892dd0546036c03187850f064c1c1ef837525d23d5c2db931d06420c947a88f4f1ebe0bec36a8edd0dd63d6425b849517c14c76031811125d23d5c263808903fe01c498e8829117a1fb440080c9279605a40768e7f0aae3d6422a8f54a5d307fc06d80d3251212347aa80330aae0b7c0b48f4f0ffe0c9497492d2a7e73eec9838f5c904f02241be832903fe033c031807104324fcc73f93cb0ffe23ac4138831263a0af415c8f5127f20ceca03c253075a4ff617082d2a7e70864088808903fe033c03193f31eaa4ff47ac86270c0615140b487ff11d6209c98e82bd1ea24ffe3798340a7fb08640ff80cf00c603b426080c926c21f943f48545121e2404301888b104a183c98e84eb057a1b6c1a08f50a7e7086404481ff00c64a242ae8f570c0611ec23c860f0c4e3d64076925e99eb3d1c10c8f2e99e3179c38b872119ea17b42fa8cf119da164c2b352dd85463d3410c8f87260e3df43918717071a0a5479980db01a64b747bb82df006612347c093e98b6e4f1667e8db5079a34ea96ec2a31e9a08647c393071efa0a5479987170e420eb46a48d3b0b6e17d47c092dd1a710a8e95982a29d1b0b8496447df80c60ae401e807485471f7c74682a28fbf3a341118295044205d407481ff00c63ccc7be811127961f7c95887fd1dc207240e589011e02219496493c51eee0c9c9ecc3ad07a93a361bd8e8ca78b0b8403182fb05fe3dec7b08323058600f4198807526ce21123efc2951e6602240ba80e903fe034c03181cd045a4f0440e83ad11d63ddc3ef82db05c200e404e53c18222022440c81b4a75b034c1268253275920664048807120224443fe881902c608bc7b3c5450c1e180a746c3791ef90a8e14a81ff019e4d8c15193c51e6d0a8e0ff93631d1a05d4074806327961fe43ff890f11d61f3441382a31dd23d9c01c82b900e94d8e0ba80e9057a0c8463942a380c605d40ff93cb0ffe23ac41387f9121e1f3407480db26c64f0403a8005007a4dcc15193d78cca1b629e0c0cf05720d0437493739f364f947ba536380c605d40ff93cb0ffe23ac4188827011203a406d80cf04a60c94153866506761b6417082d327d20eb410f8fbc9d1b05d40ff80cf00c63a349e587f90ffe243c47587cd104e4d8c15e82b91ece0d049df93fe9ecf036c7b38253064a0a9c33286d91f594d8e0ba80e903fe036c0318c7300ea0c841928005007a3d9c15182fb0cca1b647cd4e8d82ea03a414a81ff1d1a31cc19083251e6e0bec79a4e8d852a0af415c93c11e6d39660318076852b07fc06d80d3043a085414a93f326c639647c38f4d282a3ddc9d182df05c200bc01981c5091a07247c0808d02ea504c9ec822d256220749eb88eb1e021f7c9ca809d1dc139669f98215043a036c06993d5283228cc72c84c70986132496386d90daa1a047e494071f8d28ce3c287170f021c840458087011a3d3c7718f9326ea4a243e185570ada18dc7ca861714653966a0c93d527e6085410e821b03fe018c7468f8d1e9e03a472c9373019139669ea8f4f01b61e1438b87810e420c8c7cd8f8b0db21b5437586810c6e3e542b68f910c2e155c72c83cf1aad4dce9f9821527aa3d3c074936326e53a369f9817b27fa4d8c9f9821b03fe018c7468003272e058419393169d1b4ff4a0c936327e6086c0ff80db01ae034c0318e8d038a00bc018810b091a05843ff88eb0fd621e40648327055a3ecc7de86650d0210f47d853fd842a) (ReplayFast.packedGroup 6 0x18c06487e50fce1fa448789111202205c41687fd1ebe06b40d781c917820a5415193d5260a07fc0e581cd27fa05d4a1e85450c06183c11953fd9df23b549a1943ea7e350149e553cd81b64f349638fcb282e4fc29e6c6d5281e1bac7e584c31f913c667d88fbb251216dc7d94f09a6ea16dc7cc4eeda60e0a5416582209d1b4c1c1658e8d260e3ef2746d419260e0a5415193d5260a07fc06b80630796506c06487e71222201c4168f091d1a4ff477693cd036a3e6c007810f02220b4c77c82e1276e4b5478c82eb1da94ff698293e3259306ec0888f2c9ddb072414a82a327aa4c14a0c81ff00c64c1ca0d80c91e1250b43f38911105a2f040d78f9b1dda4b249fe8ef728560b84a0f542b81b6033c06987850f0602bc05a801f00b2123425853fda6863bda964c1d11e253bb606b80cf03fe0a8c14a93d5260a2f04a0c93072836018c0648f091d1a08647cd9427285a1f9c488882d0796036c06987850f064edc9fe9435286e507c17092c91dda50cc25b541f852a0a8c9ea930505a609447ba53fd81ae0a8c5e083cb27aa4edc06787870f06025c9e7c31b06753c2698394209d1b0a5415193d5260a50640ff8063260e506c06487e5121e205c7468f091d1a0a5415193d5260a50640ff8063260e506c06487e7122220b440383ad279e06d2784d41f1e9d3bf624784889d1b0a5415193d5260a50640ff8063260e506c06487e7122220b44038bc1019e035c06981c91d1a3bf49bf93fd075a509c0dd800f021e0b4c78482e100b202ba9fecf4f03963c0a77ece8d052a0a8c9ea9305283207fc0319307283603243f38911105a201c77e83ad03764f3e007942a9dfb0724a16829505464f54982941903fe018c983941b01921f94487888b0f9a2f0406780d31f2a3d3c0e68ee3268601540588f63091e00f4272822900ed3a360e4829505464f54982941903fe018c983941b01921f9c488882d17820cac0d7943128763bf4002803d279e3d8c76f8e8d05a53bf614a82a327aa4c14a0c81ff00c64c1ca0d80c90fca243c3e693fd28723c5c77e944182de01daa1cc1cb28723be29fed42d27fa183c15193d5052a4c14983941b283207fc03180c90fce244441681af178250c4a1d81c90fca243c44580cf01a650d4a1f94391eb23b74058848f09c950e614a82a327aa4c14a0c81ff00c64c1ca0d80c90fca243c3e6817500ed4ff615193d5052a4c14983941b283207fc03180c90fce244441681af17821fa44809431287606b40e487fd2872180c2a293fd28823c5c77e944382de058aa20c1cb287a3be29fec29505464f5498281ff287e50f476e8f4f27fa3d2aa1fcf1d1daa3c649fed2c904a24ff2a1ec06302ea058aa1dc1cd1e9e3d2c12882eb05a550e614a83cb044150de06d80cf01a612240588ef10b6e3bd2a1ac2a327aa4c1ca0d941917820a5498281ff019e035c02e80551dc6509c776543387e61232a18c2a3019e035c12b82ad285f1a341a0542b85a60b84a15542d9782033c9ff542b978250a6067833aa84f018c06487e9120221dc3f38911105a0f9c21b8665055a09349fad3f505a5509600e82aca8471c842f38717086615b46b38d590b6e155c7925421852a3d22a0fc2a327aa07fc9b28f1ca8370c9c7cd5419a60e10cc15193d5052a07fc03184c909824a4c7a48f9b05963f7c7ec87c31f7a086477b83ad1ebe3cb40e693c182ea4f02a0ac88f1126240443588770fde10dc06483e507da0c9ca06c48d1f25502e9b3888ea7f30f0c9274cc9864e0eb40088013037611f416c4bc197820a8c6648faca7e704441bc816097830a8c66482cb1f7a0a8c9ea82cb25d22f0414a82a327aa4c140ff80631ebe4f8c10c8f2d1fbe4b1c06487eb11d6219ca0183d4a7e34a247e9531d8aae4d825e0cbc10546036c36a82cb0f0e4c749f893d525d20a5498281ff00c61e0c7de8f491f364f8c98f8d3b1a860c6416392d1160a11ec7ec87c31fa94fc606d86d51f7a0cbc5de80db0daa4f3614a82a327aa4f8a958c17525614c7615193d501b62f0436a82cb052a35149f18fbc97830a5415193d5260a07fc06b80630f0e1e043c186db263a4c1c16586f525d22f0417083150632095c3e182ad0cf24a4c19a53b982ea4f2a949cfcd098a3f525e0c18d0db60a5415193d5260a1f449498bc100724ee417393f11e7207349e653f1a63e3d229dcc7870f0a088c14a809703f20a8c9ea81ff00c63cd47c68f1d039a04449e092b1079a2d1a3e8c063007a0b0c3e8807497830a8c9ea829503fe033c031929327723c647b48f311dbe2f047b183ad27814ee615180d7276f1c8c38b8257265f0e1c155529381ae4a4c7b953218fca03223e8c7d11202211419b407d80c601f298fc3ad18754c76151931d19924b1a98ec6db052a0a8c9ea930503fe018c98382cb25d20b1c96652938f0e1c3c3918257055a1a149498288a60f332415152e9a83a0c8c7c652df898e132498f52dd81d603b47a886eb1eb14b3606492cd066d4b6e3398f9ea50f33c479b4d2d875a356a67acf8906523ef2413d3211fa511de06483d98fca243c3e6807885470a8c79682a3052a3c541ec8f2b01a6036c23b8f1d05be00cc2468f250b6e3c6c12c8f1905724fc4413808903fe018c3c287810db21b543328cf50fda0ca41908f211e3e4c1c3758f171e4e18dc30b8c068fdb)))) (q (q (ReplayFast.packedGroup 6 0x49840d540218c5a029c7e98fd7097e06b46a880211f320f8c10593cc87c71b6433280a71fa606b47e18fbb07c63db457692cb897e018c9954fc38db2199425f80ed0112018c19380c90fce1fa44888901100e20b443b8cc903562bb63398fca8357018c21b40218daa1b6c0538fd701da008404481ad00c61e1c3c180930f6a0b6c16f8f8705c2009412c80dd1ee60ce415c8fa9063a0c8496780a503562bb26a8c0a71fa63f5c0d68d5127993db61ba806310f223ac3ff82cd1eba4ee47764d51814e136c7e583ed01a2035425f80ed00420224031820b052a3e6419380c90fca1f9c3f4890f12222404445882d10ee10dc33286d10db6139c24784790922125416b8fc31dea2066170933c852b018c3da82df1f0e096419482951ee51b9e37386ce8fa303ac0708ee887b30b9492741b39116139a053c5b7035a029c1ec84d10daa06cc98343d9a6f6008405385b70f0a1c5c3c0872109b6135c7e38fb30ada3bb4a1185570bda355c1668636814f18b405341b3812a123401384fc8363024c16f80252595029e0d687850f0606c419381b3012a4a2426b8489091a1b5436c848f0066009c00f83e507e61b6c06e84bb01be03dc05380f90cea1a1414588191eda3c8c7aa8f9f02ea1f420d9c1b1064e16dc10680210112018c7768fcf022203b426180c90fca1f9c3f4890f122224044458807105a21dc41281b503661b5436c86db0cca3c247e3940f1f020df412982a683673f3c26180ed01aa036406884db1f8e35441ec82d2836316dc1068089036206cc04a84d7004e1232966c2e7263d13f604a84fd09114b2e3c3878301260b6c16f80dd04b250aa40cc20d0112018c26488191ee23e0c7d282b925993c2626180ed00c613ac2f4843a9aa3018c126801304a610dc9fb8f8087b307243c2878305c20f6405780b500b212c21eccfcf09861e143c184b71de2026c6a885ed09c906ce2db820d011206c4a10937525960f620d8cfcf09860a8a010c1b103663c240d68021279b0f847dd46eb8db60cda010c3ad0dd63e64012802105bd4e1e01380dc9e133c2426b937a9e133c242db81ad260f0f847d94f098b6e0eb478480250042009c06c82df28191bae04481ad0f0e1e0c1d68f9901261ed416d942105be3e1c7e9824d04b20ca47b982b9007a4c1c7eb84d10dd54c1e03180ed097e1fb406486650fce1b6448884db0f664e1c7e544fd89fa0372784c5b7036202240d687870f060eb49838f0901261ed416d82df049a0964a108fc7279a1334375c6d501ba1baca15c0fb0639508604982df0066135c24653cd80c63f1c7e78f811ede136c07684c306520ae436c86650fd94c1e1d681b107b218b4965c4c90b6e02240d687850f060a8c04a84d7091212341f984bb110703dc06e42a380c63e4c7e780930f6a03b415143d987b218b626886e70da90f6626485b7011206b43c2878307b2025426b8489091a123c01983e507e612ec04b862d10320b7c7464819811203b4441462d8646037416f80f91f150f660318f571f2603a404987b505470b7c7c0825906523dbc14ac0c9057200f41ec41ad81b60a540d680eb01da0a8c79b8f4119a25082151c1ad01da03ac15180db10320864983941f1fbe4f349658d6701b60a8c0d680eb01da4c1ca0f88191e5a3f64a158d550a9a17c47ee862d1ab550ae151881901b606b407580ed260e507c7ec8fcd043250aa965d42d01b60a8c0d680eb01da4c1ca0f8819042e4b2aa16c0db054606b407580ed260e507c9e8542b8e2e1c8422a8566a83f1b54a078f9f0dd63f22983c8190432085c15193d50e2e1c84219856d260e4f347cd8fbd075a3554a01cfdf0aae3cb29e6d307035a03b407093fd279a3f529fecef70f863f629e6c81904324c1c96ec5b71fbd3a367cc8ee31f2a16dc3e18f9297833e2c3758f94903306b40748f5f035a03a406d92dd0da906b6151829501b63a340d68f3d281e50820d6ce8d17820a5415193d5260a07fc06d8063035a206410b82191a9a4f3406487e71222201ca01940f1f363cb49fe8fbca8073c8c7c88fb127fb04441d681ba90334c1c40c821f035a0a5415193d5260a07fc03193fd1e5a3ef408883ad037620247af890102ea1ff4a0193caa7fb4c1c15193d1a7aa3e6a40cce8d0546036c98388190596353240cd30705462f0474693cd035a0a549ea930503fe018c06482cb10314f06031800700ed20663f38911105a201c98281ff103206e47cd92cb875a3ef240cc1ff019e3e6c3f7cf5f1f7a4b2c1d682e10376003c16944758fde03220d6ce8d035a086423a88189ddb3cac2db8f2490333f7c2db92c488eb0a5415193d5260a036c74681ad042e35340ff8063178208649e680c90fca243c44580d30daa503c36d86eb1f963f242db84e71dfa3f1a0d6ce8d054607fc06d8eed043e06b49848475281e3ef41d68f2d1ebe018c9e04475843e3a3414a82a327aa4c140ff80631eaa3c8c23a811102ea2062984d3d51f22503c7cd4d4d9a9a0c9c7d8940f1f7935369ea8f8d1f22503ca0d44759e463e447d8811127a106b69fe93071ebe0a8c9ea8e8d1f362f0414a9305019e018c0e680c7035a06bc96292cb1dee12fc23d847505c20c1c7ec8d4d05ae3dd4984882f0f6f24043db53fd9dda087c15193d5260e4ff4a0cd41b1f794ff67769307052a0a8c9ea930503fe) (q (ReplayFast.packedGroup 6 0x1b3e26e9260881b00e41f68495013e1f743ed8901122221dc44693fc85b3008416c80e901da03ac367840d105521c603680dc90574f747ec92591ebd1b3e7a892591f4913f677982fb1f29103e7cd82fb1ded103616c80ed2862008216cc02109fa0c9c1d686cf08e613547e082d907d71f8496242d9812a008426a848d07e64a247df8ea907ca122424784730bce02243b48f7f1fa24f747cf82bd04a600fc03180790f9a1f3c4878911104620ac43882a105b20b4c206840f0c861ad417285c707d53f4623992c49f833f4401086cf09aa13f426092db0fc2025426a848d07e606b4304848927ba13cc19380631f063e947e082bd007e01e43e6890f104650e296dc095004213540d68609091213cc7ec4fd1804206b436784d50c12183c3068545012a12341f983e50912123c94484fd064e082c044806301921f943f4890f12021f64445887728563efc01f8f851f3e13949ac82e701413e1604a848d07e6009c2448783263e037407c92648d9f13f41058021035a1b3c25e860d1f0a4b6c7e3855d1e4a3f440be9387281e3f529c3cf25097a0c9c7c0837d18e60af47ea93dd1f414b6e27e86cf075a11ec6a14e7f8ff249644878f5f1cfe205c1194f8588661314260938725251b3ea1184fd064e0224105806301921fa448087fd004206b4a1f860d0a8a499c3f08f850d9e0f5c7925267835a50fc306854500c63f34796855d0222058c0be8fdc8d9f00840d6943f0c12183c306854509fa0c9c044820b00c603243f489010ffa1f9c488882d0fca243c44583ad1f0a094c16c847907ae3cb4a2292db0d9e1b6c93384ff1e4d4b6e03186650fda0af496d43d7841602241eb5445a87e0f2c0d687230e2e4f747e6806f281a0e34796837d137550fe26c84dd1f9950ce068833aa8470084a19942328773f54a1ac4dd0fc150cea1a84fd064e0224105806301921fa4480882528663e047d082bd28730ddc969543589fa0c9c044820b00c603243f2890f111600840d6943528463f5426e86d50c5a182436d8fcf286f183c275542380da13f419380890416018c06487e9120221dc3f38911105a201c3f2890f11160eb401081ad1992508c96593fd086a19942478479092a1514a1289df05ae183417080d109ba02cc77b5435804250cc1ed8fd4a86713f419380890416018c06487e9120221dc3f38911105a201c3f2890f11160eb40108cc9284606b403193fd086a11e42a282d90c1a094c26e8f88a84706b403194232863133c26e8fd8a7fb018c21a8f6709c913f6105802101124ff404a84d5091a00cc27e82df285b025426a81ad0c1212242399375098213cc7ca44fd89aa0254246803305be13f2a15c063086913f60d684d50c12183c04a848d07ca1224247847300c64dd4a15887310ee243c480888b0fd213940648f9509fa506aa15c1ad00c6508a7c2c1ad00c63dfc26c8f1b0c1a04442a2855d02c605f47c254238c1a151421a540d8f0a1e0426c860d0c1203742ae8107020618ea9fec02115da0f2c39187171f363f5404987b51f124ff425f847b1fb20e34796925902220df47af8cf3035e4ac29fecf9b01261ed47c483cb19ea082c044806301921f9448787cd24c63eb499ac2bd0126018c03c8039007a3bdc99a8f74a4c71fa448088251f36024c3da8f89079633d403193730572093c14f837d1e592bb61058089035a018c26e86090c1e498c9ea940f0daa3e449dc86db15da21cc43b890f1202222c3f484eb01920c8c5e0526389ba0f6c99e926327ef35449dc53cd86fa31ca9dcd39d1f8e12fc3168fc8a73b131426093878c5a3f3a99ec32306523dea931c3db09ba082c044806301921fa44808877104a2bb46b48f09a7ae338a6b4c4dd1aa319cc36c4ce380c63dfc7c88f9f01260b7c15e824d05412bb60d684dd0c1a15140318ce3094f18b415143db89ba4f721ebc11106fa4d82010c0211fbe35a40108aed094e49841068089075a354419383db07ad3bf627b80dc87af4b1c193806301921fac47588670fd2240443b87e5121e222c3ec92891f9a3eb477e926307ad3bf604a93fd1fb20b9c2658efd1ed90f6e0d6931f258e018c06487eb11d6219c3f4890110ee1f94487888b00da4a247e68fd924c60f6c1ba8f090cca0ac2784c06301921fa448088770fca243c445809503563c241f286db091a4cae0688340894f00842539260a63f025498f44a780422bb46b4820d01120eb42538d5181c203b49fe44a79f12094c1938095258e018c06487e50fce1fa43f5890f1222240447587cd111620b443b886705a635447d68fc305ce0fcc77b84a7091535469448fcd012a4b1c0d68d5124c63f6498fc4cb020e4c1e9c3848ca4c7018c04a85f50bda10d427283e5091e122a6b4c0211ad249861658fbc9f87018c7c48fad1f8a0af49ce4d6995da00847e193d11ad13f0e04a81ad01be03ac07080ed1d1a0b7c01280dd09963e9417d8ef29ad300841e58cf515da4b1c106808900c603243f2890f0fb235a27b6c039014135a604a8089035a3e6c16d82df05c200cc12c848b1eea123c931803d01423bda6a8c37707b52bb62db80211fa90f8e7e787850f0218dc7ab86171ad1029e1bb8f80804306b40538021012a4a2426b8489091a3f2c24783e507c63f5c27ec09509ae123401384fd0da90f8e26080ed0daa1b6436d866509ce) (ReplayFast.packedGroup 6 0x1314264888d263e3344949488d9fae3f3c7c2860890fb12f426084bf104e4b14304940f1f0a3f1a250c87d0942082c96d82cd111a4b4a250c4a110fa074c9ea806d065600840d68bc1283e49846a68f9a97833f0426884db1f91128616c887d03a64f5404484a117824984044806303a64f5443e84a117825064064806d004206b49318d4d875a277406e81071fb12f0619580630daa1b646688bc10cca3ed49ac832726711286250887d0fde50c47ef47ef89ba13447eb44a190fa074c9ea802100c63534a0c92610112018c06487e712222204416880701a221f40e9806d00421da493183ad1ac2359ca1381bb03721e7c7e28011001e045c08a8ead1fb212841698fd507861ad435087ef08fd3536044876909ae13447e78fb51d563e541f68327075a03246b08d670fce1a7c350879f1222201c416888103764bdc0dc487d90fa082c10492db059a3c82696c60d2846182243ec2d91dde074c044806310fa353406487e912021ff469687e124ce3f7a43eceef03a64f5404480631a5a4f74a0c80c924c21fa448088770fce24444038021011206b40318fdf0c1a151443e4d2d83a64f54044806327ea506406492611dde074c9ea806d004206a40d68d2d020603749f189dc9a5b179c69653f9892a28829fad3dd1ddf06b41f08eeea7cf3d0c11953879ace356c2f88d549ddf3bbc1488eef24c2074c9ea8eef2832022403180c90fce2444416880701a2008493183ad0376003c9fa52f788fe175c0078117022a4fe416952d3841608347dd4eef83a639fe33a92f685a313843c287810446185c31b82d09abf0084a2383ad0be2359a168cd5b1cea39bc16883cf1f19199e3f4890110ee1f9c4888807259606aca158fb283a706b41f081d2894f0c9496941d3894e074c7da866719a249823f7c5d7249d199e25381d31f6a134493041d3894e06b410581d3097a199c306860927ba183c3f786cf0aba01c47ec8e7f24cd1b3e25e81ad0c124a4c3678fc88fdf12f40d6860908664a4c7ec86cf812a4e1a333d3e7097a4f720e9c20b094e022403181d328624f7467a80c90fd2240443b87fd035a18342a2944483a71b3c9ee8f890416022403184a70d9e4f7467a80c903a610cc105808900c603243f38911110220b440380211fb2498c9628107075a094c664847f13ba06e4169848f0136072417080b51ded074e67a84a70e3e1c5c3418fcd0fce244441688070416008404487691fbe3ab47ec9263020e0eb41298d611ace06e40dd82d31abe1e7c3f7810f022e045417083c30d6a199c9278f1303a64b5477b46cf894e1b3c67a8eee9f833f342668fd89ddf3e24105808900c603243f38911110220b440380210ed23f7c7568fd924c6132c7ea83ad04a633246b08d67037206ec169847f0d3e1a843cf85d7022e04549fc46cf8416129c044806309ae134426d8fcf1f063f241f6832901921fa44808877287210da253ceef094e1b3c7e0544b90ea512648888809ddf3bbc25e84c1097e4f749624eef8416129c04481ad00c63bbc306854527ba33d406487e9120221dc3fe94459f7e499a964c09301b9122604a84889f7f018ca224eef894e137467a84dd0112082c03180c90fce244440380211dde0eb49644eef8112082c03192630191129e04484a71dde209c7df8fbb1efa3ec4106806f24c206b436a86d9260e19947c683250fd9209e26184bf104d3efe77793dd19ea3e24044820b00c63efc064540786ee0a9a7dfc7e71222201c3f2890f0f9a082c010808900c6498c1d681bb00063efa3f6c2bf00c603243f2890f0f9a01e400287eca60f024c16d833986720372777c4a71dde3ec426d92609ddf12f425380210112018c1058eef19ea03247c493070fce24444408807041612f406880d500420224962926308fe0eb42478491092a06e47e28ef70392016405853078fca243c3e68063000e3efe15f80789ddf082c25e80d50112135c26d8fc71efe0ca406487e50fce243c48887d9100e20b44408fbf08fe001c6648f9105f60b6c77782e101413efe19480d101aa02242478491092a3efc77782fb00b23e44a0380b2894f129c9ee9261094e4f7467a84c1011206b4031820b01921fa44808877288a5124081944b012a4c1aa25c4c10042512c3f38911110202247ef8fd50a9611fc7ee849108c63f12a25c3ed1fa951269ee8d2d89c21e043c2863700423f7c7af92630c2e34b2a22c43507ca0fb44158fd4894f129c7dd8f7d041a498426080210112018c26b8fb307da5114a1c92caa88b21d443b8911120222043f4847f019212541928ae79dd60bec7c644a789820224031820b094e33d406494030fd2240443b87e71222201c10584c100420224031887d886a00440dd83ad24c5129e10584c10112018c253944501920ca47c385571e35129e26b820b01aa13040448063288e03241938329094e3ddc1f682fb05b610d477082e110fa12545738f6ca88f018c3f387e9122224044038877285610d2a22c4d709821f9c3f489111202201c43b942b035650e633292f6a857082c010808900220fb40dd83ad094d508e2c98568a7fb0324989816285b306b41f0402185b20084930538789e612229acc3e507da20ac7e7402180424dea9aacfb524b23d4a96dc1a926a93f462c9863a9f834f74930488da4b20b347da482b812a1232010c2d90042))) (q (ReplayFast.packedGroup 6 0x3e42316c021035a3ccc0e98f7687b300840d68f3f1f26074e99481c6836700847298479022906c610782131e550456046806300e6032433287e50da2243c36d81b280e7018c04687c125950086010811501da038407480df035a0b347ac8edd011e4b0c06e84d105950086039926103620eb40d68021022a03b40398fd901be074c4ee8871099e3f7c26684cf00424ecc277938683a701cc36792608363045407581b100e63eb20d8c11501c201cc57393d10d9d01ce0d6807309a2334408a80ed01d606c47ce83ad0042037c3e8808f13b60372039c11501da038407580df004206b47d28fb51de613f41d6808f13b6037426e84db0fde2efc08a80210f0a1e040398a9b27664e1c2d58630822b0b6401083d907d63ef431683d903a612f408a80210e461c5c7da87e1075a3e0c793837d071a33ba367c02109031c8c38b848087b300841ec86678e461c5c9308f9b01261ed4240c38527890f660e982911f1a0f649ba8473098e2bb47cc43d989924e74a168f98852312f4a1093f683633e940d88f8a83a70b643679261104e1b3c08a84810112018c14881d307b24f5497480c90fce2444416880700420eb44ee81bb0372003c08781c905a60b8417382e31fb23c4c77b8f7500b6199a413c6cf27a20f62367c11509020224031829103a60f649ea92e901921f9c488882d100e209c44686cf1f69223608a802101120eb44ee81bb0372003c08781c905a60b8417382e30c5a3c3c7798f710fc2016c06880ae904f4f547ca86cf89a21f82333c0fb015d0f6608a83d9090233d40e981151fb2022403180c90fca243c3e6845f1f850f6608a83d90903082c100935525a50f661ec848103a6507414880210112018c06487e71222201c41686671efa0eb44ee81bb0372003c0e482d305c20b9c1718ee1268a3d82333c7e9120220943f2890f1086134403182bd2749120608a80211f6a0fae1d68d3a87b318b414881151f063e547da832901260b6c10582e107b10a460e98fad03a604543168fa4822b074c01087230e2e045425e84c1097e209c96283eb05b24c9424092891f663e041488aec8903130425f92c5104e00847bf8fb11f8e0af4a10848128590a461c68f25022f0eb41be8cee822b0454165811505224f54a0c808900c613840e987810f061bd408b9261041603243f38911105a201c3f2890f0f9a199a148c819022a0a44930429585c24e7a148c2950126045467a808900c603243f2890f0f9a0a4408b92c51f120af403c808900c603243f389111102201c0108037000e000c01c847f036e0f6477b848f03920b8405b4295822a33d414a811687b30224151c063057a4b4214ac08900c603243f38911105a201c3f2890f0f9a04540d48f9b27c60a8a08bc1d31f5a045616c829103a6008404480630ed20a5436793d50fc24ba426e84d709b64b4c7548fc71f963ec47c880c9075a1f9c6b08d6712221a7c350879f100e20b44408cc9037611fc0078117022a124c1ec82d28d9f1b3c40cc20b0dd7082479046cf85220a5436786eb1aa23ec2375c291052a0224031832301921f943f3890f12221f34403882d0dd60eb415146eb83a602240318291052a0c8c06487e9120220943678d511e111b3e0e9808900c6137426d92d31efe3ec419482bd01921f943f4890f1202210c41286cf0cca1bac36846cf9efe018c9968ce2852b074c7cf84db1aa10a4636782cb0d9e0a4436792610d9e0a549ea94190112018c06487e7122220b440387e5121e1f340e984e10f021e0c37a8fad0ccf3e6c1d68666852b1b3c14a808900c633d440c8291019120660d687e9120221dc7df85450c1a500a367c29526f50a8e010808900c606ec333800300f201dc34b83a11ac90a56151829103a60a549ea82a3059613843c087830dea3eb4a0c808900c603243f287e7121e24443e68807105a3e6c33383ad24c1199e010808900c606ec6b18003001e01e419782d28547137498681ad07c20a8a250cfa90aae3c7a151c4d709ba0a5406880d901aa074c010808900c60a8ca0e80c90fca1f9c333890f1222199444588070da2509436d84eb09ce123c2508fd31f7612541d68ef50372072405844a18c26357c7dc8fb30922118c7d742a389ae137414a93d503a6008404480631f1a3e647c58f9306460fb406487e7288e24442a588811f2e11fc24884631f1d0a5614a829103a60a5425082a305923eb47c4808900c603243f38911100e1f9448787cd004206a415e8079000649849f181ba89434acc67a42a383a60a547cd808900c603243f2890f0f9a3eb499a8f88852b06b426e829507c24b4a14ac1ad07c2137406a81d3004202241518f871f523eec15e82951f3212061d68bbe8547135c06a81d30112018c36784a105be09641518f7d1f3a3da419082bd007a11da151c4e103a6008404480630ed24cf415180c907da1f943f38667288e243c48886650aaa152c44588810da2120423f86db0c861acc27586a50be2237c491869712061d8474146cf89ae034406a81d30112018ca0e80c90fca199c487866511161b4436d84eb09ce357c2478f7d1f663e7424a8491057a4b3c77588191f5d128626b81d30112018c7c58f8d06460324a2385571e39074e0d6832b03a601b425084bd10fa2234984941f24c24b1c01081ad1fbe0eb436789dd2819223643e84bd0866) (q (ReplayFast.packedGroup 6 0x10361078f14822b01cc03b811527aa154427e8bc10aa202440d681c70232506c219929300c612842068d4d1f25103604881ad038e042ca0d843300c61c5c390808d1e5a03243f489010ffa103430686090a8a15a43148efb02c51036a0d8063011a03243f2890f102e3cb404881ad038e046497881c9286210349c8822d0aa912862a88091035a071c08c810b08664a4c03184a1011a03243f489010ffa3cb4a0194431e2512860318f931e4a3c347e9808b02de155c9fe4115886601cc2a8811503621f4454d9430822b01dc0398cf50aa202440d681c70232042c017871709fa10cc39089db1a5a01cc67a80770aa2024427e81ad038e00bc085811913b610cc94980631abe03243f489010ffa0454039807719ea15446af8091035a071c08584fd08664a4c6aa84a127460a8e17082a29abf02347ea44a19f424fac78f84a1011a4d826aacce30aa1276e16f89da9aa30df40b445b38b6a16cc9274aed9f023c9478682bd06fa05bc63947d1835a1c5c390820f040a06c478b860d0c121f06314856889fb06b407480eb264e1f4208acf1b1e024d7ca214073a6f601dc0d6806301aa036425e84d109ba136c27e81b100e6071c017810b02320b7c43881151f3e3f1c7918f0b011a05bc06487e50fd2243c48087cd0ffa4d4c0b087c11efd045603b80d5035a01cc0e3802f01b2045433a8bbe90e350749748f8a87b300eca20411581aa06b403b8073038e00bc16f8119021613740d884d109fa12f4031933d07b2022c06487e5121e1f3408a84fd1f063c9c7878fa502de4d4a08ac077267a13740d884d109fa03540d68073038e00bc16f810b02320f6404587230e2e0e3443893c480e7008426e81b109a213f426d84bd01a203540318f371e7e3d0479e8323011a0454039848f092212543328f3b1dae016405982e126f101de03b8aed24c11ece0d6860d1e5a3c4c7e6820f007605bc2ae87b31fba1fe448787f10262149c2288fc499c706c404881ad038e046408580631f363f7c3d9808b258e1ffc47587eb1aa20322576c07719c606b42a887870f0a2bb2671cce301b201dc2a880d5035a071c01787230e2e4cba671cce3286201dc67181ad1aaa4c7c7ec4d55836201dc67a80d5035a15440e3802f0216046416f89db1aa303a4070855493b712f403189db07b312f406a806300e20f647bb8f1d011a0df4064931326dd35367928f0d089b022c01d816f0899338e391871700ee154454d80d901aa06b4668c1c7005e4cba54dc0d5035a071c01782df0232042c54d8bc1841e3cb254dd41b01da12f40318f9b13b7022c06487e912021ff43d9cf8900c63cb478986cf86fa4db22aacf5f26023bda2a8c0211e9106ce2aa8551249d01de01081ad0f0e1e1441384fd03663ce404892f1038e008c08c87b300423c8479c8091035a071c08c8f0702de4e5c03184bd09ae137426d8fb31f763ec41f68076836706cc9ee462d8f0a1e0c048808f012a3b5c25b93f91e7d06ce0d9882709fa00840d687170e42035425e84d709ba136c0d886cf0c5a3d043f78fcf038e0234793856d0216155c7268d55079e276a367c02109ba06c426d84bd01b2035441384fd035a018c3678f3d01160c9c0e380c91e46042c08c87e91e1624040b787fd02c22a6c1be8f7e8c5b008426e81b109b6135c25e80d50366209c27e81ad0e2e1c8431683d91e7e3f4c0458327038e3c942b6810b0aae39346aa89db879a4d82316c62d27aa13740d884bd01b2035441384fd035a018c4ed81c7005e042c08c8bbf0cca4b2c0398879064e23ac7cc8f1d1e061ffc2ab9442977f1c8c38b83870565276e31693d5004213740d884bd104e13f479a832713b518b601084dd0362135c25e80d5104e13f40d68bbf1f020f6479f8fd30652022c3164bbf89ba06c425e80d5035a2efc0e3802f05be2f041938cc986523dda5e0c82709fa276a5dfc02109ba06c425e882709fa3ccc19489dba87201ca0d9c82709fa00840d687870f0a06cc79c809125e2071c01181190f6600847908f39012206b40e381191e0e05bc9cb8e5300c612f426b84dd09b63ecc7dd89db1f612bb604892f1038e008c08c87b395da03720d9c82709fa06cc9ee44fd804206b407480e101da3d6477993011e8106ce01084dd0362136c26b84bd01b2035427e83270116209c0d6806301921fa448087fd0f662a6c0d98f410fde071c793810b0232155ca218f0e953700840d680631e7a071c791802f02160464785816f10fb05843e0c375055506ce01081ad00c606cc79f8fd3038e3c9408581190aae510c78647b389fa022c19384dd036212f403180c90fce24443d984db09ae0354413887d10e21f047e7487d8116008472981ad00c63cf47bf8fc7038e094c23e810b0232005401d8f0a90e3008426e81b109ae12f406a81ad03663cfc7e98f810c5b071c792810b06fa4c7227ec827004206b43c3878509fa18b49ea8f951e6a21f404892f1038e046454d887115db03e408181fc9537008479a8f1d012206b40e381191e0605bc01d8e5300c6135c26e84db07b23e6436789db88fa01de2ab8077086a22366b787cc904f134466841d38122074a316d3dd09fa035426b84dd09b618b436783d903620ca43e044fd81c203b427e47c1811a12f403180c90fd2240443b81b30fde50e421e8f268d9f00840d68f3d03a6) (ReplayFast.packedGroup 6 0xcac94341178ffe0f6408b444d8b6e11323ffccf101311ede2d5863a881f1e1c3c28783096e07e43ff83ad081e20241be8f831e9a1edc77048099e2e3c9c3db8ed48fff3e547a78f771dc63c7424a81cd06fa2c723dbc1cd092a2ca23cfc7810f0a18dc010925b1d963b1c75b86171ab5103e6798cef08f233aa08bc09901b64f7493081170132036c9ee846d0c59045e04c80db27ba3f5404c80db27ba33d438b8723071a103c10c811705f600843c287831d9a3e2479693e306fa33cc3cf8cee822f4a4c99987850f0612dc7c48f2d1fb23bdc08b837d092a0eb4675440f8132036c9ee85b2822f02247ec840f26e63d7c24a80e700864d0204cc099022e3d2204cc11701320f6622e862c8133045c04c809305be00941ec87b31faa024c16d82e105be4ccc12682c901123cb47ec840f26e63f3408887b687b3026404982df004a045c31680ff07b203723d9c10707b7133c06e411781320bec3c287230e2e1e0c3908827096e0f6c26e84db022e3d1c79e8f391e7e3ccc7a08ed7092a0e3478a856d06fa155c687411781320f6c26d84dd0f061e1417d8827096e0b2438b8721022e3ecc7da8ae71f763ec424a85b71e4215b42ab8dee87b7024c16f8025260e1b5208bc089022e209c04c82fb07b64ee43d98f811e4a3f1c7e78ef11fa60ca41be81110fb3155c07393608f670f6c38b8723071a4ccc04482fb104e024c16f824d05b60b849f287b302224fa47eb8fcb1ee63bd43dbc3ed0086125407380a1002a1edc3ee47b38f061e1425b8eed1e4e3b5424a8d4b1bfa0f346884555a67e028204cc099022e20647a44117822e3ce41ed81b0822f0f6c9694099a60a045c7a485550f660264010845d1d8102667ea87230e2e0e3403984330c5a03fc04c87d186ee1f4223ec5b71dda0df47c34099875a26e44dd8cef19e611ec2db8f2d08fa04447c48fdf287e094c306854507ae05a43ff87fd11d624043dd88311012005416981b5006e026417081c9015e3bda3d9c11724c2045c7ea8555022e3d243918717071a16cc3ec84cf0f651f6638b87211a591ece1d6862d091a1ecc67747d186f23c6a3d9c7850f0633cc3cfc47919d61b3e23384b08c5b008476645b38e461c5c1c692dd278915567cd81178e461c5c1c680210f0a1e0c413811710fe3ce479f8eb51e663cd478a8f4100d603fc1be85b309b6037404785550c5916ce7998f1506fa21fc350869f1d4a1c5c3b4872107b63cf42b68f470aae349c6768d230aa31e7c1d383ab0b65045e2a886cf00de10cc26d86d9022e111c3064117904e1c8c38b838d0f0a1e0c08b80ff01ba023c25b87b31f663c647da93f91dd51ece1d689bb13ba277c4ec8eed08f20df47c046cf8e461c5c1c6872107b615b408b86cf1f663df47d88fbb1e42155c2db837b1a451b3e390871707b615b441383ad278a3bb43678f811f8e3f4c1be855719d91b3e39087170ada1e143c18eed0b6e3e1c7e5837d19e633b423c854f19d63f6c333c4650961045e3918717071a008475d8eb31d82496c08b4551904e1c8c38b838d00421e143c18ebd1f1a3e4c7bb8f1d00d603fc1be855109b6037404789cd1392155625b84791389154678e87170e420f6c7c8856d1f32155c2db8d2289fb3eec7a987850f0218dc7da86171cdd11367ef87850f021132250c4ff0c75113631b844d1fb112361bb8f88889b0eb46ad86171ebd0f6623684de85b33f3c0788f5685473ed40788f52835b008475b80f11d8d027e7cc80778b6e1202039c073064e0c947be407399923e32038c2d3001e094c0dd8f810b6e3e1a010c2d9004206b40388f390122071c01880731f66123426b926080e700840388f211e7202440d681c702323c1c0b7810b004600bc03b84fd011a01cc7be93d510e2498408a809f042250d47dd409f80c6027c0644115897a1314a078fb0813f018c3f489010ffa21f2039c08d004201c47908f39012206b40e381191e0e05bc97881c900ee13f49cb8f9d26a61f3c48887db00e608441018fbb1ea64d549808eeb092a027a039c07700e23e740108f211e7202440d681c702323c1c0b784fd26a61f3448787f90fca0c84046810b00c603240b184bd098e15143068fba80e301dc038928900e64f5443882a3022a02540d68551038e13f40188119091a12f40318f9b1e5a113478942a389ae1f82039c071251201cc08ac1b109aa1f42039c07700e24cf40398095035a04540e38031091a2a6c2658fd8822b4cf42a88073a51200840d6806309ae5084415803107e64adc79d8f371e7a3ccc9828f35007e03ac15e80790f9a243c3f2882301924cb426086650dce3d02038c073178201cc08a92c500e60a8c9ea8551012206b40e3811900ee13f40108e532836018c038808d1e5a0f6406484bd2526131c23d84bf1e263f7c7ec816f0c1a49642ae819f15450f6679687e5121e1f3403183d91e250a8e0398bc100ee01cc08a8cf50aa202440d681c7023213f41518aed26490a8e0398cf500ee04542a8809109fa06b40e3802f021604644ed80211ca6128416482a308f6199a151d3a305c2023404881ad038e046408592f1039213f403180c90fca1fa448789010fb21f343fe85550546504c78d8f01013a05bc770807505fe4e12151c08d054515560318f1f1e0a1b3c7bd44a1812206b40e3811902164bc40e487b319c5))))) (q (q (q (ReplayFast.packedGroup 6 0x11b47da42959f3a3d4c07788190fca243c4218077066d06e604484c70b6e4b444f98d3b1b5e0b8416782db1f19043e9858eea80ef137436d86d480e301c403b8fd4814f03f4a1b824880ef01c404c8077014e496499e820b01123eb47c48fd900ce12fc07980c90fce1fa44888901100e20b4412810f0126123415d92d9052a0a7a087c0211d9a03f410580891f364f8c12982d305c20b9c77b930b25aa07240878f12814f01c40dc8fd480ef01c47ea807701a6026403883d905b6029c17f8f5f05c21c8c38b838d278a4cf410580891f5a03bc9d5847b1f123dd403382b525a10f663918717071a4cf47d68f5f278a082c04480ef275611ec796806501921fac475886704163e247cd837d27b10a4696e8d3a80ef01c47ea809900e201dc7d681b9014e3d7c99e8f8900ce03bc049820b011200843c287811d9a0a44304860d0a8a164c31d83d9103624043fe8f2d022235421ecc60f01ea013411881c909e602c2148c067012650c416d82e105fe2c1415a8f74837301c42d940a781261e1c3c192f905b501de04c8071267a082c0448fad00ee18b403580a7011e03d406e84cf09b24ccc7cd83ad1fb22bb43f38911105a06e41298f88837303d4026808f0f0a1e0c16982e10d9d029e04c80710f0e3eb43c183191f3620cc03b8099267a0f6426786090c1e276203bc09900e2029c23e89b907d64cf40dc844d1f0d01c604c933d041602243c3878300e2024c16d82df05c2009412c831d00ee03dc431829101ba120426884db1f023e847b78fcf26660ad420744818f061e1c04c807101260b6c16f8259063a01dc07b802505c24cf410580890522037426e84db2666274424085b70fde4e34207c0f325a101de038809305be096416d82e101324cf4105808900ee3e047d08f6f1eae019c15a80ef05224b4203bc09900e2218c3c1878701260b6c16f8259063a093401282e1267a082c0448021052201dc26e80dd01ea262c75f40778f024cf410580890f0a103c4c580f501ba134426d8637266601dc7c18f4d0ffe3e1a03bc08904164cf441187e9120220943f2890f1086501c33286d10db601dc7ae8f7301de0ad419b498b80423aec9ab8eb900ce4b42207c0210f0a1e0475f8f511f5203d42db80dd09a218dc2078fa480e301c4431c0db26f520ce9668ee088fb26ec4e240a79eee26ec40440718e461c5c0388f93075a0e140538ce8822f03cc26180c8813f34ec6a487850f023f4c2fa85ed1a72335c69e40718132045c54d9259013e2b9c419898b09020eb40829259267a082c2db80711222218c92c820b08fa4f62038c089100e20b44e4807093174964010925b090120ce1d68099267a082c04487870f060c644e682e701ca30fc4c58c410b6e11ec7c380c904a620ca573d25913a1027e92c809e9537045c2688a9b1eee0eb46a18d3b08f216dc69a8f8709e6182254dc099022e019c4dd84d10c122a6c1d68ae7090130f618a80b295371344304860f267a3e2c7a780ef09022a6c573cd4308f213cc69a4a9b841602243918717035e08c440e88eb0fd6032423d838d2735276603387870f0a1e0c18c81f913b22a6c57383ad1a761e143c18d4308f234d45e0c46109712b9e01092cd1d5d2a6e1d68f511dd2073459349d9841602247c58ee31e9e0734072823116822ce440e847b263526ee0338099267a082c04489b913760eb44e884810b6e3d740778d4308f603243f588eb10ce2f024e8c0771f5126ee04b84e11d1a12024dcc7870f0a1e0c18c81f913720eb44dd8d3b0b6e4b3477a49bb9ea23ba47d481cd0b6e2cb24dccee31e9e3e640e685b716710fae0108ebd24b60faa08bc099267a082c044870f0e461c5c3c0811713763e0c7bb8f7b097e03cc1d689b9138a1374304862913b22b9c17083850ece27449688ce913b70e5c6a349d99ef63ddc7c187870f0a1e0c18c84b71dc212541738c3c938b01dc7c349b993763ddc1d687850f0234ec2db89b91f0d26ee04c811700ce26ec4e289db13b22a6c5734bc186ee4f62576c4bf26b92b9e026808f01fa1e143c186cf8d9e02ca54dc253075a4cf4105808905c20b4c416891106ee218c9ec49d989ba18342a2933d041602247c58f9501e627624edc4dd0c1a1514304860f00ce4cf43c387850f060c6425b89db075a2a6c7d28ef305ce310461f847918792a6e25f8a9b1dd203cc1eb8ed4953712fc033820b0112039c24a925e93b713743068545267a082c0448f8b1dc63e5407289d9897e03246b487e91f22240467249c580ce4cf410589c5013e0eb412980771fae12fc07e80891f5203cc06487e71222201c41682d313930b8498592d503923c44087c10f036927163c387850f060c6425b89c5075a27344e48fa51fae0b9c2db8c3e939b01dc77a49c9892a30f46a582e70b6e3ea24e2c7230e2e3b8c7cc8f950b6e12546a58dfd079a0e1468849bb8132045c99e87850f020f640dc89b989ba21f63048fd10c1906e607a80670416022440483ad04a6208c3f38911100e20b416982e1261607240dc81b502223bb2411c8191f4a3d647eb80ef27d9206625f80c901e603c47a848098f021e1431b8f4f1f323e543ffc5b7081f185c6d443d98e461c5c1c6840e822f4cf4105808900423aec7638ebd1d7e019c07984bf01921fac4758867041600849ec837d1d65026604c81171e92) (q (ReplayFast.packedGroup 6 0x4bc9e24071808e1c8c38b838d014e01c407f83410de60a42126c04f04990a4603881a914b61e143c18467096206b60d68fd4849b02443c38785276106b69e28f2d08f206b467b41b383fa4bc20d6c37d1f1104be23c812f06f233da0cdc47919ed029e02380a700e104be78d837719ed043e03280671e3501de033810b001e4adc15380db27ad01c604880211d763b1475b8eb3065208141be8ecd011a019c01088271d8e06b425f80c90fd224044129439054e093412982df1d79011e038804700ee3cdc79c806d0e461c5c78a838706f20aac5d6825705823cc203bc04700e239fc7a44047808e01c43918717070e49840368076813f0e1ca1782b0808f011c1d680710e461c5c1c3809f1e5a0de4674409f80da1c8c38b838700ef19d4158404780ee008403893d51d7a03f403687870e1e1c8c38b8781008e01340418f1d070e066c0ca94050ece0db46848bad073a322a023c07127aa011c7c58ee301ca3e6c023807100da4f5403b887104164c14391871701323e449dc806901921fa448087fd013e0074997409f80424f5475e80fd00da020c78e816b27e1011e105807700e24f54982806d0f0e1c8c38b87830206043ca0c80470c5a027c45082e106360134041816b070e0aac12693c7105e24043fe820b1e5a01949f9404780ee040c03893d500da00843c3870f0e461c5c75e809f1ec606cc02680831e3a05ac0ca8065022250149e5836b070e3c0c3fc804706c6243c6448c8d0fe206bc09741b380e201dc9ea809f02061e1c3c193ce821f39fc038409f80da4eda03bc09f1f6601c49ea930500ee49847ce8f5301de08049ea8871013204547d8806907da03243f4890110ee043c26894010db1043e08a8f5304023e7407793d510e202647d8806901921fac47588b90fce244444083ed1f1a3a9c3c087850ed23ed43f084dd0c6e3eec2db861709fa11fc6ad85fb0d3e1a8424983a9075e06ca04fc07127aa043c7c983ad2876027a087c071052211b4087422184ae0a2a087c0710f020a449ea82211f360eb416b810f00da1e14391871705a2020c14a93bb0c76180c223838705610b463c28781019e034443e4295a7aa1e04087806d0f0a1c5c3908083277618ec168410f821e2022110c07100ee0a4404c829509a21b54169822085af1e143c1804f009a4b84029937f09722cb4597847916510b4e38b872108d613fc168c5690c050886268810127aa01b44dc808f0442037214ac07100ee1e1c14893d500da1e143c187e101aa034426e89b9009a19d4156846704ae12c461e4291a7aa0faca1a862c80ef0a4403b9260852301dc3168291052a4b8c7af42958de606da148c07127aa4c1403b862d041650649e881b70522117494980c900d23f32148c0ff00da1f9c488882d06760b849e3824d0d1a0ab20dcc4470ad106de07f834080ef01dc0388021104e137404c86d50db21b6c33281b71d823ecc7a981151f6a0a8c7d8806907da10dc439890f111613ac273861f09223ee42328fae836f01c403b84dd0db2199436a86db0132209c9ea9305041606dc7c98fcf05b23f1c1938069098203243f287e9121e2404445887709d63d9c21d41b7841601c403b84dd0db2199436a86db0132209c9ea9305022e03fc0db833b05c206e4193829105a20a547ac8f5501ce0fb476e8437277e21d47a5891104a220b49e34295864e0b844138099036e1b64332832b01e2038ca0f829507da09449e3883527c210da168c3ad064e0b840db820b0db603243f287e7121e24444458807105a0b5c9e3800f000a09440dd84790aaa139c14acf71060e3bca148c09900ca01a479141b9836e4f547a78f951f2203c403483ed086e21cc487888b09d6139c30f84911f2e11947c741b7898a12fc7e4411780423af40d68ec71d860c9c25f806907da4ce203bc07127aa4c1496980771f663eec2db92611f76131c7a993d5104e02647da82a31f620b4430b806901921fac47588b90bf6155c790407780e24f5403b8f93075a3f547e98f570f0a1c5c3c08721104e026431b8fcf07c6185c6ad85f50ada355a03bc07127aa01dc7cd810f875a0a4203bc07127aa209c03b80a781fe4f7a04cc4db281d01de0108ebd075a1e7a038c09900e23cfc03b810f1e6e49647a08f3300ce023479c933d014e1034576410f80e23cfc046809900423ad42368f471e7206c47998067267a3cdc7a08117014f1fa448088251e663ce43918717021d01de0388f3f01323ce499e8f371e5e06dc7a48f391e6601dc25f80a680ef023403b81b8814f029c7a041b981de081403380c90fd623ac43387e5121e210c19b833505c206e49728f34837321fc16783d51a8a0a6c3468d40836f02640388f371e5e03bc79c82051e66019c79f808d267a1c8c38b8f4725be03243f48901104a043e1c2938f06ee270c9d440a7804211b475a4071813201c47d981b924c23df47ce832100ce02240db82bb0dd6137410c86090c1e088c9aa80f3097e008476080fd15da1f94487888b00ee029c96784e9047a0b8424a810e836f3e747be8fbb0b6e06dc010846d1d8106de15d8fbb25a6008476080fd0642019c0448fb5022e1f9c3f489111202201c3fe88251e4204441bd81b7053e05840e493ad02d6090a0dcc07101323ecc9308f9d1ea603bc1008f7d0642019c0108ec101120aec0dc8fbb052a) (ReplayFast.packedGroup 6 0x1cc429547a38ed61e8a3f3d23716851976397865c8cab1cbc32a46578e5e195a3f2c90911f51f8648488da8fb7242446844a7922e129a3ecc91710711f4648b880e8f7f240442b47bb920220823dac9010fe91ece48793208f4b21b4430479f90da214a3bfc86d10811da643688148ecf2324463470f919222c2385c8c911391bce46488888dd7232440946cf91ea2392350c8f511b9199e47a88868cc723d4469447b924611ea2d9c92311bd154649188d68a8721ac45f454190d6229a29fc86b112514f647588a48a7723ac40e44fd9222207a274c91f0efd139e48e877e894f24543bf448d92261dfa245c91b0efd121e48c877e890323fc385447d91fa1c2a23dc8f70e1500563dd801488d7019c253444d82220194981444b8bc24a62207c0f5009a2e22206c76f27850fae3b587a487c71d4c95640b7811e02da059c08f01650dbe39d836e86e31cec1b843d980da490a155c06d05550ebe04a848686e7025424542af80da0aba156c06d05590ac603682b085bb024c16e436d8e7214f2058c08f016102be04780ae816b023c05a436b8e6e198a19bc7390a850cd639c853e86631ce429d42fb8e72150216fc73b06d90b6e39d837285b31cec1b541c1812207020dfc091037d071604881c4810711cc04142d781260b7a169c06d24650b460108eca8567008476442a380423b1214ac0211d850a460108ebe849b008475e422d80423aea0fac0211d6d07ce0108eb2838f063c11741b391ea20f20d6c0f70485066e0fa879b03e505b619180ef066104be36684b0822b18a4122410f80de112a064c2190c19027e45e886881330dec6394083a5660102038c5f118d9011e028928a808300843c3870f0e461c5c3c18047035201c41c38a5b00823b14792940900d633a404193d51f260b3c6178319062a4e54026825706da4bf415740838e461c5c1c3807100823c947d080a71f01010602387230e2e0e1c038809100420234041821526024bc40e381c903ba00bc011809f1e423b047ce8eeb1e0e019407e80e5008203249ea8f8d05ce498404e8099022a1f7406e82b31f62240426e866510ee10f47dd40c9813e3df404f80711f3a0aec02381a91e420dec0108ec10106085498087230e2e0e1c52d8291176a11e45d7409f808e01c4041821526024bc40ee81a90e461c5c1c38a5b278a11ec23c809f27aa21c409780c905220de4087412f8f0e1e0c9ea8319011a3c7c77c8ed51e3a010407282e7035a316461d83d10aa9027e02381a90e461c5c1c38a5b00e2020c064821526021e143c187d1045a043a041c04700e2020c0b687230e2e0e1c0488f211ea63e74032820302ee029c7be93d5013e3e3495b81c5043a07240cd92f4814f0dec15d8bac8107011c038816d0366093403581a90e461c5c1c38a5b0f0e02443c28783014e043c9ea809f256e071406782ab0106095c0b58315016607f40cc8379025d027e08c809f038711bc0d041b3808e093403587850f06070c067808305224e540d942918f0a1e0c116cbc1096d070e02380910f0a1e0c0e38119013e06ce0d0846b0ccd05b63918717070e02440108ec11d7e3acc191837902da2eb43da82bb1d7506c600a87bf10510326046821525e207740e4930100423afc759936b1d5e3ac41918065041e01040d8809d0fb624443f38aed01923b1c26392591d9506c601082e105ce4e8c75e419b898e505a097c08d00e24f544388047035a04bc262819a835b01a40cdcf2301323cb20b6c08d00423afc9ab8eb31d6e0194107819b1d6204340b681ad043a3b2c26380c90fca1fa44878901102e1ff4119816102c60dd42f493c4835b00847598065011a4bc40e4822d1036207448088eb0ffa1fac0b180c90a8a12f4263860d1d95066e0108ebd1d7e3a8c3c387690f064e5408c8eaf06324adc1738c531896087462c8c3b0d3e1a842a88eca825f3c5c78f820501de03243f2890f102e08cc1168f290c2a07247958117843a4bc204fc24d00d61e1c3c2808326ee033c0d94073821a05b40b0407180e201b402380910e461c5c039821519a101ce038806d00421c8c38b80731d8203fc04f407380e24f54036804701221e1c39187170f060e1c0e192bd05560ac418d8073003a00bc332939501f24ddc95b81c503420d0406d81ff043a02b4235845b0b361b6c08b8f2528123f4c7e3855719f5045e0d48a5b278a023423d810f06f202447938f171e563c8c07893ef00d25052039c071008e008476280731d9901de048821d0f6501ce0108eb7040a02349ea806d0122026441381170cca1b645df80db005e071a038c047012201c410a81c7005e0b7c023807102061c8c38b838d00e601dc9ef926080ef085408193010352296c03b87d1025e11b43c28783096e06b2097c091038e042c01181a914b61e143c1882701ba12dc25e84dd09b606c40878f931e4a3f3c7788fd31f8e022c3ec410f83364f1203bd3c500421e143c18ebb1d8a3acc1be847919ee3b3441384b680e3011c0388fb300423b0412680ff00d63d4c7be8f210e461c5c1c680910f0e1e1438787810e42020c03b82fb05be00bc95b81c5043a07f47dd81991f721d9c31a856706f648bc30a8d3080ef0084760824d00d603fc041816b011a3d4c79082031efa043c0399261104e3ed415184bf01921fa448087fd104a0dec03b8160814f))) (q (ReplayFast.packedGroup 6 0x1c741db82df0eaa1d4c3a887770eea1cf438d8ca7193e2c2c6458ca30bba0f341a485ad0f5208f431a836d0bce32743f585071952249432188f88ec70edc3aa8c730e3a0b7c3b283bd07720eec65787530ef61cf43868717193e2c2c6458c250be20f341f589251256225c455876719121d8c3ce86c70d9a32ac6938c9a99131df42f085e3193a326c6918ca08ecb1c741db8c7305be352464887651a7a1ea46444765877e30ec1e08b270ea634e43bd83b70e7a1c3438b871b0be21e84492892b112e22ac3b38d4b1a9a1e743b2836d1a6e0d846984d4d8d8e1b346a28d271a69352e3be85e10bc634dc69a8d3b1a47141c2b8852b246212443104c898e3a0edc63982df19220efc61d83c1164e352438687170bba1e743638d450f523222639c7530e7a04946918d4918e60f045938d39028a34dc6988d3d0f52352a698c77d19e617c46984d4b9a4635246a58c731a8a32261e08b270ef61cf42d685dd047a322431d85e709c24a3a639cc731a4632426a5cc731a4632443d38d231a9204943a9877d076e1cf4386871707820efc5938c3b1a7205143638d370f3a177469d8d3d0bd233cc698c8951a5b48ec3d04d2398e6348a693c4e3251d348e1dd83b9077a04943aa87530efa1dec1db873d0e1a1c5c6128c8b161632bc64f83cd028a32746468ca30b5a1ea42ee823d0f3a18d431d86c70bce13849478caa98e731cc3aa8753076e1cf438e8c6d02960b641358d23077a0eec59a8b1b166e2bfc1a485070502339459e4d23964e09ac3bd83c319d230ec1408bbd1a7e0a6c31f8cef19e9343e1bc912299eb18fc32b4cf38a0e15c42964cef8cd633b62a888cc991b141c6464ceb924a18fc467865699cb1dec3bb8775199318fc9a34c738ea20edc38e8c73077a33246368b3e99c717c41f58cd78c4633463b3892a99930ee46534c8d8ae20fac2968899124d32262d685dd0c6931ce3a88d4098db050c16f4c418bb21e7261ec5d90661057608c81be82af057400d81569783107419b4bbf8e364a525dac655175f1f6c4714b2f8f4e1e72371c48b0f8e1b8a3ecc7d911dd2cb607d80b2960b1c9c1b54aed8e16139a573c75325292a6e333849e94b717b42e2862294671ac446949d9912e233c32a87050a5517062fa85c08d4f1abc35349d185020dc24e6c28105b5272635a848d0b661a9a4e2c75b0ad926ee1a589189373108c4ccc5110669262e211833689431eac25049238a220db248fc34b06dd24762cf8330923710a41b549198eb60e1a48bc6eb09cd24563ad859b0acd244e3ad85910acd24462f685bc921f2264296490989c61ae424e4901880a195247fc6490c8e00d247ec5b3091918962be852d0a56049420281fd0976088c270862491a3171c46848fb847e08dc06e48f7828a0db247ac12d03b123ae3bf82f491cb167c318480d90b2203246fd3b50ec123761a383b491af023404388d691a7023404588d291b7053c16d48d789c61272469c6410d51234628485be9107023c44148c98cd61a8423e48c780b202c245fc48910560fcc9324875a6a221d2446c437111a01e221ec0650aae10f4942816881cb0c8c9d7809f07a902860728497008a028245ec5dd03f922e64468e589163013405848a78d9a12e2452c37902c118e62d586338c721e34319489d823e06fa449c20f06fa0582445c289078e0a24145834d05bd19fe07380450936028233dc67b0cfe1caa444c64f0e55221e2f0879c87fb0ff41fd872a9103055443fc3c705b121f62ed84b090ef0afc235487382b217840fc48718fca22b42dc47df849e1f7c4cc829e90db0d2c16c486b820e4ffa434c4d9021d219e12e83648f77177c3ce41b5875a082c0da42d5843e49c213bc25105aa1eec13b48638b1a144495748618c3e139242bc3e70869214e26e86d69087502c272484186f61132378c5c70b711bb637886ed0f390c46188830f0f3920e63d984750f9a4f8441c483d84b60a2a41cc079000e10d241ac6150a9a08bc7a181629067155c0b448318a4e04c218bc3e7086d0c4e18b8799062520be02b80f7061e20b60f680ae905349e432d482781f612ac05943f787ee0fd4395482580ea2c0c22647bb8f7620ba411c0fd032a013c5c4482189ce1d9c310481f88de47921c5c175089906b60f581ac87070e0c38e838a903b20c49fd83d48aab021c2aa48198ed64d3a3d8c0690f6115ae0a3856a902b022c9e3481389864fba407c5e714650f5e19483d6887b131c21e48098ed64d32403c103068101ce10180728fff080ca1e47fd84064d8a0d5c4c103551fe60438f6c8feb1dc49c947f18042496a3f7c76b25751fae3b5929a80f3018c03c407580c601d203dc06300f51aae3b686aa8d4f1db435346a98eda1aa2352c76d0d491a8e3b686a28b831dbc2e045bd8ede16f22dcc76f0b71196639786588cb71cbc32d41b5811206d214fc067053d028604380a085ab022c16a41bb811206ea21cc069087110de0348436813b021c04e443580d210d221dc06908750a9e03382a68543019c15042a580ce0a920b4c06502d1058e032816282cb01940b2416780ca059a0b0c06502c111fe046847e8147021c05143658e660d92298c7310a6114be398852e8a5b1cc429647a18ed61e821d8c771076116fe3b785be8b771dbc2dd47e98ede49021dac77107690ece3b883b28a57) (q (ReplayFast.packedGroup 6 0x3adc8ab4fc792a6401c0b88ff89f8b17641b64fc38e9a1d0c3a48e9c9f83254c0bf8fbf83163fc27dec107020618ca708ce3d081238427ddc55f25693ee679986e09f6b093c194829e916303d44584fb385f2198412c828a9f63172c9534faf8e560fdc7d6c64d00693ea639f92b90f413e962e6857d1d753e8612f82dc9f3f048495b4f9d89aa18227b3c3c51ecd3da62ee83c90f563da2677c63f19de359a388c7190e221c7c3928f9ba5560ab27cbc059015d3e567fc817b21a53e462ba85790af638da7c7c6bd0ca91b7636e84a69f1b177c17d4f8b8b8e14242954f898c4e18127c3c20301de352a28dc51b0e553e160ea81cb21053e0e1088f818aae058a0f6c1ed0f393dfe185833a9efb1d6c1c64f7b8bc2248a7bbc72505f53dce1be87fc8f931f243b047df8e521c742b642b985721f7a757c75b1d5d3da6363879c8547010c2aa408381060a8a2acc5590cd13bbe2e38eee9ec321e499b9283267600240b14f5f8c821ac432b4f1f8e4a1c642b44a3b8c7e19524c3c3292799260639f87a092fb1b3405684ba92e30fb423f493b92763fd47f081cd1fe524ee49d8fe503a2402a49dc1d503963f8a2a9c5531276154c06b80cd0046005c0b5824912e225f451e85a302b125f64df839512cd25e644b88c3111b17343114013802600144464977844606724bac6bf1e3d25c60358f688aa7154c7b98d5a8aa73dcc2a9496d8a0e14aa2a9ca3b130e01bc036806b208a452c8e6921f057e1384037806b12ee25d42a984710d2e1a543478405130225e44be84e30d6e18fc4b68655083a23544b8870b0b9a14aa51dc98709c201bc0358a3b12ee3dcc2b289750ae225c42388697083a2604271896c947b1d547b04a3b819a01b40358f73147a40ac1638a3a947b033403582bf057640e434b834094771a5c1a091ba946f01bc4e3c5110ad1261e7af80d700de01b40358f730aca261c8229009205641041bd854f138e28d61f08382930f3d7c0378f730aca03644c392950f4e1a3c34a86d7146a01bc91692230a9e453a51aca37147a28ec51a8f758e8e3dd24c3cf730ea203640368697130e1b5c15f91ce930f1cf434b8695130e26044bc8f758d6e4a3a7b9c0d901ae18227b8c17f1ff93da64a98f6903063db60bb8ff09ed3254c0358d2d9ffa05c47fa4953831a061c0bd90cc82d30a9c9758168927716bc49d48c19a5a23023b2c3c90ec924be4a9892e9ebf16bc23480d7019a09247af893a9ecf1b2c1408b0505b13d86036834b07113d7e0358f5f200a05dc80a4f5f831a05ec8844f5d80da3d7416382c523313d76036806b20460b0480c47b18fa621e49e08434813305ec04c42a18f620a827acc5e10661009e00f8027005a00cc91a83349eaf0fcc1d74f55a5560aaa0ddc5b703753d4e104811102d11006200872a935b0c94153495d841e05a24a1c5930c62356c91f4933879207e445e8119256d24be4978943025a24ca4a9c9ad12a604ac4ae49ad8252049c4d64f5180da0ab401580dc9e9f241446786549e9b1d043b04f4b8a223d1e3ad872a9e87168c9574f418c82195279ec5dd0c6d3cee39f8760991b17346464f398f321e5c0fc81f700aa02ca5dac6b70c822ed43514f37869e04fc1b849cf8c861a8a4e1c3c90d9a02b418c49b7882a109c01a49859386273c4db89849e671f6c47849b7871e26da797c08f01261b2c140831a9e5b169c94a4f2b880a0cd2793c37923353c9689a837722493c8e2ea81291dd93c86279926c9e3f09bc32e4eeb8d663baa78dc5af25293c6678c9077092241c278cc495092e44ea6a8cd510c453c5e2cc8ae69e2b16a494a45958b2a2b9a789c4f30c753c4691d87a29e1f1c1416d81250a5d3c36385852a9e1711e49184f098bc612da783c12504460682782c5a506d9214633188509e071d5c0dc4f018bb2162c4914efba1ba07348264ef985d60b8c8564ef7a1220b9c8d249b5936a09b4139897a936b258c13789b49deb190432b4ef38afe3bbe284852c9ddb141c2ba852c9dd7190416784790d5121ce047802900320244439819a9dc3023c049809120f6456c173915c9dbb122c3e386de9daf16745734ed58916198c32a4ecd91fa1a92765d34b0f45099e3b883bb04cd3b2687681d121713b1e8b4918b039a42e2762c08f0122177411e81f89387270c1c989aa9d871f242964ec18fca249a75fc7c70915243e48784869d7b2bb42954ebb8e5a1d844828eb9919e129c38086569d6f07448464eb584be0ab2759cb0302c13ac602c80b28ab31bf438285589d5f14441988ead88a215a2133c6b5059e123442c83b084cb0994133872a9d5722ac46186229d532cb41e480b09d4f18a43054ea5828e0b6a2fec6130bf93a8e3a387a29d1b040c73fc21901b9394e0188d27246a05526f7c0fd1ad301445c44d678d6e33d2490c9211205196e320865a9acb125424890569ac71b846b0c7c7121522e645c84349abf417c0be90469ab701bc2b24d57820a03dc82e4d558a12494a6a8c76709cd20c602488308263149c0988e588fe70434088904882631fcc0984d4d823e4ada6a5c06527f934c602f80349a4f192c3ac872a9a47034436a4c8984064c5c0b34c7386960f1c16f47778e1e24ac45786cf0d461bf43d04775a47a213a3b2c5e3015a07f23b1c3b70e3a31cc16f8765077232bc3b183b9077a) (ReplayFast.packedGroup 6 0x14644e24eaf9d1617b473e4ea9872e2f52753c6b11b6d2cbe39a8b2e99e7007c1464ce18f5618da386c70d0f3923761dc88dc8d57190c355488d87d633444464cdb8ae614b4644c70b121a3cea636c4f3157b16a43184a5787262c6a526c42d14930a0c1b54a478e5a1cc46604a43842a090a520c41f06d528e60328c88945f1dac25389051e7528b635b84e893432ebc32b499f873a2bba4cecdd7073a2f524cdc9050ec1265e1148aa6932732444c1c3bd161525f62bb8abc92a30ee41e08b26926724cc66d86af19b924ce35b86b119c120d62ee8932840f081c41a494d8e8e19a23d8c0ed0f61026615f8098923b3be477b41c781d2071a2fec4c30bf924462c88eae887b084421e48fd8d6e3ff232dc6b10cb523ae1de8fb0841b171c77941bb841a06ea474c7391e951dde357877691c70864753433f820e0cfa452c20f1149170628685c091af17144884815864e2052409c0f11025234e2ec891c9097017c7d94845843a3e7241fc5e312f920ee35789ce906f0f1c636481f8b9a33ca3fcc0fb1d5101ce03280728f2303843fc4021804249da379c089011a3cfc0458f3528423d22361c1c500624bc406d882b043601022cac3b9200913ae10e8f9e866719c4388430d878a3cba17ac7a90b29070610e81c0851f12a4182894d2055060646b89a90e661ab4046808711d60bd43b68181051e430c1868791010e022c04690a310761ab405c8001018202fc17086cb06020bf452790932162234c138833311ce211442586f326ce14fc24e807909d63fb4309846f21810c360c0828f010e023436186c713520c341449092861b1b0c3638a56851f26a446b88eb05ea1db439986ad106e1e4436189a911ae23ac41b81811076123c3cb878b010e022c186883f051e132c40f808701164294044907d21520d8c82881dd211218dc30b899b04e6291a147c1810116021c4d4883b091e235c41b883f0d860ebc019801f051d20fe16e803306e50c364d488d7106e2544186428f851e295c847481f8512423a186c9a911ae23ac17a86ad0eda0234045868d14023fc432186a8830326a446b88eb05ea1db439986ad11fa0c340c0879193420efc8044181830203ec3cb878b01ee18dc17a830d0d5a0234043808b0d864b948f391e32302185c4cd88e3148d060617a830d1076123c3cb86ad0112023475880b300aa06044d083bf130622bc52185bf11a2141417d8a2e830320ec24780b300aa3ac43cb86ad011202343618181077e2674469899711ce1c3c2df88d10a0a0bec4c94181891e02cc02a8057009a02d40e4876d0e6602e400080bd01120234043808b2072479c8b191a12062439c0ef883f2302060403a87d30a7608bc30b88e8861b20ec3cb87910f161e0c35680b90002030405f808d010e022c17086cb0d8e0c441868305149e479c8d091d311a609c447383330de62114425849d26ce14fc03c84eb2062184c40f48fd9352235c41d848f11fa034424448fd9076123c41b8ff5016520fe138826d133920de3638a0a85eb20ec3cb86ad011a021c0458a53133e1b0c1df8a4d04e60bd441b883f11521bcc24f849d080a10242708a2d1482292447e83310a2228e2802c089011623727fac01f06e529063cb878b11c9253606882dd00660eba475c8d713521ab4044808d010e022c2f3900511d6294c4cf86c3149a09cc17a8837115216f452048fd8b4a168c4a648eb9352235c2f390050e661ab4043808b0eda405482088fd04d613a44758ff491fb022c04691a1010e428c399883b11fa123c83b80b700aa411283bc08d011602248b180872146078c822c36321cd41064d488d70e66179c80288fd25c9295e52b898ea073123c815c0b3003a0b7280ac9a91076123c805c4d5091140262458983810e022c0d982f504da260a47ec76d0d5a1b2c3638a4f11fa234a802c3bf133e3fd63568089011a3fd44d086c3133a234c473870f0b7a265a7fac6ad0112023436586c7149e234c473870f0b7a290a4cfca530d8e267a7f9c4e30c41235e4d488d71409295e13989fa9473023451c92311481272639987710772122a4a8c3c1077e25424a6ca57073e253246bc9c911ae1b2c4c748d790761ab4046808701163fcc35488e70de61c3c46b849f093a13847fa89fb13ee10243cb878b0c62167c4f44ff5811202342f385bd13e13fce32089fa9fe31ccc47e49c98eda1ccc046808b077e2722474c48b0cce127241dc83b0d92278a41dc83b13f5238e4698273077e23ac474483b9076238c36689e290771ccc3568087011609cc1df82f50efe3fcc356808b010e09cc1df82f51fe220ea471c7330d5a267c3b688d30c82238c36787db1fe93ff613886569feb122c1af86569fe71c042744ff18fb6195a7f2c58d06613f7e2cd85649fbb09bc35f8cf49eff03e47bf482d81ee20b27edc257055d0a9635b865480f70f9c01f82bf06f601ec3e68d6f25de10dc06382a49faf2c0c72c4fd58e520e227e9c0fb01693f46171816c8543135c369401380260a8203dc17b00f53f3e26e89ad843e1822129c25313593f361dc8a8e9f97016c0ad4fc99a6e0ef459a4f85877a2cda5a5c5c71695196e204865a9c7f38fc7c286b90d6e38227c2ce3f1d261af470a4e3f8d5e1acc3588e0a98cb319435d8e3e969717542e98b4a985b0f041e18c2c9d933b248b44eb79f0a)))) (q (q (ReplayFast.packedGroup 6 0x2e561388b9499af335c42753d18bc64f429eec6971b8d4f66092826b06e1268637f87e885db09ac16c42e58c821b8417282ed13424f3a63dcc7b0d5e1ad43588c7c918323043114e498bda17c472440718bda01c29ebc1450b4e0db2564c5ed0be22b229abc5ed26ad4f463628b2ea79f190435253cb877e313a93cc76d24f23d02715c5cd0b8a38aa714c5cd0b8a38a29e3c6430e9f1d3c14d866a9dfb10749b144ed89da3bf2956c52f20563d0294dd2ad090d382694d8e0887fb0ff408753c58e5e48c27c5c4091f1640ac32e53c38a0e36629e0c5670ad213643044a9b953622ba9dfc6c914814eee35786b518a94ee628b9256a76f0e8454e53b3872e2a529d8c32f17914ebe2c08aa4a75b23c437053ab865e2f329d4c32f0dc14e9628b872aa73f132c244539d88e61014258539b91da1b7a9cbc8a90b754e562f88f4a9bc7378c02c81faa7271674551539188f220ea9c7c66b0aa223b2701c5d31c054e3620f84b0a70f129c49287a09e9b13541d74d618dbe35847a64df592161a843354de19bea37829c2c5090fd1378e0fb81fb01ee02ca6f0cde30b9e17146f04de39bc617247134ebd8dfe3af29a2c41906d5319e9a28cac98cb319435786b518cd158e9448562a6ff17342e38e72a6f73f1c905cd09071e2f627e3c39d07262eb27e0cfc11f8d334e2e28e2c889717840a2844b1d6207ea665c6430d4933166628cd30bd2332a662c5f10bda3312439c0cb01a609244395189a312482c30f918ca31318543099188a6f3462c904861724194dde048808f03f50e469bb839107362eb29bbca95071e29aa9bacd071a0a20ec68153738e8a1d0c67d536f849207e273ec76f0eda39f29b6c76f0eda36ba9b5c5cf0b8a344299fd33f1a120e4455751cfa39e12e2954c5e125513f962888fe498bb317435986b50d5e317a70ace150d6a1abc6424c398d6a1abc61c53638bc205149afc5a5066d4d7639f928e98a7314c9acc6b30d6a3112629cc530d8235fa9abc5f11b314d56288858f06614d3e6df839319fd4c1669485c91a254aa62d3934e9d3f1dbc98249798ae225e270ace9f0d76320a640c5f12551317662e8e150d823202749c3f306e5317635c86bb18b931ee74986bb0d6e31ea749ce930d7e32029a9c055015d2dce2e885c516e54d3e0a28336a69b0efc6284e458bda39125cbc27304e22e5a9a5c3bf16114d1e1398c56a68b0efc62b53418eb219343954e758bea17b472b4b1196222c4c2e58ccc962317142e88b109bfb39d42e285cf1bf94cfe1c9839f152939d670385c91ce94cf61ce839f14d54ce699c8d790b9236a299cc5c50b9e35da99ad24d0ec12e561398b94a6672ce42e28b3a91bf1cb446f4e4f8bea393a997c5cb0ba236a2992d3251b7d384e39f87411c254cb61cf8aa6a6531d5c39552f98d624be2993c39919154c962e88b44a6434c845ab85cf17014c862eb85d11c094c7e98f8d790bae2cea98fc5cf0ba22cca68ccd190b8a346a946d28d1e754c761ce8bc89e1b3c3446a531b8a124c5e2838e4aa62709cc1388b8ea5734ae458552db87824b6a96cc5d525b14c361df827324f54c2e35f8c52a6131af42048ebca60f171c2e68da8a60b142475e5303881227626fac5c70ba617346fa5135995e44d46ef530181ee02ba97ec39d171d4be635a8c4ea5ef0e745e852cb8bb64b2a97ac4ff0c714bae24584870cc61ebc974c3650e0e195a92dd25b11a94b8e2f887a0a5bf0d143a7847aa5bb1d641c4488d8be2223275ec7311d794b6e1df8afea5b3173459d52d38f4e375a7facff506c94b3e3ad8566a59b0e6c53f52cb89f218c2963c6971b914b1602b80b688030ffc20052c389161b3c4e752bd8ae615f4727529b8d624a6a95dc4091f1d4ae61e18c24a56b121c3ed8f8ea5670efc62352ad8fb6196a953c79f06c9382670486bf0d7a3172704cc7b0d82382294dc6b50d66316a5adc76903b52d366c585d116692d265a6929b1692173c5ad529b8ba2175c6f14b4d8ba617342ea8b4ca533015c058528b96964a2a949cb650bae37aa945cd730bae2cd2892cd95224a3272943c27117b1295e52b8b0aa4ef1acc933c6b11af5498e1ce8bce933b267465452618d661ac4706525f81f602c25a7c6b30d622d3a92dc70b0a61490e1c98d0aa483322c1cb8b9ca47b0e745e3523789960eba4bcc5f112f2207a576caed0a6148ce48285730ec135462f88d50a4631db432086b1244749e432b45958b2a275290fc4690661479e234883ea3c71d242fa8818a3a7334431051cf9056132c25d4997932e2cf2462c623118a1d828e6c031105539162f88e4499bf1cb43978cdea37728441c989bea3370ee46a2515d805e0b5a80ac0db2029456e1dc8d46a29700c400f8158a2770e745e65135873a2f6a892c39319f143361c98cfca15b0e745fe50a5883e20fa848c7350f521e72844d0890c45423e28b8034a113088c0928764a0ef138441f46258bc6241448688970ece18924c9c9511325411615b866aa0834b9c32c50398a5e40ae38588d4a02b0b5c019882a9fe33fc465650098a3200d2802c5970ac53ff639287190ac53fd6384852c9fe30f045a24fb3922e076a7d8c8ef0dbd3d2e3a387a09e93359c37082b50cd53cfe1e08b429e6b0ca404c4e1d8bda17c470e4f2f8a321caa77bc4630c6139462fa8e509de7) (q (ReplayFast.packedGroup 6 0xeac12a881d903a4df26b1c6430e7e358c3b082bb1be94a4607984c325a13d2632086630d9e3d2432b4563a4ea158a940c05f214d470694885ba87d32f6c0f7ccaf071e342a0f6ce950d7a385a025c1ef03d900561f4804b002911de031847692c3024c047831312c121de1bd8876a377132442b49f58982153c42b43db820201ac10f83da93db13141f68434826300ec0984833842220ca4f3c0fb0996128c058801f075d1dd607580788ca71f4c72c45538ca609da06cc77513ea154c2bb857d134e27b44f3875b01b11dd63ba855393ea28442a9875323811dd64d3877513ea1d748dd91c193da17c450b51bb8eb646ea3bac06d134e0e4c4df83830eea285a47bc5e111ed3fce2e78ff2881b06bc2064f058bc23c12089c113021a14b26adc34707720eca49ac3792381036606c806b07260e7c49a8591034a4a046ad52b58c7e1af495a54898e4e1c641c4544f868611ea761cec30ec13d2695c826b05920c52493c63f0d6e24944938929119e1f843e38f48a7af3ddc1b553cf8d020ab2988c28d0516093e1e292a08363093c0d88fb498db176c6364cef8e8e33ba453c0ad114d4b6e1e3944e9e27176c78946a38d621a8a96cc5e127ad4ae635893ce969b4b645a64f61a5b64ae2526c6cd14993d063588f4092371b2448d4cdf8e66337a729c755282522e60198e528fff019498840e5840a039225ac0651ec112ce25a879709651ec60ba87b125061ffc008800311713ae63978eb8a90f172424354858e8615ec3b05483878a1e729c4c10527114fae48281af27d552062d08fc4a8ff13fc37a48118b961424094852d102223aa490c9211e7551f62f687ea9c7302440478e38a8c3023c04a84b8a7ef516ca3053278eb64c9a9a7d2cf0e522462091c71b0e3a048a07ac0f50165468e8d18d770ba63622510c5c70ba6288299fd34f19454c9e9fb933f264d3a7e2e38e9ea8ef1c9c38c8386a83f1cfca0f53a5859a0672439c5e126ee05144394e75842a4ada70ece751c3a39ca920c75b27493f0e7e19240a89b4cf4a2654638be22082a13c145047a168431a819b09d60db29d9c28528c50e669d98bad073229aa9d9c3a1276548f691e8c9a850f0a1c9b7c257246147561a58d26a3530b3c17851a38b8e17246b951a18836144c17d4f2f8eae3cba859d09323520b9c8d0509d923a474484e82ef233d38e606580d326dd381ea138e390ba6381a853c09528ed425684a91d521660bac8d65095a12a0b8c17790a6a12b425417391a2a8f7311c2e68c4ca8f34bec19d4f959f2a061c0b89006a8ef0fcc01a5475806600bc95b92ed01b620ac020547387fe0ebaa38c72905bd4ee639b8f470e6e51849dc5415819e5052523c733148d507e7e1941ea8c70f1ca315407855a48c299ed33d151e0e845ce41bd837a048a6b8cd71190d3d1e1a58f46a62f501c98b8e2ca8c7495ca2e9462a8df1d64a2d872aa8db1b0417b546b993e51a61ce8bcaa8cf4c7464e5465a3de46cc17191d89ae33a841678d70a8c704ec16f54618eb63cbaa2fc13b006951761a6834f00691dd639f8f3b07961dd2a2dc35128b5035e03680d6904f0164413545b86a600d2a2cc3cd1779515e6a383cd1a1138762f88e4a9597387456554559e6e0dc41a68034a8a7498c65154278b9a173c6f652fda5fa509aa28c75b0a320d4c395413d8bc248d401a813d06d93c260568f08a89f050c16d4e278e520e1256ccab11bbe0e7c6574ad3847a18ca565ce1f0bea389a564cac915a617d45654ad195b217a4568544d995a2f641cd8aaea88f34245ec8395155d511669b83cd19f1510e6d985ed1b7d51061c88b9ca1231774848543f82360474395543d81a2036c124543b87362ac2453c5e3114d50e6124819aa86b0e5c4df5431873a2f5a931d2631b7d20d62e491e281af035c51a40a591f603740528834a85f18042b6542d8d72237a920c7411cc1482e7e3920b19593f1e7e39240a5fb50b42b9942d0b022a82936d2fd184922fe6c885731b41120e93688bf090649d2a16cd870af62a7aa15c5090b8e4e5aa13cd951b4a15d455754258bba107427992af066e144ca12878b097612c40f592750c6550962ee863b0c6207ac93a84b28d530b24354529d8f524a72a11c82308e1507e3a38e5e8d5311cc354541d847a18eaa0dc71d25291a8e32086a2a8332ac41d08bdaa78714249e14d639ac63ceaa0bc5ab09413ec64678fb0a72f4e5c2464f138f5216a4789541581a21832a09c7a90b5a4a52a07c7551e2b1ea478a540d924a1e8aa05d40b0b8e17246f5540b9c5a174c6fd540989e61edaa03c5090a1a3892a02c5e106d9500e2e28daa9c4315dc71054018b8e34a2782c1451e094ffe2e28db29f5b1d5c395864b8c963eb29a0d34100694ff61d08aa49147105c17d455b9146156a9fdc7090b754fce09293f2a64f4c9c54753f9a27632829fbd33f19594fd62b793f3880a0cda9f8c6b124994fbe2c68922a7db10149b15243a48632ba918c75b0711196e204925b0cb5433628b8d269deb1afc3588c8285d3433465042e58d7e1cbc17284a7091a48c447785b30dc20b8c9e742e585ca23bc46788e11dea0ba49e7529b8e5e1db494d524d8ec2493477a53d98b0215cc565502b919e225c77a93d90a593c46815865a91db3c4447653eb915616ea9f4cbe30b92301a9f1c7db1acd) (ReplayFast.packedGroup 6 0x543604583272675542e22b905c9f13115c82c4d6589a23e22698c3f71a6100de0368ed31d9e524403a904d006e095c01f803507ee415a430c4671aca415c07884bf08de417c430888f266e27d48234b93863e0c84828904f20c6097ca4943db89920f6c83042e385c6413c237846720be415c190817f05760dec236905d13ea21e443d928318de0594007829e85c70cac83180fd00d610cc33a8eb5055a0ac4479846f20a200ac1a8904d0626417c17190470582153c5c9856505aa2462a84d0470a9e541e237905ea98703b403c53cd89ae122296bc4d529850f6e26284c120b6417404a83da8463411c6af93cc840b4b5c82a820f208d05b60b6820504611f063e0856caa0b0b64950950380b60552a80ca9d19360e7c6c154fd9b2e35246da8811168d4aaea7e92ab184953fe6e493659b6e15f46c652aba9fa0eec648510d9a020f3469f45618abe15849555109a212184c8864f719ee2405c0bd910a9ee3064c7b85115a8ae377a836ccff079a34f2336c63f0cd941a66cb8dc10afa377a613c0e926c90b9e17382eb05c641b2173d06905ce445257ecd95168a04b46564a7d988e31342be8c5694bf297c53e8b0102562bf253ec1270252309a52fca8114be04b453e54fd877e0ee461d54fb8bc612c27e6cfcd152d43cea7d90f3092e4172a7dc49b0922416aa7cc17502cd53d626d94f4a9ef1cdc39d8257051953d69e786810066043aa79c5711b2953c6101854f02cd53be02a815aa9db01740ad54eb811e28ac18d54e99d6a23cc18d54e79a9612d40088434a9cb08e431954e39eda29aaa70c5cd0ba22bca7b6cbcf04522bba696cb9d26262f424a9c9531eda34b2a6fc5d50bae3792994c511265153762ee823d282d26360a794dc931326344d283bb131153761e385e126ed536e0a19376a9b3034c0658246a933141c2b9852ca4ab1b2492a49918a1204a4296495b93e6256c4c8949913ae0b3c503549993ca277e04a808f0126024404d90a320fa11e40d789de9d6f3adca4c54d78b3e128292ac5df085251828a8c4231fc943762ec859f131527763b7877113b9435620e9460931b0ee41df898c94570064015828c944324fc1cf89aa943f288451585c9143d421e04780930f161e3c18d4feb8d9a495277dcefb21a93fa6843915103a243727f3cfe929ae3f9c1718feaa9af0b9c175901ca9ab14442c58568a05f0734117501b90b2356a7f4cfe920360bbc8174bc18b462f02597c6c7165d3dde2ef84291eee246a99ac76d0d66175c2535333a66a3d025c0cb650b9a2e025aec5d10b9a2d72997d32f26652926365842f149139be18d80f901612df6324827b12352dce5b98b7d0b9639baa34c3c30ba2129a973c4091e8133562cd81a098f351a46d24c2b888615a2605c10d02c92e8e5d18cd504de30aa5cbcb9718f209b46054793a5ce19523c4c7930f12250c06e54d38956231aa68c63f1da9533e11c86010c6949e63589278928717fc4a154cd96ca04ac58c54cb8a02090431d4ad195922b4456e54c98e961dac1e683bd1d95531e3d193491ebd3d261958f48910f1ce41e488868d071a0c7aa837f0e5553161378f5ea9870ffc41554c1a87e00d28d4c3bb235127664ec899a816f015405b54bf869a0b62a5ec5df08520cc29fbd3f7006952ee26e8e8ca97331647518c50a96f1444a5ac75b0ad1156e283874907d617c42b8855aa967168419b54b18f2e1e6c18c43ef8bc20fba07ac04d01e952be02b8b2c9227144448954ad9e0217642c594ab80ba0cc21d8c3cd06920ec2a54c4dd0da91ba637482a0a94f178417d487d89f221f29c4c0932711529639d82df0f0e1caaa51ce5f15c215d471e4e278e36389aa50cdd31a820f3468140e181c201e2a4fc20501e211d24d0c5ed247622a44d087a0a93b177c19b41058c62041431a549b8e6217542535499a0be436c0e690e0a92300f4a484847807a3962118c2310a76211a803c177031a06448035497a92e063c0ba912aa92f40040bc9036a92b04440b154938cea0ab27fdcffb202205d487f5491858601d2a47c3ed098a10da7fdc18f02f23feaa46c59f1f89522e1a483b29edb060c11189531ed95126045808920f94df610193e702c144461bb9110926b0dec49a5379871e328a9b7c7a90c7546268c49378a5a3097c15551d589a60fe40874fb1954208a459b4ec19b822ac41148b4686670ccc479836a9d770fcc7a645538d3a154a6faccf70726326a6b3c757088e1a0a6b1c14b05b5336ea2e8035026e0b7a464c5d909fe1eac47248bb8a0e336a45bc34b116b4dbca0348658d6e20ee3978ebb0dfa1bec911481d8296169419a47c5829e31ca352cec1109d17ee394871d0acd16d639d91d48a8f3ec47af449399de0ddc196447f8bbe12ea1f7d23506610f563cd836c87570f2c1498384874f14642b4432d9d464d246b342978b562b4a12ac3bd094d027e321873f0eda1cb41cb87c51ac61e8c4c08213013e1b8447788f111c21f8441d86a50cd219ac193854b052e095416783d5065a219212ac3270426095447c85b50756129c1d3881c8757152c26386110bf622dc196d33713d9027e39f86430f8a1e8c4c082131ac60e5c3b6872d065e0cb415d866b11b21f8447088f110761a9436f84c70c260954464854707de16d42fd88b51176027ca2483d508fe0e9c24984a684ab))) (q (ReplayFast.packedGroup 6 0x7240728115209503a60749047023e04820b2c2bf209d04861bd904e81d3411c0e7810b01d212f426c84d3099a418482d905d0422023414e93610a9a116482f40e981d2413c08fc02f07ad03a622e8fe1023e4a0c3e9880118de073c00280e920a602ec23540e988b211446af8168800b0af40748005053d047e82384b50422080c104906120964124171811f02423f842a19047021615142ae8d5f02c9150e0188ed31d9e043c33d9062896b411c0858161096a3f8422c8d5e896b0b8c22d8805209511ae82381cf0216008c014800f01ba544406f81031fc2412c0ba820302c21ffc94180010ca50f5e9e7906285f31a04157810f06ea15147a942a788ba416210dc0230052003c06f829d01ba134482e4207805e0ab20e7c1cf20c507fe9ea9050839f073c0179492839f413c19490550357003c1f04007841e019414e8175000e03ac3e693671ade31d4a7c81610a8a004483194f520b213040d5950d0cca3ad482840eb853a3962003c20f000e000c01e8161209a200c47993e10cca06ac82c868120c503a615e8774817f03a40c78e58804b12d421a400f81d6417414e82f920b20094827800f0986418410f821d0432411c82a904920960df405f8fe102ea0e2c94187d308d505a6a089056817f0be482c8169004a413c075905d001e130c830821f20aa411c1be8219209608743f9829d0c3e05e49be400f81d6417414e81ff1da20f5c825800f20aa086c10f904720921fcc830861702ee02fc82f854d040e058c0e788030a7e15042a1881309ca161c2c285fd0d72526c14cc73f281902fe3748fe105f2211a007c0eb20ba0a7414c86e91fc20f5c8259047004a413c03380eb20ba0a7405f81ff06524cec9b882f920b20df4153800f08b61ffc402c17920bd02fe075905d053a0be482c8025209e022405f904904360874823905520c2002c2a681688dd30f5c82580eb20ba0a74012904f0dd2022400080092092086c823905502ea3f5c44947ed80fa1f3463a88408dd30f5c82580eb20ba0a7417c9059004a413c831867308a2415c3f6832906424154829821f2a5e1ba4830941121e6185c42147ed81d6417414e8299004a413c0ff87ec88d7504440243d781d6417414e8025209e07fc17182171fc2411c79a9054853b03b4078952885330be482c829908ba3f8214cc3d7004a413c194829d05324154a9789f525090f5e17c905907ae11ac402c45120ad11ae6af8025209e019c0ff803f282220143e6829b18ea1ecc0048161208d0f5e17c845920b10be682380eb20ba1304012904f03fe0be482f83d7209603c4235855720c2087c10e905520921fcc194837d01121ffc0ba951688d703ac82e83d72096130407887b11fc20be4a8343d781d641742608025209e0b8c10a8219042e3f84824906120aa03b42ab83d685f303ac82e84c1004a413c2a782f920960b8c10a82171fc2412482a80ed07ad0be6075905d03fe03c430f817927ce05e4012904f29e23e04a9640eb81d611b47f040eb81d6415410f90612a5e411c10d87f3042e412c074845f08ae415c82c803f1fae3e0a075d0472a420094827837d065207fc075951f209603a404c40eb804a413c4008c6f057e0094827837d03fe261c7da846b01d64134828905305f20cfaa97c2172a3b547482548059abe0094827806703fe20140449049043654ba132c26505ad54be1189054aa5b0df482a552b81de03aca94d04b05c63f827c0c1ff0436087c82387f31f024182a93c0eb2921547e10a9047089a4122942c2170436412ca8f9046804b00948314cf18cf20ab24fad2830fa601f2012c02529251f560bb904a804b411c067801d004a27d4a9340258faa009482347d58faa2126a4990628fab412c10b9055042a4124942825f20a20eb45de40259fc24a14074817520c6524c12b825f209a414401e80750f9a1f5463a8849004a33c482a402583fe086c01287f302c5549e06782ab003a2e2417181c2a50b411c94288608877200c9f0843aa50b548c942552582f2541a942c0cf055a0ac400e89f586ea2e240b582e3209611bc233845d08da417c82b905920ba53c494289f490c33f84a9188f310c1548e33a90629fa34a140b34cf19fa233c4829552182f6411aa8fc38b2091182e1119055033a0de454a40258cea097c8288257209a1514019802b004a542482c85570a9e418482f84dd05aa087c30588e31aca0422a84c4db021d50de831831f20a619d43054861858a4132429c86120b5211e22d905885c703f422e905920c60b8c9ef905285c75424171904688ab115482e416988b6417a005c20f00ca0df4005933b26c24dc400782a68017002400581688c1703fc7f081032096041c82e80df2a3e413c30595210559182e06f80ff1fc2040c825951f209e182c82c95230559182e081904b01fe3f840ba810720ba037c06880cf0f62155c423854520c21f5c29f906310a61b6ca1b860aaa47037c07f8fe10206412c01981750406018c068810f0a8a211c3e6936718ea54340b3905506ea4b02a90ced31d9e12fc26084c320b64164830856123a9547e1018325013154760ba9046aa37155c82355198422411aa8bc46f1fc10b4e6b78c7505a60dd4823817b02cd0b4e1ec82d320b2199421d55158132413aa89c09520b611b482e845d10c24162a88c06b01fe0372a87c1c9037d) (q (ReplayFast.packedGroup 6 0x18c00980df264601a60039055208e004c06681cf1fc201dc045808d00020024828905b00d2413412c928120ae01e403a87cd18ea05ec4524079839e3f8415e82ab209d01d600980df039e3f8407480751aae5472034d055039e3f84823817b039e3f840049047041e004c06f83790369001e8239055041e004c06f80cd039e3f8403b837500d2413c003808b011a0024828905b04be042c82b9281209a01e482e8d57020e412c8298175036901e603b808b20a2097c046905b00260334940904d001200041ba9047041e037c0e78fe109c204548298109036a357c03c87cd18ea25742a2844f20b220cc830862903fd01e60e78fe10586004c06f8078836b05845819490822b411c00981cf1fc2040c8258175033a0b14498410b800e00240008375208e083c00980df039e3f8408590530206412c0ba8eb31cb1042e0038089209200241ba9047041e004c0e78fe100ee003c0858d572096543c958410b86ea411c0e78fe1021631d40bd81608217073c7f087cd058e03a2003c375208e083c00980df039e3f8403187b32676205c98a8007208e083c00981cf1fc201dc0078d5720960e2c824950f184d001e823820f039e3f841ba80070f72414a072c2571a61001e00981cf1fc2411c1ba8103000e412a001c0e50f661ffc3e680031cb10396009904701be073c7f0808b001241440b0884b2506415c3e9941080d30a4c1c1403f8aee15f46c340138026416401f806909b254648304069807e073c7f0800f208e08441019061209604540099059039e3f840da904f208e003c03792c920a201a43e692ef10ed01a60e78fe1046206d482782bd2a5601f201fc069002641640378231036a413c19081cf1fc20af4a95800f01ca41440859057007e11dc046905b09a64b22085c01308a24162072c069046206d48278321039e3f84a95806301164cec0e78fe1046206d482782bd01ca41749b380e920ae004c82c844f021503a601f94c281cb004c7c4406980264164a8580e920c208c40da904f064254ac0e78fe1057a01a407290550026416403784bf20c6416c04a82d481d3004c82c806f001e130c263905d2632416a034c01320b201a483084c308a901a600990590aba11540099059097e416c07491d480270a740da904f039e3f8411882bd06421304a9580130cca418c21980690db106d60da829d80f641720dad523053a4164118800f055a06d47a8429da0c619e400784db1ea108c6118905280f701ec8314231a7be418a102c0531711073e153820520a62e4c823846d20ba0b8c825829d2a0e0036260820302f2153c0e7800d29cd073e0bc81ce840b0b8c825951320c611b482e82e32096003c22e820510a64162102c4d72a21073e101854f004905a6260831680d34164827832100d20a7425e906309ae137482d9061011a0fb40b441b5a0c6135c82d84dd20c20fb40468069053a12f412f9051063e05a6a8c933b266e546c21a412189b23b4c7678121021e1584156412180660ab208fc54f208d042e15e952b26ce357c03e40e98ce6418a072d047041e08c203dc0e50ce6416433a904f08da3f84332845f20ae01ec82340e589a21b9a05dd2b7209102667f080bb018a031c0728099012a416c2628f8881cb01b4a8a4099a0963f840ba80bb018a0264072837501d2183c313937d0466417c001881b26ce02fa074c4bd001e1822072cfe102ea182a04ccfcf001e48fa03bc03101d2416404c904900ee12f426484c50982418482d905d075e13cc42240778132412482381cf0216008c014800f0242418414f906301ca137406e811f20ba355c03b81012096414c7f081751f0d047e090906101ca06d414f9047039e042c08f904b040605a208fc0e920b20484830811f05c63f8482381cf00ca0a7c0da80e5040a20e208fd063023e413c0909061004600a41eb904b05c652ec7f082bd20a50f5e072812120c206d414f80e920b2411c0e7810b04061ec46a595251fc10a7e0909061036a03a482c90470a9e417c2a2812120c20a7c101904b040e418a14fd047023e413c1bd80e920b2411c2a7905f0a8a048483081cf0216418c07282070faa1ffa08ac16b022a357a10dc17b00f9081e26e88e283ff135493441b5804600a400780df053a0374267905c824300bc0da904f02420dd41554121836a413c823821101d241642ab81cf021604849b0808b03fd048601781210cca0ab20dad063208e084407490590aae073c085800f043603949b0837506fa0f7482a416982ee352a072c02f01160b5c828409981ca418c08f904f208e08240e78029001e086c0b4951101323f820b4d063208e082404480e920b201940e784bd09ae137423a905b20c24f841f6855708690396823811f209e0dec829811f209e03a482c9047004600a400780e520aa05a425e84c107b603746ab8fe10ffa412a0b4d05301ca4154a959063208e082404480e920b2073c08580230052003c9b085450aae153c830905f09ba0b546b288e308de0422072d52b023e413c0b480e522ba41420b4c0e920b2411c0118029001e12f426080dd20ba04046ab8fe11ee6412a090c0e920b2411c08580230052003c06f829d01ba417426784cb20c210f482d411faa46081a08ac629049103960749059208e0224104810b039e4d842a7905f0aae41843ff816b00ca4f6c97f81b5075a) (ReplayFast.packedGroup 6 0xe22172c76b05c93b4e35e929a945f1cb45174ed18bba509a767c6bd1f15196e2e9865a91eb0f0447a4eb38e763d1a510ca2114293aae39f8fc29d031d6ca174e7f8bb65022484c5cf121139c6144828d04b252c2463c0f7118d0ba61748db29ccf038c8174e5784125252723c5db0c761e2c2584e1f8e363f526b2c5db0d9213cc9c64d5f8f564b2a6abc46d08ce20fa6a5caab04522d024ecc5cf081215f44ec4cd382960422665c5cd1d7a113a620c5e1028a262e2d2898a984f138423994fa910f1b1c4434b93880a3e3a5c0c8df0ec21c047a74b05a93e4f840b44b038292109419a43ed8d720fb2134c2a904d12c064938f4a95db1cc44874ab5828a069a47bc5a111ed2ace2e581af272d29f62e99302854f1cc415349cd8b4227324fac751252927462708638939b14444258c3c930f165c2b243db8e720f6a4bec36902ad257646788970cae1de47764923825a17540eb49178c7611840cf48518cae214442448eda486377a460c7570ad1224e358930a911b336c0a392a090ef190c335486f967a1adc5a148678786026c2eb924b05ed0ff619783fc90c30f144e6485391da1b7a3dec5df0661194e04587bc85cf194c173906a82431724090484b8c0e18c2424c34707720d92423cf9b07112116a0d82d890870d2c9dc48418796179c9a748138ba22c023e5c60f188e204c53e42878f960b8ca2d82869073147c92748338ee20d2447c48318bce3d2a409c68f0ae231244098c50902f249440b482584d64b6a40bc6131e95204e2b78695189e2e3c35b863f18b21d1c49394b91e960f2c2f38613269e1b7c61788f10e9f1f843a74805a54221b40a38220900715c444647fd8d7e09cc467884d25d11fce39985cd0afe04ac3f987fc9003365476b8a9e8ffb1ccc2e6812b10cd1fce384890e8fdb15dc92647d58e863b0a3e9c5010c751ee60c288308a1f0a7c327850f003a054a240c63f0e9a12022acc74d10de15442ac47b1a54a249442d88ab27f60eca3d0caff07762c9a3bbc3c3077a310a3bac73115d91ba687690eb21a63fe48708f7321c91b9e78c91388cf70f1c8484653812e0b9c88982ef224d18a68d282c52069189e00e802f02a902d607b80b484ab1dc412a460b890a48dc23841338a4e04ca062c2cf018917f620492ac8b0b047484744cd8bfe18cc26685648abb0d2c2da93408a871e9c1f1453991fe0a0404c44d3877a245c47544cb80aa497a264c0f70163015405844b58502041e3cb879b020e2c141b841b98b3606e223bc5ed118111ae2e285ed1d5616ea22ace1d1d21113e2be88de887b00bc00d828a87fb1aec7dc8fdc87db138c36f43dd8d8a1eac92343db8f5631021ecc3c528ba0dc21ebc42b1f190e2e1a5814706dd0e0637f86fb0baa243a1bfc3c903ed0b562cb82c305520c8416a8517089215a2190c34b1232165c43683e1062f1e3c3cd94ce85ab0b54171c05b00a2068a16ac035026e4c42169c79910d90b0e1a5923085730f144e842a78baa04a4487429f8062007c0a9421b9f22086c2c085831c3d0a7604a84d51cfd086e7c8821b1cad08c6279926484373e442bf8e24842317a4733420f9c8e17c473642079ce2392474041cf839e2b6c5628571159d07fe10e92b6839f073c9ec8abe839f15f44be41b595662ad42be8ab883571c6c394838682cb3b6476d8fb2824311e43bb85bc823f1adc31f86df1e661952072c06d01c903863e680e0822b401c7b8410b880a4cca084c5911245041e20d842f0a725152075c3c5069e04ec4e840e98e76520a062c6af199502ee20e949c81331b2c1b5407b8ae601e628384090ba614aa03bc27f02a20dc203acb810baa174471b4069a6fe334c71b40638ede1cc4a1540378d9a3c22009ce1d0f41003e39387190709001e7ca817f03263efa002ca9515620f3454b4003800a0dd4031904f208e000c00992bf209a50dc9689050800b073c0038013000a01ec084400580c6413c00190470026003c82894370009003e031904f006e411c0e78fe1000e412c0ba801301be01dc007825f256e4124412803d1eb64132031c077001e02ec8238013006e073c7f08007209605d406f87ec806f073c7f08165039e2182003c0030026073c7f0810320a60c84827800705860016002904c800f000c009810320a60c7c82890630642413c06380c3208e073c7f0800720b200dc3e682d30a8a047c2ab905f040e418201bc013039e3f8482380df0435001e001832320aa0c7c82890630642413c06380c3208e004c06f80d10196073c7f080771da63b3c34083d906fe0e041fe817b0a8a00dc16987cc8007411c00980df039e3f8400180c5000e018c6ab40078006073c03480130212001c7c4406980060314823801301be073c7f0810720ba018ea8a800720b2130c83090630d020482003d0470026073c26084c920ba355c831809920c1001612b8848800706ac823801301be073c7f0806320aa083c00290530206412c0ba8007209e0df415c80032099001e0029053000e41540e78fe1257e413401e8013208e040c8258175020e417410780df00c64b44828950d26ce03aa002c007039e3f8400282c3057a01e48268257209d001600980df039e3f84031904720aa083c034933b26e21ecc3e68075209e0df40024075800e073c7f08075007a4afc8264075a08e415410781cf1fc2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x23aa07bcab10b020bd46ef406d8bce0f241db806d01ee2d1c6a48db51b2e06bc27984ff1b0a377435c806281ef1e3c76b806d09c2179c07b8db309e613fc6bb8db10d724d7207bc3c901ee172c2e38b3481ef082c1e2878f1dae291c9b685e707920edc07b87090a12365459a81af05f216f418184a7124a2602181c78f1dae365410585e7076e0c0c1da87a5125a2602181c69f1b210be63c78ed71b2a179c387892b130103de10583c50f1e3b5c523936d0bce0f241db80f71b2a327459a873f068e06bc55985bb115a22cc3f287a511ba1a746c840f784160f143c78ed7148e01b49b685e707920edc17080f709fe376c5a18cab035e2acc1a3812d0f6216ec27983cf115a22cc6c087af0ed21e9492986bd06ca23d446e8043073a09da07bd36d0bce13cc07b82e98d721abc6bf40f789e60f241db8ab301ed082e1e2878f1dae291c03685e7076e34ec69b850909e634d49298d42820b17540d7850905d101b600a856f078a1e3c036810515ce23b2082c78f00da00542b7879b0c76088c1e483c5020a0bd410542e9a382522a105c3b71a8e2d146568db31b2a34240d78923101a1fd2082c2230bce0f241e283b70eba0ba4892810314ae171c28481af0f6216ec1e688b319161da449140fb835e172c3d840f796722d046aa8b3280db0f143c78ed7148e00542b7860100da1e6c31d82410bfe179c3cc83b71106037414e84b713e627ac4f2850924a6281a037c48528e615a2036c75b00da01bc2b483e10e523df200ac01501fa1e3c3cd859701ee18c431d85ff048203ec0dd810503461d6c1f081ab08ba1f020ddc5971f8604362288f4e820b035c1f083c9078a1e543c394770706514479a815b29de3f2c00c8e8d0625040e6748a37192100e601c8b2681fb165c18b40f7802a165c07b8f8a81f700542cb878f15ce03ea01cc039168d03de31585ff0c0203dc00a859707920f140d081a500d6013c080815b0052037207dc3c5241503de00a85971f861e3c4e6862b08c2069201cc3cd1635005600a83c50b261e3c01c40e18a223dcc33788c080733f0c22883e3264e535200ac0150c020f841e480150c024bc42ff83c502ae16fc2c985450f361e3c17080fb0c76088c12180df01fa03dc0818ec9021a436c86990eb1ff2000c082803921ca0df415e8f5318ea0382086c10d0376049c59541bb99422a3c4088c9c821b181c5308a8c820b1e543c390db21a643ac87b8ff90006082c03283230072041487a810d0aaa1e4487d84c10fba43c498a856107f20be2086c48f09363d5c8774105892a264207dc3c925e20f140ab92591d6e023c18580fb01ba055c035806d125e1ba200ac3c50792055c24c85bf0b2615143cd878f05c2290c3188635020a036c10b85f91926022408691311d9201940888e5713ce0c0c1878eed2506481c8ec91b32402094400a410d8b261264521878f0f3618c41e48635020a036c10b82e1078a16fc2fc8c930bf615940ab800506ea1d6c1c68ac5245a15141e490fb229a07440868c0b21961fec4f3830325fe48a48f483ad0375324e2fd856522d200148bc875b071a2b1634084ff0dad17e60ab85f921fe05c486d45f98f361e3c2b2863102ae17e40d78ca115ce08922fcc6070bf234ea303c1270252324a2fcd0f90b6e43d427984848933164c1e4879b0f1e17e4318863504462ac424c94fc8bf317e42df859307920f143cd878f0c024bc4303863b1a922b146608ab09f87144461e4cc1824e36d40d790db02ae144461e84611ff52b166a485930c0e0f2430092f10b7e455c0d78db48c0f0f2430085bf0b26090c07e86071a91264625f85548c0f18049788db5156206bc808817b21fd17e61e28cae8b7f164c1e483c50f1e131a082c105048618d2263cae71f691266288860718790a8e44b8eee844f0f2c80d42259f6a1dac52383b70bf236cc6ca8a931a8e283c55785c7035e14244c88811121e225444f8225044e22a442c87690f3e16fc2dd8d5b11ea212426383cf09320a8a2fccfb50ed6291c1db873f073e2a8c49c8a9f152e171c0d78509025a14b44878895113e48ec45488590ed21e7c2df85bb0bee356c47588f5109217e41e784990086038c2aa4a4387921e6c3c78105148618d2549ca93299a04a40938cc095272b14532812d15253efe64887f519152c4e2e68b129f731e3c78b4cb58d6e32d25f2cbe50d6e2fa27dacb0b14c60e7c5a24fb39f2a1adc7c34f9597ae32ac1cd8aac9f2301440ce4ea78d5e3712595c12d153d2a667538dba94c32a64595812b14c12a660968127153128de1c98d468fd7179c3fa930f0fd5036606c8a369a97352c6dd4f8b88ae15927c4c39d17793e1e6528aa707362f427c1d10d1b951c5638e87150e461ca41324e839c3a3a0a0a4c139029200d2733c2011ccd27362ec89cc94fb1af453e49238782248a4c8c5c7132121de3a3887683731d5c0dc400d81e200327c0c74925c53dce39c93289ee31ad48d4466d8e8219b2439c98d10e53d6e2cf942491eb175447a4971898a25c2581c5a51605215e260885680ef0f1403b48a38bbe228a5e0c5df178121f6362887c9e9f1644a5b46d589ae1b527a3c54b23753cd603692c8937316344dc4eab8eba3aaa636c7a918d913260f584c89e67021ca244f098a2252b2776c0fb29a522e601688b89db71d04a164ed986a6) (q (ReplayFast.packedGroup 6 0x244459a4303968e16747298b3b0b9a143c70f8b390606159422e8679034a2cfc111874708ed0c0e0d5855f043e0c0a287ced7168e1dac3d387550b3a1e042b485530a1e1554393923104c619bca0345559d66254458545538d2a21ba287c50f0a122ce2287c7310a3a394c5a684a7124a230c59d890f024a154c59b868f0a1e2cfa2a9ce53167616740d08b470446296c59c450fa72a2d1a104c5d30ae63b6a100c209221e080488042098412080c8ac44fd82f605c47fb4187a1a2061c80144c790ae12de43a867e8933024c938449599b217d4663448f9c9e3a12235c7390f750fe61bd8f2687e301ac02794c0875b4a841ef439fa52617542e98b56864f1e5c3c5941c861f022c04390a0849725c4a2589ec8457174c204925b2575089e2a5854d225d089610e81d789aa473495b4157896e3e5c2584127824e38343608c7e824f1afc35e8c6082373bd463f86b51d29036635f86bd188902eea5e8725123501b62d280ba802f15bc0d04015861e005c00a878f00da36fc573859d03ae2a92036c06d0f1e005c6d9811b061d01b600b812700da36543cd9151002e049c6e4806d1b2a036435e822681b3049c00b806d1b2a1e6c9f7812501b2005c6e8863f1a8e0c3c9438850824f1e3c00b806d07c60c3c5e4839b100101b63c7806d0ade2b9c2bf851d061e005c00a83c9078a351c5a28aaf035e049c125938511661da449182230089049e00b8d47061e0f245a281af0a3a0f1457e82251ab60054a2b906880db0c3c00b801507920f14170822b00da351c0d78b4480db0b841e283c9002a005c187822b0f361e3c09381af00d9049e28e8b27024e3b5c1228157152e08a42cc90e084574cbc3c78f170a12147439983b71a8e2d145078afd044a3bbc0318d5b11ba225444f832711521da43cf85bb11a2248c42485eb0bde1a7c11582510ca50c3e7dc830e86fb1dbc3b88c94862f1cbc93c430f878a005c65640d9802e0f1434780d919590a8e42d88ab07661c243f4424ba886377a112c85d10be2264375870f1dde248c30a938480c714240d7877100c6243c30a84d281b3005c3478d4701b236cc0d780151b7e0f249928ddf049608946eb424b9a8e1dc439983b713421232113c8631b05089635886af1b921a146ed41d787362f3a08dcbcd07364e4c57340d98f1e0f141e48017168a2c2c036ced714c60e6c57740238546241200bc24b002a0f2401180170eba0f143cd87950f0e0edc08d920b0b1a03644318fe5082610941cf932f0ee21d74396806d1f6a28849968aa32a0206bca2d86bd1232089c246406d8b1a03647f2806d1e9e536422981a48237075c00b839d17920c5c00b839d0792008c187875d078a0b842be8323113e1da41be822302360114905411b844a2b62022c59b034201140178519023606e4a03437d879223ac5774317a276005a125c017073a092c5e642778d661dd2125c79b002e45441ce801507924cbc0eb8023061e0edc1708277035e092a13bc3c915dd092e1ce824b10ba22641918bc884970e7432883470ee21cb41d988dd064e2f24284857d0646243c44f88990ed222b4468879f03b21a7c424804304ed075e00a83c50eba514a011cf89002f0c5c1e28015061e005c6488ca31942160c11488eb0ed2232c52d8cae802f0f145478015078a0f2400b89ab03ad005e00b802300d6092c0ce81a50b22056a0ebc3c519220c5c00a83c507922c44187879b0f2a1e1c1db859b194632840d7837d00da32741918895113e22a43b4938503ae179c11189150a3201121bec317078a32840d7801519461dc41e48b110eba0c3c39683b719161d141a4837d224a14242be8323121e2254454847b11a21a6c654437d8eba0f1418b8ca1035e1dc400a83c916221cb43cd83b710c6454464d8ca50d7a13a43d28fbf11d90c8e2be8eee80db14440848fe51606104c036814928b6098c9184317878a0f24585430f802a0f241e28323062e0df41878b0a86fb1d74a29857d28cd0c3e187818304460f14191812519aa2a3a187c317078a0054191830f1946328464e81af0a1211ac657427589fa09d2191c3c9064604b44cf4323a63a0c5e3cd812527dd0c3e1e4879b078a049e0928b27192204b40938d3702122a5a07dc5ed01f50c2e30092ce86071d6c2b4810d87c206aa081c08f062503862238f4e808b06840d2804f02b5005600a856f07920f143ca8787008a3c247808fc305ea038408689d313ae01b4081410d81c20edc3c787870f2a1e6c1e283c9002a15bc02283030616038400a856f008a3f0c7808f0907920f143ca878728a204340a9430b878a3f1a181c2f51f863c047848511168a36cc50a8ddf142206bc036884b1a12515c3f5406da8a223a40a9806d28b50be62e58db28417172c55140e181c2011400a856f0f360f141e482f51e024544287820b1e9e482a105c4511f85038602280150ade1c9c3c380e080db0fc47a74045802a01142b7806c81ef342c1cb8bda80db1e3c3cd8f8b0c61011600a83c9078a1e3c17085e700da01145518d890b023c5c6d94045808a327454f82f5073e3652022d36d0ade1e3c263878f076e03dc0228a970b023c5c6a340458a12171c39881af0b7622b445987af11321da43d282f504161cfc2c087b100c62a3c1e78347025a23d446e83650fca14bc022839d0aa5082e5498aaf0322) (ReplayFast.packedGroup 6 0x535a183c3bb077a2c2217fd15f06f643f2100c7551e5907562f0833683973d045d786a282d3165ca724161972e2e8a063c0c71df504465b78b6b0bea2e0a080d3572269031e7f481d5039641ea061ccc5092a3332035ca2f2269018e1658040801b014412b806b08ce018c2fc846f020205ac236845d001a030c06388f3257e199433b86890ce219d41ba8221051a04dc0a1832307ce4bb4088808f060e0bfc2b582cb07ca0fc40b081690a9e3f4421b4169a3e60c7c8f0416182c205a48f8831f23bd058643c9283089a45e2088c05104ae17e4080845d001a23cc95f86770ce219d4344828d026e050c031832325da11bc0b5846d07ce088417083750cca031c0618467040204449109217219612dc0b4411188ea044422681610ff6484485f93510cfd11d68b8916f097642120b4c169291e484a1f3c3750cca031c06194f705961a0c37491752456487408881608403040447992bf04ae0144344828d064617e41b4867500d60b2c29d4065810e0234840402589aa51ca006c45d08da17e4080846f1046018c233825700a201ac38492bf001a0ab40b582570d1219d41468fd9245648748c991f9242a0da429d854f040603bc1f39225098a0092006c70908ba17e4080846f1046018c028825700d60ab41ba816b29ee095c33286770d1219c433a828d02860d9c1b4832305961cac29d86e9097e080423a80f300ca48a490c800d232111d62de91fc80cb023403284750ffe4f84088948f22e11c26479868d036d1ba6922815c836b1d0c39f8da682034afc0288b8911e61d6408080d1019617e4732840f008e11bc411806329ee095c035845d0d1e1a2433886750d3e0884146836706d20e1c0da8683246a1ba4a0a86328dd319d430281cf245a2b440bb91968c1b183431846e780d61b9a34fc75b0d3d1b9e3ad845d0d3f15a478f87210e52086a2fcc2570bf20ab234ecda51bbe17d46d9469b8116021c04690a281cf039c078908c8cdf167c2ec83368ca748d417d4617879a351230ad1ef0a9e47b210dd24127ed073e10d81ce8b7b16f48c345f984ae0144344828d0b760d2c95f45eb8bd6155c2a692028bd748142a7920c898f33ec6d28397179512ee2a784c686471d64051406384ae018c15641c182920cd2051c34b070d02862868d88813f1abc04f4063814611bc22e846d08ce014412b806b0cca1a3c3448221051a0f1495f93111046052c03185e71fbe18e405081c1228e3ca48a0913d098614ec0b49145266e124444784e501e2442a0e0c45501bf366c2b98d8a8143179c05086152211028630b914680c74afc12b80510d120a34051867706960e1c988814b104604949518221078a19d4338868f0d1a11bc22e846d08ce53dc135806b03820284047888d0c460b2c1f88403169a14140318b3b10de037c59b8b41168a0c263a187ec80c72d341848dbb01be37546d78d431b221cbc35b83bd00c50c265a680df278a3d7c7e483bd11aa351c69d8d3d0e160c8a06fd4ff1b3a37243ea8d8c8143095c0288467014611b422e808108de19dc344867504420a3495f931110460f14170806b09761e0c18486cd0a76037c4f2834b070e04dc332816b111a0f94976914f043e037425e80df2292443c8a6861f014114ee04a85ea89774afc12b80510d120a3411083c508da028c233806b0a7612cc25d80950f0a17ae1f8888c8a77095c02894f708ce028c236845d08de19dc34686890ce219d4110828d257e4c4441181c1257e028c33a825700a21a2414692a32622052c33b834b070e08841e2868f0d1a53dc3d682cb0bca1e720e0c34b070e4a8c040863924ba087c39581c1036e0f14170853b0126023ca5883190f1618ea29dd25d0c1e4a8c332816b00d6223406e83e507e212f472388b101be4524050c0a101ce03c483340a18bf213944478891266e14ec21b85eb226e41cc050913e8c2f185c88546238372145c80446078b9636222fdc3bd19d2276c5de45ef9a0237241cb8bd08b6b2bbc58d83971689028e479868f01450fc61ff85b4836b1e0c9ea831881bf3c6437381b520e9028e95f805111e61d6412b80a30d120a341a585ef27020e1a051c8f30cea117495f8051171223cc3ac86650202037c2078def08ce53dc12b806b0d12088414682e1078a0d2c950838705960fc41f290cd0b6a22e428983ff039220fc0fc846f0bba17ec0518f190dce06d624d91428147028c0da9147097e17e20dac21b036917ee97e90788bf31f743f193370a7e10dc27291410c3e441a1f8d2bf00a22e244798759019653dc12b867107e117be34485ba88771b341184161887605822f5d1f12306459c857861f1ccd16fe2b9857d17fd12fe26084bf243116f600691f28b77095c110828d0ac30f1416f455f872e341a2aacbad177a0f345ed443b8a9e10ea2a9c7a715cd14d631d82190c61143e29a926e8943128427f942289033f2ca76836a88ef1ccc3a682710902339495343038eaa394c59d83030ade4a543d38b4716861a3c59f874708ee2cdc9ca8695167a249c57744778eaa0c0c2b792950f4e2d0c5a3868f167e1d1c34a8b3d15de249c58088411d450c0e7298b3b06062cdc23b8b35169a16bc5a385f10d1e2cfc9ca89251256225c3b3881f1e0e188a23bc303166e394c59d87550b4e4a543d386030d1e2d1c2f886d124590c0e76b878d0606))) (q (ReplayFast.packedGroup 6 0x174c5a94de98baa175c6f34b5596aa37a271ac12d2931331e2be8573198d34be69785d116492dfe3b589e696c72dfc5b185d11c692dfe2e685d516fd269e4d38b3c9bd337a42eb8b629c8b26fc16f4e2f884a016c19b4e299dde5264726448f9c8a123a68ecda70ae6365a5d5cb6f175532a66548d1c9c4738a46db49eba57a27aa107c20f0bda3942710c07b1b3d380ea6f8b5e99b7336c59e4ded998a2bba0aec15d05bd37960a783c7096e36be16f84250826223a6cdd1250b9a4cfa6bfc3c710fe0b6c0a6888e9a670f1c699421f843e1592699c88f0f220b7a5b3cce9077630ba5accd3316ce174c5ac4d338baa175c6f64c379636175467c4c359a6630d43588c369a671ad435f8d329127224c97c8dc49a1b0b6416f843d2a052dbe1cb8bbc963f2dbc68685d7163d2dbe2ea85d316392bc65b785d515e12d766bd85d7167926465ae89911c5d333666694e117e5356e2e485cf1cd92ad655a83149aab145442443b586920b3c0d783b49a6331541df8caa91ff1ce447f410982920422688c5d70b963442672c3d505bd336e1e18c4e99b31d742f74cd58f3208f41938827117928862ea8a2096ab17542e98b548e071c0c2954ccd8baa173457b4cc587862e3a496c73b106e0f1c0a18723125933061c98ca49953171c6954c9581ea07f2649d43f02a930ae1dc8bbc98432bbc5de81af1799275e4eb8b0f0ba232ea605c727108d2f8e4088330977f15cc6d14baf9baa1acc6c049d98f1627625d1cae30d6a2a2251bca371bfe174c7184ba1974238d42e78de8974317347014b9790222caa5c1c1970c612dbe5ee85d715e52bc62e98af0819b4a843cd80cc96d7191c32489be96a31c64393871f0e4a1cdc42349e78eda30822dfc5bf13cd2cae0a49480861714442c5830a959b08e40ce45678b1a2b342b34b139ae61b046234ae7a19245dc0e6919495b3312c1e18b38959b087c9e04ac58b3630aa1e0c3c115dd037e1668382807f00fc06f4ac1a3aa12ca55ad29906312a4e02981a2951f0e845774a8d81a2036c1234a618f56066a52dca5b1c4615ec5604a5b8b0215cc5664a578ba62d42521c6b308f24b0a51ecc4f077634fa51bc5cd0b9e3792510c3c1025a2bb24bbc5f10b9a32344bb8cd6942f32344018977824a25da09ec4130279284635f94688f431e841de83c318752826019801f051527fe0d58f9a891f123c73549f98b9a174c5f149f3972a2e824f6c7391022232a4f5ce211c5d279e5f7857717e5216e00f885a937f05444df44178bbe10ac1b68331082e0522215c5df0a2620440a4842b066d19f6392867d0ad9279611c81a493b752ac1b649d98f2e18ea4ebc5d51625274e11e8ab4939b04640e248678d82219a4dfc13f00690a9e28382a6936f1ae426a49a7878232924d0c76b1d95267e3d18dca93232d742ea8b788ad70f141a5824f0ad60b624b8c51711c9259e08c815485470ef41e6947d0bda06bc151892492a3162c7e140fb877a03ea49ac7ab09f224be2ed863a925b08f445e8f6907ba03d40ce4927879202b42f181f8901b176c4064175a26240f40ba918a82cb026c0b249238e5e3b52299c533177d236e1e388da922b00340ce490f919a16cc95c48ff8a22239247dc40524f523de0a5891e91eb034406d82428f771eec0fd48ed965a18ea3f4c3410625194ea4b918489570f243f440f9862a0c6c07c83408337178476888f7028a168411e81d50c7618d402c84ab09d6066a066c0cd0ca5126606684988d3f033434f421b819a086a0e0c0cd0381188e0668622829303340a44287819a0a1a25ac0cd09690b5606682d487b303341ec4539819a14e214ec0cd0539161606685848c97033432548e5819a3eb2083c0cd020d1576066855c91bb03346984789819a1e22465c0cd28dd230e06688fe87df03341f748b9819a4e22456c0cd19b5227e06690a6912303349d94843819a210a09ec0cd0279223e066945c911b0334a2a4883819a516a052c0cd014913b606684ec90eb03347d7486f819a26da42ec0cd2591216e06688b88673033419c4851819a220a425c0cd11f515ae066856a9093033492b40dd819a037240ac0cd247d00d606680349023033491a480d8d9a03a2400c26b27891ffe1358f5e854b1df420487f90dfa1bfc78682a48ff7050c3b244bf8ba6102425f86fd0dfe3c347c747f994fa266a3f6c5ad047a4dba3f5c157015e007c93a47e98d9a02b418d47e38f8e1adc7a486e08fbb0d2c1e282d88fab09ac1b741cb88f2072a3ddce7503f91ec636492648f5f1b14932479f8ede49423cac21503ba090a04ec4170f79010e02182eb04a202749e488148f2303340a6945e87f30fe488891168b73141c576446b8d8a11aa248c4910b711c26454840c8dd314ec1b84105877a041233fc5bd06e117e62c08129045517ae1de949a8b7b1ca47e2453b8e520bea0cdc1f70ff2066a26ac76f290d13162f59132897f1af44ec44bb8b36069225bc14f078e51c4a53444da2520dec8db40d785764072066c967019a12dc50840cd889a03341a0896701ae12ec4ff8a09147a1a544df89f905363d741358cef142d035e06b89bf134e0e3c4b344bb8d1e28444b384b781ae50d2226c44d01ae26fa24ac5d911c91136226839712cd11d649a912f06ee447a226c697142110de358902a87cf17ac898431f8bb2) (q (ReplayFast.packedGroup 6 0x17642d0814b131a08f41e381fd089e223607a819e8dd31e6c3cc93d6885f4684374842f11192de673585cb16f12c764c6814b11460f5c41b489f8d9216ac344841f1aca13cc11891d5270611c2419ccc7197215dc65d4793886611c221bc5d90b42227c233833680f71db43a283990eba1cb403d84370f2620cc7e38b1d072e2f5c26385b517921abc2ea85730ec2237c482853119892df62e38b3896d70a0418683c51ece0b6420a8427111d2c761cc85a10bb2052c15c8fc523420cdc39485150852256c424836e93a749545be842b297920ce34987938eba17bc1cb87931f8e01ec3a2875d0e5a2dac6aa89d30c821ac43b68b1d14fa141c1db883329362c9a6aac39717912dae3ae872d078a2f244e98a7d8d621db417685071d9239424e9c9050ec215cc26342ed8c821db446788f91ebe0d0c17640a1a78602823c9cfc7086e1d141cc875d0e5a16842ec814b06da0cdc2828729080a0b7c1e2889316de0d243c985ee913f16840d147938eda19043c94531912e0f1418682811ece0b6416d8405069e0d340928147006a14c420c8b351f924cd46b944b58852246c4518d551f190ae625a830d0502274c15c91a1085e223a21bc07b07323f1c3a28397086e009c5a6803f0ec2241444f890b0d42241444b875d14fa131a013c14b0b4a108c60e806d066a009c727895b1aa910de1cc8b6b007e2d343ae84c70ec2240c482876d0e5a10dc44984a7076e3bd466d44378eda1d7439683c50bde10dc5e44b6b829616940368b6b120a48bc3b04b6b919e22ac7858f411ebe10141358e4e94fb0c341408a7d05721c9c1a78f2894fb0494a4c8f2693971db4253933524cd1ffe320876d119e23e47a085051e5501ee1cc807b047a3f1c0a185ab034119fe0a185dd047a0f1c0fb81fd0b5603ac0cf80f51aca13cc31c821d2661066e3c7819a889f19bc4e582790cfd01ee1cb8bcf072e3c6401f876d0e8a0e643ae8761120a233c44b807b1e3e1ffc5e4844f0d6a482c0758b8e8fff1db43a2875d0ffe113c35885ee8fff44946c683c70ffe0b6a03dc7451e3200fc3b08905112e0e5c3b6875d179201ec5b584c7103e049453e4b6b8ef6236a53ec0eb241501ee3a28f19007e1d8448288e1119e0e6403d8cd91ebe2dac13592db255501ee3a28f19007e1d84482807b14fa367203dcf19072e2f243be83b70e8a00fc3b08905112e240c1c9876d0e5a336421b807a81d70c3414080eb05721c9c794c34d10de0262793cbc90d124f1c6c74f1f824a050c1c98c9d103e327a53ecd7514fa361a78cd22f1e31266e4cd9363080a233c4558f411e3d3c661cc81450e8a1d8448288ab1e32075420293331e3f3bf46208f0b9af636dc6ce8f0b1b553c662d28398983b0a0421189d29827304c35b8c1c911712dc4454ecd911e0b62580c32f1891236e5e78bc9171e2ef41dd844e896f12dc4c6841b112117ae5778bbd0bd62f2244fc76d0e5a2bbc5e78b01171d20fe41f889f006d222e46d814f096e017c4454d2da62634b41378c2480f7327c64d807b193938ce2ec91509bcf379c2e78e329b53336c449949b167935e62278d78876b36a41da8d3c96d71ac45b54d178d66345a688c34305b1332e3b68b1f094e30c635a86b318612dae9f88641266609ac20286a8963b3b5472844d59a222c7426a8b2096031ad4a34491b923649545b58f7693a70f1479b853901321c9c03b4997932e36da1ebc72907ad1ff62d089d28cfb1c6433e44bf8afa12fa1dfc3bf0ff92ace3a38b008fdb1adc51d47af8bba1fb2300c4f90f5d05a630081688a1f0fd4287406581120192451c51311451d5e02692e08d871e1c3c182d70635013600d86c30f0e1e14026804f0f7518962e686248def1dc455946a58eda3b32269c57d19950b563ab82d483631dc4269406780ce06c22fec76b0d49157635e85fc87031bdc1c0444f8b9a113a0b6c73b0ab904ce1a5950480930124099400b8652002a077c0ef02d9296e52d94a29e1b1ccc96f45478d6e151a783c34b280d04c60c481309da7174c76944b5861a12d229cc30d0a7122464488d7e8d5312ac35488a69533352c358899715313bee0a78f7a9deb10dc75b4eed94c60f0c53f4edb96360f0c6174ed598920f0c59b44378c8210da768cce9077a2c6a764cf851a7136ee6dd8d91103e368221bc507289e10da75bcc4707862cd2746cb3307863112742cd430ff23f226a1cd35077a2cca5a0cd43077a2d0273ac3f700ba10c247ac9cb11a5239639d85111e023c2409f88e4819317643d5859f09fe0c7c31888f5019139b6a228d96977f2efc6c94e2b9c5636f2733c7ff25b534ae1e382da96e317142e88b70964b2c942e58d2a87af0d344df83d7111d399627086e29a33346472bc5cd2801294e5298a9e9ca3361ca4d8b36814302846c3499f9f06267a6f2c98d1bc9272e2128413137e2044a46495792ae17444e54e4f866e1e6c16d4e4d973a0efc5c74e4787723502718d34d194d380e9598c9c9a7f4f2c652437f828a17841bf4cb1996234fa6f4d19b195532c61de8b3c94a715f49d749f993f22fcc2e78bdc949f052c7804a3394a628cc5274b7b8a1a17d4559455f8abe2f5a5afc343249d1dd62028774961f2c3c2e685d516f52c3e71885d116bd295e70194df14ad2c366588b0f0ba62c32658c5d50bae32c25b0cde916c2) (ReplayFast.packedGroup 6 0x1fac32a8399004e3f1c0fd830d00f61ffc364876d0e5a33fc61786b50916134c46f81b3080a1d0468186450d0a0dac5d6855f19d209ac1978f70861b0f1418641fb80f61db439681fb186a2d9c24387db19b23d7c03d8c2f04de2eb232ac6550d6701ec67c41fb80f633fc1cc807b004e3f1c32a81fb19f20f142be8d01046b1db435893c511be09ac37f82db024a2bb20fdced1078a02b40a185e30eca20dc0fd82351a9919567e38655004d09de35a8c2e804f01ec3f2807b004e1fac03d87c110021db413b8c3111be1d0403d86891a0509de03d87c1004e20047e3876d078a0a047b382db080a04943598d1b04ee344a359cf67080a01ec3b68cf719f21acc26948018f8201ec1cc8fc70fff3b443fd8b668fd733fc2be8cf8804f0e643e08fc7096e009a3e0c07b0f821f969b593048f8301ec3f2807b07323f1c3e08ed10eba1fac3ff453b82964f1418b826b080a358c1b7879b0a751ffe3b6872d0fc6122c3678cf71a0230bc6748eeb19f91fae1e28d63100217ba3f2ccff19ee340425f8cf88f8301ec1cc8cf70f8234023f1c6b10d6634523e0ccff097e33e494b8cfb26e615dc4cd44b5a4aa052c25a47459bce174c2e68e008cab0e64298c14b00d9120e0498419811e032c1a08318869b233c44b83498caa1c14297407b80f63aa218dc5730ff10ae6283862484cf024c047831a81d71b1415c407b81d601ec1cc875d0e5a3f1c2fd834d08320e5c5e48b8f0b6a2dbc2ea834904ce0f3407b441989063f1c075807b0732178c0a183c70832165c11e81f7099a3594279882b02d200c495b4419869a0e640758fc709061a4c9dd841889070d341cc807b01d63f1c2fd876d0e8a209429883971792120c6d48925133d120e2ed83990b2e1e8444987c10f321e3c279863b0c6209042ff848302ae02bc00f882a8f8317ac320876d0e5a4f1446f826b0fd62d7c16c45319f8e03ac1cc834d1126106603d85fb0eda1d14298434d873201ec0758fc7002a0d34186c30d050211f40a381370a721064766447d85021b341b8847d0e4e4d1223ec281061a0dc41ec872714990d363ae85ef07323f1c03d80eb0bf60d346aa847d0bd717545be447d9f8e0e64075807b002a0d3436685eb0f821d142fd8d5509e621c4320876d0e5a1f943f587e308fa198c3ff4871872e0d245d547ff8c82176c36680150eda3d7c7a0826b080a0b64258872906861c74239928910e2179c80247e38c821db43f18d3b069211f23f5c5090a3e34ec59c83bd062d057644e815c8fcb1ac43f247c18b2e005439d89350f560f7492483df0e2e010494487c08fcb1cb43b089050fca0bb23f1c7e31b611f9648285090fc917ae1cc807b01d63f1c1a685fb0e8a0e5c3ae8bc9130617bc358876d0ec217ac48247e59672095469d45fb8bbe334a1a6c0150bc6050c9bb85fb05020d322fdc75d085a4a5c3a283970bde4b6c5e78bc904d615f49f842b98b2e176c49a84f91abe09043f5848281d70e5c5e3807b05723f1c2fd839901d622343ff874518ba1db449683970e5a123491d848b0d9e1a8446d86890fca1e8c1bb887717a524b603d82b91f8e0e64075888d0f41236e3ae85fb00f60ae47e3839901d622343ff8c5d149e1db439688db1d1a2b6423c8eb71d1a1f9c66d8409176922362cb823d02860f1c44688bc8bf70e6403d82b91f8e24b44c68a4f25161db439683970bf62f345e38a430d0a2f4a2fdc0eb26b21cb44c682b900f60e647e38a4f125a4a2c3b684870fb60e5c3ae85fa931b0ae41cc8fc701d624b43d047ff8732293c945434f8d8e024ca7540eb9f8e2dac7e380eb069e1db41cc875d0e5a49dc3ff928b11b7121c1cb87db0bf717bc5e492e7178d03ae2fd83991f8e050c075882587323f1c3ffc7450eba03dc1cb85ef25b6516413594c68727179c1c947e59b6a37749c88dd28727138414b434f869e0ae403d8951080a0e6494b8a4f08460e4a24ec5d70b922ce21c9c3931bea330458585d7062d0d3e15c807b07324a5c52788db069d0ed679f8caa869f0e4c64842b9904a0d3c3f282b926b21ffc98f839900f60d3c3d0849d167631343b6872d09d21e941da449da6b215bc3b6872d072613a424587690cce12740a58cd313321e6c4ad8dae893b4d645858c9b184a026c24e840508460c5c652449d8ade26640928ca103b611e430f849c8fcb15f46aa42b9931a3f1c3ff807b002a0d3c3b687450e5a4c7c15c839716d64d943588641062e4f14243826b05b20d0c3f2851f17910ae62b783990eba052c15c8999080a0c5c2f7498d8ffe17ea4c1c57d179d17ee3ae85fb0b69236e1dc89828fff0d3c3ff857d104b0e5c5e747ff873201ec94b8d54869f1db43a2834f26b21ffc98f87a111bd1ffe1a7935900f61db43a28399252e14c61cb88da869f0e641a78fc705721ffc98f87450e5a1d8429889048fff0d3c1cc8fc70ff70a0496d434f8eda1d141cc8fc7069e224c3fd8db71af6173c51e88de8ff71d143ff931f0f421fea3ffc745104a4fc21a7c7450ffe4c7c3fd87ff00f63f1c1cc875d0bde1d143b0890527e209ac7428591069d1ffe7e3874519b21d8448288cf1cce0e62030c07f00c11fee3b6872d0ec2237c48289cb169d10b611e87fa8573052c15c434f878a1cb40a58d110ffd0d3636483c705b21c9c1a7834d06d610642168034889f)))) (q (q (ReplayFast.packedGroup 6 0x237c38586ff0e822992007c80b001d2a165c18ce087ab0f549504a83827e054439d803507ee26321d5c32d075633ba540ceb70ae63b5224ac495282a090a53eceab11bd19ae31f866a94cb2d342968d8e83ef1b7c27081f694a735e46b9405980b202ca526c6bd09d1290e6a483bd168d28f68368dc091eb1cbca6844f5955e23d45a2447f8d8a13d420e847e93c329942e88ada9397102481c92ba933f2aec56384bf15b910ee2e99308831f02b4208843a82f3267c0c781792005267e809817d22091fee3fd9238911f47ac29390e88ff73f244478cb08f9f1fec64286b718fd19a63348c5684eb09d43e741838b561e6c3c794ca82e305c40c1817721a105c686f81712209090e29a82430c75266e0a888c882ff06440bf9104931b05445f149839ad60b3c63f40b381661eea27ed10506f645f20c3c4fd030d02ce05980cf256d19a61dd8d4680e301c462646578c7e19a4676865689f7390427d8d52893b1ca424e497ba9b638e21e6cda719f60f3469c4973848206923ffc76b270d083e10787fe92e33d2c6e8496f9c6e390c2718dea8bd73f242b98ec8862b39bc18a44d589aa38b42e58b6483f717ac0fd45bd8b42052c2de495793460b3c4f04935a6da237a3f3c5a706da1e3494a42a58fce336c74682a51d6d24b65458a81150a323454148f5845236fa46dc6bf0d6e3152465c63f15c1232640888f4914718fc43e489d8bae49ea447c2a51a8516f62de82de82f7223c898817b2079223e0bf819320052236446818d02ee400a446d10502f6404a43ec72f244521de55185ed154921c698d8aec9073043c238482d8ede1dc46ae4013a83e004a412d3bd1cf114e65708e3d0afe3a1a0b2cb8d0a72386c1e181648cfb19f43f5480190021aec35c86b718b520064008c7d0d82382a400c6bd0d7e317a107c20f1cf617a473047ff841e3a223fdc6bb0d7e3a5a22ace1d08aa3a0c2f48e6884cb0994189477792de25ec4bf865b12e51ace6bf827904fe34ca183c3070eee2cc2351c6b30d4507360e682c5057e46720e6d01f056e409a073c3c3013651b2021d011207a410c7f790332042405c07381cd00851fae7978971006910be35886af1829041e083842e8fcb0cc43cb836a8c8b19145a84211842202541f987c08fc717d43cf47d5959e2b5c2fa8ae88f83223c722477d80ba324a3b6c0e325e51ace15d82bf20751a8e81682c7237919fe33f82bb057e40da33fd029058e46e232ac65506f60ddc89846559a1e470a192c3250652476a303cae30d762a1a2fdcac315be2b547678ab68abf0ef45bd41558062007c0aa453b858e0b1415f91988423017402f82da840f0844103449d8e4e100a094c129093914e65748e9104522e3227dc2cf18d113562ea85c716e9081e72a8e8f0bea081a108ce490422081a25ac5f1156512762ea8771077a2bb2115c63f045511f66ad8df70b8a37fa227c5db0f56357c27c887d0a6a4cc2216c6431e96152c3344381870236321ebc5d9066e30f43d584ff1192128429a8fba873335d42bd8a9c870315cc6ce430d893a35dc2e58b32846b2bd42e38af283f7181c59a41f7919e23847a0939d0d45075e57b85cb180d03de693864b119503ae1c088de81571d0c2bb88de80f7294c2c185811b15009e6158b9c802f01ec682801700f603dc0eb8c36802f009c7e3839901d6005c36481d700f608d43b6872d0d12107c6b2823108e602ac76d8c3909161b3c9ba40ab878a11f405581370a7103ae03d823501d6075c7e380f7002e1cb42af8b6b1db6332c47786e1185e0cbc5d641d7873207ec01380171f8e1fec1e3888d047a050c2ee81f71aca13cc0b481d7052d09de27990a4846b1a4c00b41fb81ee005c013807b07323f1c11a81fb163e227c1868b1e846b03dc3b6807b03f64dcc11a8edb04ee14ea11acfc716d6005a0fdcfc7002e009c33f839881ef005c01383991f8e052c86e40eb8d5e345a00bc0271f8e03ac1cc801700f603dc25a8c36802f0e6403d802701d63f1c07b8c37073201ec01380eb1f8e03dc6548fc7004e0e649b9801681ef170c3bc877d0e5a16840a58337080a03dc5928f410fb601b426a40f79eb6113a057d2d5015e13ec31d40eb80f634040138399085a3f1c0fd876d00f61ac432085fb062e4f14202826b25b60f5c11a80eb0caa1a141a186b30e7e03da359c72d1072237a342c2d906de1e643c78147046220b473f4655986634841728d1e846b4f1413583170e5a1ac43b6848d0c820f1416c834319f208d428f875f08f50f5e2fd872d0d621db4245866303f601ec1eb45fb885a3f1c013807b07323b4425ac597047a050c0d0442d8eba17bc25a8fc726e607ec3b6807b0d6210b429dc8df19f215cc67d442da6e6009c03d83990e5a0edc2168cf919f629f491944b580f6340403d87e31f8e4dcc0fd80270eda0e6439684b50916198c1eb44b59da2005e11e814325b609ac00b93f0885b10b45b343d799ee4b9c67c41fb804e0e647e3814b29021ca416f83b70eba14ec2f7402780f60e643ae802703f60f5c68c84b5241514c659185cb1a510f5e013807b073219541eb85310fd50f5e0fd807b07ae395c35943d78caa07ec013807b073217ec0a5937311462c74697895727e20f5c3ea465583f6009c03d83990eba366c99f85d11dfa2c6a0fdc02700f60e647e381fb096a) (q (ReplayFast.packedGroup 6 0x7461e3897a813b193413440538a260272026cb890eae103c028801d0d861e1c391804f06e21e14390805305f63bfc52f82dd1ec63dac00f8783239e0dcc7b78edf092e013479881d116a60b3c594455d8e9225da080c10128a50a9e2ba82a68a570ef437b43098d620c22269d23d1b0510b62e9855c884f1af465a4415865e219a174cc0d17ce12fc5fb42d38e7214443ad8f4f1606211c0a0c43f110503165fe8c11097e2fb2054c5e713a1027e7a7867924610266a0a8fbc80c31a24007875d289a0184620842c80c3003c3ae944d00c2027c21686cf0ade003c39b875d28ce25b42be875b28a629a411e836b034a11b4193406192b6027c21686cf001e1a4c05486cb0792026403080f913561c6476c88c28153003c3ae869305d2519c4ce913525563cec51789050ba623840628d80813f027c216814107921b2c367800f082a109c34989ab01f20b4c4b6409f801e1d74a2686cf085a05043498427082a0f243658405001e02a404f89ab01f21d14169c883246102a6367842d02821a4c00780a9080a468c3a241bd8eba519c26994528283003c9b6814125561d7c2b7800f18a61b3c4b6872d2346129c3d14141801e4aac9b68c53080a468c29540c59a6a31140628d7c81530f2476286cb05a603e404c87190e4e1c9403088c3026a06f41c640618152050403042d38da23a4c213841507923b1444185ab0d96114422f80f905a510b64ad89f90d9e1a4c216931f05d2159a53bc7370a2216442118a690fc9159e007875d0ace28dc350d46b0aee514a2b3c5110eb61644211856728ee1f92216c693001e264c9b6830d001e0ba44fc8e331d561d74396893509161234350923b133a51ac89a842d14eb2f4c1ce8ca6935726ac1ce896a838314442c881c094e750c465549f9801e1a4c17489f9251625b451bc99300d527e6007928b0d9e1cb44c9936d0d260ba4253806b0ade1d7c3d1c9250f450ba61748bae89bf1cb426f89050ec21bec75e44df912e137a1c6c3e10719256e007933c8f471d7489a895b07961e8a4adc95b269d01ae3ae806a92db519c2b9946a8e8b1d74a33946b226a32244b6409f97421d1470389f9013e28da534c7250e3e302a37fc46706d514ae3968a2f09ce237c38586ff0a5642b46614a6795e20e74586426986a209a252bc7eb006a1ca4224856c94ab14442c8875b278128c62e786e29303117c77b494988ce118c0d2484b88da0692381c79b06391b3e0078fc689bf1c0c25340f99d6a03e2169c75b05a64a7c1c642d38c66137c425400f96d6003c1e3886d002d003e344800e846b0aa496e400f85a6005c39687a1046a003c4368693277e1e643c7879b06d6118c22f84670e221b3c68e876b1292317401f84a70c6224944adc5e713011b3e00b8235001e21b43cc836b08c6119c3888eab0d264efc3d082d30e5a1d849b6894918ba4ed211ac2350d26246ca0c42358eba2dfc00b82d30e5a1e8411a800f10da1a4c3cc878f0f364efc1b58af115ae118c233845f091a129c388923b120a3aac3b08adf0c62179c3678f4b17a51b3e5fe8573180908d63d08b7f05a61a4c5ed895b046a28c4396848b0d9e29542c08bc894ab29d45338a7314ee03145344a318c0e1604632471193760b340d2400f8c92191c48f8b670e22003a4adc7a116fe3cec4828bab1792526c577491b87422aac554809f15590b4e211801706962b740a8813f12360b4c1b5895b1185252e2bc8c809293295c5ac8af116aa027c5b0494797fa09bc63549178472245a3c8c13b06961cec13c879111ba0fc4453460797461abc30349419292251c4a084bf1295289652a8a250aba28c25f0c08f019650e259dcb3b17b12ed61a5887e97572e3c35a8bd4885f10bc6094b9b80be4d7a5ccc67119252e463c782de921f0b3c48745f997922f445358bc70bf22bba5c6ca7f0af6312218fc823063d2e0e02787d28fd3024c04780cb0fd12df62eb887c8c9f00ac016864e96f71cec41e4b798bd62b1a023c40f008d0c663cc947e808f011c18c4b75816a3f4c31d4b71a78a375a59dcb3b1bb52dbe7068e7708f23a524b7c73112de3e8a5b3c137028e00d2487c90f1ebd2d7e1a08ab496a3360c6eb84791b65222612d888895d32ba49f44b33847a39fa0f6d26103d92c7658e8b3318292d3e13793c4957338146f5857f15712cee1978c5696731ae435b8d7a96671ae45f24b3196622dd42e48b569663175c2e58dfa964b1aec35b8b98964709bc43e42af855e3f6ca5f4b1f88124ad203bc077078a0b6413c87c0963b1af45f24ad795ae2e6c3608be896372c6c2c1857714dd2c6e5ff857b14e12bde2e28af495d317142e78be0846b08d42e585d517e11f4e41187d317112b8e35d86b918892b7e2df8c0f180615c45fd4add8dd20dc256dc76f0ee230fa28dc51b18c21ae46424ad996e22de256bc6bb0d722e4256ac017288d2b3e0a888fe80b31eec02c8de2958f2d141de8d469587392c40f8e7295773894716840d1c6d06c62e581b0956f4f8c24344a3894611c254ec7311b19254e4a98aae892b176424a48298e5e20a2545cd831da636524c1c9831d292a1e72f8e3d0ae23a1a532c71b291908ae6e88d830456365228dc6c10d7638620b7c16f00050fde1fb851a920318f448040798ec2241444b88cf27e233d472e8e0f00f238ea3a0c72d09ce) (ReplayFast.packedGroup 6 0x52a4231846f08d219c434180210f0a12c2062c01510da09e413f82b90e7609ac2238651018a1cfc34f856f27e217ec1d082e88573111c3ac858d138d0ace15987dd04d10ace13386510eba1a643ac82690e760d2c13f8279049e0f1415c81cf0b620df409d838919e219c400682b30e5614141eb85e3107e1e44366845f28c10f5e3ae81cf0b620acc092834b0e761d643288e7508e21384062875d039e3cec4868767120a225c6f0852d07ae2b2c1d0928d157d03164cf83a101890df61a5873b0eb204cc96e811d0ce20034159872a857309a41a5875d04ce194434c8759071219c41a5827f04f2093c3ac8389001a0d2c301813f0f8a1ceca0c82450572538c0fa885b12d627b215cc3a1159224fc168881101ed09a699e82678ca21d7434c8269002a0384223859b1fbe52d428c85170356387c10f82a905720df436682670c4613b403f842108e10df643684be85730b8c93f860884d309a43ee86510eba09a43fd825f0d9a0df41e480ad0b7e1d74a35945328ce1d0c15c876086fb16fc3ae946b28a6519c4c987430ec2241444b844306fa3e9212fc6cd0d3216942ef841d255e5184394842b013a097c96e4445888a03723fdc26901424a8c25f86598b4a05149b1846703450e76666839d13ad1896217839d126517961e58e2684d319443ae869904d21794312824f024a4a8c1358b4d007e19643f0cfc91d9222ec5214625807e1b343ae826b28d6514ca3387430a0e17343b08905112e1f841e480ad0c491f86221899310751796328875d0d3209a4135806d02960c26a35945306122672134c75d04d609a425f92a30f5a2d242f286ad007e19443fd883a8bcb0f14951834b0e7617943ce92dd27aa2d7c06892fb0912010225fc75d09a6514c25f946684d309a40a5824e84d31d74135865109a651aca2982690e8615dc2e7883b0ec22414467865d27da264a38ac715246107de35b81f68f13036c36c4659a65e4f144328dd48a4726bc4aa89b3134a10344d8435d912e2134467872f0cb23fd41ae852311f1110e5a686b7088632aa1becb4d132600fc3b08905112e237c3b8837d06c634e469e881f1a6d110e5a18da31c6a364a1f7c59301ba1e242ff8443259e3ff4394821a8207024c081413d827a0fba3dbc5dd047a1eda3b6cd890b8a362a1ebcbf317f22fbc1eb8bdc888b1a6422284708e1b118c8f345f78e2e1c322dfc5bf073a20ca295c03319e50ece22f921e84271dac27487a50ed2129c49281af0a5606c41d985f703b2084c1e7876c8eaf1afc5914745857633ba393cb170baa32fa37bc72f094e3ae41be827315b5167e20e80ea8a6314c42e8859e83af075c2e88af68b3f171459044278be22da21ebc5f11fe503ae2cf83d6814301840508d7b01d601840508cb081d7018405084270dee03ac5ae8cd90e5a372c3b584a7120a36745179485070223dc55346f78dee109c36080a100c21f7462746f780c2028466c40eb884e03ac05080610eba1bdc47b85ee8def0184050866d97a20e8455340eb81420184658806101421d742138dcb0ed62f446c68b3d16ba17bc1d0886d123e2a9c1e281250642313c9b286c101d5109e03080a106374bdc65240a181420edc00b886d132602820dec7430635028600b80a1037a0dcc47b928b037a005c050837311ee247c092842708f735d46c288bb1ae5109e0de801701420dcc47b886d078a01844dd8321253e3f7c223936d1c2638245294373a76e2f1a0dec0a12479008e0118f3a8143028498f80a1002e109c0de886d11ee0f14219803f0d7a0dcc5178947107510ce4dd82cd253e166c149cfdf08ba06920dec47b01421af43ae876b037a0a4c93180ab28d50a4e65180ab193d06f639686bd0ed6129c46c8017145e15bc21381bd0a223d3c48984330bce20241e58383052619b47818a74837b1dac05086bd28ce10240de442781421af400b933d069621b4a0c87870f361dac51786bd0e5a121c3ed856f00f61bdc58d83a1084e2a9237bc51111d20cc431e8b928c9b15dc550442781562a82050c30d002e0284326842711ee11ea326c4270142005c35e847b0642365c68e837288f71d7489a4427a832028600b847b014223dc21385d70bf32a3c5314427802e1af423d834b10da1e1c050876b0e5a121c3ed85f909d21da4517856f11ee0f145c68427074225d41378aa1152e298c20288670abe4eac1eb8db0884f2bbc535809b084d17e64a8890111d10286945801708f61dac35e872d090e1f6c2fc83210ed61af4396848711321f6c48f812510da0f14050864d0aea1b3e62394c51b2119365ea92e7179117e62fc83a115564b9c54f45f980c22f5432085f88acf1dac35e872d090e1f6c2b38c4717923f746c74575881214ba23dc30d0aea1dac35e80170eba1cb4a26847b01c251ac326839d15de2ef42af8bcc8c9b1dac5858c910abe328223dc75d289a1af400b8a2f0ade1cfc3968a7503761dac24387db091a176431f94d119ea1014198850508f60d6c5858c911942157c64f45758d7a005c9458a2f0ed61d74396944d12da519c58f8a750372111c0d5929f130d159e3b586bd0e5a121c44c8b1f1c41137e31f87db0fc2411467a426984d20e7458e44978ed6228a213c1910316076a1b9c40909bd09a6213826886e3143429542fb8b0228ba167c63f16f909a666e86b91965))) (q (ReplayFast.packedGroup 6 0x2ce1f583cb0705014e0598021054a0e342d2806d08fe1074029938326a61a341ad438d8eba194434c80b30b4a105c1a8823486b7034427b8838854b3bf405941bd8ca234b2059c021016606f4951928b014209ac06c82a505722a0468e876b10fa18fc34685671af90a9694580a104d6036439782a5150234743b5927b177e0c2c2b984091ae90c2e59a8c471ae64ec443342b98f4220ea152c0a104d61944152883a837b02cc0de411f9476047c46684e1247620c414b41bd8eba51ac26981bd28cd02ce01086510e7202cc2d085d905720d2c47b814b0b7a10f4a4083370f1e1e1c38d80e5122e0e3215cc0b30ca2008415c82cb05120282165c5d9047a051464a87fc857302cc010819b05960282059c02101660d2c44581b511ee052c13587a105be1e6c9b6932f01b2237c9fa927a8167008432882890572008405942b985721a3475583b700421d7435080d90ec2241499c86f685730ae41db875d00421944400830b01424d8c202945328d6134c2bb85cf0e862e02185c0210597194414442b98042194414480b3814205142f093631e0a109422585150165097e3288698813f28ac04f421f9c3e1ef210bc6cd002a12ac07c8714842324641c18351055901e600a859b008a027c546880701f20c741c1821710a100de4898f4f09b2164452a89ad04320e0c00681a4804300dc03c83d70d1a0082016c6c7078a21b413c830b12a20f6c10883e10081008603c8037078a21b41a5873b04fe1944010802d07ae1d6c135824f024a111c2c981ab01260254065880b08322e241c280410d9a19c47b98e75143e3acc238850509c228942a3894f074225fa0d5c593088e0f1443682790e7609fc34f40c586960ba203cc03700f21d64062811d8696202c1c340c580f200dc1e2886d04f209fc127802d0042232406283730216063c699410b8eb20d2c39d8133023a4b741c386750cf219c41658682818b00843ae8037078a21b413c827f119200b4a0c873f04d64bf42154079806e00b4a0c876b078a21b413c826b049e0d2c3ae80210ca21a6436387ab0572266c47980c500f20e2438b880c818b0d2c2ee85f7071101e61b986bd024a07ec3f0875d14fa21f431f8a5a806f4cf4016c0210ca200b401b8321116e26ec40582d4806f00b40108651135600dc035c5970372111c38981ab1c3e3f7c10f82a90bfe1a7c06e807f12e500de3ae80370b2e00543ad8699013e1eac27f94dd014205a4022924904822b1406e402d80d61a3401683c510da09e403c880b055a0e0a03cc021005a01ac2d583c510da4a8c127856b00f21044227407984d6052c0928079117e17ac94593c480f33aac3e4807927e21de40e08d9080d700b43ae86510d3201ac405832280d70084328875d0b561a64016824f0ad6110403586cd0bb613cc20884710962208c92e83f080d700b4328875d078a21b4127826b0296049495181f70796042c062873f00d64fc43fc8b4b117637c2062cb59018a226c3318f5f1bb1042e9b6810b1a3907de191869882171d7c3288e3f00d615cc5a5810b298e37c2085c4090bd649ea035d4c71b2100b6016896d04be1a34a35802d12da519c283874300421d7432887610ff2241426988e10d9a176c2218625133a01ac320810b0d5101ae3ae91350ed61d8448587c728ce1fe426989050e5e1944312899d0c8207dc9f888f9076a0d6c393806a88871d74a358743005a25b41358267a7e2267212fc0210eba194434c94dd133a264c0fd86b100d500b64d580210ca200b4346875d04ce196412f80a084cf17642d0852b1c5e2e5c4418234805b00843ae86510d322984075859f226a02844c9840509a61dac13586bd061a49ea010c0210d1a00b41eb826688574fc43fc8d9087af1d6c1bec3c505b30d2c16c82e991e60e22159c58d06960b6402d873b0f8210fc34f4267805a0f141a582d904d61d7413382b3039e506439f93f105d2093a184c13b107d0ba63ae81cf28323cec4828897024a36ea15cc3c506960b6413c80d307c20e0c1c3867705590ace010868d005a099ca0c82691e7624143e883c506960b64135873f27e21f142fc824f024a0084159847f012e2dcc6a58b4103b50acea0c82691e76241446787c50bf20d2c16c826b0e5e0dcc35e85d704aa33d46a0426996360e843268aa484cf00b41e2834b05b20084133868d116d099e010868d005a093c0a583c506960b6413581251d5600fc3b093f1120a225c6dd41c19dde52646cc40c59c52365a016c75d289a00844d58651005a00dc25f868d135600dc363859b013e00543ae945328ce44d42e6857d0e7e031405684ab29d21c52062c59b008a088c46285e7059a4d3a04fc52b05c6220c45a40378b223d3c01b809f08920d4444181c102922a4a01bc2d30f0a2442016c75d005a16fca359453226a17c47d4402d80421a343ae85a5005a4abc38d8729070e51aca298eab079615dc3b0890324760fac89a402d8cb20284135875d061100863ae86510d32099c1598015088e09a4436824f04d609fc09282b9004200a404a8133005a229c22f8036805b032c5c480d5005a25042188503074211c42b78776804319443ae869904ce0acc134801510da09fc13c82b90e76111c06280210e1a1a7a010c6cd002a21b413c827f049e16141a5873b088e1d6409981551de626ec78192dd0bce) (q (ReplayFast.packedGroup 6 0x236c25881bd097e13367268d3107fa38c225fc4bf099a1dac7b284ed865e3772266c87d02d218fc65344bf973a2f6c3b5816889631a5c223868f092d125624a8c54892f4aac0de8c590ed6194463d88a318a101ee03d8c630baa2c1a223c34b0402052c5c8436d9c06365c24b8d8e82a727cc5ca826f185104a622381530d1e1a5c094836c89570d2c1a8844308ff0ba41b7412986961d543288129252a1e3c1a88d0c82531d5434b8651069615bc2cc83511a1a0edc5a6865118f611fc2558d8f1b3e2cfc6a08507025112ae31f8cf510fa23543b8870b1a6e34e47918b2686a30d2c5da8c73029a0d4224acc510756316223fc49515590db63478f95067a113c328828906da11fc24a846307360cbc64e857f23590db62cc844f1f2a19447d9872f08fe12541cd92ab193a327c6538caf0b9a07ea0a9c7550ca2168c34b92950f1a1e3c347815306964a84436815106a308841c441539f2a04f424a815308c60e6c1fe8ca682a72f6c1d58bd2827b1ca41a8835313b60db409e8152892b29ac53f83fd155111fe7268b8f17b629ac5ce8bc90d7e1dac3f94463a59a3092227cbcf19460e6c552444b94c60e6c585444784d6111c5da81bc888f09ac3aa81bd069621b448f878f252a168c34784438c4e10ae1568388882f1d5439a89ff07050ee62f68c0487330e6406bc53b01ae40621ccc2c1056e0b14811438d877232b2194c77b19ea0cb467788cd119e0ca491d88ef1e961b7c37085f325210dc663b8e7d1612321c621855f18e10d3627d92b91c810d2637e86411d5e213a18bcf110ae90bee39785d3163d0bc63a485f50b8e1ffa176c72f0d6e07ea152d40b1666135214cc5c71b650a4e397927b090e0d8c3ed8899069109ce3b5946284ab1d1c35b8f751082214a109c76b1db907ee3a681fa84174d243f641fb8be21ffa059c2f109f6102470b8f711a9d00de6f98e0516ae353c6fd85e906e10086328875d004200dc0158019005202cc14581fb289a0d2c440891e83f719440108037003200ac14581fb069621b443f87990f36435405041fba67a02ce01b801900560084328828b016626ac04a808f254621b405087991e4102ce3288021006e0064015828b01a626ac47b83e1137602ca0ddc72f199105a613980d901fb4fcc02940dd84e6014a03dc5cd1025014e39792ea806f008401b941901ba17e402983a1171e37b435f807b1792175417d407b8042037402983a11bda00dc2fc807b01fa25442028bcd02d22f5207ec02100a60e845c786bf01ba37b401b85f928321cfc3b58bcb0af6237c2e58bcc80a700dc02980dd0bf201ec30794190e7e1dac010872f14fe24f449c8a6b1dda1afc13780fd03762a7c2ea8a97145e49ec43e85270a3e1c1c1098aa283772544202820b24f503f60108a7f0d7e17e4a0c873f0eba03f497e825481fb29fc535826f0d7e3bb43b5834b0ca217640dd856f01fa38bc11083890e36234c9578405113a0e620ddca7f0d7e1cfc3b5820b11bd05a62e5831681fb21b4050878f09e6125206ec03700a650641a580210ca21f1443f8c7304d6049402d822101ba1d6c1c283cb01fa0e845e48bcd0b02008a07ed419153e2a8c2848299078e506439f872f05da2aaa06ec0210eba4bf41c48f3b0eb2241446780dd07422f245e58bd30c7e257206eca7f14d63f74554407b806e50643b5802100f617e406e89051e7603f41d08583179d03f653f8aa514d63bb455585d1169d037639780dd07422e3c5088bce81bb1cbc53f8a11154901ee06e875b006e014ca0c834b004219443e2887f18e6049402d8221070a0f2c03d8f3b1242241443b8897074203ee5e48eef1799037601b94190ed6008439782691e762414486876701ba17e407d86bf28d24ff45e740fb989231344a58a7e81bb00dc029941904d23cec48288970e7e0d2c3e2887f18e609ac09293f11b75036635f930c80a74cf401bc0530042194406c89bb058620141f080fd0042036402989bb07964a8c01b80dd02d21afc57f8c4d18b230ec07d8c4a82d34a8c5a682c30ca220144dd929f059a0edc0b4856f052505a6517883b04de316206ec0dd0d7e2e3a06ec037254633346f682c313761cec06e886d123e0e2c3c3929f024a04dc9b681690e8215bc7ef845d0e2105a63ad864b0552295a06ec65104d606ec11040d98042014c01b82a526da03647b081fb037a49b435f887d0c7e0d3206cc0d9054a014c2cb823d099a0694279808102d203721a6c06b14e90a960108053006e519c3ae94530b9a15f40de926d0d7e0a92133d3070ed90366328802100a600dc3ae80d90512134c25f94670142165c11e85d30812068489a81250e7e0d343d141bb907615bc171403790c64a5c0dd80370141014e13381b525460084029838d0ef21afc6238c4918b22bfc2838573189630ec3b085f527d50e361338053036a4a8c010872f04aa3474540876b057207ec24586630d9e15cc62494c51b410ae65e48573179509560108761120a0ae40fd825485732f246f68aef17b61daca4d40b3836a4a8c1a58021007e1d844828903112e48ec15c87790d7e311c6268c4918b2207c2f880b3024a23141b7822312290ae63b0890500420e345a6825585721cbc1378c3b04aa2bfa1c6cded199a0d6e46f8a2f13cd099e029946b12da00843a1875d037a099a152d2ab1075) (ReplayFast.packedGroup 6 0x176c0298ddb282e088c08e86b1133904762ea812d0e5e0a4c27484050ed204f2029c5d5025a1dac00c80210d6e4a1c02940fd81fa008400c8b451fe244d43b580c70e5e04746ed80eb0b3e101426986bd0bae1a3493d94d104e2306208ec0c70bb202442d5802100322d147f8876b0e5e1adc08e84d30bae04ac02993f324f904ae00c8021250d04762ec85ab083a218c95784f3025e36cc63c850508e6172c3f140fd80420064063809101fa16ac62b86bf168a3fc489a876b023a1afc89a876b0bb2167c0958168827b076c04b86008257175c26940fd8042006462b9347168a44d43b580c701221cbc59d886709a6176c2d580190042315c35f8b451fe203f408ecd95025a175406e40fd8d7e006401082f902d1031e00c8021195a0064a29802122b626745ec827127fe4f1204ace7d0e5e2be45e18c231806307c60486b10abd024e616934a81230064a26407b8d7a06ea033c4730f3d00663aa8067005601ec1a580190d1610aa00cc07b0032019c3aa86511e360d2c04987550f161e3c4058419100a0e1203dc69700ce006403d86511456394c3f4809104ce1a3c0de8496812316bc00c407b8ca2019c51580191ca6034c065872f0b4e08043c6878f0f4e421c52a88730682236c4c489dd00f64cbc273870f0a4609c49e28a0680f71944515896312c2075c0b4401980ce00643aa811c80331d5478a807b0ca2019c51580cb00322e24069808f0052024404a815904922f8422580c7058a24ea04ac07b00ce0354069865101fa02542a186090255025603380fd00f619440658019171203540698095012218143f8812b0d160f8420b412b9456032c04a808f01261fa47ca834108c626d4770832f216616dc8d7407b92d6019e3aa8f1500cd01de1a584ab078a10ac13c886c80cf01dc133806680ef019c03b807b049e0f14436805b04f220443e28f43263d01de033826700ee019c997814500da4ce203bc44f00ce01dc3d3812b0402099a095c0670b8a03f607e8bcc80ef019c2e680770256364c6cb836d0d1e363a095c4b100cd01de03380770ba217142e7812b06060514347806d1bfa11f41b68df8825717442e28af5028a01b457440778d1e01da07ecca107362a8a03bcf9502a6019c2e6877900f61d5407e92950f161e3c03b85c30ca204f41c4812981f2095c717828c81fb019c2e687790b4601de6c780771791019e03d80670eaa04a2033c6970d1e019c6e08db9179e0db46de40678eaa019c2d792950f161a3c34b807b01fa04ac6e9875500f6019c2d786970d1e4a543c580fd0256329c3b5875500f6019c2d786970d1e4a543c580fd025614743288dcf0d6e058403c809f042e35f472381bb88120a4a0b0c6b70ed6367c28385710be228841818e470e5e0a4c21d8821080a41dc6be412b82560ca431f812b068e09c428e86510ed60db40b08da300f2027c10b8d811bd20bea0b0c7470ed618fc283857102c21dec1ae89251f0105863a3876b0c7e21f41ac81ba82572f4c5ed851d0ca22f5c0958079013e095410b84e3178d03f6033868f02c203f4653806702c203f434b8329995e0db465540fd8eaa16bc94a87810d1e1a5c07e82d31b26365c1b68d8e81fb09c43aa85af252a1e3434786970652374c6c78dcf0ed61adc72380fd24f50ca634b83ab0652364c1b68d968757369c6d1836d8d6e01da194c63f0d2e0ca41a3cddd0d6e23f433189c91a910ca634b876b0be22acc1a383b506c20d6419492d8868f18fc138869710fa1af46c08d4500da3d0c1a381250653141423b41618eaa019c2d792950f021a3c0b082d3179105863478bd30d2e1a3c095cbcb17ae2f6c35b836d05d9019e3aa806700f604a61e2886d04f20d2c347842a80cf194434b8fb31f2a019c0a980770d1e04a203bc74709be23c437082c10e89019e03d8077173a019c34b86511f66054c347876b073609c4554863f1f9a21f2033c44f0d2e3e543288fb305c20dd45e4815300ce1a3c5e9406794d625944b4857f0256019c1af832880cf1d1c31f876b0e5e12341498aed10fa3b2c2a8840b080e142c033866a80ef01ec3aa81610696093c03b80330b46104c94a878d131905863aa86510d2e168c94a8fb31f2a054c3c6868f027a058409487470756137c16093ac82c3168c3aa92950f1a04f40a9876b0d1e1e0434b86511f6605847f288e9080a18f4013892282c319447d9844f0e5e05841b6cb9d06be12520b0c1530ed6129c4928bcb272a2f4a0a9cbdb287632ba094caa90736329a03dc1290d2e1a3c1b681532546111c6668b63161e0ff403d415386da1d5409485af252a1e0434b868f02c2054c2588e2b07fa363c2e68db889632f242e68bce82a704a43aa86970d1e16bc94a878106da05840a9865105120cf41698779092a12c419791ad096a0ff46dc44b58c36184430c917b235e49ac8d544b19b7a173c2e88d811dfa2d0a24acbdb17962f3c5e98ceb27290586a3d82d3189a315462c8c51189212d45c741538ca205842e2815286db1d5409485af252a1e3c34786970ca212c424a81bd069620141c441bd899a06f432882890d7e0cf41b684bf0ed63d942768bda897f1afc93d887d0c7e329c6e78bd301ba0cbc29391ac892b1d5409485af252a1e3c34b868f092e0d2c436826b092912c63aa81290b5e4a543c68697067a1a3c32884470512))))) (q (q (q (ReplayFast.packedGroup 6 0xda43e988e915064b94131838525f651e49a983991fce42540c98a78809b008400c8c5704de014c1a5891f0c4e0ab40268385009e51e406b4047806e0064029873b0042194402387c5176a0f1c639807704d6049438b805107ba375c6c18d9525fa196a023c037008e00640108053024a0d2c39d807b078a21b413c842b0e2e014436383dd07b64c5c6eb8d83085a365203dc0190042014c73e834b0e761944183811b0d321eac03d886d1a1a09ac02d85d9063e08841c487170bee0f7406486ef0dca1a8a064caf918320b3c5f5407b8ca2008400c80530d32315c1b48bd904de01ec31382ad009a017402a860101d501ee32880c90d310136010801918ae09bc1c192fb28f22e2406b4047806e014c1a58019004219441b782df049e09ac3cd8c570d7e01ec6eb94c5119e23bc048804701d613e4479804c81d7375c563839f278902466ed8b3b0dc101ee60f890f178501a660182a717f501361c182cd253e3382023c04704ae29941c440478516017c075403780a6013412783c510da09fc13c80470b0a00dc2b589bb116e112494f89c4806f00dc3468053009a0f14436824f008e09ac0928019004201a42a28dd71ebe235438588cd0b661ac45578d951b7e377c6e8857f041a1d1c4e7865b0496195a034c053009a0f144368279049e0acc023c0470d1a00da023c053009a093c09280190042011c951814b1b7e36945a28d951a8e207c44a87091b65011e029804d078a21b413c827f049e049401b834b003200842158717008e073c034822b078a1cec2f186ed061101a6029824f024a0f14436826b0042006403486511cfa2b1c04893c5153236447318ea112f23a2a023c053009a0f144368279069610ac38b8037003200843e2872f1cfa2b1c02387790215011e13583c5278a011c35e8d8325a611aa023c72f008e232c43e404d806e1a3400c8053009a4a8c010807b023a09ac183811e823b09ac951834b0ca2052c16f879b0242028e5cd80dc80f70064029804d2546008447b8075060e0472026c01900a60d2c0108651009a1d6c03d87c5176a31cc135814d04420e141e58e7d00d2046c33493c51d7221f47508925069101ee00c802100f609ac18380a2823f01d473e811e82430c1c73e9325023f4f1462b86bf10fa18fc74d407b80320084183804d00a60d2c436891f0f0e01ec08f8075023b2f6462b826f16e101ee029891f024a00640108e7d060e047403a8bd918ae1afc137887d0e0a18fc03d411d803200840298e7d10da1e1c183804d06961944474863d02362f6462b826f264a21f2026c01900a60084328804d0f8a2ed4639835104d604943ac8c570d7e01a473e86690121013600c80210e5e0c1c62b86bf1cfa0132085c773008e2782026caaf008f36fc6ef8da509ea4c942bc8d50806f014c1a580190ca200dc085804d176a31cc02d811d06961cec5da86b307ca09e41e3854506ea097c33290cd08921e0c16b8047049a0a5421c887b18de094c11686750c59047632882212461042e08583c50ad621b428b81b9116d042e4dd82c306961cec4028787253e0b3434c82a9219a19f45b38f910715013601b8053009a093c1e2886d04f20f5c159810a809b00dc029834b003200843288b3b067a047412f812104d610f402d83690266088432588ff1ace348c02682908243008400c805304be00dc08e834b10da1e643c3879b023e0484029834b25b9048632887cf1cfa0c1c3978075090e1f6c24685b306961cec86681250eb619c46498eb30efa375c1a680550a0a4b9c57691cf1571047e09f8ace823b008400c86510f9e0c1c029834b0e5e0dbc16f8e7d04d61e643cd869927de01d49e2927b09d21dfc59d86510f9e4b742028651141209ac2dd80571906473c059403780a60d2c00c80210ca200dc95187c5176a31cc2d881cf023a1acc34c875925ba0034301845505a21e441f88b51244d04761a887590d3100de02980370032008456383c510da09ac051d32516e101466ef8ddb17b20db46e8403780a60d2c328803701b2028c0288369018f201496e40518ca200dc06c80a300a60d2c06380dd00a24e9206ec22125b9031e029832301b1028e3ac865100320084029834b048a0e24006822100b6254a01bc33d0042006459d86510f9e0c1c029834b0e5e21b448f87990f0e1e6c73e812501b2028c97d929f26a603740a58137071601d411a816d091a121c01a850f07fe11544548899097247d40638ac31bae11e401b40dd923e4bec9a983cb024a21b43c3834b0e76091442d92dd1f420aa406e89bf009e16c40e78653212a24b206ec34b0e76216c3ac82a9137e2e62051c7590146014a06cc01904bd031e5b28abb1aa50246397887d090e1c1431f88991c7a2a1c296407b8a722bb471e40538032008450a805280d702dc0d340538042006465680190042031c029809129ba376c35b91350ed6036406e8d95023a134c2e9840900f6047c1af83611ba2197403588d518f21c2c2838574823b0f242d585dd047a02b43b284f303f204d40ff8ad281bb53746ed823d1dfa4a5c1bf84d318f206a46d9899d0bea048206cc0190042031c04894dd1bb61adc2d5876b0ca20a24633934718ae0cf459d91ad023a365414c80dd0a4e036208ecefd01fb066c16540538122031c0108019168a3fc489a876b01fa36542ea807b09a6) (q (ReplayFast.packedGroup 6 0xcf459d8ddb113e02d662b86bb04461dac5a28f61016a134c04d85d71dca139c43386eb03b60d8c65640c7a81e513205dcc851716219c70c407b808e00647c38e531b91011e00c807b06361a4c03d8047289a006418d809528a629cc06394670b9a02ea063c07b008e514ca26801906360254a3585770e861d84483872d016631042698f61136e4fe205dd26d14e61aeca29946b0aee44d49558a2e812b166c062828700c101ee02380191b921a4c0238095289a00646e480c7148e315c06284d30d8202eca298ddb09c601ea063c75b01c20262062c41f0d121b2439b875b0b3629a4143836a812b011c00c8dc901761a4c04a40bba8a6513499285cd1882365204ac04718ae376c63394530176291c6ca809509a632b427186bb18f215c41399134812b36545238c571bb61aeca2980c5195a00646e486c918ce31e46d985710bd20252062cd9518ae376c35d9453195a2d146338c79025a141c2b88e7d15d902ee0238c571bb61aec19e8b3b003237246339453289a31042d280b3168a134c035809b09c63b9477386e280d74e0c05a806a802739f4246923b002502ce2d28423017601b49e9821e813b3a846b8809d1d39008e0118daa814b396c5c38d6d081a39e204ec6430d49026653b8591050d01ce63a807280af015c98040958a121dbc74f88210f3e101461340839d221dac02e407b8db62cec6338e7d0dc5017e00c8dc880a73b7436f87010df64e3a023c01900a6011c34a93dc80a7006434a8db6808f1a54023801900f6388c02982890db60cf404180190b5e017a041c01917a101ee02380192806169c00c805305121b6c19e8bd100bf34fc6528dcb189e1ccc136876b065e1a3c25386e3235a205c6e1405d8d763afc9d440518be20142029c6db18f501463108cd11e9501360fd8dc2808f1a5400c8f86806f1ccc5d2402d8c8a0daa010c7310e6632f200cc02d0032008450a402d80a6194401b802d008e0c8416a88b6808f011c346801900a600dc0168047009a19441e2886d069616ac96e800d13ca0f840fb404d808e00b401b805300320084026868d0ca24a8c183834b1676031c328811b1cfa09ac951834b0e761e6c1b4805100ba0e7c328811b0e5e122c0d9927b278a02cc641405d9cfa168459888fb066d01463cd87870f1e1e64328843d0eb216ac0c18e7f09e620bc318815724ca4b5c2108874809b0064029802d2546008401b804706961cec436891f11ee0e2c3c3879b026e08d407b803507f60fd402f80950ca2046c26a8e7d060e1cbc59d833d06e2122c13781b3234e1a14059404780a600b4951803700320084026826b008e093c0a580d900a22b1c32881ed1cfa0172028c6c70f560f142ed85f70189011e0268053005a00dc00c873b0ca228240288369028e052c32886990f56011c36c950909ba134454285db086216aca1192f4808f194434c807b0bb60f7402393a680f71eac32884310b5613fc03d87970dea026419d407b89fe16ac3d5805f10d218c202fc5ab094101761cf927b10fa18fc70840518ca200640298037005a01341a582df0d3223cc3cd878f008e0c643c48a34809b00b401b801900a61944436891f078a1a643cd878f008e0c6436c84dd09a22a12023c8a1282d00b601b805306961cec328802d008e013402886b30a2e43342248e810f0217744a180a480a331cc0a68bb506960372026c047005a00dc02981ab008e00b401b80530696006439d80210ca2013468683b70f321e1c3cd90cd00a209ac4be805d00ae017c06b405d869616ec96e4051804200640298651069600dc0168047009a343462b873b0f0e43343cd8799076e247c028805500ba2f648e78dd704de2a2a028c02d00a619441a58037008e0134686891f0c4e1e1c39d87eb00a25222026c7590696176478088e50a223c242c587810f0e1f4c4368a090442158c0414047805a1d6401b80530032008432880470f8a2ed4639813b029a0d441358279024a00d498b8dd7031e3654a05807a808f00b43ac8053069600640108047078a4b74436800d013a0e1c02681f3059a4a7c0fa82d102ee1f52026c05306961d641e2824f10da09fc02692dc813b014c02383c510da09fc1a5802d25ba0aa44648036808f006401080531cfa00b43ac803706961cec3288c57060e046c0238d0d0f321e1c0348dd704de365404e843d0712039411080570462032206bcd951bae473c064ced31b050276010801900a639f41838651023601a462b826f069634343cd8799123e049496e815500a2015402e8d951bae135498b91cf00f70c5c6c1406994f201a457c405180a6247c328834b1a1a1e1c3ac804d8e762e62023c02d00a60d2c3288047254221b496e81510441011e01b802d0eb2014c1a5873b0ca21e1c972804706d210f41c480e50cdd011e1a5873b123e027442d89be805b00dc0298047005a1f145da83c718e6053409283d70eb6014c1a580190e760084328869904420e146eb8d952716194441e83dd0a0a10b46c1402d80a6011c3ad834b0e76194401683d71a1a1e1c0268a09111223cc70f404d804200643ad804d17b100b60298037008e0064010807b005a014203dc037008e162c78485111e021764029875b0ca201ec4368a0916f608842b187810fa6020a03dc0210032014c01b804718ae162c7848f010bb21d6c1a5878f0f0e) (ReplayFast.packedGroup 6 0x372c0118d8c80f300644c88dc91b96367445d8d8c80ef00640308cdb00d620b46e481b507022cf46c685d51126237a035c04500c201441a588f702960b7c127878f0f3601ac2d088f3290252cc713891707c101ae00c882d1962372459e8db71b3a174444980aa80c301143aa837d00a2111c3aa85af252a1e043c792a110da051c504926f16f5014600c805100bf19b46e4405186961cec3aa8077009a10ac174838910da098c3c787870a661caa026c34b08fd011e5c28d6b1cee2dbc4c181af22c5011600c8047009a0144729809f0e6e16ac0228277047a5374620913509a6036406f86b90ba61a2406e80610e8e017c0d2807900fe1b9a030c04d00a2394c00c809f008a310406f80eb008e44d43a4827709a6174ca6e80d90d72291c11e80dd015201ac4b68d6107263ea202fce531882291c11e82770cc202a4030806a808b014402680470032394c04f86cb0e6e1a2402f8015016603144a8807906d60114a0382830472090439183ee818b1a4c365841f0192252202fc04d00a2394c06284d301d603743a680470032027c89a80f701b2038435c805f148e037c2e980c7132602a610980a90ffd031e02680511ca6011c00c809f00be134c07b80d901ba088c06f85d3148e1ae43b58993018e084c10484e909362d1457e8b5a80bf01e402f88d281ef01340288e5300321a4c04f40e1809a014472980eb01ba03142699135080a006404f8423018e0362064c8c70cc203f2063c6b901be174c2838a470ed6264c104848711322bf429740c5809a014472980eb009a01447298019013e16ac02389d301be141c6b28473226a03142fa80c8818b44d406e8f4b124a22ac37880c881671c64534409f86363722028c0c7009b0144059875b008e027c3658737009a1a242cd8a6901c201e41b5940705060312070c59b0d261a2436583c90cc21144a5a80f91c3d025604a886e80a30144344809e80a302cc04f804d0d2a3104349945301d6037407b80df01b2173407080510796027c34a80b3009a310406f80f701d6514c0238d570aba44d2070c047013e038436583330705038604f869528a602cc0268c4101be173434980d901ee0382028c4d309c6014489a40fd900e0c72059d44d0d2a027e0268047003202cc18d8db71f0e37242ce86970d1e4f746e1809f1b961d1c10b82111af62ce41e584e310a502ce00c80b306361a3c6e440b3809a011c00c831b1b6e3e1c6ce8dc31b924f746e593950be22494494892b112e1f1c3b383ed1af63bf46c685cd0ae2422440f404d809a1a4c05940eba8d63692059c047009a1b2c059864904f601e434486950dfe107c22f9453289a0364269894909c6201c46383131d6a03aa059c04d0d1202ca06fd4671b2903269fc8db281670324023804d0d961cdc059875b280e166c53487290e460d4ca5a82d308ba12040d140b3809a1a5406f80b301ef514c2df94f31b4903ae03081cd17b102ce026869501be44d405980dd01b226743578a370166291ca298da51fe207ea070c69501ba107c26986b909c644d46b080511b49037e064804d0d2a0364a2980470b4a274c26986b909c644d4080941f251d037653a8dd081b329cc6ed406380c6237206bc2ad01bd0326a268695009903160a0869e81331cdc392871f0c8e026205ac1c3033902ce1ce8074814b17b421340998eb6220c4234095855a025203cc6cb0c9209ec1b5405f8e4a2924408404d8032013418d92c6809b011c00c804d06363e1c6e48ed70f1a24443c5868f00f1013600c831b00be006456c868f1b3a36dc4d3882d009a008404c80b2809b1d5400c8f870b5e4a543c7878d0f161a3c02381291db202d400c860315b236dc0e2804d0e66333c58a80c3192e06bc7a2404d803220b43478d9d134e139c387804d014902d600c80988167129c4928dc3272a372a04ccea71b8d02563ad8ed880d70e348ad8c98808f00640358099008e025418d4047808e006403586930635011e035946b0e86006418d8099008e16ac059923d016a310411e946712da174c2838ec3024a068205ac06b01660264023926d14e61aec3ae91351ec251ac05a896d14ce28ba05acf6100320c6c03085ab0e5a17644c5842327a60c349fc8c3d0bca478a059c099008e16ac035801906361d74279889f01662b4c4b685e71f5244d204dc5d90b422e5c408841b066101ee2ac889480d701ac03d804701360bd473e8c67289a315ca6e8597050e08f494b8b3b1bb606946d981a1148e365435d804f0a12171c09281351186139c385852f080a0dac7328326813701ac03d80470132394ca6e8c6718ae2cec6ed86bb013603f42698a471b2a174c3448e53226a1daca6e8ddb016a179c7328296816b1dac253892512e1026e02380991ca6315c035807b29ba376c35d8da518ce026c5238d950a0e13cc14b8d650bce11cc6d985c70f3d026e2ee8145085252ca04cc0c7008d01ae03d868900f61a4c03d8737008e031c064875b14d202642cb8e53168a44d462b833d1676376c06284d3016a01ac04d81a503423ba4027943f02b50326023807b018e394c0648693226a1dac5a28c571ec20cf459d8ddb0d76035c270889f09a63f4c04d85d71dca1b8a06bcc571bb61aec59d833d226a507c5a28f61113e134c04d85d70b5618e403585e71dca1ffa064c07b008e031c7298693226a))) (q (ReplayFast.packedGroup 6 0x35406980cb1ea2202c1c1400f8bc24542003c0450696001c3ad800f00461c8438f94a5005a1a24009402d93760b0c154929f16ce11244e24023801e1a24003804506961cec00790cd002626ec16182a916ce0dbc00693a4802700b4007c007008a004c0078f07116e26ec324886d0f320dac16684670975003e02280070026008c3ad834b001e1e1c436805b008e1a4c01f40479712003497d8384807f1b44316400f808a004c003803f0d26003a01fc02300b600fa007c045000e004c035833d004621b45da800f0f321e6c0238c5716764544313809506d60b7436880992362475c02a82eb2169011e34a8012807f0264421402386961cec1b782df04fa0a143c380990435004e003804508660064022805f000e1d6c78b878f05b1001e009868d000d004e0038689008a001c1a592dd008a008c951803f029604940098079026e001c023856b00660f14436875906961cec006804d13ca110440a84710cea0fcc031404da546052c09285ab00f1011e0228023007e052c09292a3000e0d2c009807925ba011409b8007028e192c0a592a30eb20d2c39d8019055220141108b670f321e1c0c189cd07ee0fc47d0935304620284023403f808a001c1a592dd008a008c9518013007e01341a582df0f0e093c1b7843d000e1d6439d800d01ca2b340c185ab102a1112026c019049e20b465889911b9227ac63d804c807f0114011824f06960dbc00382df0f36028a016c0190d1e017a011c01900be004e3478007808a001c95180130d260142009c013008a001c9518bb506960ba43aa87c525fa2ed4951834b18e60ba439e87c50ec2241444b9419024a246c07d4013808a001c95180510d26011400392a3176a0d2c17487550f8a4bf4022800725462ed41a58c7302760ba43aa8051112201ac13e83c70f8a197c4378c571bb61aec59d833d0e321c6c00985dd0bee1b4404891fd11de11bc317845911c240ec8c38403031a11cc57089cf15c9004e2d884550c0647ea003c0230d26008c022802d000e01ac135803f0026015c9458eab0e5a04940308d1d0ed60ae423d8bbf061615cc6248415166d018694580710ec2241444b81c080af018402280131d56008c035802d007e4b140038369050a09f40a588c906e617e4a0c82690f5a175c02b86ad123601a202bc14b04d250641a5842b0bee14dc02b401380461a4c022802300d6018401f802d258a001c142827d00262f64035826b1cfa2cec03f401396760cf428d8307024a052c4648c57048a4c840b280130c0611547d34071a5163adc5898a2f1b2d01a66f6835a80af180c122876b0bf2175c3d089cd14fa2b9c3608070807f001c022802d00460494030806b012e01a47558057113e00fc3b08905112e01da02bceab083e1b241b48285024a0d2c22189670d26506402b8d65046213cc8ea840f08e215bc479838307961fba02bc5f90b62073c12287ad0ec217dc48285c3112e180c0e08acb00ae103c5734069812e008c003804500c201ac034889f0d260cf459d86d10c0611548ff4069883e01ac73e86c9024a1a4c19e830718ae2cec6ed86bb00d2365403a8d65046213cc8ea840f08e215bc26a887080eb1cc435d85b1039e01d412280830b723ec48c2409780461b240038045005a0da4142827d00c20d2c46485df08561a4c3d685f680ef1e849b68b4d0e8207046c886b5188d015e1228115169a2a7ca4c8aa0805b001c0228061004601ac1a5873b10da003c1db87990f1e1e1c3cd805700ee00b41cf8097028e04dc34985ab11860cf459d851b06d61bfc4c089e50bce0434395873d0da23eac3ff809c812f00b40078e7d10da1e641db806b0c4e191462b86930dfe02ac19e82ad073101de0038045004601ac02b80b700c2003c73e886d0f320edc990802d18ae2f6403b8147026e230c1b586930dfe117c19e8b3b0a3625bc1cc848b1a8e3ad40d98fe71bae0b147b84077824a19140e78d951b060dac3608774805b21b43cc84230059015e022802310da1e643228a40800f0114030802300d60d2c1b787a104d609f4142800700ae026c03b8693012e1cb40da928b013e317449a8d1d177e1dac185857318922cdc20a8d74813f06d45bf8ad70572237a04bc26b015101fe6ca87310176360c5a2841518ad01de035889e80af001c022834b00460dbc142827d00c201fc04b869306960b7c3cd878f0f320dbc03580b3283201dc20f805680ef1dac97e83730f4201dc04f86b90d820e8454440b384d619840548057846213cc02b863a812f20441ea407f800e0114011806100fe1a4c04b40ab97d61b0403440978ade0d2c16f879b0f1e0dbc135806b0f42198423480970f62027c054941925160e845178ae3155902a662b8e7d1676360c6ca873110ce2d1204bc26b0f42025c02b86370bce02a47d494188153315c59d8e1501221f6417b409f8f422dfc56b807700d101fe00380450696008c1b7828504fa232203bc5f914fa175c1b94007808a008c003834b06de09f406b80b4809b06d446f4007808a0d2c011836f050a01840358077009a1cf40e785b10d260cf404f838307964bec5c4867f000e01fa04fc7a1001a001c9b68607169a237c557407fa9c629ec5368a71100629ba03bc34b06de0a1413e8423019901ae1e2828110d9018634a8023808a0064030806b00ee093c0928dc90702) (q (ReplayFast.packedGroup 6 0x6c08c81fe803717743d485a90c6a140479c8799117a2cb400d81fe8097026c2d490910d2e028402580a903ca11b406440a98b521a3c30781c9015207c407a8827165a007c30580bd011202348b990d922aa00ec80740c9833e3f0449e40a98112021c03282a12109012e34b90910f521cd404480870096078403286d52109028684885dd0f521cd4044808701164dbc3188535047e012c0f0907d0932421204dc4f30f5e005c49e408fa2ba02a2020c017128900d6279892e8053026c9cd4017800e05ac0644015802e00540414017802e163428887531d59005e00a8fe50f1a3c5c0414015802a3f943c683e30a2220740484015802e104c2888b03002a00ac014814b07b100a62c685111d5a1d4c0484015a52e218c00b80a10826108c202858d000e144439c80151e022cac527813906aa3c0c081808e802b4a5c43180170142104c21180150052334c084834f210e38fc9b689931dae033a014c0170a222c0c94b8863002a1e5c16b8314802f001c020801708261444581858d0e7200a412d80350292047c0d14029a52e163401481390246045c9788fdf042a114c0cf40298ea6001c020801708261444581803504f2024200bc413084610142c688630a2200ac01480d31e06048400b81028243144439c88892782293c1aa41038ea6289c5288a4503962962067ccdf02060d3c5138a5d14960cac067404190c6001c3c28fe51d260102047c02b011e193c361872a823f114c23283a6823b18fc3ab41018a8a04442f881008237115c5604113882200c42f187bb081e128a086c49306be1dac04d80aa8217170c1988266806f1cbc01b41018bd22dda024c527009216242a087f681ff2ab41ca8d0681fb03f415d82bf200103f67ff82c7223103ee3978a9c81f34d543c68f1681ef172428685f51eea3d2c49288cf115612443f640f3800e5102078c007002d03ae00384c681cb001c2da40e3800e07ba070c00707d1037e003937a81bb29cc67340af80aa02ba06cc5d31395035e2d6884b26dd033e2718a30819b2f3c003937919fd032e1978bda8133169c04c40c9872251041ca8c8a818f168c2d2808280a70a6c36f805311e21be43a740c58c8e0daa053c007014d02ce39d87350121027e0038d0880f702ac42c83b080871cbc93d84e7124609ac3858f0e807b50cca14885c805f00bc1ef800d0caa2eb2017c3df001a010c33f802f007a19544038697002e3422017c00d07be010c017822300f640a40c681a5000901ee1bb8115034a2a52021c12506ae0f7c0068823009e19544de8d0b1382010c07f8b8902d6050c0a58c3719f201ec8e1918b22620adc10191b327ca4d0c22e846d27be42e49019209064a038c04f407b808603fc411807b27be465a03dc00d009e010c07f8b89028601ec05980e301e211b48e590c7056e4d0c8da40b387be003432a8ce91a160f441e7804f01fe2e240a58cf9028630dc0b589c1137a04941ab809f01fe11b49ef922a813f13043d9933b0166215499b83a308ce22ec42b913c80f7027c078807b08ba450204fc45d08da486a03dc3df001a19546748d0b07a20f3c027804301fe2e240a58cf9028630dc0b589c1137a04941ab80b300f60f7c0068655186e342c1ab809f002e0e8a04fc8550f7e31d440d8167013e08ca03dc16b09863ea41d18d0910aa1a3c63a8d03114a059c03d811280870f7c00686551382342c4de8ce9104604941ab846d00860f3c1e880c52372472c8bf912301e605dc54a8143029630dc67c80b3098211748e440c5938226f4092835705760adc8c2912b23ee46b40bb80f106ce2a5441b814b186e33e405984c108ba47c2059c17714721ecc45d88550745010e8e182bb23dd00f68bf82bf202d00be8e182bf2079003605d92bf001a4b4490583df0aaa020c0b5937b25b6032c2da8043207a00f4155801d005600bc01982611d9a0f147bf9429114202cc763403d807a476412891ef28ca09d4a934043a416003496883df0aaa010ca3282ab12c200740198ecd078a2e3a021c2ab01fe0074015803306760f14766400da5a202ec90583df001a4afc15580cb003a00ac017803304c20b1476683c51efe50a419d833f114202cc07f8042801b02ec1ef80c9018e0b0406580bb07be0034062903c819703148d940c787be031a064c0bb07be0b1c063d1ef018b005c88a40bf8c2e377205dc68f056100462a78e5900221f3201dc03b017e4da40e340119ade31d421a801102c502de259812f270502ce43f81be81571cbc35b848c80ef01dc556407980f22aa2054d015256d028e00385ee80af015c1f3409d8a96027204fc5f123a63e0204ecf4710f214f42c340218e5e0082049c093185a2c6204dc74b2476154475183770cd502660a580130fcd025e8db82bf2069025600383de80271ca438d801305bd0246003920a8107001c56a407f88de05dc0c8913080f32cfc1148db880ef2d0c1148dbc80b31784a0281d50a2a0162035c06b091e396a03ac6b7156d01c61058f4a80bb0f0c02e404187be0102035c48f1049018e0318a7e80d3364c1978c4680c70cbc55640618c2a44a202fc17902e9015e11384c480a3033c1a0404d895a18ea023cb011b45011620083ae807f1cbc3988bf4805b204419a4019975a057c5e540138f1e4a52003c0070032004c34489fc8047255c52c4013800e) (ReplayFast.packedGroup 6 0x4b6c41b83ad04d60d0c88a868d1ba20abc14d863f21c601246d2859b2386149c29090408093141c2f885fc808b1a5c0168397168a351c34b802d072e36fc6ef82a30035010601683971bbe37946a3801b05462d1201ec02d072e00c434b8cac805b00b4078809e80770f1419e40358b4e02640a5871b0e3a3392018c0df071e00b60038d0b0d1e340c00386970d2a341c1b68d00804717b42fa8d248037001c67e8db5072e36cc34b868f1b6236b41b686951b55004660e84b7002249544d1895f148a289c01189de8023108c00d8151027e0044461851310920dac3cc8ecc8037108c00d828504fa031c016401b8dd2041a008c42300172074041400387860472000c001000e27041cb8968800300040018a0a8003284c000869513f500060088a1900161dfc000898f0ed60f0c00d85cb13e1002e4b480110002263c1e1808701161aec19782f28003286400089f70112023400588e70e1e27c446885c114261ea44f483e313dd002e509808d011600c450286a70d56002c5194031940a284c046808b0d5600d2000c00112b200c41de89d4806b1a1c5004031943200c4044808d135227c446b88b30f4a1652018c5d10112023404383c5143227c446b88b30ed2076409292a113820a8c4ea40258e5e293200dc72f14590046000895880071a5c50940019426000c0038001011202344c789d5143227dc4e083bb0fea217c38788d713e1002e3458a008003023400880870002431400d800100220194012808d010e2a4485b8031001616642b2400b8a8a0234043907500161a5c369400b8172030404680870cca1a04005909a80630004043808d0022006c83a8025218627bc2ab854d217a43043398065010e023477883c90da62cbc2d7845b03ce2b440b78fec803700040088065011a021c04590a301b6074a008c01109ae00d400d4011804a000401d8f33010e022c77180850022270c02080308023022c0438f3320d642a47718485002200f4187404187924f440284031a56e0ce40188119100e1d941d7401b8002006a01dd421006b023c0008089010e4212012c00124e6009406d821d0432019449386030b3201ba012c0011f3a1824043808d09ba431200dc087011642aa000c0010de602b400d87a7110e286434889e3004a1af44fd402593f6099c044808d010e009451f8d8b11a2102454d402593e20224046808711ae22bc333849f081227a2000c0010f4e006e056808d010e27dc00d8885141624244f1401b93e222a4044808d11ae2862008c4850e6a1d4c3ef856d008a036c7cf40098aaa4622000c1df03c607a405683c90e6a0724008879d062200042d1826705b60602000c3050002002413388450301002674983368003023404590e7230247940c280010302186c51185c9147d0006046808b21ce02e40048001017a0d5c4ca4003839202e400480bd01120234045860f0f52177400183c90022424400d8305004a458c0f181df21ce46042d491e50c76061401d822f2062206c23087b50f72477200dc7350f5200447f585dd006a006a01ec55713dd006e34d87a9003500d62d480250f52177401a86350c6208dc45c808d010e431201ac087011a009403283c900224244180909305fa42c4170803d216e021c046803527aa426a01ac60f0392023404382b5006a03bc845403d8e6a13ac9d0875504c900d6032821d011a021c11f84992189009600887350f523fac2ee801ba0164e7c55e4011811a021c04586f300223b8c0478ef080231bcca3a939905ae1bcc046808b1e3a3e4c40782251f31000e3d4808d010e022c00186f327463b8c7c993990f86089479e40038022006c1e3867b0bba1ea434785a9004a00d46f180490006209c0ef863a8007177466a808d010e022c0fe8003047e081402090a31fda3ad401e8189213642c415e893080931ea475d89808083023404390c11d760fcc91b8630806b006c3478025140216a41e38011254219ec1ab85dd0c1e0724043803503fa000c11e804100924f348654049810e022c024909f20e23e840b9909912620a6c49b404983160122020c08d010e42ec860907502e6012201ac5a9039202e40048089011603d402081df006a0a3c86b916522c204c480640418b5217749b78085165a52bc00f8d7e806b02e40048089011a012a012c5a90d1e004400d83c70cf61ea40e480b90012022404684f3006a31b43d780250082077c254840f009745cc80790d9026245b2020c4b32512044c93a40258d8a1b440468087094a12bc8624011803619ec3d480250b5200440208035094a07740324025804a006a020c5dd03d60132012c1430bba1ea434785a917060044279803518da14d423881dd035a046c26c8065087e20aa008c7a90b5217740a18b83029a04ec012801103ba07fc31a4025899223b2008c0b90002030405e8089010e01948418fe320ca12140be801120fd006e2ee87a90b52026c025818100364dbc3d786310a6a08fc0208795035a01940128ebb1e9a234c8a540418bba16a49b7823f0f5218c402081d513c6174c02c40418b5202340438eb11d76000c86085250082287402cc5c9145101063cc85a900b1006e025809b0bba1ea428084ef003608dc11e862b014201044c0866e8083012c0c0809b003608f44f185d3008102863ca81ad0912019200dc5010b5217743d486351e72)))) (q (q (ReplayFast.packedGroup 6 0x142f6801b00d6081c2f48ec10e5e1adc0d88d58800b0f7c1228013000a00e41e682290af24652009c2452312463427089971d8201dc009807880830f7c1228d3d147a01048c689971d8201dca718ab300f101060188ad10036017c0d7807f22a500f601d8bc10046053c01a85a30bbe218c30194150f5213cc1214023804600ec7a1871b1e29008e01d8023083a4aa4012402380763d0c282869717821a5400388630d1e00f4018876f139a264c02080c300d6081c1078733015618fc03a8f0d04e2008c5dd404187be180c0008555184245aa01ec53116220e3c0eb403b810601b40a58090806700042aa403180022f32016c00117ad00ae611826f1d31009600080f2803b0004535401b820204440528b6c802717b47ba400d80022f22001cddd01963162000c003008a000400392bf297e0aaa001c0070002011439d878700061ca438e8f548007000400382ab008a001c000802d072e095c1b78003222a000400380ba8007000412b800d008a0f1400383df0006006c016839705621a3c59d8628801b01141e2801302960f1c3cd800700020f7c00192d1003600b41cb882303324e0c006802505ce0de448e801c804b315c62a80d70f96313200ec003000e000496891d10582467a009c00700024b441ef8003003600b41ca800514fe018c8d291d1058a3be4207903480070114000801b000e4afc155801d005600cc01d8ecc80030254016839700620004656868f005a00c40008caf003632ac1cb8cad194e0db434a8ca4800300940018001005a00f432a8025000e00d40d1846700260ddc1bc8e6d219e149c88e4013805a000401e81a30086117423a80250026158438e85690d1e010423380350caa011c88d90e3237e153c2938d86808f00b414d837b1ba6363c6dc855b1b3d010e0208001007a068c2338025006a00b432a801b067a012c021804705760dec8944047867a46dc87191bf0a4e01a2021c01b005a0ddc1bc80bf065e4462020c001004a006c016800728261c743a886950ac201041bb8f83294202fc1b6804c8083006c000802528261c742b0833d005a00f40d1845d08ea0bd423380350caa010444780611b0d010600d82bb008e153c88d40018002208c021403d80360004237803c804b00b41cb80070106377c0208d95004a15bc23785ab0b3636fc07591150ab9009601683970036376c0128dc90d6e01046ca87311bbe1d2c04180070092068c0a19115168a2b1c2ea89a0809300b432a801b004a0e5c6e480411b2a377c3a58001000e208c233911500a20f1416d826b298e375a012c02d072e006c0208d950002001c01286550092208c2338f67222a014619e8b3b111d01260008043803600f6403806e804b020c000819708de218401240018002020c001c6950d1e0212000c03d003600b41cb80b500021a5434480911bb6377c5a28dd116d6052c3b5829b067a315c59d8d951ef2175402e4001816a04940168397000602440a58d950086069432a845d0001010e01683971bbe001c2d5859b1b7e03ac88a8c8c800300f4016839700062d1405a8091029636542ea8147142a006c34c8dc90e5e377c3b58ddb0d6e15bc0d2846708da0004311803300f60122000c02d08ea00f41cb8b451b2a17546e4872f0036376c6ef836d0e961adc50780eb0a9e152c000837716f22062000c0012242446c88e910309820f4c5824003807a006c0168031000e1a3c2d78059034a195422e8475000632946e38dc31b9627f401a829b0ed603ec6c685d500ba313c03d80511b3a153c7c1911a800700b42d781a508ba11d432a803d0d1e016405a8125003600c40218cab1bba373c50680350ed618fc6c985d500ca368c028807b00063152032c5490ae203646de8f131b01010e01685af034a117423a86550d1e02d4092804301c6286c6e98035053618fc6cb804d00f601446d385490ae203646e08f131b09013600d802d067a3164197911906f246da021c02d0b5e069422e84750caa00f4347805900620db465380351b1e1754021806518a20b94026406586da00c465380351b1e280c2d781a501020f1403d80511b3e15c46dc80d71e261e5c55a82c900c901463a985170ad1010e02c836d005a363c2ea8031194e1d2c3b586b70e5e006c1cb8395000e0cac19e8051078a0574a5080651a820bfc1d480430dc62064309809c807b006c01880870d2a1a3c04280b5028632ac01e8cae810b006c0168395000e03fc0428ab0810f020c0488143016901be01680fd06f60de40374085954e0db4554407b80f60f147668279115901ee1e2827f1d4901be81282c7236d0196016876b06da363c6a085d5077a01ea02cc01b16862d1c59e836d167d013600d8dcd1b8a37541b68dd8809731343e58c5480930174a648c428083020c0a58437005a0e5c0208dbe808b006c0168397006232b46558caf0d2a1a3c01ecca506da329a012c01b067a00b41cb8007222a2cec04b401b807a00b41cb869701060114012801b1b2900960a58436803700b41cb8697008a020c012869d1a8e001c88a94dd168a041400d4025805a0e5c34b8083008a53745638d47007a001c88a8b450f5616ac6ef876b0d2637245278d9500360a940d781050fea179c3d28d5f004a360a022c693005a0e5c34b8dc90e5e00f46ef874b0ed6020c0038dbf0082365402283c70286) (q (ReplayFast.packedGroup 6 0x4345e9404380022f42020c63f0ed6129c10988f511b213842028793129900fea1e8145151900f61e08b9c8077035c02140398aa6010a01ad413008500ce6368042805f16bc02140298f52010a00ed29500850056021801b0002001c347801517a62eb45eb869517a21adc014401b8d2e010a00ac003007a2ea2009c2f50085003e3a387491b3d000e00380430002003c0098a6b0006002c1338695002a050c00d8bdb0016000401f8bbd175a5324577401b8086003c34a8001002629ac2ce8553085d0056021800f0002004c535868f0d2a16742a98bd71dae1e3c00a82db04d62f6c5e9832d17a1004e02183df001e002c0008015000605ac00680130afe006c7b682450b32462a00dc043001e16641e3800302d6004c007800b001a15fc1ef8015005e00e416d400f87be003a00cc68f0085003e02180bb0086000400c8a6b002a003c02080430036088c000801914d600d400a80030065006e0218015003200045358035001e007400d8bef007601062d7913080770054868856f0a4e068c233912c8037010c00a8019000229ac01a800f003600ac2ad800c805700045ed401d8086003c00a91050002006453580350006050c0cb8a8d005e007402186970d1e1b5c792401b8002000c5e7400f801e010c000801914d600d400a800306ae088c00d802b006715bc0d0812500662f3a015c02b008500ce5ed800d191a008a00dc00117662edc5dd8051176221540398c8c801f010c0018001003229ac01a8267002a006c007402b8002006453585af0ca9006e021801b000200645358035002a000c00e84fd0086000c000801914d600d400e837b002a2a3434b868f0dae471a00ecbb3176e15c45d8401b8086000400c8a6b002a000c0a192db106e09ac39487230e3a00742b7929505c606840d184670d2a1a3c3c687a7047611745eb801b03a22f4403d849d053a015c6cf832d18090076021800300020064535803504ce0054007c00f003a2eda007c003002a00041bd80310c06003c8e2401d9766338c5dd4019800200640b580150006007403f9105104637bc6958244803b0054001816b000205ec446943d11c644cc0078030802b001c0194003800e00cc0188043003a00ac236846708ba1a5434b94130e3a20dc3a887190e2e1c6c2d68035002a09ac17a876f000200fc0228041163a000c1e28561032a276431984830bce1d8c03d803b080614340334003963a011401f876f1bda00ec24591e3171e06cc57d8bed0006039a020c0430f5220342ed8c6d016e282493a402b8086007434a869728261c7441b87510e7a1c5c2d68035002a1ea40008bd70056011c0248031008a0102024c7630085011e35680e9164901162e385cb15e50106021876f17ae00fc13587a9008218c42f38819182e01bc60d40418ede2f5c01f84e11db900ae0218001003a1a5c34a94130b5a0bd42ed8b1d034a010c38e879b05be0494018876f0bb6170c01a803f106e1d441118763007613a48f1876915f623ac5e2401d800e0f7c0038043002a00740158039830e37bc0b8402b8b5200bc0bd882302fd005602187a90b5221141e2929d07be1a5c019833d0f364a5438e836f00020f1c0358b8f213a3e845d683f9089a0bbc84b80a720dd003e00783b917fd003e2f485f5182100261988c3d0f7a0cd47ac800f0012010c00884cb0f361e5c236886b063a39c401a82450029004634a80428013010c198879b0f1a1e5c61e87bd066a3d64007800b00224a5430187510eaa1a5434b8009006a0a3429582590056043c068932b156900ae2388195003f0f7c024400980861d540058603048a007c2388d69258200040048012803f117400ac1150039004602183310f7a3d643cd83350f1a002c4fa8015016222c426480d100210056021869706621e344fa8f590f360cd40058039036e4cac403801188e2043c42281a5053d003e021800b003e276c3c689f5084a0cd4027805b00aa00e434b886b265620e2005c00f0d26010403b80110b1a3bec00a805f00ee16340088efb00c6028c034863f000a005402c804500561dac49180770a22002a022c58d00223bec03b80a300d218fc002801500b21444022800b880a002a022c06310521dac023400f80ee003c7198699008316342888f02801f1444007858d1e05004603b8090801f01dc34c807700d201e4092858d002a001400385110022108c0079151021601943cb8031008a1ccc040804104d61f940628649010626140a4404186ca00041a28040808b019402e804d01ba0114029804a81031dbc03b8015000a017412e40798b1a01dc2888999137211444608698809300cc02440778b1e1d4c4e3845101f101268c480cc805700ac024404d9946013406e40758f4e010a028c00100a1004634a801080df1cbc03a406d8e620bc2035c0af16e90136271804c80c7018c002800d0baa0392021c001008500ae078802a802303c4008406981e23742032c0f10125018e0788b3080bf03c4183405d81e2146a02cc0f1024d014607883a4809b03c465b404b81e2323a024c0f1190d011e0788dde808b03c45d3404381e22f62020c0f1177100f61ab80e08077367c6008bdf05f62fba01cc7970e05008e0008bca803702cc41e401380022f3a002c03b0d1e008c01d86970b4600f4636800710c600d45e0814f0d2a049401889cd0082) (ReplayFast.packedGroup 4 0x138c00480050022099c1768042801300045e34007800e006c0018019000200ac5eb801100860024066801f0b8a00c200fc001008d00260018019002e00045eb802b0016008c00880430012170c01885db008a03dc5cf400980060094014800117ae002c004801100861adc01b803b047218340018001004a00ec11e803d006a1c6c015876b09c213cc1d980131db9005e0008bd28027000c01280010b862bc411e803a8013002400d932a801300042aa935b0016008c00484db09ba015a004c0010aaa000c012802b00160064007800900ea1b1c37a846d09e2005c0d24009800215549ad80db01aa000c00580230056002440a84cf019a17c4907400980022f5c00980010006009c0058023004a00ac00c800f003e00d400884670e36010c00486b7006201b4006401f802a00042aa8003004e4d6c005802300561dac06683eb124a005c00f918f09b2187c30e80611f6e1b7200bc02b0006002c01180cd0be2036c06880250446091c32c800d04ce15c466b4013802a00045eb85550006009c9ad800b0046009400b802b034a40fc076807d0fae14fc0d18013019a00fc50b800c8027000425e80030016008c015860f09ca004435c8037106a00c2005c0070072004c0158003003200440008bd70016099c0008043008f2e74022c001175a))) (q (ReplayFast.packedGroup 2 0xac00080170086393402040098036006400a40058032001c005802b0006006c00f80110052003c000802500462e3c00b80431c9a2f5c01b87b7000a002407b8030800b1aec0008033000a179c0068f4b00e21ffc29485d5124a0efc575401f8036005600a8007001600ac00180010046005c0668e4d17ae) (q (ReplayFast.packedGroup 1 0x6002800908be00a400e871b11a613cc00380130001001e00d802c800300240088003000a117c014801d0e36234c0108007003613cc400846d0032) (ReplayFast.packedGroup 0 0x4001802f0049)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok40253 : (runProg 6 (evenMask 217) (s40253,get4 s40253 0) p40253).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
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
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z466 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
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
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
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
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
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
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1289 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1417 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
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
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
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
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2190 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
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
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2288 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2403 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2405 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2567 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2725 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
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
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2812 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2938 := (m.upC 56 0 [58, 60] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2942 := (m.upC 56 0 [60, 48] (by decide))
  have Z2943 := (m.upC 56 0 [60, 40] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3102 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3129 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3131 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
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
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4124 := (m.poolC true [19, 21] [4] 0 1 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4137 := (m.poolC true [19, 31] [2] 0 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4139 := (m.poolC true [19, 31] [4] 0 0 (by decide))
  have Z4140 := (m.poolC true [19, 31] [4] 0 1 (by decide))
  have Z4146 := (m.poolC true [19, 37] [2] 1 0 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4166 := (m.poolC true [19, 49] [2] 1 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4178 := (m.poolC true [19, 55] [2] 1 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4197 := (m.poolC true [21, 28] [2] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4369 := (m.poolC true [28, 31] [2] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4468 := (m.poolC true [31, 62] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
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
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [19, 21, 44] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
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
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [19, 37, 44] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [19, 41, 44] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [19, 44, 47] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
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
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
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
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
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
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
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
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [37, 44, 62] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5874 := (m.poolC false [3] [57, 60] 0 1 (by decide))
  have Z5890 := (m.poolC false [12] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5926 := (m.poolC false [34] [57, 60] 0 1 (by decide))
  have Z5934 := (m.poolC false [39] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6031 := (m.poolC false [5, 9] [60] 0 0 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6043 := (m.poolC false [5, 15] [60] 0 0 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6059 := (m.poolC false [5, 23] [60] 0 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6072 := (m.poolC false [5, 33] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6112 := (m.poolC false [9, 15] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6140 := (m.poolC false [9, 33] [60] 0 1 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6332 := (m.poolC false [15, 39] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6359 := (m.poolC false [17, 23] [60] 0 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6372 := (m.poolC false [17, 33] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6405 := (m.poolC false [18, 23] [57] 0 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6432 := (m.poolC false [18, 39] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6513 := (m.poolC false [23, 39] [57] 0 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6521 := (m.poolC false [23, 46] [57] 0 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6585 := (m.poolC false [30, 43] [57] 0 0 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6612 := (m.poolC false [33, 39] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 10, 30] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [9, 12, 20] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [9, 18, 30] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [12, 33, 36] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [15, 18, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [17, 23, 46] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [20, 30, 43] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [20, 30, 54] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7720 := (m.poolC false [23, 36, 46] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [30, 46, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h55 h64 h75 h84 h87 h93 h96 h100 h109 h116 h117 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have good : Claims4 f s40253 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3428,(R Z6753 u75 75),(R u1 Z4 1)⟩,⟨(R u7 Z707 7),(R (R Z4451 u32 32) u96 96),Z7772,(R u7 Z707 7)⟩,⟨(R u65 Z1704 65),(R Z5159 u84 84),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2434,(R Z5734 u117 117),Z2434,Z2434⟩⟩,⟨⟨(R u100 Z185 100),Z3663,Z6926,(R u100 Z185 100)⟩,⟨Z908,Z4774,Z908,Z908⟩,⟨Z1897,(R Z5307 u117 117),Z1897,Z1897⟩,⟨Z2658,(R (R Z5836 u109 109) u127 127),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z367 71),Z3854,(R (R Z7187 u55 55) u75 75),(R u71 Z367 71)⟩,⟨Z1109,Z4927,Z1109,Z1109⟩,⟨(R u100 Z2074 100),(R (R Z5437 u32 32) u96 96),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R u57 Z2942 57),Z6120,(R u57 Z2942 57),(R u57 Z2942 57)⟩⟩,⟨⟨Z557,(R Z4178 u84 84),Z7428,Z557⟩,⟨Z1385,Z5040,Z1385,Z1385⟩,⟨Z2258,(R (R Z5605 u32 32) u96 96),Z2258,Z2258⟩,⟨(R u126 Z3195 126),Z6428,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3491,Z6802,(R u65 Z24 65)⟩,⟨(R Z754 u75 75),(R Z4524 u109 109),(R Z7829 u55 55),(R Z754 u75 75)⟩,⟨(R u100 Z1751 100),(R (R (R Z5189 u84 84) u117 117) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R Z2475 u64 64),Z5755,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨Z270,Z3716,Z6975,Z270⟩,⟨Z940,(R (R Z4829 u32 32) u96 96),Z940,Z940⟩,⟨Z1951,(R (R (R Z5344 u32 32) u96 96) u109 109),Z1951,Z1951⟩,⟨Z2738,(R (R Z5871 u117 117) u127 127),Z2738,Z2738⟩⟩,⟨⟨(R u65 Z431 65),Z3880,(R Z7222 u75 75),(R u65 Z431 65)⟩,⟨(R u7 Z1135 7),(R Z4958 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2140,(R Z5472 u127 127),Z2140,Z2140⟩,⟨(R u121 Z2959 121),(R Z6200 u75 75),(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R (R Z595 u75 75) u92 92),Z4243,Z7506,(R (R Z595 u75 75) u92 92)⟩,⟨(R u28 Z1414 28),(R (R Z5080 u84 84) u109 109),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2281,(R (R (R Z5621 u32 32) u96 96) u117 117),Z2281,Z2281⟩,⟨(R (R Z3232 u55 55) u64 64),Z6512,(R (R Z3232 u55 55) u64 64),(R (R Z3232 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3534,Z6866,(R u1 Z40 1)⟩,⟨Z802,(R (R Z4635 u109 109) u117 117),Z802,Z802⟩,⟨(R u100 Z1794 100),(R (R Z5231 u93 93) u117 117),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u57 Z2512 57),(R Z5784 u117 117),(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z310 7),Z3758,Z7023,(R u7 Z310 7)⟩,⟨(R u28 Z981 28),Z4863,(R u28 Z981 28),(R u28 Z981 28)⟩,⟨(R u7 Z1984 7),Z5380,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u62 Z2792 62),Z5996,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨Z477,Z4008,(R Z7274 u75 75),Z477⟩,⟨(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z4987 u32 32) u96 96) u117 117),(R (R (R Z1233 u84 84) u87 87) u96 96),(R (R (R Z1233 u84 84) u87 87) u96 96)⟩,⟨Z2187,(R (R (R Z5516 u32 32) u93 93) u96 96),Z2187,Z2187⟩,⟨(R u57 Z3020 57),Z6276,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z647 u109 109),(R (R Z4319 u32 32) u96 96),Z7598,(R Z647 u109 109)⟩,⟨(R u62 Z1519 62),(R (R Z5108 u84 84) u93 93),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2321,(R (R (R Z5637 u32 32) u96 96) u127 127),Z2321,Z2321⟩,⟨Z3326,Z6612,Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z87,Z3596,Z6898,Z87⟩,⟨(R u65 Z851 65),(R Z4737 u93 93),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u100 Z1857 100),Z5266,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2602 116),(R Z5810 u127 127),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3803,Z7078,(R u7 Z335 7)⟩,⟨Z1076,Z4896,Z1076,Z1076⟩,⟨Z2030,(R Z5412 u117 117),Z2030,Z2030⟩,⟨(R (R (R Z2900 u52 52) u55 55) u64 64),Z6052,(R (R (R Z2900 u52 52) u55 55) u64 64),(R (R (R Z2900 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z514,(R Z4124 u84 84),Z7335,Z514⟩,⟨(R u28 Z1300 28),(R Z5017 u117 117),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨Z2232,(R (R (R Z5562 u93 93) u109 109) u117 117),Z2232,Z2232⟩,⟨(R (R Z3092 u52 52) u64 64),Z6352,(R (R Z3092 u52 52) u64 64),(R (R Z3092 u52 52) u64 64)⟩⟩,⟨⟨Z681,(R Z4416 u93 93),(R Z7672 u55 55),Z681⟩,⟨(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R Z5140 u84 84) u109 109),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1603 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2393 126),(R Z5709 u109 109),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3378,Z6713,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3445,(R Z6761 u75 75),(R u1 Z12 1)⟩,⟨(R u7 Z716 7),(R (R Z4458 u32 32) u96 96),Z7787,(R u7 Z716 7)⟩,⟨Z1729,(R (R Z5170 u84 84) u109 109),Z1729,Z1729⟩,⟨(R (R Z2451 u109 109) u127 127),(R Z5739 u117 117),(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3677,Z6934,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z912 u84 84),Z4781,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R (R Z1921 u109 109) u117 117),(R Z5313 u93 93),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u116 (R u100 Z2695 100) 116),(R Z5846 u127 127),(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z386,Z3861,(R Z7197 u75 75),Z386⟩,⟨Z1115,Z4935,Z1115,Z1115⟩,⟨(R u57 Z2089 57),(R (R Z5441 u32 32) u96 96),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2947 57),Z6140,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z561,Z4192,Z7456,Z561⟩,⟨(R (R Z1391 u75 75) u92 92),(R (R Z5053 u117 117) u127 127),(R (R Z1391 u75 75) u92 92),(R (R Z1391 u75 75) u92 92)⟩,⟨(R Z2268 u36 36),(R (R (R Z5609 u32 32) u96 96) u109 109),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3200 126),(R Z6448 u55 55),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3505,Z6814,(R u65 Z28 65)⟩,⟨Z771,(R Z4559 u109 109),(R Z7839 u55 55),Z771⟩,⟨Z1755,(R Z5200 u109 109),Z1755,Z1755⟩,⟨Z2487,(R Z5762 u109 109),Z2487,Z2487⟩⟩,⟨⟨Z290,Z3733,Z6979,Z290⟩,⟨Z958,(R (R Z4833 u32 32) u96 96),Z958,Z958⟩,⟨Z1960,(R (R (R Z5348 u32 32) u96 96) u117 117),Z1960,Z1960⟩,⟨Z2744,Z5926,Z2744,Z2744⟩⟩,⟨⟨Z453,Z3884,(R Z7239 u75 75),Z453⟩,⟨(R u7 Z1146 7),(R Z4968 u93 93),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2154,(R Z5481 u109 109),Z2154,Z2154⟩,⟨(R u121 Z2963 121),(R Z6220 u75 75),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z599,(R (R Z4263 u32 32) u96 96),Z7516,Z599⟩,⟨Z1455,(R (R Z5087 u84 84) u127 127),Z1455,Z1455⟩,⟨(R u100 Z2285 100),(R (R (R Z5625 u32 32) u96 96) u109 109),(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R u126 Z3302 126),Z6524,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3550,Z6885,(R u1 Z44 1)⟩,⟨(R Z809 u96 96),(R Z4659 u117 117),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1805,(R (R Z5238 u32 32) u96 96),Z1805,Z1805⟩,⟨(R u121 Z2542 121),(R Z5793 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3763,Z7031,(R u7 Z317 7)⟩,⟨Z1023,(R Z4868 u109 109),Z1023,Z1023⟩,⟨(R u7 Z1995 7),(R Z5386 u117 117),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u126 Z2815 126),Z6016,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z481,Z4024,(R (R Z7286 u55 55) u75 75),Z481⟩,⟨(R u57 Z1248 57),Z5002,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2191,(R (R (R (R Z5520 u32 32) u93 93) u96 96) u127 127),Z2191,Z2191⟩,⟨(R u57 Z3030 57),(R Z6292 u55 55),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z652,(R Z4340 u109 109),Z7614,Z652⟩,⟨(R u126 Z1546 126),(R (R (R Z5117 u32 32) u84 84) u96 96),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u62 Z2356 62),(R (R Z5641 u32 32) u96 96),(R u62 Z2356 62),(R u62 Z2356 62)⟩,⟨Z3337,Z6636,Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3611,(R Z6903 u75 75),(R u7 (R u1 Z101 1) 7)⟩,⟨Z859,(R (R Z4754 u84 84) u93 93),Z859,Z859⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5275,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨(R (R Z2634 u52 52) u55 55),(R Z5816 u127 127),(R (R Z2634 u52 52) u55 55),(R (R Z2634 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z339 7),Z3809,Z7119,(R u7 Z339 7)⟩,⟨Z1081,(R Z4903 u127 127),Z1081,Z1081⟩,⟨Z2054,(R (R (R Z5418 u32 32) u93 93) u96 96),Z2054,Z2054⟩,⟨(R u116 Z2911 116),Z6060,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z519,(R (R (R Z4139 u32 32) u84 84) u96 96),Z7366,Z519⟩,⟨Z1331,(R Z5021 u109 109),Z1331,Z1331⟩,⟨(R Z2239 u75 75),(R (R Z5571 u93 93) u127 127),(R Z2239 u75 75),(R Z2239 u75 75)⟩,⟨Z3124,Z6368,Z3124,Z3124⟩⟩,⟨⟨Z687,(R (R Z4431 u32 32) u96 96),(R Z7684 u55 55),Z687⟩,⟨(R u1 Z1666 1),(R Z5145 u84 84),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2402,Z5714,Z2402,Z2402⟩,⟨Z3385,Z6719,Z3385,Z3385⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3454,Z6775,(R u1 Z16 1)⟩,⟨(R u7 Z723 7),(R (R Z4462 u32 32) u96 96),(R Z7802 u55 55),(R u7 Z723 7)⟩,⟨(R u100 Z1739 100),(R (R Z5177 u84 84) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2455,Z5745,Z2455,Z2455⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3692,Z6950,(R u71 (R u65 Z231 65) 71)⟩,⟨(R Z916 u84 84),(R Z4795 u117 117),(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1925,(R (R (R Z5327 u32 32) u93 93) u96 96),Z1925,Z1925⟩,⟨(R u116 Z2703 116),(R Z5852 u127 127),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u1 Z398 1),Z3868,(R Z7202 u75 75),(R u1 Z398 1)⟩,⟨Z1121,(R Z4944 u109 109),Z1121,Z1121⟩,⟨(R u121 Z2112 121),(R Z5456 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2951 121),Z6160,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨(R u28 Z565 28),(R (R Z4204 u32 32) u96 96),(R Z7478 u55 55),(R u28 Z565 28)⟩,⟨(R u28 Z1397 28),(R Z5062 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2272,(R (R (R Z5613 u32 32) u96 96) u117 117),Z2272,Z2272⟩,⟨(R u126 Z3204 126),Z6468,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3522,Z6823,(R u65 Z32 65)⟩,⟨(R Z782 u32 32),Z4580,(R Z782 u32 32),(R Z782 u32 32)⟩,⟨Z1763,Z5211,Z1763,Z1763⟩,⟨Z2501,Z5769,Z2501,Z2501⟩⟩,⟨⟨Z295,Z3739,Z6986,Z295⟩,⟨(R (R Z968 u84 84) u87 87),(R (R (R Z4837 u32 32) u96 96) u127 127),(R (R Z968 u84 84) u87 87),(R (R Z968 u84 84) u87 87)⟩,⟨Z1971,Z5363,Z1971,Z1971⟩,⟨(R u62 Z2777 62),Z5960,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨Z462,(R Z3979 u84 84),(R Z7261 u75 75),Z462⟩,⟨(R Z1203 u32 32),(R Z4977 u93 93),(R Z1203 u32 32),(R Z1203 u32 32)⟩,⟨Z2162,Z5492,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2971 57) 62),Z6240,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z615,(R Z4284 u109 109),(R Z7521 u55 55),Z615⟩,⟨Z1469,(R Z5092 u84 84),Z1469,Z1469⟩,⟨Z2291,(R (R (R Z5629 u32 32) u96 96) u109 109),Z2291,Z2291⟩,⟨Z3318,Z6576,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3568,Z6889,(R u65 Z64 65)⟩,⟨(R u1 Z817 1),Z4688,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R (R Z5242 u32 32) u96 96),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2560,Z5797,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R Z7044 u75 75),(R u71 Z322 71)⟩,⟨Z1038,(R Z4875 u127 127),Z1038,Z1038⟩,⟨(R u71 Z2013 71),(R (R Z5393 u109 109) u117 117),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R (R (R Z2873 u87 87) u117 117) u127 127),Z6031,(R (R (R Z2873 u87 87) u117 117) u127 127),(R (R (R Z2873 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z486,Z4055,Z7293,Z486⟩,⟨(R u121 Z1276 121),Z5007,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2200,(R (R Z5541 u93 93) u127 127),Z2200,Z2200⟩,⟨(R u121 Z3046 121),Z6308,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z657,(R (R (R Z4369 u32 32) u93 93) u96 96),Z7634,Z657⟩,⟨Z1569,(R (R (R Z5121 u32 32) u84 84) u96 96),Z1569,Z1569⟩,⟨(R u62 Z2364 62),(R (R Z5645 u32 32) u96 96),(R u62 Z2364 62),(R u62 Z2364 62)⟩,⟨Z3353,Z6660,Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3633,(R Z6909 u75 75),Z141⟩,⟨Z879,(R Z4761 u84 84),Z879,Z879⟩,⟨(R u100 Z1866 100),Z5283,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R u116 Z2643 116),(R Z5820 u109 109),(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3828,Z7154,(R u7 Z343 7)⟩,⟨Z1098,(R Z4910 u84 84),Z1098,Z1098⟩,⟨Z2064,(R Z5424 u93 93),Z2064,Z2064⟩,⟨(R u116 Z2921 116),Z6080,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨(R u28 Z549 28),(R Z4150 u84 84),(R Z7382 u55 55),(R u28 Z549 28)⟩,⟨Z1339,(R Z5030 u109 109),Z1339,Z1339⟩,⟨Z2243,(R (R Z5586 u93 93) u127 127),Z2243,Z2243⟩,⟨(R u62 (R u57 Z3131 57) 62),Z6384,(R u62 (R u57 Z3131 57) 62),(R u62 (R u57 Z3131 57) 62)⟩⟩,⟨⟨Z695,(R (R (R Z4439 u32 32) u96 96) u109 109),Z7714,Z695⟩,⟨(R u65 Z1689 65),(R (R Z5149 u84 84) u109 109),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2407,(R Z5721 u117 117),Z2407,Z2407⟩,⟨Z3412,(R Z6731 u75 75),Z3412,Z3412⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z6793,(R u65 Z20 65)⟩,⟨(R u71 Z740 71),(R (R (R Z4467 u32 32) u96 96) u127 127),(R Z7822 u55 55),(R u71 Z740 71)⟩,⟨Z1744,(R Z5185 u84 84),Z1744,Z1744⟩,⟨Z2465,Z5750,Z2465,Z2465⟩⟩,⟨⟨Z259,Z3710,Z6963,Z259⟩,⟨Z924,(R Z4816 u93 93),Z924,Z924⟩,⟨Z1934,(R Z5338 u93 93),Z1934,Z1934⟩,⟨(R u116 (R Z2714 u84 84) 116),(R Z5862 u127 127),(R u116 (R Z2714 u84 84) 116),(R u116 (R Z2714 u84 84) 116)⟩⟩,⟨⟨(R u65 Z418 65),Z3876,(R Z7216 u75 75),(R u65 Z418 65)⟩,⟨Z1126,Z4950,Z1126,Z1126⟩,⟨(R u121 Z2125 121),(R Z5465 u109 109),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2955 121),(R Z6180 u75 75),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z587,(R Z4224 u109 109),Z7490,Z587⟩,⟨(R u28 Z1404 28),(R Z5067 u84 84),(R u28 Z1404 28),(R u28 Z1404 28)⟩,⟨(R u100 Z2276 100),(R (R (R Z5617 u32 32) u96 96) u109 109),(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3208 126),Z6484,(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3528,Z6836,(R u1 Z36 1)⟩,⟨Z791,(R Z4607 u117 117),Z791,Z791⟩,⟨(R Z1789 u36 36),Z5219,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2505,(R Z5773 u127 127),Z2505,Z2505⟩⟩,⟨⟨(R u7 Z302 7),Z3754,Z7005,(R u7 Z302 7)⟩,⟨Z973,Z4857,Z973,Z973⟩,⟨Z1975,Z5373,Z1975,Z1975⟩,⟨(R u62 Z2786 62),Z5976,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨Z470,(R (R Z3997 u32 32) u96 96),(R Z7266 u75 75),Z470⟩,⟨Z1224,(R (R (R Z4983 u32 32) u96 96) u109 109),Z1224,Z1224⟩,⟨Z2180,(R (R (R Z5512 u32 32) u93 93) u96 96),Z2180,Z2180⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6260,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z623,(R Z4313 u93 93),Z7584,Z623⟩,⟨(R u62 Z1507 62),(R Z5100 u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨Z2316,(R (R Z5633 u32 32) u96 96),Z2316,Z2316⟩,⟨Z3322,Z6588,Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3589,Z6894,(R u65 Z68 65)⟩,⟨(R u65 Z843 65),(R Z4716 u117 117),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u116 (R u100 Z1852 100) 116),(R (R (R Z5246 u32 32) u96 96) u127 127),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R Z2584 u52 52),(R Z5801 u127 127),(R Z2584 u52 52),(R Z2584 u52 52)⟩⟩,⟨⟨(R u71 Z329 71),Z3786,Z7062,(R u71 Z329 71)⟩,⟨Z1049,(R (R Z4882 u109 109) u127 127),Z1049,Z1049⟩,⟨(R u71 Z2021 71),(R Z5402 u127 127),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R (R (R Z2877 u87 87) u117 117) u127 127),Z6041,(R (R (R Z2877 u87 87) u117 117) u127 127),(R (R (R Z2877 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z490,(R (R Z4071 u32 32) u96 96),(R Z7306 u55 55),Z490⟩,⟨(R u28 Z1289 28),(R Z5011 u127 127),(R u28 Z1289 28),(R u28 Z1289 28)⟩,⟨Z2210,(R (R Z5558 u93 93) u127 127),Z2210,Z2210⟩,⟨(R u121 Z3059 121),Z6332,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z677,(R Z4380 u93 93),Z7656,Z677⟩,⟨(R Z1578 u32 32),(R (R (R Z5125 u32 32) u84 84) u96 96),(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R u126 Z2386 126),(R (R (R (R Z5649 u32 32) u96 96) u117 117) u127 127),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3372,(R Z6688 u55 55),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3647,(R Z6913 u75 75),(R Z164 u36 36)⟩,⟨Z895,(R Z4766 u84 84),Z895,Z895⟩,⟨Z1879,Z5292,Z1879,Z1879⟩,⟨(R u116 Z2649 116),(R (R Z5827 u109 109) u127 127),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z363 71),Z3835,Z7167,(R u71 Z363 71)⟩,⟨Z1103,(R Z4919 u84 84),Z1103,Z1103⟩,⟨Z2070,(R (R Z5433 u32 32) u96 96),Z2070,Z2070⟩,⟨(R u57 Z2935 57),(R Z6104 u75 75),(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨Z553,(R Z4166 u84 84),(R Z7394 u55 55),Z553⟩,⟨(R u28 Z1347 28),Z5036,(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2249,(R (R Z5601 u32 32) u96 96),Z2249,Z2249⟩,⟨(R u62 Z3191 62),Z6405,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z702,(R (R Z4446 u32 32) u96 96),(R Z7726 u55 55),Z702⟩,⟨(R u65 Z1698 65),(R Z5154 u84 84),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2417,(R Z5729 u109 109),Z2417,Z2417⟩,⟨Z3422,Z6744,Z3422,Z3422⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3430,(R Z6755 u75 75),(R u1 Z5 1)⟩,⟨(R u7 Z710 7),(R (R Z4452 u32 32) u96 96),Z7778,(R u7 Z710 7)⟩,⟨Z1706,(R Z5163 u84 84),Z1706,Z1706⟩,⟨(R (R Z2448 u109 109) u127 127),Z5735,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩⟩,⟨⟨(R Z188 u84 84),Z3666,Z6928,(R Z188 u84 84)⟩,⟨Z909,Z4775,Z909,Z909⟩,⟨Z1898,(R Z5308 u117 117),Z1898,Z1898⟩,⟨Z2665,(R (R Z5837 u109 109) u127 127),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z368 71),Z3858,(R Z7189 u75 75),(R u71 Z368 71)⟩,⟨Z1110,Z4928,Z1110,Z1110⟩,⟨Z2080,(R (R Z5438 u32 32) u96 96),Z2080,Z2080⟩,⟨(R u57 Z2943 57),Z6124,(R u57 Z2943 57),(R u57 Z2943 57)⟩⟩,⟨⟨(R u28 Z558 28),(R Z4179 u84 84),Z7437,(R u28 Z558 28)⟩,⟨(R (R Z1388 u75 75) u92 92),(R Z5041 u127 127),(R (R Z1388 u75 75) u92 92),(R (R Z1388 u75 75) u92 92)⟩,⟨Z2261,(R (R Z5606 u32 32) u96 96),Z2261,Z2261⟩,⟨(R u126 Z3197 126),Z6432,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3498,Z6807,(R u65 Z25 65)⟩,⟨Z758,Z4527,(R Z7831 u55 55),Z758⟩,⟨(R u100 Z1752 100),(R (R Z5192 u84 84) u127 127),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R Z2477 u64 64),Z5756,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨Z271,Z3722,Z6976,Z271⟩,⟨Z941,(R (R (R Z4830 u32 32) u96 96) u109 109),Z941,Z941⟩,⟨Z1954,(R (R Z5345 u32 32) u96 96),Z1954,Z1954⟩,⟨(R Z2740 u55 55),Z5874,(R Z2740 u55 55),(R Z2740 u55 55)⟩⟩,⟨⟨(R Z436 u75 75),Z3881,(R Z7223 u75 75),(R Z436 u75 75)⟩,⟨(R u7 Z1137 7),Z4959,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2145,(R Z5473 u109 109),Z2145,Z2145⟩,⟨(R u121 Z2960 121),(R Z6208 u75 75),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨(R (R Z596 u75 75) u92 92),Z4248,Z7508,(R (R Z596 u75 75) u92 92)⟩,⟨(R (R u28 Z1417 28) u32 32),(R Z5081 u84 84),(R (R u28 Z1417 28) u32 32),(R (R u28 Z1417 28) u32 32)⟩,⟨(R u100 Z2282 100),(R (R Z5622 u32 32) u96 96),(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R (R Z3233 u55 55) u64 64),Z6513,(R (R Z3233 u55 55) u64 64),(R (R Z3233 u55 55) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3545,Z6874,(R u1 Z41 1)⟩,⟨(R Z805 u96 96),(R Z4639 u109 109),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u100 Z1796 100),(R Z5233 u93 93),(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u57 Z2518 57),Z5786,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z314 7),Z3759,Z7024,(R u7 Z314 7)⟩,⟨Z982,(R Z4864 u117 117),Z982,Z982⟩,⟨(R u7 Z1986 7),(R Z5381 u127 127),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u126 Z2809 126),Z6004,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z478,Z4010,(R Z7278 u75 75),Z478⟩,⟨Z1235,(R (R Z4988 u32 32) u96 96),Z1235,Z1235⟩,⟨Z2188,(R (R (R (R Z5517 u32 32) u93 93) u96 96) u117 117),Z2188,Z2188⟩,⟨(R u57 Z3021 57),Z6280,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R (R Z649 u93 93) u109 109),(R (R Z4320 u32 32) u96 96),Z7601,(R (R Z649 u93 93) u109 109)⟩,⟨(R u62 Z1520 62),(R (R Z5113 u84 84) u93 93),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2348,(R (R Z5638 u32 32) u96 96),Z2348,Z2348⟩,⟨Z3328,Z6620,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3608,(R Z6900 u55 55),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u65 Z853 65),(R (R Z4738 u32 32) u96 96),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u116 (R u100 Z1858 100) 116),Z5270,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨Z2611,(R Z5812 u117 117),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z336 7),Z3805,Z7098,(R u7 Z336 7)⟩,⟨Z1077,(R Z4898 u117 117),Z1077,Z1077⟩,⟨Z2044,(R Z5413 u117 117),Z2044,Z2044⟩,⟨(R (R Z2904 u52 52) u64 64),Z6056,(R (R Z2904 u52 52) u64 64),(R (R Z2904 u52 52) u64 64)⟩⟩,⟨⟨Z515,(R Z4128 u84 84),Z7337,Z515⟩,⟨(R u28 Z1302 28),Z5018,(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨Z2236,(R (R Z5563 u93 93) u109 109),Z2236,Z2236⟩,⟨(R u116 Z3102 116),Z6356,(R u116 Z3102 116),(R u116 Z3102 116)⟩⟩,⟨⟨Z683,(R (R Z4427 u32 32) u96 96),Z7673,Z683⟩,⟨(R (R (R Z1605 u87 87) u93 93) u127 127),(R Z5141 u84 84),(R (R (R Z1605 u87 87) u93 93) u127 127),(R (R (R Z1605 u87 87) u93 93) u127 127)⟩,⟨(R u126 Z2394 126),Z5710,(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3380,Z6715,Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3446,Z6764,(R u1 Z13 1)⟩,⟨(R u7 Z719 7),(R (R Z4459 u32 32) u96 96),Z7788,(R u7 Z719 7)⟩,⟨Z1732,(R Z5172 u84 84),Z1732,Z1732⟩,⟨(R Z2452 u127 127),Z5740,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3689,Z6940,(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z913 u84 84),(R Z4783 u127 127),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R (R Z1922 u109 109) u117 117),(R (R Z5314 u32 32) u96 96),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u116 Z2697 116),(R Z5848 u117 117),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z387,Z3862,(R Z7198 u75 75),Z387⟩,⟨Z1116,(R (R Z4939 u32 32) u96 96),Z1116,Z1116⟩,⟨(R u57 Z2093 57),(R (R (R Z5442 u32 32) u96 96) u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨(R u57 Z2948 57),Z6144,(R u57 Z2948 57),(R u57 Z2948 57)⟩⟩,⟨⟨(R u28 Z562 28),(R Z4197 u93 93),Z7457,(R u28 Z562 28)⟩,⟨(R (R Z1392 u75 75) u92 92),Z5054,(R (R Z1392 u75 75) u92 92),(R (R Z1392 u75 75) u92 92)⟩,⟨Z2269,(R (R Z5610 u32 32) u96 96),Z2269,Z2269⟩,⟨(R u126 Z3201 126),Z6452,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3517,Z6815,(R u65 Z29 65)⟩,⟨Z773,(R Z4560 u109 109),(R Z7845 u55 55),Z773⟩,⟨Z1756,Z5201,Z1756,Z1756⟩,⟨Z2489,(R Z5765 u109 109),Z2489,Z2489⟩⟩,⟨⟨Z292,Z3735,(R Z6981 u55 55),Z292⟩,⟨(R (R Z964 u84 84) u87 87),(R (R (R Z4834 u32 32) u96 96) u117 117),(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,⟨Z1963,(R (R Z5349 u32 32) u96 96),Z1963,Z1963⟩,⟨(R Z2745 u55 55),Z5934,(R Z2745 u55 55),(R Z2745 u55 55)⟩⟩,⟨⟨Z456,Z3885,(R Z7244 u75 75),Z456⟩,⟨Z1182,(R Z4969 u93 93),Z1182,Z1182⟩,⟨Z2157,(R Z5482 u109 109),Z2157,Z2157⟩,⟨(R u121 Z2964 121),(R Z6224 u75 75),(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨Z603,(R (R Z4264 u32 32) u96 96),Z7517,Z603⟩,⟨Z1458,(R (R Z5088 u84 84) u93 93),Z1458,Z1458⟩,⟨(R u100 Z2286 100),(R (R (R Z5626 u32 32) u96 96) u109 109),(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R u126 Z3304 126),(R Z6529 u55 55),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3551,Z6886,(R u1 Z45 1)⟩,⟨(R Z810 u96 96),Z4668,(R Z810 u96 96),(R Z810 u96 96)⟩,⟨Z1817,(R (R (R Z5239 u32 32) u96 96) u109 109),Z1817,Z1817⟩,⟨(R u121 Z2547 121),(R Z5794 u109 109),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z318 71),Z3764,(R Z7033 u55 55),(R u71 Z318 71)⟩,⟨Z1025,Z4869,Z1025,Z1025⟩,⟨(R u71 Z2007 71),(R Z5389 u127 127),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u126 Z2816 126),Z6020,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z482,Z4028,(R Z7287 u75 75),Z482⟩,⟨(R u121 Z1265 121),(R Z5004 u109 109),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2194,(R (R Z5534 u93 93) u109 109),Z2194,Z2194⟩,⟨(R u57 Z3031 57),Z6296,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z653,Z4344,Z7623,Z653⟩,⟨Z1553,(R (R (R Z5118 u32 32) u84 84) u96 96),Z1553,Z1553⟩,⟨(R u62 Z2358 62),(R (R (R Z5642 u32 32) u96 96) u127 127),(R u62 Z2358 62),(R u62 Z2358 62)⟩,⟨Z3341,Z6644,Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3613,(R Z6905 u75 75),(R u71 (R u65 Z115 65) 71)⟩,⟨Z864,(R (R (R Z4755 u32 32) u84 84) u96 96),Z864,Z864⟩,⟨(R u100 Z1862 100),(R Z5276 u127 127),(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨(R (R Z2635 u52 52) u55 55),(R Z5817 u109 109),(R (R Z2635 u52 52) u55 55),(R (R Z2635 u52 52) u55 55)⟩⟩,⟨⟨(R u7 Z340 7),Z3823,Z7124,(R u7 Z340 7)⟩,⟨Z1082,(R Z4905 u84 84),Z1082,Z1082⟩,⟨(R Z2055 u36 36),(R Z5420 u93 93),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2914,Z6068,Z2914,Z2914⟩⟩,⟨⟨Z546,(R (R (R Z4140 u32 32) u84 84) u96 96),Z7367,Z546⟩,⟨(R Z1336 u92 92),Z5022,(R Z1336 u92 92),(R Z1336 u92 92)⟩,⟨(R Z2240 u75 75),(R Z5575 u93 93),(R Z2240 u75 75),(R Z2240 u75 75)⟩,⟨(R u62 (R u57 Z3125 57) 62),Z6372,(R u62 (R u57 Z3125 57) 62),(R u62 (R u57 Z3125 57) 62)⟩⟩,⟨⟨Z689,(R (R Z4432 u32 32) u96 96),Z7697,Z689⟩,⟨(R u1 Z1668 1),(R Z5146 u84 84),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2403,Z5715,Z2403,Z2403⟩,⟨Z3386,Z6720,Z3386,Z3386⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3456,Z6784,(R u1 Z17 1)⟩,⟨(R u7 Z725 7),(R (R Z4463 u32 32) u96 96),Z7804,(R u7 Z725 7)⟩,⟨(R u100 Z1740 100),(R (R Z5179 u84 84) u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2459,(R Z5746 u127 127),Z2459,Z2459⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3696,Z6953,(R u71 (R u65 Z232 65) 71)⟩,⟨Z917,Z4797,Z917,Z917⟩,⟨Z1926,(R Z5330 u93 93),Z1926,Z1926⟩,⟨(R u116 (R u100 Z2704 100) 116),(R Z5857 u117 117),(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨(R u1 Z402 1),Z3873,(R Z7203 u75 75),(R u1 Z402 1)⟩,⟨Z1123,Z4945,Z1123,Z1123⟩,⟨(R u121 Z2117 121),Z5457,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2952 121),(R Z6168 u55 55),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨(R u28 Z566 28),Z4215,(R Z7482 u55 55),(R u28 Z566 28)⟩,⟨(R u28 Z1398 28),(R Z5064 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨(R u100 Z2273 100),(R (R Z5614 u32 32) u96 96),(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3205 126),Z6472,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3524,Z6825,(R u65 Z33 65)⟩,⟨(R Z783 u32 32),Z4595,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨Z1765,Z5212,Z1765,Z1765⟩,⟨Z2502,(R Z5770 u117 117),Z2502,Z2502⟩⟩,⟨⟨Z296,Z3741,Z6988,Z296⟩,⟨(R Z969 u87 87),Z4849,(R Z969 u87 87),(R Z969 u87 87)⟩,⟨Z1972,Z5367,Z1972,Z1972⟩,⟨(R u62 Z2780 62),(R Z5964 u75 75),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨Z466,Z3986,(R Z7262 u75 75),Z466⟩,⟨Z1205,(R (R Z4980 u32 32) u96 96),Z1205,Z1205⟩,⟨Z2166,(R Z5495 u117 117),Z2166,Z2166⟩,⟨(R u62 (R u57 Z2972 57) 62),Z6244,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z618,Z4288,Z7535,Z618⟩,⟨Z1470,(R Z5093 u84 84),Z1470,Z1470⟩,⟨Z2297,(R (R (R Z5630 u32 32) u96 96) u109 109),Z2297,Z2297⟩,⟨Z3319,Z6580,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3570,Z6890,(R u65 Z65 65)⟩,⟨(R u1 Z823 1),(R Z4711 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1848 100),(R (R (R Z5243 u32 32) u96 96) u117 117),(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2567,(R Z5798 u117 117),Z2567,Z2567⟩⟩,⟨⟨(R u71 Z324 71),Z3780,(R Z7049 u75 75),(R u71 Z324 71)⟩,⟨Z1044,(R Z4876 u109 109),Z1044,Z1044⟩,⟨(R u71 Z2016 71),(R (R Z5396 u109 109) u127 127),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2874 u87 87) u117 117),Z6032,(R (R Z2874 u87 87) u117 117),(R (R Z2874 u87 87) u117 117)⟩⟩,⟨⟨Z487,Z4058,Z7298,Z487⟩,⟨(R u121 Z1277 121),(R Z5008 u117 117),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2204,(R Z5549 u93 93),Z2204,Z2204⟩,⟨(R u121 Z3047 121),Z6316,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z661,(R (R (R Z4370 u32 32) u93 93) u96 96),Z7637,Z661⟩,⟨Z1571,(R (R (R Z5122 u32 32) u84 84) u96 96),Z1571,Z1571⟩,⟨(R u62 Z2365 62),(R (R (R Z5646 u32 32) u96 96) u127 127),(R u62 Z2365 62),(R u62 Z2365 62)⟩,⟨Z3355,Z6664,Z3355,Z3355⟩⟩⟩,⟨⟨⟨Z158,Z3642,(R Z6910 u75 75),Z158⟩,⟨Z882,(R Z4763 u84 84),Z882,Z882⟩,⟨Z1871,(R Z5284 u127 127),Z1871,Z1871⟩,⟨(R u116 Z2645 116),(R Z5821 u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u7 Z344 7),Z3829,Z7158,(R u7 Z344 7)⟩,⟨Z1100,(R Z4911 u84 84),Z1100,Z1100⟩,⟨(R u100 Z2067 100),(R (R Z5427 u93 93) u117 117),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u116 Z2923 116),Z6084,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z550,(R Z4152 u84 84),Z7384,Z550⟩,⟨(R Z1340 u92 92),(R (R Z5032 u109 109) u117 117),(R Z1340 u92 92),(R Z1340 u92 92)⟩,⟨Z2245,(R (R Z5598 u32 32) u96 96),Z2245,Z2245⟩,⟨(R u62 Z3182 62),Z6392,(R u62 Z3182 62),(R u62 Z3182 62)⟩⟩,⟨⟨Z699,(R (R (R Z4440 u32 32) u96 96) u109 109),(R Z7717 u55 55),Z699⟩,⟨(R u65 Z1692 65),(R Z5150 u84 84),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2411,Z5723,Z2411,Z2411⟩,⟨Z3413,Z6732,Z3413,Z3413⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z6794,(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R (R (R Z4468 u32 32) u96 96) u127 127),Z7823,(R u71 Z745 71)⟩,⟨Z1746,(R (R Z5186 u84 84) u127 127),Z1746,Z1746⟩,⟨Z2467,(R Z5752 u127 127),Z2467,Z2467⟩⟩,⟨⟨Z267,Z3712,Z6965,Z267⟩,⟨Z926,(R (R Z4818 u93 93) u109 109),Z926,Z926⟩,⟨Z1937,(R (R Z5341 u32 32) u96 96),Z1937,Z1937⟩,⟨Z2725,(R Z5864 u117 117),Z2725,Z2725⟩⟩,⟨⟨(R u65 Z421 65),Z3877,(R Z7218 u75 75),(R u65 Z421 65)⟩,⟨Z1127,(R (R Z4953 u32 32) u96 96),Z1127,Z1127⟩,⟨(R Z2131 u109 109),Z5466,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2956 121),(R Z6184 u75 75),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z590,Z4227,Z7492,Z590⟩,⟨(R u28 Z1408 28),(R Z5070 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨(R u100 Z2277 100),(R (R Z5618 u32 32) u96 96),(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3209 126),(R Z6492 u55 55),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3530,(R Z6838 u55 55),(R u1 Z37 1)⟩,⟨Z795,Z4610,Z795,Z795⟩,⟨(R Z1790 u36 36),(R (R (R Z5222 u32 32) u93 93) u96 96),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2506,(R Z5779 u117 117),Z2506,Z2506⟩⟩,⟨⟨(R u7 Z306 7),Z3755,Z7010,(R u7 Z306 7)⟩,⟨(R u28 Z975 28),(R Z4858 u127 127),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨Z1976,Z5375,Z1976,Z1976⟩,⟨(R u62 Z2787 62),Z5980,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨Z472,(R (R Z3998 u32 32) u96 96),(R Z7267 u75 75),Z472⟩,⟨(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R Z4984 u32 32) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96),(R (R (R Z1229 u84 84) u87 87) u96 96)⟩,⟨Z2183,(R (R (R (R Z5513 u32 32) u93 93) u96 96) u109 109),Z2183,Z2183⟩,⟨(R u126 (R u121 Z2998 121) 126),Z6264,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z625,(R Z4316 u93 93),Z7585,Z625⟩,⟨(R u62 Z1509 62),(R (R Z5101 u84 84) u127 127),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2318,(R (R (R Z5634 u32 32) u96 96) u117 117),Z2318,Z2318⟩,⟨Z3323,Z6592,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3591,Z6895,(R u65 Z69 65)⟩,⟨(R u65 Z845 65),(R (R Z4720 u117 117) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1853 100),Z5262,(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨Z2585,(R Z5806 u127 127),Z2585,Z2585⟩⟩,⟨⟨(R u71 Z331 71),Z3787,Z7064,(R u71 Z331 71)⟩,⟨(R (R (R Z1073 u87 87) u93 93) u117 117),Z4887,(R (R (R Z1073 u87 87) u93 93) u117 117),(R (R (R Z1073 u87 87) u93 93) u117 117)⟩,⟨(R u71 Z2022 71),(R Z5404 u117 117),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z2878,Z6043,Z2878,Z2878⟩⟩,⟨⟨Z491,(R (R Z4072 u32 32) u96 96),Z7308,Z491⟩,⟨(R u28 Z1290 28),Z5014,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2212,(R (R Z5559 u93 93) u109 109),Z2212,Z2212⟩,⟨(R u121 Z3060 121),Z6336,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨Z678,(R (R Z4390 u93 93) u109 109),(R Z7659 u55 55),Z678⟩,⟨Z1579,(R (R (R (R Z5126 u32 32) u84 84) u96 96) u127 127),Z1579,Z1579⟩,⟨(R u126 Z2388 126),(R (R Z5650 u32 32) u96 96),(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3373,Z6692,Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3649,Z6918,(R Z165 u36 36)⟩,⟨Z897,(R (R Z4767 u84 84) u127 127),Z897,Z897⟩,⟨Z1885,(R Z5299 u117 117),Z1885,Z1885⟩,⟨Z2651,(R (R Z5831 u109 109) u127 127),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z364 71),Z3837,(R Z7169 u55 55),(R u71 Z364 71)⟩,⟨Z1105,(R (R Z4920 u84 84) u127 127),Z1105,Z1105⟩,⟨Z2071,(R (R Z5434 u32 32) u96 96),Z2071,Z2071⟩,⟨(R u57 Z2938 57),Z6108,(R u57 Z2938 57),(R u57 Z2938 57)⟩⟩,⟨⟨(R u28 Z554 28),(R Z4168 u84 84),Z7400,(R u28 Z554 28)⟩,⟨(R u28 Z1349 28),Z5037,(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2252,(R (R Z5602 u32 32) u96 96),Z2252,Z2252⟩,⟨(R u62 Z3192 62),Z6408,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z703,(R (R Z4447 u32 32) u96 96),Z7727,Z703⟩,⟨(R u65 Z1700 65),(R Z5155 u84 84),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2423,(R Z5730 u109 109),Z2423,Z2423⟩,⟨Z3424,(R Z6748 u75 75),Z3424,Z3424⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3441,(R Z6759 u75 75),(R u1 Z6 1)⟩,⟨(R u7 Z713 7),(R (R (R Z4455 u32 32) u96 96) u117 117),Z7779,(R u7 Z713 7)⟩,⟨Z1712,(R (R Z5164 u84 84) u127 127),Z1712,Z1712⟩,⟨(R Z2449 u109 109),Z5736,(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨Z194,Z3671,(R Z6931 u55 55),Z194⟩,⟨Z910,Z4777,Z910,Z910⟩,⟨(R Z1919 u109 109),Z5310,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u116 Z2693 116),(R Z5842 u127 127),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨(R u71 Z369 71),Z3859,(R Z7193 u75 75),(R u71 Z369 71)⟩,⟨Z1112,(R Z4929 u109 109),Z1112,Z1112⟩,⟨Z2083,(R (R (R Z5439 u32 32) u96 96) u117 117),Z2083,Z2083⟩,⟨(R u57 Z2945 57),Z6128,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z559,(R Z4184 u84 84),Z7440,Z559⟩,⟨(R Z1389 u92 92),Z5045,(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨(R Z2264 u36 36),(R (R (R Z5607 u32 32) u96 96) u127 127),(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R u126 Z3198 126),Z6436,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3501,Z6809,(R u65 Z26 65)⟩,⟨Z759,Z4544,(R Z7836 u55 55),Z759⟩,⟨(R u100 Z1753 100),(R (R Z5195 u32 32) u96 96),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R Z2480 u64 64),Z5759,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z287,Z3729,Z6977,Z287⟩,⟨Z942,(R (R Z4831 u32 32) u96 96),Z942,Z942⟩,⟨Z1956,(R (R Z5346 u32 32) u96 96),Z1956,Z1956⟩,⟨(R Z2741 u55 55),Z5890,(R Z2741 u55 55),(R Z2741 u55 55)⟩⟩,⟨⟨Z440,Z3882,(R (R Z7226 u55 55) u75 75),Z440⟩,⟨(R u7 Z1141 7),Z4960,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2149,Z5474,Z2149,Z2149⟩,⟨(R u121 Z2961 121),(R Z6212 u75 75),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R (R Z597 u75 75) u92 92),(R Z4260 u93 93),Z7513,(R (R Z597 u75 75) u92 92)⟩,⟨(R u28 Z1418 28),(R Z5082 u84 84),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u100 Z2283 100),(R (R Z5623 u32 32) u96 96),(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R Z3234 u64 64),Z6516,(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3547,Z6878,(R u1 Z42 1)⟩,⟨(R Z807 u96 96),(R Z4644 u109 109),(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R u100 Z1797 100),(R (R Z5236 u32 32) u96 96),(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u121 Z2535 121),(R Z5790 u109 109),(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3760,(R Z7026 u55 55),(R u7 Z315 7)⟩,⟨(R u28 Z984 28),Z4866,(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u7 Z1990 7),(R Z5382 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u126 Z2812 126),Z6008,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z479,Z4011,(R Z7279 u75 75),Z479⟩,⟨(R u57 Z1239 57),(R (R Z4989 u32 32) u96 96),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2189,(R (R (R Z5518 u32 32) u93 93) u96 96),Z2189,Z2189⟩,⟨(R u57 Z3022 57),Z6281,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R (R Z650 u93 93) u109 109),Z4328,Z7602,(R (R Z650 u93 93) u109 109)⟩,⟨(R u126 Z1544 126),(R (R (R Z5114 u84 84) u93 93) u127 127),(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u62 Z2351 62),(R (R (R Z5639 u32 32) u96 96) u117 117),(R u62 Z2351 62),(R u62 Z2351 62)⟩,⟨Z3333,(R Z6628 u55 55),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3609,(R Z6901 u75 75),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z854 65),Z4749,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1859 100),(R Z5273 u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨Z2613,(R (R Z5813 u117 117) u127 127),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z337 7),Z3806,Z7103,(R u7 Z337 7)⟩,⟨Z1078,(R Z4899 u117 117),Z1078,Z1078⟩,⟨(R Z2052 u36 36),(R (R Z5414 u117 117) u127 127),(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R u116 Z2905 116),Z6057,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨Z517,(R (R (R Z4137 u32 32) u84 84) u96 96),Z7339,Z517⟩,⟨Z1313,Z5019,Z1313,Z1313⟩,⟨(R Z2237 u75 75),(R (R Z5564 u93 93) u109 109),(R Z2237 u75 75),(R Z2237 u75 75)⟩,⟨Z3103,Z6359,Z3103,Z3103⟩⟩,⟨⟨Z684,(R (R Z4428 u32 32) u96 96),Z7674,Z684⟩,⟨Z1659,(R Z5142 u84 84),Z1659,Z1659⟩,⟨(R Z2396 u109 109),Z5712,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3382,Z6716,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3451,Z6767,(R u1 Z14 1)⟩,⟨(R u7 Z720 7),(R (R Z4460 u32 32) u96 96),Z7791,(R u7 Z720 7)⟩,⟨(R Z1734 u36 36),(R (R Z5174 u84 84) u117 117),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R (R Z2453 u109 109) u127 127),Z5741,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3690,Z6942,(R u7 (R u1 Z207 1) 7)⟩,⟨(R Z914 u84 84),(R Z4785 u93 93),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R (R Z1923 u109 109) u117 117),(R Z5319 u109 109),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u116 (R u100 Z2698 100) 116),(R (R Z5849 u117 117) u127 127),(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3863,(R Z7199 u75 75),(R u1 Z389 1)⟩,⟨Z1118,Z4941,Z1118,Z1118⟩,⟨(R u57 Z2095 57),Z5454,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z2949 121),Z6148,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4200 u93 93),Z7458,(R u28 Z563 28)⟩,⟨(R Z1393 u75 75),(R Z5056 u127 127),(R Z1393 u75 75),(R Z1393 u75 75)⟩,⟨(R u100 Z2270 100),(R (R Z5611 u32 32) u96 96),(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R u126 Z3202 126),Z6460,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3519,(R Z6817 u55 55),(R u65 Z30 65)⟩,⟨(R Z779 u32 32),(R Z4575 u117 117),(R Z7850 u55 55),(R Z779 u32 32)⟩,⟨Z1757,Z5206,Z1757,Z1757⟩,⟨Z2498,(R Z5766 u109 109),Z2498,Z2498⟩⟩,⟨⟨Z293,Z3737,Z6983,Z293⟩,⟨(R (R Z966 u84 84) u87 87),(R (R Z4835 u32 32) u96 96),(R (R Z966 u84 84) u87 87),(R (R Z966 u84 84) u87 87)⟩,⟨Z1966,(R (R Z5350 u32 32) u96 96),Z1966,Z1966⟩,⟨Z2772,(R Z5950 u55 55),Z2772,Z2772⟩⟩,⟨⟨Z459,Z3886,(R Z7257 u75 75),Z459⟩,⟨Z1189,(R (R Z4971 u93 93) u109 109),Z1189,Z1189⟩,⟨Z2159,(R (R Z5487 u109 109) u127 127),Z2159,Z2159⟩,⟨(R u62 (R u57 Z2966 57) 62),(R (R Z6232 u55 55) u75 75),(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z606,Z4274,Z7518,Z606⟩,⟨Z1461,(R (R (R Z5089 u32 32) u84 84) u96 96),Z1461,Z1461⟩,⟨Z2287,(R (R (R Z5627 u32 32) u96 96) u109 109),Z2287,Z2287⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z6532 u55 55),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3564,Z6887,(R u65 Z62 65)⟩,⟨Z811,(R Z4679 u117 117),Z811,Z811⟩,⟨(R u100 Z1845 100),(R (R Z5240 u32 32) u96 96),(R u100 Z1845 100),(R u100 Z1845 100)⟩,⟨(R u121 Z2548 121),(R (R Z5795 u109 109) u127 127),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z319 71),Z3775,(R Z7038 u75 75),(R u71 Z319 71)⟩,⟨Z1027,Z4871,Z1027,Z1027⟩,⟨(R u71 Z2010 71),(R Z5390 u109 109),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u126 Z2818 126),(R Z6028 u55 55),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z483,(R Z4035 u117 117),(R (R Z7289 u55 55) u75 75),Z483⟩,⟨(R u121 Z1270 121),Z5005,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2196,(R (R Z5538 u93 93) u117 117),Z2196,Z2196⟩,⟨(R u57 Z3032 57),Z6300,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z654,(R Z4356 u117 117),Z7627,Z654⟩,⟨Z1566,(R (R (R (R Z5119 u32 32) u84 84) u96 96) u109 109),Z1566,Z1566⟩,⟨(R u62 Z2360 62),(R (R (R Z5643 u32 32) u96 96) u117 117),(R u62 Z2360 62),(R u62 Z2360 62)⟩,⟨Z3351,(R Z6652 u55 55),Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3620,(R Z6906 u75 75),(R u71 (R u65 Z126 65) 71)⟩,⟨Z875,(R Z4758 u84 84),Z875,Z875⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5277 u109 109),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨(R Z2637 u52 52),(R Z5818 u109 109),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z341 7),Z3826,Z7141,(R u7 Z341 7)⟩,⟨Z1087,(R (R Z4907 u84 84) u93 93),Z1087,Z1087⟩,⟨(R u100 Z2057 100),(R Z5422 u93 93),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u116 Z2916 116),Z6072,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z547,(R Z4146 u84 84),Z7371,Z547⟩,⟨(R Z1337 u92 92),(R Z5028 u127 127),(R Z1337 u92 92),(R Z1337 u92 92)⟩,⟨(R Z2241 u75 75),(R (R Z5576 u93 93) u127 127),(R Z2241 u75 75),(R Z2241 u75 75)⟩,⟨(R u62 (R u57 Z3129 57) 62),Z6376,(R u62 (R u57 Z3129 57) 62),(R u62 (R u57 Z3129 57) 62)⟩⟩,⟨⟨Z692,(R (R Z4434 u32 32) u96 96),Z7698,Z692⟩,⟨(R u1 Z1672 1),(R (R Z5147 u84 84) u127 127),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2404,(R Z5716 u127 127),Z2404,Z2404⟩,⟨Z3388,Z6725,Z3388,Z3388⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3458,Z6788,(R u1 Z18 1)⟩,⟨(R u71 Z733 71),(R (R Z4464 u32 32) u96 96),(R Z7811 u55 55),(R u71 Z733 71)⟩,⟨(R u100 Z1741 100),(R Z5180 u84 84),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2461,(R Z5747 u117 117),Z2461,Z2461⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3707,Z6955,(R u71 (R u65 Z233 65) 71)⟩,⟨Z919,(R (R Z4800 u32 32) u96 96),Z919,Z919⟩,⟨Z1928,(R (R Z5332 u93 93) u109 109),Z1928,Z1928⟩,⟨(R u116 (R u100 Z2706 100) 116),(R Z5858 u117 117),(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩⟩,⟨⟨(R u1 Z404 1),Z3874,(R Z7204 u75 75),(R u1 Z404 1)⟩,⟨Z1124,Z4946,Z1124,Z1124⟩,⟨(R u121 Z2119 121),Z5458,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2953 121),(R Z6172 u75 75),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z583,(R Z4221 u109 109),Z7483,Z583⟩,⟨(R u28 Z1402 28),(R (R Z5065 u84 84) u109 109),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2274,(R (R Z5615 u32 32) u96 96),Z2274,Z2274⟩,⟨(R u126 Z3206 126),Z6476,(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3525,Z6830,(R u65 Z34 65)⟩,⟨Z785,Z4598,Z785,Z785⟩,⟨(R Z1787 u36 36),Z5216,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2503,Z5771,Z2503,Z2503⟩⟩,⟨⟨Z297,Z3752,(R Z6991 u55 55),Z297⟩,⟨Z971,Z4852,Z971,Z971⟩,⟨Z1973,Z5370,Z1973,Z1973⟩,⟨(R u62 Z2781 62),Z5968,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨Z467,Z3990,(R (R Z7264 u55 55) u75 75),Z467⟩,⟨(R Z1206 u32 32),(R (R Z4981 u32 32) u96 96),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨Z2171,(R (R (R Z5510 u32 32) u93 93) u96 96),Z2171,Z2171⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6248,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z620,Z4292,Z7557,Z620⟩,⟨Z1472,(R (R Z5094 u84 84) u109 109),Z1472,Z1472⟩,⟨Z2306,(R (R (R (R Z5631 u32 32) u96 96) u109 109) u127 127),Z2306,Z2306⟩,⟨Z3320,Z6584,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3581,Z6892,(R u65 Z66 65)⟩,⟨(R u1 Z828 1),(R Z4712 u117 117),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u100 Z1849 100),(R (R Z5244 u32 32) u96 96),(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R Z2581 u52 52),Z5799,(R Z2581 u52 52),(R Z2581 u52 52)⟩⟩,⟨⟨(R u71 Z326 71),Z3782,Z7054,(R u71 Z326 71)⟩,⟨Z1046,(R (R Z4879 u109 109) u117 117),Z1046,Z1046⟩,⟨(R u71 Z2018 71),Z5397,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R (R (R Z2875 u87 87) u117 117) u127 127),(R Z6036 u75 75),(R (R (R Z2875 u87 87) u117 117) u127 127),(R (R (R Z2875 u87 87) u117 117) u127 127)⟩⟩,⟨⟨Z488,Z4060,Z7301,Z488⟩,⟨(R Z1282 u93 93),Z5009,(R Z1282 u93 93),(R Z1282 u93 93)⟩,⟨Z2206,(R (R Z5551 u93 93) u109 109),Z2206,Z2206⟩,⟨(R u121 Z3048 121),Z6324,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z663,(R (R (R Z4371 u32 32) u93 93) u96 96),Z7639,Z663⟩,⟨(R Z1574 u32 32),(R (R (R (R Z5123 u32 32) u84 84) u96 96) u117 117),(R Z1574 u32 32),(R Z1574 u32 32)⟩,⟨(R u62 Z2367 62),(R (R (R Z5647 u32 32) u96 96) u117 117),(R u62 Z2367 62),(R u62 Z2367 62)⟩,⟨Z3357,(R Z6672 u55 55),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z162,Z3644,(R Z6911 u75 75),Z162⟩,⟨Z885,(R (R Z4764 u84 84) u117 117),Z885,Z885⟩,⟨Z1873,(R (R Z5288 u109 109) u117 117),Z1873,Z1873⟩,⟨(R u116 Z2646 116),(R (R Z5822 u109 109) u127 127),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z361 71),Z3830,Z7159,(R u71 Z361 71)⟩,⟨Z1101,(R (R Z4913 u84 84) u109 109),Z1101,Z1101⟩,⟨(R u100 Z2068 100),(R (R Z5430 u93 93) u127 127),(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2928,Z6092,Z2928,Z2928⟩⟩,⟨⟨Z551,(R Z4154 u84 84),(R Z7391 u55 55),Z551⟩,⟨Z1341,(R Z5034 u109 109),Z1341,Z1341⟩,⟨Z2246,(R (R Z5599 u32 32) u96 96),Z2246,Z2246⟩,⟨(R u62 Z3183 62),(R Z6400 u55 55),(R u62 Z3183 62),(R u62 Z3183 62)⟩⟩,⟨⟨Z700,(R (R Z4442 u32 32) u96 96),Z7720,Z700⟩,⟨(R u65 Z1694 65),(R Z5151 u84 84),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2413,(R Z5725 u109 109),Z2413,Z2413⟩,⟨Z3415,Z6733,Z3415,Z3415⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3472,Z6795,(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z4515,(R Z7826 u55 55),(R u71 Z746 71)⟩,⟨(R u100 Z1749 100),(R (R Z5187 u84 84) u117 117),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2469,(R Z5753 u109 109),Z2469,Z2469⟩⟩,⟨⟨Z268,Z3713,Z6973,Z268⟩,⟨Z935,(R (R Z4827 u32 32) u96 96),Z935,Z935⟩,⟨Z1948,(R (R Z5342 u32 32) u96 96),Z1948,Z1948⟩,⟨Z2726,(R Z5868 u127 127),Z2726,Z2726⟩⟩,⟨⟨(R u65 Z422 65),Z3878,(R Z7219 u75 75),(R u65 Z422 65)⟩,⟨Z1128,Z4955,Z1128,Z1128⟩,⟨Z2136,Z5467,Z2136,Z2136⟩,⟨(R u121 Z2957 121),(R Z6188 u75 75),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R (R Z593 u75 75) u92 92),Z4231,Z7496,(R (R Z593 u75 75) u92 92)⟩,⟨(R u28 Z1409 28),(R (R (R Z5075 u32 32) u84 84) u96 96),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2278,(R (R Z5619 u32 32) u96 96),Z2278,Z2278⟩,⟨(R u126 Z3210 126),Z6500,(R u126 Z3210 126),(R u126 Z3210 126)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3531,Z6852,(R u1 Z38 1)⟩,⟨Z797,(R Z4618 u127 127),Z797,Z797⟩,⟨Z1791,(R Z5224 u93 93),Z1791,Z1791⟩,⟨Z2507,Z5781,Z2507,Z2507⟩⟩,⟨⟨(R u7 Z308 7),Z3756,Z7016,(R u7 Z308 7)⟩,⟨Z976,Z4859,Z976,Z976⟩,⟨Z1977,Z5376,Z1977,Z1977⟩,⟨(R u62 Z2789 62),Z5984,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨Z473,(R (R Z3999 u32 32) u96 96),(R Z7268 u75 75),Z473⟩,⟨(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R Z4985 u32 32) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96),(R (R (R Z1230 u84 84) u87 87) u96 96)⟩,⟨Z2185,(R (R (R Z5514 u32 32) u93 93) u96 96),Z2185,Z2185⟩,⟨Z3018,Z6268,Z3018,Z3018⟩⟩,⟨⟨Z626,(R (R Z4317 u32 32) u96 96),(R Z7587 u55 55),Z626⟩,⟨(R u62 Z1510 62),(R (R (R (R Z5102 u32 32) u84 84) u93 93) u96 96),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨Z2319,(R (R Z5635 u32 32) u96 96),Z2319,Z2319⟩,⟨Z3324,(R Z6600 u55 55),Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3593,Z6896,(R u65 Z70 65)⟩,⟨(R u65 Z847 65),Z4724,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u116 (R u100 Z1854 100) 116),(R Z5264 u117 117),(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R Z2586 u52 52),(R Z5807 u117 117),(R Z2586 u52 52),(R Z2586 u52 52)⟩⟩,⟨⟨(R (R u71 Z333 71) u87 87),Z3789,Z7068,(R (R u71 Z333 71) u87 87)⟩,⟨(R (R Z1074 u93 93) u117 117),(R Z4888 u127 127),(R (R Z1074 u93 93) u117 117),(R (R Z1074 u93 93) u117 117)⟩,⟨(R u71 Z2023 71),Z5405,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2894,Z6044,Z2894,Z2894⟩⟩,⟨⟨Z492,Z4082,Z7309,Z492⟩,⟨(R u28 Z1291 28),Z5015,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨Z2220,(R (R Z5560 u93 93) u109 109),Z2220,Z2220⟩,⟨Z3071,Z6340,Z3071,Z3071⟩⟩,⟨⟨Z679,(R (R Z4392 u93 93) u109 109),Z7661,Z679⟩,⟨(R (R (R Z1600 u87 87) u93 93) u96 96),(R Z5138 u84 84),(R (R (R Z1600 u87 87) u93 93) u96 96),(R (R (R Z1600 u87 87) u93 93) u96 96)⟩,⟨(R u126 Z2390 126),(R (R (R Z5651 u32 32) u96 96) u127 127),(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3375,(R Z6700 u55 55),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3651,Z6920,(R Z166 u36 36)⟩,⟨Z899,Z4768,Z899,Z899⟩,⟨Z1888,Z5300,Z1888,Z1888⟩,⟨Z2655,(R (R Z5833 u109 109) u117 117),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z365 71),Z3839,(R Z7179 u75 75),(R u71 Z365 71)⟩,⟨Z1106,Z4921,Z1106,Z1106⟩,⟨Z2072,(R (R (R Z5435 u32 32) u96 96) u109 109),Z2072,Z2072⟩,⟨(R u57 Z2939 57),Z6112,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z555,(R Z4170 u84 84),Z7414,Z555⟩,⟨Z1358,(R Z5038 u117 117),Z1358,Z1358⟩,⟨Z2254,(R (R Z5603 u32 32) u96 96),Z2254,Z2254⟩,⟨(R u62 Z3193 62),Z6416,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z704,(R (R Z4448 u32 32) u96 96),(R Z7729 u55 55),Z704⟩,⟨(R u65 Z1701 65),(R (R Z5156 u84 84) u127 127),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2426,(R (R Z5731 u109 109) u127 127),Z2426,Z2426⟩,⟨Z3425,(R Z6749 u75 75),Z3425,Z3425⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3443,(R Z6760 u75 75),(R u1 Z7 1)⟩,⟨(R u7 Z714 7),(R (R (R Z4456 u32 32) u96 96) u117 117),Z7783,(R u7 Z714 7)⟩,⟨Z1720,(R (R Z5165 u84 84) u109 109),Z1720,Z1720⟩,⟨(R (R Z2450 u109 109) u127 127),(R Z5737 u127 127),(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3675,Z6932,(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z911 u84 84),(R Z4780 u117 117),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R Z1920 u117 117),(R Z5312 u127 127),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u116 Z2694 116),Z5845,(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z370 71),Z3860,(R Z7195 u75 75),(R u71 Z370 71)⟩,⟨Z1114,Z4930,Z1114,Z1114⟩,⟨(R u57 Z2086 57),(R (R Z5440 u32 32) u96 96),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2946 57),Z6136,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u28 Z560 28),(R (R Z4186 u84 84) u127 127),(R Z7443 u55 55),(R u28 Z560 28)⟩,⟨(R (R Z1390 u75 75) u92 92),(R Z5046 u127 127),(R (R Z1390 u75 75) u92 92),(R (R Z1390 u75 75) u92 92)⟩,⟨(R Z2267 u36 36),(R (R Z5608 u32 32) u96 96),(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3199 126),Z6440,(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3503,Z6813,(R u65 Z27 65)⟩,⟨Z769,Z4548,Z7837,Z769⟩,⟨(R u100 Z1754 100),Z5198,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2485,(R Z5761 u109 109),Z2485,Z2485⟩⟩,⟨⟨Z289,Z3732,Z6978,Z289⟩,⟨Z943,(R (R Z4832 u32 32) u96 96),Z943,Z943⟩,⟨Z1957,(R (R Z5347 u32 32) u96 96),Z1957,Z1957⟩,⟨(R Z2743 u55 55),Z5918,(R Z2743 u55 55),(R Z2743 u55 55)⟩⟩,⟨⟨Z452,Z3883,(R Z7227 u75 75),Z452⟩,⟨(R u7 Z1143 7),(R (R (R Z4966 u32 32) u93 93) u96 96),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2151,(R Z5480 u127 127),Z2151,Z2151⟩,⟨(R u121 Z2962 121),(R Z6216 u75 75),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z598 u92 92),(R (R Z4262 u32 32) u96 96),Z7514,(R Z598 u92 92)⟩,⟨Z1449,(R Z5086 u84 84),Z1449,Z1449⟩,⟨Z2284,(R (R (R Z5624 u32 32) u96 96) u127 127),Z2284,Z2284⟩,⟨(R u126 Z3301 126),Z6521,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3548,(R Z6884 u75 75),(R u1 Z43 1)⟩,⟨(R Z808 u96 96),Z4651,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R u100 Z1799 100),(R (R Z5237 u32 32) u96 96),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u121 Z2541 121),(R Z5791 u109 109),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3762,Z7027,(R u7 Z316 7)⟩,⟨(R u28 Z987 28),(R Z4867 u127 127),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u7 Z1992 7),Z5383,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u126 Z2813 126),Z6012,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z480,Z4012,(R Z7283 u75 75),Z480⟩,⟨(R u57 Z1242 57),(R (R (R Z4990 u32 32) u96 96) u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2190,(R (R (R Z5519 u32 32) u93 93) u96 96),Z2190,Z2190⟩,⟨(R u57 Z3029 57),Z6284,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R (R Z651 u93 93) u109 109),Z4334,(R Z7604 u55 55),(R (R Z651 u93 93) u109 109)⟩,⟨(R u126 Z1545 126),(R (R (R Z5116 u32 32) u84 84) u96 96),(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u62 Z2354 62),(R (R Z5640 u32 32) u96 96),(R u62 Z2354 62),(R u62 Z2354 62)⟩,⟨Z3335,Z6632,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3610,(R Z6902 u75 75),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z856 65),(R Z4751 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5274,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2629,(R Z5815 u127 127),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z338 7),Z3808,Z7112,(R u7 Z338 7)⟩,⟨Z1079,(R (R Z4900 u117 117) u127 127),Z1079,Z1079⟩,⟨(R Z2053 u36 36),Z5415,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R u116 Z2910 116),Z6059,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z518,(R (R (R Z4138 u32 32) u84 84) u96 96),Z7346,Z518⟩,⟨Z1322,(R Z5020 u127 127),Z1322,Z1322⟩,⟨(R Z2238 u75 75),(R (R (R Z5565 u93 93) u109 109) u127 127),(R Z2238 u75 75),(R Z2238 u75 75)⟩,⟨(R Z3120 u92 92),Z6360,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z685,(R (R Z4430 u32 32) u96 96),Z7675,Z685⟩,⟨(R u1 Z1663 1),(R (R Z5144 u84 84) u117 117),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2401,(R Z5713 u117 117),Z2401,Z2401⟩,⟨Z3384,Z6717,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3452,Z6773,(R u1 Z15 1)⟩,⟨(R u7 Z722 7),(R (R Z4461 u32 32) u96 96),(R Z7795 u55 55),(R u7 Z722 7)⟩,⟨(R Z1735 u36 36),(R Z5176 u84 84),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2454,(R Z5743 u117 117),Z2454,Z2454⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3691,Z6947,(R u71 (R u65 Z221 65) 71)⟩,⟨Z915,(R (R Z4786 u32 32) u96 96),Z915,Z915⟩,⟨Z1924,Z5325,Z1924,Z1924⟩,⟨(R u116 (R u100 Z2700 100) 116),(R Z5851 u127 127),(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩⟩,⟨⟨(R u1 Z392 1),Z3866,(R (R Z7201 u55 55) u75 75),(R u1 Z392 1)⟩,⟨Z1119,Z4942,Z1119,Z1119⟩,⟨(R u57 Z2102 57),Z5455,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2950 121),Z6152,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z564,(R (R Z4203 u32 32) u96 96),(R Z7460 u55 55),Z564⟩,⟨(R u28 Z1396 28),(R (R (R Z5060 u32 32) u84 84) u96 96),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2271,(R (R Z5612 u32 32) u96 96),Z2271,Z2271⟩,⟨(R u126 Z3203 126),Z6464,(R u126 Z3203 126),(R u126 Z3203 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3521,Z6818,(R u65 Z31 65)⟩,⟨Z780,Z4579,Z780,Z780⟩,⟨Z1758,(R (R Z5209 u32 32) u96 96),Z1758,Z1758⟩,⟨Z2499,Z5768,Z2499,Z2499⟩⟩,⟨⟨Z294,Z3738,Z6985,Z294⟩,⟨(R Z967 u84 84),(R (R Z4836 u32 32) u96 96),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1969,(R (R (R Z5351 u32 32) u96 96) u127 127),Z1969,Z1969⟩,⟨(R u62 Z2774 62),Z5956,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z461,Z3974,(R Z7258 u75 75),Z461⟩,⟨Z1195,(R (R Z4975 u93 93) u117 117),Z1195,Z1195⟩,⟨Z2161,Z5488,Z2161,Z2161⟩,⟨(R u62 (R u57 Z2970 57) 62),Z6236,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨Z609,Z4280,Z7519,Z609⟩,⟨Z1464,(R Z5091 u84 84),Z1464,Z1464⟩,⟨(R u100 Z2288 100),(R (R (R (R Z5628 u32 32) u96 96) u109 109) u117 117),(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨Z3317,Z6572,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3566,Z6888,(R u65 Z63 65)⟩,⟨(R u1 Z814 1),Z4683,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1846 100),(R (R Z5241 u32 32) u96 96),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R Z2556 u117 117),Z5796,(R Z2556 u117 117),(R Z2556 u117 117)⟩⟩,⟨⟨(R u71 Z320 71),Z3776,(R Z7040 u75 75),(R u71 Z320 71)⟩,⟨Z1032,Z4874,Z1032,Z1032⟩,⟨(R u71 Z2012 71),(R Z5391 u109 109),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R Z2872 u117 117) u127 127),Z6030,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z485,(R Z4036 u117 117),(R (R Z7291 u55 55) u75 75),Z485⟩,⟨(R u121 Z1271 121),Z5006,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2198,(R Z5540 u93 93),Z2198,Z2198⟩,⟨(R u57 Z3033 57),Z6304,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z655,Z4364,(R Z7631 u55 55),Z655⟩,⟨Z1568,(R (R (R Z5120 u32 32) u84 84) u96 96),Z1568,Z1568⟩,⟨(R u62 Z2362 62),(R (R Z5644 u32 32) u96 96),(R u62 Z2362 62),(R u62 Z2362 62)⟩,⟨Z3352,Z6656,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3632,(R Z6908 u75 75),(R u71 (R u65 Z127 65) 71)⟩,⟨Z877,(R Z4759 u84 84),Z877,Z877⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5278,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨(R u116 Z2642 116),(R (R Z5819 u109 109) u117 117),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u7 Z342 7),Z3827,Z7148,(R u7 Z342 7)⟩,⟨Z1088,(R (R (R Z4908 u32 32) u84 84) u96 96),Z1088,Z1088⟩,⟨(R u100 Z2061 100),(R (R Z5423 u93 93) u109 109),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u116 Z2917 116),Z6076,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨Z548,(R Z4148 u84 84),(R Z7376 u55 55),Z548⟩,⟨(R Z1338 u92 92),(R Z5029 u109 109),(R Z1338 u92 92),(R Z1338 u92 92)⟩,⟨Z2242,(R (R (R Z5583 u93 93) u117 117) u127 127),Z2242,Z2242⟩,⟨(R u62 (R u57 Z3130 57) 62),Z6380,(R u62 (R u57 Z3130 57) 62),(R u62 (R u57 Z3130 57) 62)⟩⟩,⟨⟨Z693,(R (R Z4435 u32 32) u96 96),Z7701,Z693⟩,⟨(R u1 Z1677 1),(R Z5148 u84 84),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨Z2405,(R Z5717 u109 109),Z2405,Z2405⟩,⟨Z3390,Z6727,Z3390,Z3390⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,Z6789,(R u65 Z19 65)⟩,⟨(R u71 Z739 71),(R (R (R Z4466 u32 32) u96 96) u127 127),(R Z7814 u55 55),(R u71 Z739 71)⟩,⟨Z1743,(R (R Z5182 u84 84) u127 127),Z1743,Z1743⟩,⟨Z2463,(R Z5748 u117 117),Z2463,Z2463⟩⟩,⟨⟨Z247,Z3708,Z6962,Z247⟩,⟨Z921,(R (R (R Z4813 u32 32) u93 93) u96 96),Z921,Z921⟩,⟨Z1931,(R Z5334 u93 93),Z1931,Z1931⟩,⟨(R u116 (R u100 Z2709 100) 116),Z5860,(R u116 (R u100 Z2709 100) 116),(R u116 (R u100 Z2709 100) 116)⟩⟩,⟨⟨(R u1 Z405 1),Z3875,(R Z7206 u75 75),(R u1 Z405 1)⟩,⟨Z1125,Z4949,Z1125,Z1125⟩,⟨(R u121 Z2123 121),Z5461,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2954 121),(R Z6176 u75 75),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z585,(R Z4223 u109 109),(R Z7485 u55 55),Z585⟩,⟨(R u28 Z1403 28),(R Z5066 u84 84),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2275,(R (R (R Z5616 u32 32) u96 96) u127 127),Z2275,Z2275⟩,⟨(R u126 Z3207 126),Z6480,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨Z35,Z3527,Z6835,Z35⟩,⟨Z788,Z4602,Z788,Z788⟩,⟨(R Z1788 u36 36),(R Z5218 u117 117),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2504,Z5772,Z2504,Z2504⟩⟩,⟨⟨Z298,Z3753,Z7003,Z298⟩,⟨(R u28 Z972 28),(R Z4855 u117 117),(R u28 Z972 28),(R u28 Z972 28)⟩,⟨Z1974,Z5371,Z1974,Z1974⟩,⟨(R u62 Z2783 62),Z5972,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨Z469,Z3991,(R Z7265 u75 75),Z469⟩,⟨(R Z1207 u32 32),(R (R Z4982 u32 32) u96 96),(R Z1207 u32 32),(R Z1207 u32 32)⟩,⟨Z2175,(R (R (R Z5511 u32 32) u93 93) u96 96),Z2175,Z2175⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6252,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z621,Z4308,Z7579,Z621⟩,⟨Z1500,(R Z5095 u84 84),Z1500,Z1500⟩,⟨Z2310,(R (R Z5632 u32 32) u96 96),Z2310,Z2310⟩,⟨Z3321,Z6585,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3583,Z6893,(R u65 Z67 65)⟩,⟨(R u65 Z840 65),(R Z4715 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u116 (R u100 Z1850 100) 116),(R (R Z5245 u32 32) u96 96),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2582 u52 52),Z5800,(R Z2582 u52 52),(R Z2582 u52 52)⟩⟩,⟨⟨(R u71 Z327 71),Z3784,Z7056,(R u71 Z327 71)⟩,⟨Z1047,(R Z4881 u109 109),Z1047,Z1047⟩,⟨(R u71 Z2019 71),(R Z5399 u117 117),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2876 u87 87) u127 127),Z6040,(R (R Z2876 u87 87) u127 127),(R (R Z2876 u87 87) u127 127)⟩⟩,⟨⟨Z489,Z4064,Z7303,Z489⟩,⟨Z1288,Z5010,Z1288,Z1288⟩,⟨Z2207,(R Z5552 u93 93),Z2207,Z2207⟩,⟨(R u121 Z3058 121),Z6328,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨Z675,(R (R (R Z4372 u32 32) u93 93) u96 96),(R Z7642 u55 55),Z675⟩,⟨(R Z1577 u32 32),(R (R (R Z5124 u32 32) u84 84) u96 96),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨(R u62 Z2368 62),(R (R (R Z5648 u32 32) u96 96) u117 117),(R u62 Z2368 62),(R u62 Z2368 62)⟩,⟨Z3359,Z6680,Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3645,(R Z6912 u75 75),(R Z163 u36 36)⟩,⟨Z887,(R Z4765 u84 84),Z887,Z887⟩,⟨Z1877,(R Z5290 u109 109),Z1877,Z1877⟩,⟨(R u116 Z2648 116),(R Z5826 u109 109),(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨(R u71 Z362 71),Z3833,Z7163,(R u71 Z362 71)⟩,⟨Z1102,(R Z4914 u84 84),Z1102,Z1102⟩,⟨(R u100 Z2069 100),(R (R Z5432 u32 32) u96 96),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨(R u57 Z2933 57),(R Z6100 u55 55),(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4162 u84 84),Z7392,(R u28 Z552 28)⟩,⟨(R u28 Z1346 28),(R (R Z5035 u109 109) u127 127),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2248,(R (R (R Z5600 u32 32) u96 96) u109 109),Z2248,Z2248⟩,⟨(R u62 Z3190 62),Z6404,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z701,(R (R Z4443 u32 32) u96 96),Z7723,Z701⟩,⟨(R u65 Z1695 65),(R (R Z5153 u84 84) u117 117),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2415,(R Z5727 u109 109),Z2415,Z2415⟩,⟨Z3420,Z6739,Z3420,Z3420⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3489,Z6801,(R u65 Z23 65)⟩,⟨(R u71 Z751 71),Z4516,Z7827,(R u71 Z751 71)⟩,⟨(R u100 Z1750 100),(R (R Z5188 u84 84) u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2472,Z5754,Z2472,Z2472⟩⟩,⟨⟨Z269,Z3715,Z6974,Z269⟩,⟨Z938,(R (R Z4828 u32 32) u96 96),Z938,Z938⟩,⟨Z1949,(R (R Z5343 u32 32) u96 96),Z1949,Z1949⟩,⟨Z2729,(R Z5869 u117 117),Z2729,Z2729⟩⟩,⟨⟨(R u65 Z430 65),Z3879,(R Z7220 u75 75),(R u65 Z430 65)⟩,⟨(R u7 Z1132 7),Z4956,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2138,Z5470,Z2138,Z2138⟩,⟨(R u121 Z2958 121),(R Z6192 u75 75),(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨(R Z594 u75 75),(R Z4239 u117 117),Z7503,(R Z594 u75 75)⟩,⟨(R u28 Z1410 28),(R Z5077 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u100 Z2279 100),(R (R Z5620 u32 32) u96 96),(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨Z3230,Z6508,Z3230,Z3230⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3533,(R Z6855 u55 55),(R u1 Z39 1)⟩,⟨Z799,(R Z4623 u109 109),Z799,Z799⟩,⟨(R u100 Z1793 100),(R (R Z5227 u93 93) u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u57 Z2509 57),(R Z5783 u117 117),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z309 7),Z3757,(R Z7021 u55 55),(R u7 Z309 7)⟩,⟨(R u28 Z978 28),Z4861,(R u28 Z978 28),(R u28 Z978 28)⟩,⟨(R u7 Z1981 7),Z5379,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u62 Z2790 62),Z5988,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨Z476,(R (R Z4000 u32 32) u96 96),(R Z7272 u75 75),Z476⟩,⟨(R (R Z1231 u84 84) u87 87),(R (R Z4986 u32 32) u96 96),(R (R Z1231 u84 84) u87 87),(R (R Z1231 u84 84) u87 87)⟩,⟨Z2186,(R (R (R Z5515 u32 32) u93 93) u96 96),Z2186,Z2186⟩,⟨(R u57 Z3019 57),Z6272,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R Z646 u93 93),(R (R Z4318 u32 32) u96 96),Z7597,(R Z646 u93 93)⟩,⟨(R u62 Z1518 62),(R (R (R Z5107 u84 84) u93 93) u109 109),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨Z2320,(R (R Z5636 u32 32) u96 96),Z2320,Z2320⟩,⟨Z3325,Z6604,Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3595,Z6897,(R u65 Z71 65)⟩,⟨(R u65 Z849 65),Z4734,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5265,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2599 116),Z5809,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z334,Z3801,Z7073,Z334⟩,⟨(R (R (R Z1075 u87 87) u93 93) u117 117),(R Z4890 u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117),(R (R (R Z1075 u87 87) u93 93) u117 117)⟩,⟨Z2024,Z5406,Z2024,Z2024⟩,⟨(R (R (R Z2899 u52 52) u55 55) u64 64),Z6048,(R (R (R Z2899 u52 52) u55 55) u64 64),(R (R (R Z2899 u52 52) u55 55) u64 64)⟩⟩,⟨⟨Z503,Z4116,Z7323,Z503⟩,⟨(R u28 Z1299 28),Z5016,(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨Z2226,(R (R Z5561 u93 93) u109 109),Z2226,Z2226⟩,⟨(R u28 Z3081 28),(R Z6348 u55 55),(R u28 Z3081 28),(R u28 Z3081 28)⟩⟩,⟨⟨Z680,(R (R Z4408 u93 93) u117 117),Z7669,Z680⟩,⟨(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R Z5139 u84 84),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127),(R (R (R (R Z1601 u87 87) u93 93) u96 96) u127 127)⟩,⟨(R u126 Z2391 126),(R (R (R Z5652 u32 32) u96 96) u127 127),(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3376,(R Z6708 u55 55),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3661,Z6925,(R u100 Z182 100)⟩,⟨Z907,(R (R Z4771 u32 32) u96 96),Z907,Z907⟩,⟨Z1893,Z5301,Z1893,Z1893⟩,⟨Z2656,(R (R (R Z5834 u109 109) u117 117) u127 127),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z366 71),Z3841,(R Z7184 u75 75),(R u71 Z366 71)⟩,⟨Z1108,(R (R Z4924 u32 32) u96 96),Z1108,Z1108⟩,⟨(R u100 Z2073 100),(R (R Z5436 u32 32) u96 96),(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R u57 Z2940 57),Z6116,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u28 Z556 28),(R (R Z4176 u84 84) u117 117),Z7419,(R u28 Z556 28)⟩,⟨Z1378,Z5039,Z1378,Z1378⟩,⟨Z2255,(R (R (R Z5604 u32 32) u96 96) u117 117),Z2255,Z2255⟩,⟨(R (R u62 Z3194 62) u64 64),Z6424,(R (R u62 Z3194 62) u64 64),(R (R u62 Z3194 62) u64 64)⟩⟩,⟨⟨Z705,(R (R Z4450 u32 32) u96 96),(R Z7731 u55 55),Z705⟩,⟨(R u65 Z1703 65),(R Z5158 u84 84),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2432,Z5733,Z2432,Z2432⟩,⟨Z3427,(R Z6751 u75 75),Z3427,Z3427⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p40253 ok40253)
