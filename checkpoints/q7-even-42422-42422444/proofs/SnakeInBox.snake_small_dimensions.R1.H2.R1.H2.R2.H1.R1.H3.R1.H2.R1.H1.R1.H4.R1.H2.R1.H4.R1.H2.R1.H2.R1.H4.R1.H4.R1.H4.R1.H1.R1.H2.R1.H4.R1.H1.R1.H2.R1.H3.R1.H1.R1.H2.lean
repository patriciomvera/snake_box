import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1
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
private def s34958 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3195205) (lf 155653) (lf 155653)) (node (lf 720662262378037388) (lf 8486276978811053899804) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 11953868503918561476612) (lf 1080976068271882316) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 9003074085041039229092) (lf 7969687068957837836296) (lf 9003074085041039229092) (lf 9003074085041039229092))) (node (node (lf 1663115) (lf 3449251) (lf 1663115) (lf 1663115)) (node (lf 99517413499043) (lf 116559775957036) (lf 99517413499043) (lf 99517413499043)) (node (lf 42336231399437) (lf 131948912394330) (lf 42336231399437) (lf 42336231399437)) (node (lf 7315693613) (lf 8191264172823892541452) (lf 7315693613) (lf 7315693613))) (node (node (lf 12013707411) (lf 12483354682) (lf 12013707411) (lf 12013707411)) (node (lf 33538393350181) (lf 8264979113515059462196) (lf 33538393350181) (lf 33538393350181)) (node (lf 9003002017000365523092) (lf 1130488178797658132) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 958565) (lf 8560199065293870940192) (lf 958565) (lf 958565))) (node (node (lf 5972893717) (lf 1117019160754192486) (lf 5972893717) (lf 5972893717)) (node (lf 134152566751396) (lf 125358553464916) (lf 134152566751396) (lf 134152566751396)) (node (lf 6510321755) (lf 1130511269750145062) (lf 6510321755) (lf 6510321755)) (lf 3318163))) (node (node (node (lf 1335435) (lf 3473749) (lf 1335435) (lf 1335435)) (node (lf 10805829787) (lf 126454307012636) (lf 10805829787) (lf 10805829787)) (node (lf 1630279) (lf 963886875604074580) (lf 1630279) (lf 1630279)) (node (lf 9076870068535266394278) (lf 7453232278088559411208) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 7527046286980976582794) (lf 3473791) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1035923583015338118) (lf 7822338316140471222316) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449731147) (lf 1117018059967381604) (lf 7449731147) (lf 7449731147)) (node (lf 7449960495) (lf 7453232284685629177876) (lf 7449960495) (lf 7449960495))) (node (node (lf 117108257235091) (lf 15436177510) (lf 117108257235091) (lf 117108257235091)) (node (lf 1433647) (lf 954862084163272756) (lf 1433647) (lf 1433647)) (node (lf 8191327264458147414166) (lf 1130496975025029142) (lf 8191327264458147414166) (lf 8191327264458147414166)) (node (lf 136356019618006) (lf 8781695104366632828964) (lf 136356019618006) (lf 136356019618006))) (node (node (lf 7969714099905612644488) (lf 98966247473176) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 32439015923739) (lf 16107044954) (lf 32439015923739) (lf 32439015923739)) (node (lf 1008927826794610844) (lf 1130531061228175402) (lf 1008927826794610844) (lf 1008927826794610844)) (lf 3260687))) (node (node (node (lf 9463472261) (lf 3473761) (lf 9463472261) (lf 9463472261)) (node (lf 10625756950164884652056) (lf 954848888949997596) (lf 10625756950164884652056) (lf 10625756950164884652056)) (node (lf 1777863) (lf 1035944469642133588) (lf 1777863) (lf 1777863)) (node (lf 13282196226605860044900) (lf 8560181037701221892104) (lf 13282196226605860044900) (lf 13282196226605860044900))) (node (node (lf 1695883) (lf 1116976279532273688) (lf 1695883) (lf 1695883)) (node (lf 7046832165) (lf 963864885371519020) (lf 7046832165) (lf 7046832165)) (node (lf 1843405) (lf 1130484879457419272) (lf 1843405) (lf 1843405)) (node (lf 132507192074417) (lf 8191264178321450680342) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 7822230220957885309074) (lf 963886877550231636) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 16040452267) (lf 8855446060660679245876) (lf 16040452267) (lf 16040452267)) (node (lf 123709622509781) (lf 1130507970409906202) (lf 123709622509781) (lf 123709622509781)) (node (lf 761917) (lf 8560081977201117233194) (lf 761917) (lf 761917))) (node (node (lf 87421711769747) (lf 126454038577176) (lf 87421711769747) (lf 87421711769747)) (node (lf 4094009373) (lf 136355548954736) (lf 4094009373) (lf 4094009373)) (node (lf 53332690051161) (lf 1130514570298343492) (lf 53332690051161) (lf 53332690051161)) (lf 3293467))) (node (node (node (lf 1368199) (lf 3457387) (lf 1368199) (lf 1368199)) (node (lf 6644129827) (lf 9150593952646429409308) (lf 6644129827) (lf 6644129827)) (node (lf 50033081294923) (lf 1026938369899003990) (lf 50033081294923) (lf 50033081294923)) (node (lf 61030076604459) (lf 6272586616372495335436) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11879456909) (lf 12080701492) (lf 11879456909) (lf 11879456909)) (node (lf 102816082665643) (lf 1080958476085968940) (lf 102816082665643) (lf 102816082665643)) (node (lf 14430150867) (lf 1130531058946473992) (lf 14430150867) (lf 14430150867)) (node (lf 2056437) (lf 8781415875692177211418) (lf 2056437) (lf 2056437))) (node (node (lf 963857191810515078) (lf 131950455947354) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3959857203) (lf 126456320278586) (lf 3959857203) (lf 3959857203)) (node (lf 15101272217) (lf 1103492970118201376) (lf 15101272217) (lf 15101272217)) (node (lf 210014103650366) (lf 8781650089261079969866) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 18143888187405) (lf 963853890255241240) (lf 18143888187405) (lf 18143888187405)) (node (lf 4765294659) (lf 8855473085556978401338) (lf 4765294659) (lf 4765294659)) (node (lf 15504023779) (lf 1130531064717836382) (lf 15504023779) (lf 15504023779)) (lf 3457325)))) (node (node (node (node (lf 548899) (lf 3260743) (lf 548899) (lf 548899)) (node (lf 990879889489035404) (lf 98966515908636) (lf 990879889489035404) (lf 990879889489035404)) (node (lf 117111747289283) (lf 9150593979034708475980) (lf 117111747289283) (lf 117111747289283)) (node (lf 1892455) (lf 8191075019440519381000) (lf 1892455) (lf 1892455))) (node (node (lf 24740957888517) (lf 3219847) (lf 24740957888517) (lf 24740957888517)) (node (lf 125906229502117) (lf 125355869110316) (lf 125906229502117) (lf 125906229502117)) (node (lf 13758980293) (lf 1026943867457142880) (lf 13758980293) (lf 13758980293)) (node (lf 16175177901) (lf 7453160227091591118868) (lf 16175177901) (lf 16175177901))) (node (node (lf 12013756563) (lf 14228185172) (lf 12013756563) (lf 12013756563)) (node (lf 90673421238059478307602444) (lf 7822338320538517733428) (lf 90673421238059478307602444) (lf 90673421238059478307602444)) (node (lf 52232775720983) (lf 1130496974890811412) (lf 52232775720983) (lf 52232775720983)) (node (lf 2007269) (lf 6494001601647080685604) (lf 2007269) (lf 2007269))) (node (node (lf 5972893705) (lf 85772107743256) (lf 5972893705) (lf 5972893705)) (node (lf 434201) (lf 136353669906516) (lf 434201) (lf 434201)) (node (lf 6510321749) (lf 1130522264866586662) (lf 6510321749) (lf 6510321749)) (lf 3514795))) (node (node (node (lf 1597603) (lf 3424599) (lf 1597603) (lf 1597603)) (node (lf 10671579287) (lf 7822257242551085383708) (lf 10671579287) (lf 10671579287)) (node (lf 12027736550504854511622) (lf 1035944469373599828) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 9076870067985174806694) (lf 8781397851398063046664) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 647185) (lf 117656804573195) (lf 647185) (lf 647185)) (node (lf 3288653861) (lf 8412634126500250615852) (lf 3288653861) (lf 3288653861)) (node (lf 1695947) (lf 9150666050922397696102) (lf 1695947) (lf 1695947)) (node (lf 131957436235950) (lf 5903651740395191353366) (lf 131957436235950) (lf 131957436235950))) (node (node (lf 86321931657349) (lf 16644104312) (lf 86321931657349) (lf 86321931657349)) (node (lf 3154468903) (lf 8265105214304626065460) (lf 3154468903) (lf 3154468903)) (node (lf 9076798001593970114710) (lf 1103492969447112726) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 13872496543863466164312) (lf 8560081975002093977638) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 972865490711117960) (lf 8264952076524132401176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 11584825526706189451290) (lf 15033253984) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 6510338139) (lf 1130512369932877872) (lf 6510338139) (lf 6510338139)) (lf 3195157))) (node (node (node (lf 10000375941) (lf 3391845) (lf 10000375941) (lf 10000375941)) (node (lf 15100813471) (lf 8855392004271011168284) (lf 15100813471) (lf 15100813471)) (node (lf 15637995657) (lf 1117009263874359380) (lf 15637995657) (lf 15637995657)) (node (lf 136905372803303) (lf 8781559980984648679432) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 1433759) (lf 85769020735495) (lf 1433759) (lf 1433759)) (node (lf 401417) (lf 1080958476085837868) (lf 401417) (lf 401417)) (node (lf 15101173905) (lf 1103469878763061256) (lf 15101173905) (lf 15101173905)) (node (lf 16175177905) (lf 6051252716781923729434) (lf 16175177905) (lf 16175177905))) (node (node (lf 1237015) (lf 117656804606038) (lf 1237015) (lf 1237015)) (node (lf 1450033) (lf 9150611980239078457396) (lf 1450033) (lf 1450033)) (node (lf 15101272279) (lf 1130522264061280282) (lf 15101272279) (lf 15101272279)) (node (lf 2056413) (lf 8781695107665167712298) (lf 2056413) (lf 2056413))) (node (node (lf 711654513434574986) (lf 837753099614896152) (lf 711654513434574986) (lf 711654513434574986)) (node (lf 12819325087) (lf 8412670162993851039802) (lf 12819325087) (lf 12819325087)) (node (lf 12986944728738600517664) (lf 1130522267014070342) (lf 12986944728738600517664) (lf 12986944728738600517664)) (lf 3178785))) (node (node (node (lf 9739988966106397196292) (lf 3408241) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 15235063971) (lf 98967589650476) (lf 15235063971) (lf 15235063971)) (node (lf 58829979607107) (lf 8855473100950141190230) (lf 58829979607107) (lf 58829979607107)) (node (lf 13355938164705535279146) (lf 6051252709085342334988) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1187977) (lf 918833289090400308) (lf 1187977) (lf 1187977)) (node (lf 837765199746654346) (lf 112162266251316) (lf 837765199746654346) (lf 837765199746654346)) (node (lf 14430134419) (lf 1130488178260787212) (lf 14430134419) (lf 14430134419)) (node (lf 2056439) (lf 8781623041275036631066) (lf 2056439) (lf 2056439))) (node (node (lf 1677910037) (lf 1026943869671735392) (lf 1677910037) (lf 1677910037)) (node (lf 12148170915) (lf 116561923440716) (lf 12148170915) (lf 12148170915)) (node (lf 52233044189259) (lf 1130531060557086752) (lf 52233044189259) (lf 52233044189259)) (lf 17248952545)) (node (node (lf 85837127663780156267462668) (lf 1080947480969560088) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 5570650179) (lf 954875277229064268) (lf 5570650179) (lf 5570650179)) (node (lf 15504007331) (lf 5534689829625983565832) (lf 15504007331) (lf 15504007331)) (lf 3473717)))) (node (node (node (node (lf 1204357) (lf 3244363) (lf 1204357) (lf 1204357)) (node (lf 4228128799) (lf 9150395794262824747036) (lf 4228128799) (lf 4228128799)) (node (lf 15369609413) (lf 1035940071595622476) (lf 15369609413) (lf 15369609413)) (node (lf 56631493189671) (lf 6493992579054663139336) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 81000833945388945089052676) (lf 3441021) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1026919682631049378) (lf 136350985551916) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 13758931085) (lf 8855473106447699329120) (lf 13758931085) (lf 13758931085)) (node (lf 1080994217999302828) (lf 6125012668180596998164) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 46731190542357) (lf 14362435670) (lf 46731190542357) (lf 46731190542357)) (node (lf 97318390243469) (lf 8486421107193269551156) (lf 97318390243469) (lf 97318390243469)) (node (lf 103367511432038939215151126) (lf 1130514567077117972) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 991351) (lf 8781397866791225835556) (lf 991351) (lf 991351))) (node (node (lf 88520954929289) (lf 94568200896536) (lf 88520954929289) (lf 88520954929289)) (node (lf 1531963) (lf 126458199326806) (lf 1531963) (lf 1531963)) (node (lf 6241820701) (lf 1130500274902138922) (lf 6241820701) (lf 6241820701)) (lf 3178765))) (node (node (node (lf 1409359877) (lf 3440987) (lf 1409359877) (lf 1409359877)) (node (lf 14966579351) (lf 837755299711893532) (lf 14966579351) (lf 14966579351)) (node (lf 14430101703) (lf 8412724220483030745172) (lf 14430101703) (lf 14430101703)) (node (lf 7047274597) (lf 7453277314084833198088) (lf 7047274597) (lf 7047274597))) (node (node (lf 81605370723245044590002182) (lf 10201686040) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 401447) (lf 954857685043019820) (lf 401447) (lf 401447)) (node (lf 13893198023) (lf 137999716098084) (lf 13893198023) (lf 13893198023)) (node (lf 131407076245678) (lf 8191075027137100775446) (lf 131407076245678) (lf 131407076245678))) (node (node (lf 117108257235077) (lf 102263641948218) (lf 117108257235077) (lf 117108257235077)) (node (lf 7449468967) (lf 9150548929844295155764) (lf 7449468967) (lf 7449468967)) (node (lf 48934106603545) (lf 1130531059885998102) (lf 48934106603545) (lf 48934106603545)) (node (lf 1153058410315284712) (lf 7969903258232626429990) (lf 1153058410315284712) (lf 1153058410315284712))) (node (node (lf 50029725442067) (lf 9150395792063801491480) (lf 50029725442067) (lf 50029725442067)) (node (lf 1126004372998078618) (lf 15301689444) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 105784551419033653416149022) (lf 1130531061630828592) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3211543))) (node (node (node (lf 13221666949) (lf 3359079) (lf 13221666949) (lf 13221666949)) (node (lf 15100813469) (lf 1026906483659063324) (lf 15100813469) (lf 15100813469)) (node (lf 14564237449) (lf 117654858448982) (lf 14564237449) (lf 14564237449)) (node (lf 16175145189) (lf 8781695088973470040072) (lf 16175145189) (lf 16175145189))) (node (node (lf 1187857) (lf 94567328858156) (lf 1187857) (lf 1187857)) (node (lf 1400875) (lf 8855446056262632734764) (lf 1400875) (lf 1400875)) (node (lf 1974417) (lf 1130496974085505032) (lf 1974417) (lf 1974417)) (node (lf 9445818464107210014896) (lf 8781370839695903424538) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 10256777031044749778950) (lf 1080981567373705302) (lf 10256777031044749778950) (lf 10256777031044749778950)) (node (lf 132503030849709) (lf 1080962874132480052) (lf 132503030849709) (lf 132503030849709)) (node (lf 136903762043033) (lf 1130534358689366042) (lf 136903762043033) (lf 136903762043033)) (node (lf 1153058959936815324) (lf 8560199081786545356862) (lf 1153058959936815324) (lf 1153058959936815324))) (node (node (lf 1286173) (lf 8265060162915189489688) (lf 1286173) (lf 1286173)) (node (lf 17248542881) (lf 8412679170193105797178) (lf 17248542881) (lf 17248542881)) (node (lf 123710025179297) (lf 1130522267282505802) (lf 123710025179297) (lf 123710025179297)) (lf 3227943))) (node (node (node (lf 1138699) (lf 3506545) (lf 1138699) (lf 1138699)) (node (lf 12013887651) (lf 7896017206044386557996) (lf 12013887651) (lf 12013887651)) (node (lf 99740291233317385788735498) (lf 123152416637018) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 7584194667) (lf 7969732107153134878732) (lf 7584194667) (lf 7584194667))) (node (node (lf 1204243) (lf 1008905281637974068) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 123157382692916) (lf 26941055131685) (lf 26941055131685)) (node (lf 102762974726248130400632900) (lf 1130496974353940492) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2056419) (lf 7453232291282698944544) (lf 2056419) (lf 2056419))) (node (node (lf 48930482233367) (lf 1080987065200279648) (lf 48930482233367) (lf 48930482233367)) (node (lf 1482805) (lf 125358016593996) (lf 1482805) (lf 1482805)) (node (lf 52232909840411) (lf 1130507971080994852) (lf 52232909840411) (lf 52232909840411)) (lf 3187075)) (node (node (lf 121506840682651) (lf 8855446045267516456984) (lf 121506840682651) (lf 121506840682651)) (node (lf 15235326147) (lf 9150539935839179931724) (lf 15235326147) (lf 15235326147)) (node (lf 107598678076773038304280612) (lf 5903633718300100444168) (lf 107598678076773038304280612) (lf 107598678076773038304280612)) (lf 3522875)))) (node (node (node (node (lf 1204359) (lf 3490125) (lf 1204359) (lf 1204359)) (node (lf 6375596059) (lf 117658213859356) (lf 6375596059) (lf 6375596059)) (node (lf 125908377247941) (lf 9150666036628746534988) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407277777095) (lf 8781388844198808289288) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 112711552966797) (lf 3359103) (lf 112711552966797) (lf 112711552966797)) (node (lf 6912532515) (lf 8486340038001930223660) (lf 6912532515) (lf 6912532515)) (node (lf 8707854107422429315212) (lf 9150666047623862812768) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129856929871) (lf 6051252713483388846100) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 83418980732527781374738436) (lf 15033524320) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 1062946280693907620) (lf 7896161325630509187124) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 122609976631447) (lf 1103469879702585366) (lf 122609976631447) (lf 122609976631447)) (node (lf 974935) (lf 8781442902787499622436) (lf 974935) (lf 974935))) (node (node (lf 119307817394325) (lf 8264916047727113371672) (lf 119307817394325) (lf 119307817394325)) (node (lf 33539064422427) (lf 15033172058) (lf 33539064422427) (lf 33539064422427)) (node (lf 15101304989) (lf 1103492970789290026) (lf 15101304989) (lf 15101304989)) (lf 3293453))) (node (node (node (lf 2483134469) (lf 3318163) (lf 2483134469) (lf 2483134469)) (node (lf 53328528777241) (lf 918820091930968092) (lf 53328528777241) (lf 53328528777241)) (node (lf 8486466157489704943750) (lf 9150593983432754987092) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 66528037642341) (lf 7453340364479616499720) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 1433745) (lf 83571944144920) (lf 1433745) (lf 1433745)) (node (lf 860199) (lf 8855392013067104190508) (lf 860199) (lf 860199)) (node (lf 16040845519) (lf 138002266234954) (lf 16040845519) (lf 16040845519)) (node (lf 1657386792662171696) (lf 7453232285785140805654) (lf 1657386792662171696) (lf 1657386792662171696))) (node (node (lf 117110136348821) (lf 1035940073810214988) (lf 117110136348821) (lf 117110136348821)) (node (lf 12819243183) (lf 98963160776756) (lf 12819243183) (lf 12819243183)) (node (lf 66526963769429) (lf 1130494776270176282) (lf 66526963769429) (lf 66526963769429)) (node (lf 2056379) (lf 8191327237512327004198) (lf 2056379) (lf 2056379))) (node (node (lf 85231410240267290920763402) (lf 117657945423896) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 4094124077) (lf 131956831289446) (lf 4094124077) (lf 4094124077)) (node (lf 123160269275294) (lf 1130522266477199422) (lf 123160269275294) (lf 123160269275294)) (lf 3162395))) (node (node (node (lf 319495) (lf 3211625) (lf 319495) (lf 319495)) (node (lf 1335331) (lf 8412724189696705167388) (lf 1335331) (lf 1335331)) (node (lf 1908873) (lf 1008923971389489238) (lf 1908873) (lf 1908873)) (node (lf 61030211084363) (lf 7453160222693544607756) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 3288473609) (lf 1080958477897957420) (lf 3288473609) (lf 3288473609)) (node (lf 90067113590792198824411146) (lf 9150611975841031946284) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 6107603027) (lf 1103492968507588616) (lf 6107603027) (lf 6107603027)) (node (lf 811059) (lf 8191102050933888303130) (lf 811059) (lf 811059))) (node (node (lf 711652314142883974) (lf 126452897726554) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 132503030833297) (lf 116560715481146) (lf 132503030833297) (lf 132503030833297)) (node (lf 16711885013) (lf 1130500274231050272) (lf 16711885013) (lf 16711885013)) (node (lf 7449862207) (lf 8560289158177139441734) (lf 7449862207) (lf 7449862207))) (node (node (lf 51129505521691) (lf 954846691000483864) (lf 51129505521691) (lf 51129505521691)) (node (lf 17181425824) (lf 102261695660090) (lf 17181425824) (lf 17181425824)) (node (lf 1859683) (lf 1130531063375659082) (lf 1859683) (lf 1859683)) (lf 3195179))) (node (node (node (lf 614411) (lf 3252619) (lf 614411) (lf 614411)) (node (lf 3557138469) (lf 8855247897879028072492) (lf 3557138469) (lf 3557138469)) (node (lf 112163810721930) (lf 1117018059967332442) (lf 112163810721930) (lf 112163810721930)) (node (lf 7584194661) (lf 7453250294686092181516) (lf 7584194661) (lf 7584194661))) (node (node (lf 3422773267) (lf 98965107064884) (lf 3422773267) (lf 3422773267)) (node (lf 33538124898341) (lf 131953475846196) (lf 33538124898341) (lf 33538124898341)) (node (lf 117112149942421) (lf 1130514566540247052) (lf 117112149942421) (lf 117112149942421)) (node (lf 1859763) (lf 7453367399271520305184) (lf 1859763) (lf 1859763))) (node (node (lf 18143619751945) (lf 1080989264223535204) (lf 18143619751945) (lf 18143619751945)) (node (lf 4094074901) (lf 136353133035596) (lf 4094074901) (lf 4094074901)) (node (lf 12765570287955624935450) (lf 1130534359360454692) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3252619)) (node (node (lf 88521223348365) (lf 9150666008041444212760) (lf 88521223348365) (lf 88521223348365)) (node (lf 8338874188302428700867) (lf 8486466156383682871372) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 130307766132901) (lf 8191029983444245594120) (lf 130307766132901) (lf 130307766132901)) (lf 3277119))))) (node (node (node (node (node (lf 548869) (lf 3162439) (lf 548869) (lf 548869)) (node (lf 990879889489084564) (lf 774704904928591900) (lf 990879889489084564) (lf 990879889489084564)) (node (lf 11953940561512599404548) (lf 1117004865827717196) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 9003056068993060733092) (lf 6125039683181291503624) (lf 9003056068993060733092) (lf 9003056068993060733092))) (node (node (lf 1155085) (lf 3473785) (lf 1155085) (lf 1155085)) (node (lf 125905692565667) (lf 117659287601196) (lf 125905692565667) (lf 125905692565667)) (node (lf 12249124504285601153092) (lf 136347495776346) (lf 12249124504285601153092) (lf 12249124504285601153092)) (node (lf 7315497005) (lf 8560199054298754662412) (lf 7315497005) (lf 7315497005))) (node (node (lf 14161191059) (lf 12483387450) (lf 14161191059) (lf 14161191059)) (node (lf 26941055082509) (lf 8412553066105004310580) (lf 26941055082509) (lf 26941055082509)) (node (lf 9003002018649834291348) (lf 1130491477332590612) (lf 9003002018649834291348) (lf 9003002018649834291348)) (node (lf 958549) (lf 8560262115688654241824) (lf 958549) (lf 958549))) (node (node (lf 2214797321) (lf 131950724382826) (lf 2214797321) (lf 2214797321)) (node (lf 134152566751380) (lf 126458065109076) (lf 134152566751380) (lf 134152566751380)) (node (lf 6241869909) (lf 1130512369261789222) (lf 6241869909) (lf 6241869909)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3490133) (lf 1597579) (lf 1597579)) (node (lf 10805829783) (lf 10469851164) (lf 10805829783) (lf 10805829783)) (node (lf 56630687883331) (lf 8855401042256591503444) (lf 56630687883331) (lf 56630687883331)) (node (lf 8781695141208057757862) (lf 7969741112153366380552) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 7527046286980775231620) (lf 3506559) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 126455045701766) (lf 7896125292435443646508) (lf 126455045701766) (lf 126455045701766)) (node (lf 6375989319) (lf 9150666049822886068324) (lf 6375989319) (lf 6375989319)) (node (lf 132507192058063) (lf 7453340371076686266388) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 99516339626131) (lf 1106026) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719403) (lf 8855392017465150701620) (lf 3288719403) (lf 3288719403)) (node (lf 9076798002144061571222) (lf 1130500273559961622) (lf 9076798002144061571222) (lf 9076798002144061571222)) (node (lf 2039929) (lf 7453250308979743342630) (lf 2039929) (lf 2039929))) (node (node (lf 972865490711134356) (lf 7527082313574408159256) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11584834534455804051498) (lf 16643981402) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 1826911) (lf 1071950177655177258) (lf 1826911) (lf 1826911)) (lf 3293455))) (node (node (node (lf 10000343173) (lf 3490145) (lf 10000343173) (lf 10000343173)) (node (lf 10625756950164884619280) (lf 8265096193911231774748) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 1908935) (lf 8855473099850629562452) (lf 1908935) (lf 1908935)) (node (lf 132506789404901) (lf 8781541966586139164680) (lf 132506789404901) (lf 132506789404901))) (node (node (lf 1302663) (lf 10470088732) (lf 1302663) (lf 1302663)) (node (lf 303113) (lf 1008900880974168108) (lf 303113) (lf 303113)) (node (lf 1974477) (lf 1103464381204840456) (lf 1974477) (lf 1974477)) (node (lf 16175194289) (lf 8560199059796312801302) (lf 16175194289) (lf 16175194289))) (node (node (lf 7822230218758660702340) (lf 116557292978260) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12819226791) (lf 9150593965840568942644) (lf 12819226791) (lf 12819226791)) (node (lf 14564384981) (lf 1130511268944838682) (lf 14564384981) (lf 14564384981)) (node (lf 1711431637323710524) (lf 7969903260431649685546) (lf 1711431637323710524) (lf 1711431637323710524))) (node (node (lf 102815008792731) (lf 10201415704) (lf 102815008792731) (lf 102815008792731)) (node (lf 1564735) (lf 8486421110491804434490) (lf 1564735) (lf 1564735)) (node (lf 53332690051105) (lf 1130525565414785092) (lf 53332690051105) (lf 53332690051105)) (lf 3440925))) (node (node (node (lf 1630343) (lf 3506539) (lf 1630343) (lf 1630343)) (node (lf 11208532131) (lf 1035913683316555804) (lf 11208532131) (lf 11208532131)) (node (lf 50032947060803) (lf 8855464093750886432854) (lf 50032947060803) (lf 50032947060803)) (node (lf 58830516477995) (lf 7453178237092054122508) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 1187981) (lf 12080734260) (lf 1187981) (lf 1187981)) (node (lf 102815948431523) (lf 1116987273641803820) (lf 102815948431523) (lf 102815948431523)) (node (lf 14295916739) (lf 1130534357481406472) (lf 14295916739) (lf 14295916739)) (node (lf 2007267) (lf 7969903251635556663322) (lf 2007267) (lf 2007267))) (node (node (lf 1253401) (lf 131950724382810) (lf 1253401) (lf 1253401)) (node (lf 3959840803) (lf 12483117114) (lf 3959840803) (lf 3959840803)) (node (lf 136904298930329) (lf 1130514567882424352) (lf 136904298930329) (lf 136904298930329)) (node (lf 17249018097) (lf 8781695125257353756746) (lf 17249018097) (lf 17249018097))) (node (node (lf 33537319477269) (lf 8855401009271242670104) (lf 33537319477269) (lf 33537319477269)) (node (lf 5033730115) (lf 1080966172667363386) (lf 5033730115) (lf 5033730115)) (node (lf 15369789635) (lf 1130534363252768862) (lf 15369789635) (lf 15369789635)) (lf 3522861)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3293511) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1302559) (lf 6862999529118679597084) (lf 1302559) (lf 1302559)) (node (lf 125907840311491) (lf 1026932872340865100) (lf 125907840311491) (lf 125907840311491)) (node (lf 61029942616135) (lf 8560009900915381501960) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 42334217674757) (lf 3375485) (lf 42334217674757) (lf 42334217674757)) (node (lf 125905692565637) (lf 126455380754476) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758980237) (lf 8855464099248444571744) (lf 13758980237) (lf 13758980237)) (node (lf 15906676941) (lf 7969669061156398088212) (lf 15906676941) (lf 15906676941))) (node (node (lf 14161240211) (lf 14227767307) (lf 14161240211) (lf 14161240211)) (node (lf 97318390292645) (lf 7896125296833490157620) (lf 97318390292645) (lf 97318390292645)) (node (lf 48934106488855) (lf 1130500273425743892) (lf 48934106488855) (lf 48934106488855)) (node (lf 2007253) (lf 7453232293481722200100) (lf 2007253) (lf 2007253))) (node (node (lf 88520954929301) (lf 7822122132363240767512) (lf 88520954929301) (lf 88520954929301)) (node (lf 991285) (lf 14362034262) (lf 991285) (lf 991285)) (node (lf 6510321741) (lf 1130525563401519142) (lf 6510321741) (lf 6510321741)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3490135) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 12819095707) (lf 7896044218846057807900) (lf 12819095707) (lf 12819095707)) (node (lf 98531217821735768159698950) (lf 116555346821204) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908841) (lf 7305676339897124077576) (lf 1908841) (lf 1908841))) (node (node (lf 253963) (lf 810731504870522904) (lf 253963) (lf 253963)) (node (lf 319525) (lf 918828889097732140) (lf 319525) (lf 319525)) (node (lf 1695943) (lf 1117024657037197418) (lf 1695943) (lf 1695943)) (node (lf 1080995317645164718) (lf 6272586621870053474326) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516339658901) (lf 16644137080) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228243499) (lf 8486466143189543338036) (lf 4228243499) (lf 4228243499)) (node (lf 1777753) (lf 1130514567211335702) (lf 1777753) (lf 1777753)) (node (lf 136905775456473) (lf 7453340380972290916390) (lf 136905775456473) (lf 136905775456473))) (node (node (lf 1269787) (lf 8486313005409049673752) (lf 1269787) (lf 1269787)) (node (lf 105015911276715) (lf 131956428636256) (lf 105015911276715) (lf 105015911276715)) (node (lf 53332690001999) (lf 1130514568956166192) (lf 53332690001999) (lf 53332690001999)) (lf 3227925))) (node (node (node (lf 11074117765) (lf 3424613) (lf 11074117765) (lf 11074117765)) (node (lf 10805813401) (lf 9150539909450900865052) (lf 10805813401) (lf 10805813401)) (node (lf 1777861) (lf 9150666041026793046100) (lf 1777861) (lf 1777861)) (node (lf 16175145191) (lf 8191327221019652587528) (lf 16175145191) (lf 16175145191))) (node (node (lf 1695903) (lf 85771235967004) (lf 1695903) (lf 1695903)) (node (lf 860209) (lf 1116987273641672748) (lf 860209) (lf 860209)) (node (lf 16174915729) (lf 1130491476527284232) (lf 16174915729) (lf 16174915729)) (node (lf 17248952553) (lf 6125039693076896153626) (lf 17248952553) (lf 17248952553))) (node (node (lf 10256524826167014998022) (lf 1008923973335646294) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 7583703085) (lf 1035926877456089140) (lf 7583703085) (lf 7583703085)) (node (lf 136904298930391) (lf 999883787524096026) (lf 136904298930391) (lf 136904298930391)) (node (lf 2105581) (lf 8560199074089963962416) (lf 2105581) (lf 2105581))) (node (node (lf 837756402579759242) (lf 837753100688637976) (lf 837756402579759242) (lf 837756402579759242)) (node (lf 105015844126878) (lf 8855392020763685584954) (lf 105015844126878) (lf 105015844126878)) (node (lf 1585320401457348640) (lf 1130525565549002822) (lf 1585320401457348640) (lf 1585320401457348640)) (lf 3211553))) (node (node (node (lf 10268778629) (lf 3441009) (lf 10268778629) (lf 10268778629)) (node (lf 11476983971) (lf 6862999537914772619308) (lf 11476983971) (lf 11476983971)) (node (lf 99739700883462732043010058) (lf 9150621006130030886998) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 13355929156955920744490) (lf 6125039685380314759180) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 11879587985) (lf 954862086109429812) (lf 11879587985) (lf 11879587985)) (node (lf 837764100167843978) (lf 116560312827956) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 963886882651390098) (lf 1130491476795719692) (lf 963886882651390098) (lf 963886882651390098)) (node (lf 2023651) (lf 8781650062872800903194) (lf 2023651) (lf 2023651))) (node (node (lf 48929945346069) (lf 1035951068658057312) (lf 48929945346069) (lf 48929945346069)) (node (lf 12148170899) (lf 117661435084876) (lf 12148170899) (lf 12148170899)) (node (lf 52233044189211) (lf 1130534359092019232) (lf 52233044189211) (lf 52233044189211)) (lf 2105585)) (node (node (lf 85837127663781805736230924) (lf 1116976278525394968) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 6644392003) (lf 8265096220299510841420) (lf 6644392003) (lf 6644392003)) (node (lf 1876069) (lf 5903624711100845686792) (lf 1876069) (lf 1876069)) (lf 3522869)))) (node (node (node (node (lf 1335429) (lf 3260747) (lf 1335429) (lf 1335429)) (node (lf 6375612447) (lf 102265050841116) (lf 6375612447) (lf 6375612447)) (node (lf 15369674949) (lf 8855473095452583051340) (lf 15369674949) (lf 15369674949)) (node (lf 61029808136231) (lf 7453223270889304653832) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 81000834017446539126980612) (lf 3473789) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1026915284114751620) (lf 7822257251347178405932) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 14832738445) (lf 9150621011627589025888) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 7453178241490100633620) (lf 1957999) (lf 1957999))) (node (node (lf 46732801155093) (lf 1106010) (lf 46732801155093) (lf 46732801155093)) (node (lf 130304007577765) (lf 918833287144243252) (lf 130304007577765) (lf 130304007577765)) (node (lf 122610110881991) (lf 1130525562193559572) (lf 122610110881991) (lf 122610110881991)) (node (lf 8121147495) (lf 7453250307880231714852) (lf 8121147495) (lf 8121147495))) (node (node (lf 119307817394327) (lf 7527046284777389129752) (lf 119307817394327) (lf 119307817394327)) (node (lf 34638710399027) (lf 14362165334) (lf 34638710399027) (lf 34638710399027)) (node (lf 6241755165) (lf 1130507971483648042) (lf 6241755165) (lf 6241755165)) (lf 3195149))) (node (node (node (lf 2483101701) (lf 3473755) (lf 2483101701) (lf 2483101701)) (node (lf 14966841503) (lf 8855274910680699322396) (lf 14966841503) (lf 14966841503)) (node (lf 15503843527) (lf 8486511196778003169364) (lf 15503843527) (lf 15503843527)) (node (lf 66528037642343) (lf 8191147077034557440008) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 1187979) (lf 837753102903230488) (lf 1187979) (lf 1187979)) (node (lf 3288653833) (lf 8265096202707324796972) (lf 3288653833) (lf 3288653833)) (node (lf 14966972619) (lf 138000118751274) (lf 14966972619) (lf 14966972619)) (node (lf 1974385) (lf 8560009908611962896406) (lf 1974385) (lf 1974385))) (node (node (lf 117110136316053) (lf 102263910383674) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449600047) (lf 1008905279020679220) (lf 7449600047) (lf 7449600047)) (node (lf 66526963769431) (lf 1130534358420930582) (lf 66526963769431) (lf 66526963769431)) (node (lf 1153058410315284696) (lf 8191264187117543702566) (lf 1153058410315284696) (lf 1153058410315284696))) (node (node (lf 50031738724379) (lf 102264782405656) (lf 50031738724379) (lf 50031738724379)) (node (lf 1126004372998013082) (lf 131956697071716) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 123160269340878) (lf 1130534360165761072) (lf 123160269340878) (lf 123160269340878)) (lf 3227927))) (node (node (node (lf 13221798021) (lf 3408231) (lf 13221798021) (lf 13221798021)) (node (lf 10805780625) (lf 1035913683048022044) (lf 10805780625) (lf 10805780625)) (node (lf 15637979273) (lf 1080981565830021206) (lf 15637979273) (lf 15637979273)) (node (lf 16712016101) (lf 6051198665889813790732) (lf 16712016101) (lf 16712016101))) (node (node (lf 1140957193) (lf 1008900883591462956) (lf 1140957193) (lf 1140957193)) (node (lf 32438747504683) (lf 9150593961442522431532) (lf 32438747504683) (lf 32438747504683)) (node (lf 1080987069697327248) (lf 1130507969201946632) (lf 1080987069697327248) (lf 1080987069697327248)) (node (lf 974947) (lf 7453223280784909303834) (lf 974947) (lf 974947))) (node (node (lf 10256777031044682629126) (lf 1117010364392734806) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 16174686383) (lf 1116991671688314932) (lf 16174686383) (lf 16174686383)) (node (lf 15101272277) (lf 1130493677161185312) (lf 15101272277) (lf 15101272277)) (node (lf 7986864223) (lf 8781695121958818873412) (lf 7986864223) (lf 7986864223))) (node (node (lf 18143888236565) (lf 8855355973274968883224) (lf 18143888236565) (lf 18143888236565)) (node (lf 17248428193) (lf 8855401027962940342330) (lf 17248428193) (lf 17248428193)) (node (lf 15101321377) (lf 1103503968053215306) (lf 15101321377) (lf 15101321377)) (lf 3260711))) (node (node (node (lf 106507) (lf 3359091) (lf 106507) (lf 106507)) (node (lf 15235113123) (lf 810742496966901804) (lf 15235113123) (lf 15235113123)) (node (lf 927853687049044106) (lf 1080987063388209242) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742821) (lf 8560027917512914272268) (lf 7315742821) (lf 7315742821))) (node (node (lf 1543675923) (lf 1008905281906409524) (lf 1543675923) (lf 1543675923)) (node (lf 33538393350187) (lf 125356405981236) (lf 33538393350187) (lf 33538393350187)) (node (lf 102762974726248130400632852) (lf 1130500272888872972) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2056403) (lf 8191102054232423186464) (lf 2056403) (lf 2056403))) (node (node (lf 1677910025) (lf 1117015861950873696) (lf 1677910025) (lf 1677910025)) (node (lf 3557187621) (lf 126457528238156) (lf 3557187621) (lf 3557187621)) (node (lf 50033349713947) (lf 1130512369127571492) (lf 50033349713947) (lf 50033349713947)) (lf 3195139)) (node (node (lf 86322065875085) (lf 8855464059666025971736) (lf 86322065875085) (lf 86322065875085)) (node (lf 13624729795) (lf 963882476483821644) (lf 13624729795) (lf 13624729795)) (node (lf 107598678058756990325784612) (lf 6124994647185017716744) (lf 107598678058756990325784612) (lf 107598678058756990325784612)) (lf 3162431)))) (node (node (node (node (lf 1335431) (lf 3375445) (lf 1335431) (lf 1335431)) (node (lf 4228112407) (lf 10469720092) (lf 4228112407) (lf 4228112407)) (node (lf 125907840311429) (lf 963886874530332756) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407277777063) (lf 6272640657369000624136) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 6346382602072256233604) (lf 3383707) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 10847144907794593103878) (lf 837764095804915756) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 1695823) (lf 8855473108646722584676) (lf 1695823) (lf 1695823)) (node (lf 7584211047) (lf 6125039689778361270292) (lf 7584211047) (lf 7584211047))) (node (node (lf 83418980840616371454885892) (lf 15301640199) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 1062946280693907596) (lf 954862083089530932) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 122609976533143) (lf 1130491477466808342) (lf 122609976533143) (lf 122609976533143)) (node (lf 16712130791) (lf 7453340379872779288612) (lf 16712130791) (lf 16712130791))) (node (node (lf 119307280490633) (lf 8412490000317058220056) (lf 119307280490633) (lf 119307280490633)) (node (lf 34638576115755) (lf 15301640282) (lf 34638576115755) (lf 34638576115755)) (node (lf 14832804045) (lf 1130514568553513002) (lf 14832804045) (lf 14832804045)) (lf 3162383))) (node (node (node (lf 2483200005) (lf 3375457) (lf 2483200005) (lf 2483200005)) (node (lf 53328528777233) (lf 8265060165114212745244) (lf 53328528777233) (lf 53328528777233)) (node (lf 1630405) (lf 8486529211176512684116) (lf 1630405) (lf 1630405)) (node (lf 7584161893) (lf 7453376393276635529224) (lf 7584161893) (lf 7584161893))) (node (node (lf 1695889) (lf 1026904286984699928) (lf 1695889) (lf 1695889)) (node (lf 7046750217) (lf 9150539918246993887276) (lf 7046750217) (lf 7046750217)) (node (lf 1695949) (lf 138003608412254) (lf 1695949) (lf 1695949)) (node (lf 1657386792527921200) (lf 7969741119849947774998) (lf 1657386792527921200) (lf 1657386792527921200))) (node (node (lf 117110136283269) (lf 1080976070084001868) (lf 117110136283269) (lf 117110136283269)) (node (lf 16040468655) (lf 1080962874132348980) (lf 16040468655) (lf 16040468655)) (node (lf 53332287332377) (lf 765696606900404250) (lf 53332287332377) (lf 53332287332377)) (node (lf 958525) (lf 8560289140584953397286) (lf 958525) (lf 958525))) (node (node (lf 85232590831888008332066826) (lf 10201284632) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 4094124061) (lf 136354877866086) (lf 4094124061) (lf 4094124061)) (node (lf 1008928926440472734) (lf 1130525565012131902) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3195163))) (node (node (node (lf 581639) (lf 3359083) (lf 581639) (lf 581639)) (node (lf 2885984291) (lf 8486511165991677591580) (lf 2885984291) (lf 2885984291)) (node (lf 15638143113) (lf 8855446079352376918102) (lf 15638143113) (lf 15638143113)) (node (lf 61030211084331) (lf 7969669056758351577100) (lf 61030211084331) (lf 61030211084331))) (node (node (lf 3288604689) (lf 1116987274648551468) (lf 3288604689) (lf 3288604689)) (node (lf 90068884478223274941366282) (lf 1035922479409578028) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 6107619411) (lf 1130514566271811592) (lf 6107619411) (lf 6107619411)) (node (lf 679987) (lf 7453250302382673575962) (lf 679987) (lf 679987))) (node (node (lf 7895918115861830975622) (lf 126453166162010) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 16174686353) (lf 12482986042) (lf 16174686353) (lf 16174686353)) (node (lf 14564368537) (lf 1130507970812559392) (lf 14564368537) (lf 14564368537)) (node (lf 210014640652382) (lf 8781650087062056714310) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 15944730714125) (lf 8855392002071987912728) (lf 15944730714125) (lf 15944730714125)) (node (lf 140750240481440) (lf 1080966172667232314) (lf 140750240481440) (lf 140750240481440)) (node (lf 6913040483) (lf 1130534361910591562) (lf 6913040483) (lf 6913040483)) (lf 3244331))) (node (node (node (lf 1155211) (lf 3375481) (lf 1155211) (lf 1155211)) (node (lf 6778363941) (lf 9150395803058917769260) (lf 6778363941) (lf 6778363941)) (node (lf 113263322349706) (lf 126450951569498) (lf 113263322349706) (lf 113263322349706)) (node (lf 7584194637) (lf 8560054939110678544396) (lf 7584194637) (lf 7584194637))) (node (node (lf 5570256915) (lf 98965375500340) (lf 5570256915) (lf 5570256915)) (node (lf 24741897609229) (lf 136351522422836) (lf 24741897609229) (lf 24741897609229)) (node (lf 9003002018649834406084) (lf 1130525561656688652) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1728691) (lf 7453376406470775062560) (lf 1728691) (lf 1728691))) (node (node (lf 2214797333) (lf 1117018061242564708) (lf 2214797333) (lf 2214797333)) (node (lf 3557072917) (lf 117661971955796) (lf 3557072917) (lf 3557072917)) (node (lf 12765561280206010400794) (lf 1130496976098770982) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3260675)) (node (node (lf 121506840682645) (lf 94568469331996) (lf 121506840682645) (lf 121506840682645)) (node (lf 1613893) (lf 1008918473160212556) (lf 1613893) (lf 1613893)) (node (lf 128108474179749) (lf 8559964864919107715080) (lf 128108474179749) (lf 128108474179749)) (lf 3350935))))) (node (node (node (node (node (lf 286739) (lf 3211591) (lf 286739) (lf 286739)) (node (lf 990879889489084556) (lf 8855211860285916020764) (lf 990879889489084556) (lf 990879889489084556)) (node (lf 14295802051) (lf 1008918473831350348) (lf 14295802051) (lf 14295802051)) (node (lf 9003074083391570215076) (lf 7453205256490795139080) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 24740152582149) (lf 3506553) (lf 24740152582149) (lf 24740152582149)) (node (lf 125906229436579) (lf 11543461932) (lf 125906229436579) (lf 125906229436579)) (node (lf 12249124504285601153036) (lf 1117024657037197402) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 16175177957) (lf 8781695091172493295628) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 13691347020) (lf 10403111059) (lf 10403111059)) (node (lf 90673421238059478307651620) (lf 8855274923874838855732) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (node (lf 1761367) (lf 1130493676355878932) (lf 1761367) (lf 1761367)) (node (lf 958517) (lf 8781623044573571514400) (lf 958517) (lf 958517))) (node (node (lf 48930482233353) (lf 136348502524010) (lf 48930482233353) (lf 48930482233353)) (node (lf 1098977826827436180) (lf 14227947604) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 6241869901) (lf 1103492970520854566) (lf 6241869901) (lf 6241869901)) (lf 3449251))) (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (node (lf 12819112095) (lf 131951865233436) (lf 12819112095) (lf 12819112095)) (node (lf 12027664488512300269574) (lf 9150548947436481200212) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 9076843046387410583718) (lf 8191102041038283653128) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 253969) (lf 3539327) (lf 253969) (lf 253969)) (node (lf 126455515504774) (lf 918828888023990316) (lf 126455515504774) (lf 126455515504774)) (node (lf 7449731143) (lf 1080990361923174502) (lf 7449731143) (lf 7449731143)) (node (lf 132507192058031) (lf 8191264177221939052564) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 117108525670547) (lf 1138794) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 9150539922645040398388) (lf 4228259887) (lf 4228259887)) (node (lf 9076770979996205891734) (lf 1130507970141470742) (lf 9076770979996205891734) (lf 9076770979996205891734)) (node (lf 8121147497) (lf 8560054953404329705510) (lf 8121147497) (lf 8121147497))) (node (node (lf 972861642219094152) (lf 7822230218754297856024) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11584834534455804051482) (lf 125359358771296) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 53332690034775) (lf 1130534359763107882) (lf 53332690034775) (lf 53332690034775)) (lf 3326223))) (node (node (node (lf 11074084997) (lf 3514795) (lf 11074084997) (lf 11074084997)) (node (lf 10805829789) (lf 8412670146501176623132) (lf 10805829789) (lf 10805829789)) (node (lf 1630345) (lf 9150621005030519259220) (lf 1630345) (lf 1630345)) (node (lf 136904835916005) (lf 8191264170624869285896) (lf 136904835916005) (lf 136904835916005))) (node (node (lf 1433735) (lf 10470121500) (lf 1433735) (lf 1433735)) (node (lf 860197) (lf 1035922479141044268) (lf 860197) (lf 860197)) (node (lf 1679505) (lf 1130485978969063432) (lf 1679505) (lf 1679505)) (node (lf 16175177961) (lf 8560262110191096102934) (lf 16175177961) (lf 16175177961))) (node (node (lf 7822230220957683957892) (lf 1008922873824018516) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16040452263) (lf 8486529193584326639668) (lf 16040452263) (lf 16040452263)) (node (lf 136903762043093) (lf 1130512368456482842) (lf 136903762043093) (lf 136903762043093)) (node (lf 2105595) (lf 8191264189316566958122) (lf 2105595) (lf 2105595))) (node (node (lf 102814874558611) (lf 131951596797976) (lf 102814874558611) (lf 102814874558611)) (node (lf 1432179320012783646) (lf 918836585679126586) (lf 1432179320012783646) (lf 1432179320012783646)) (node (lf 53332690018337) (lf 1130534361507938372) (lf 53332690018337) (lf 53332690018337)) (lf 3490077))) (node (node (node (lf 1122313) (lf 3285391) (lf 1122313) (lf 1122313)) (node (lf 11476967587) (lf 8855473069064303984668) (lf 11476967587) (lf 11476967587)) (node (lf 58829979623499) (lf 9150611998930776129622) (lf 58829979623499) (lf 58829979623499)) (node (lf 13355938164705535475786) (lf 7969687071156861091852) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 10805715081) (lf 837768495797583924) (lf 10805715081) (lf 10805715081)) (node (lf 6862972516324592599178) (lf 9150666019036560490540) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 14295916691) (lf 1130484879725854732) (lf 14295916691) (lf 14295916691)) (node (lf 2007251) (lf 8560199061995336056858) (lf 2007251) (lf 2007251))) (node (node (lf 18143619768341) (lf 136348502523994) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959840787) (lf 131953878499386) (lf 3959840787) (lf 3959840787)) (node (lf 16711884953) (lf 1130522264463933472) (lf 16711884953) (lf 16711884953)) (node (lf 17249018081) (lf 8560289168072744091736) (lf 17249018081) (lf 17249018081))) (node (node (lf 85837127663781805736280084) (lf 1008889885857890328) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 5033746499) (lf 1116994970223198266) (lf 5033746499) (lf 5033746499)) (node (lf 15369789603) (lf 1130534363923857512) (lf 15369789603) (lf 15369789603)) (lf 3309873)))) (node (node (node (node (lf 1106053) (lf 3342663) (lf 1106053) (lf 1106053)) (node (lf 2214846491) (lf 7527082315773431414812) (lf 2214846491) (lf 2214846491)) (node (lf 125908377182403) (lf 8855464088253328293964) (lf 125908377182403) (lf 125908377182403)) (node (lf 61029942616103) (lf 8781370829800298774536) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 42334217805837) (lf 3391869) (lf 42334217805837) (lf 42334217805837)) (node (lf 125906229436549) (lf 11543593004) (lf 125906229436549) (lf 125906229436549)) (node (lf 112713566560397) (lf 9150612004428334268512) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906676909) (lf 5903651739295679725588) (lf 15906676909) (lf 15906676909))) (node (node (lf 7748434236364146507923) (lf 14228217940) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390292621) (lf 918833286070501428) (lf 97318390292621) (lf 97318390292621)) (node (lf 52232641372183) (lf 1130507970007253012) (lf 52232641372183) (lf 52232641372183)) (node (lf 2007221) (lf 8191102056431446442020) (lf 2007221) (lf 2007221))) (node (node (lf 84122774184073) (lf 8855139800492854706200) (lf 84122774184073) (lf 84122774184073)) (node (lf 8120606745) (lf 123159664394326) (lf 8120606745) (lf 8120606745)) (node (lf 6510321693) (lf 1130531060959739942) (lf 6510321693) (lf 6510321693)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3359067) (lf 1089541) (lf 1089541)) (node (lf 14966579355) (lf 8264979100320919928860) (lf 14966579355) (lf 14966579355)) (node (lf 14430036163) (lf 1080980466318393428) (lf 14430036163) (lf 14430036163)) (node (lf 62129454243941) (lf 7453250292487068925960) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 253959) (lf 810731505138958360) (lf 253959) (lf 253959)) (node (lf 2617548809) (lf 8855355984270085161004) (lf 2617548809) (lf 2617548809)) (node (lf 1827023) (lf 137998105485324) (lf 1827023) (lf 1827023)) (node (lf 131957436039342) (lf 7453205264187376533526) (lf 131957436039342) (lf 131957436039342))) (node (node (lf 117108525703317) (lf 102263641817146) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449468971) (lf 963869283418030132) (lf 7449468971) (lf 7449468971)) (node (lf 53332287348821) (lf 1130522263792844822) (lf 53332287348821) (lf 53332287348821)) (node (lf 141303956185305) (lf 7453376409769309945894) (lf 141303956185305) (lf 141303956185305))) (node (node (lf 50029859676187) (lf 810731502924365848) (lf 50029859676187) (lf 50029859676187)) (node (lf 105015911211163) (lf 136354475212896) (lf 105015911211163) (lf 105015911211163)) (node (lf 6510338135) (lf 1130522265537675312) (lf 6510338135) (lf 6510338135)) (lf 3277077))) (node (node (node (lf 13221601413) (lf 3457381) (lf 13221601413) (lf 13221601413)) (node (lf 123705863938201) (lf 963856088204754972) (lf 123705863938201) (lf 123705863938201)) (node (lf 1908933) (lf 1008923970718351446) (lf 1908933) (lf 1908933)) (node (lf 16712016103) (lf 8560262102494514708488) (lf 16712016103) (lf 16712016103))) (node (node (lf 1695919) (lf 1116978478823964700) (lf 1695919) (lf 1695919)) (node (lf 7046832137) (lf 8486511174787770613804) (lf 7046832137) (lf 7046832137)) (node (lf 1974497) (lf 1130493675550572552) (lf 1974497) (lf 1974497)) (node (lf 16175145137) (lf 7453205266386399789082) (lf 16175145137) (lf 16175145137))) (node (node (lf 84023517438318590189256710) (lf 1035945571099918422) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11216124826914795126800) (lf 8855473082258443518004) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 16711885015) (lf 1130525562596212762) (lf 16711885015) (lf 16711885015)) (node (lf 2105565) (lf 8781695110963702595632) (lf 2105565) (lf 2105565))) (node (node (lf 837755303000948874) (lf 7822338305145354944536) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12819243169) (lf 9150539925943575281722) (lf 12819243169) (lf 12819243169)) (node (lf 1585320401323098144) (lf 1130531063107223622) (lf 1585320401323098144) (lf 1585320401323098144)) (lf 3244321))) (node (node (node (lf 10268844169) (lf 3457393) (lf 10268844169) (lf 10268844169)) (node (lf 12013854883) (lf 7527082324569524437036) (lf 12013854883) (lf 12013854883)) (node (lf 99740291179273090748661770) (lf 1080981565830152278) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 13355938164155175485482) (lf 7453205258689818394636) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1319057) (lf 954862086377865268) (lf 1319057) (lf 1319057)) (node (lf 837765199679471754) (lf 117659824472116) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 46734814781461) (lf 1130493675819008012) (lf 46734814781461) (lf 46734814781461)) (node (lf 2023635) (lf 8781695098869074690074) (lf 2023635) (lf 2023635))) (node (node (lf 18143619768329) (lf 1035951068926492768) (lf 18143619768329) (lf 18143619768329)) (node (lf 12550824099) (lf 13690945612) (lf 12550824099) (lf 12550824099)) (node (lf 51133398212635) (lf 1130494776941264932) (lf 51133398212635) (lf 51133398212635)) (lf 2105569)) (node (node (lf 88521223397525) (lf 8412724187497681911832) (lf 88521223397525) (lf 88521223397525)) (node (lf 13624713411) (lf 8412670172889455689804) (lf 13624713411) (lf 13624713411)) (node (lf 57731139264581) (lf 7453151213295266594824) (lf 57731139264581) (lf 57731139264581)) (lf 3359035)))) (node (node (node (node (lf 1597573) (lf 3391821) (lf 1597573) (lf 1597573)) (node (lf 2080595991) (lf 112160655638556) (lf 2080595991) (lf 2080595991)) (node (lf 14295801989) (lf 1080976068272013388) (lf 14295801989) (lf 14295801989)) (node (lf 108203214782563847118798918) (lf 8191093033839028895752) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 112710479126669) (lf 3506557) (lf 112710479126669) (lf 112710479126669)) (node (lf 1026919682161262724) (lf 7896044227642150830124) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15906480269) (lf 1080987063388291168) (lf 15906480269) (lf 15906480269)) (node (lf 62129856929895) (lf 7969687075554907602964) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 46732801187861) (lf 1138778) (lf 46732801187861) (lf 46732801187861)) (node (lf 130304007577741) (lf 8855355988668131672116) (lf 130304007577741) (lf 130304007577741)) (node (lf 122610110881943) (lf 1130534358286712852) (lf 122610110881943) (lf 122610110881943)) (node (lf 8121147479) (lf 8560054952304818077732) (lf 8121147479) (lf 8121147479))) (node (node (lf 119307280507017) (lf 7895981166252251250712) (lf 119307280507017) (lf 119307280507017)) (node (lf 34638710399019) (lf 131955757547606) (lf 34638710399019) (lf 34638710399019)) (node (lf 15101305045) (lf 1130511270018580522) (lf 15101305045) (lf 15101305045)) (lf 3244301))) (node (node (node (lf 4630585349) (lf 3490139) (lf 4630585349) (lf 4630585349)) (node (lf 8191210140627843104918) (lf 9150422815860589019164) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 15503909063) (lf 1008922871877861460) (lf 15503909063) (lf 15503909063)) (node (lf 7584161895) (lf 8560081958509419560968) (lf 7584161895) (lf 7584161895))) (node (node (lf 1187975) (lf 954846692946640920) (lf 1187975) (lf 1187975)) (node (lf 7046832167) (lf 8412670155297269645356) (lf 7046832167) (lf 7046832167)) (node (lf 16040714443) (lf 138000521404464) (lf 16040714443) (lf 16040714443)) (node (lf 1657386792662171752) (lf 8781370837496880168982) (lf 1657386792662171752) (lf 1657386792662171752))) (node (node (lf 99516339626117) (lf 1008918475777507404) (lf 99516339626117) (lf 99516339626117)) (node (lf 11879702699) (lf 1026919677798596660) (lf 11879702699) (lf 11879702699)) (node (lf 53332287348761) (lf 1130491477735243802) (lf 53332287348761) (lf 53332287348761)) (node (lf 1121531563521933528) (lf 8560199068592405823526) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 50031738740763) (lf 112160387203096) (lf 50031738740763) (lf 50031738740763)) (node (lf 1126002723126591642) (lf 136354743648356) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1008928926440472734) (lf 1130512370872401982) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3277079))) (node (node (node (lf 73735) (lf 3424615) (lf 73735) (lf 73735)) (node (lf 15100813465) (lf 85769021243420) (lf 15100813465) (lf 15100813465)) (node (lf 1908953) (lf 1117010363385856086) (lf 1908953) (lf 1908953)) (node (lf 16712081641) (lf 6124985642184786214924) (lf 16712081641) (lf 16712081641))) (node (node (lf 2214731789) (lf 1008900883859898412) (lf 2214731789) (lf 2214731789)) (node (lf 58827026571307) (lf 1026915280154820652) (lf 58827026571307) (lf 58827026571307)) (node (lf 1728595) (lf 1130512367248523272) (lf 1728595) (lf 1728595)) (node (lf 974931) (lf 7453232287984164061210) (lf 974931) (lf 974931))) (node (node (lf 118207768879251) (lf 123154362794074) (lf 118207768879251) (lf 118207768879251)) (node (lf 11879686289) (lf 9150666023434607001652) (lf 11879686289) (lf 11879686289)) (node (lf 136904298930389) (lf 1130494776672829472) (lf 136904298930389) (lf 136904298930389)) (node (lf 7986864191) (lf 7969903275824812474438) (lf 7986864191) (lf 7986864191))) (node (node (lf 18143888236557) (lf 954846689926742040) (lf 18143888236557) (lf 18143888236557)) (node (lf 12752126112) (lf 1008908577555562554) (lf 12752126112) (lf 12752126112)) (node (lf 15101272225) (lf 1130525565817438282) (lf 15101272225) (lf 15101272225)) (lf 3309863))) (node (node (node (lf 221195) (lf 3391859) (lf 221195) (lf 221195)) (node (lf 1351717) (lf 8264952087519248678956) (lf 1351717) (lf 1351717)) (node (lf 927853687049044106) (lf 1117015860944044122) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 7315742797) (lf 7453232280287582666764) (lf 7315742797) (lf 7315742797))) (node (node (lf 1812111379) (lf 1026919680415924276) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131661) (lf 126455917625396) (lf 26941055131661) (lf 26941055131661)) (node (lf 102762974726246480931749908) (lf 1130507969470382092) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2056371) (lf 7453250305681208459296) (lf 2056371) (lf 2056371))) (node (node (lf 48929945346057) (lf 1117015862219309152) (lf 48929945346057) (lf 48929945346057)) (node (lf 3557187605) (lf 13691076684) (lf 3557187605) (lf 3557187605)) (node (lf 12765570287955625001034) (lf 1130514568150859812) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3219847)) (node (node (lf 121506572230805) (lf 1035911484293300248) (lf 121506572230805) (lf 121506572230805)) (node (lf 14161633475) (lf 8265105227498765598796) (lf 14161633475) (lf 14161633475)) (node (lf 107598678076771388835266596) (lf 7453160220494521352200) (lf 107598678076771388835266596) (lf 107598678076771388835266596)) (lf 3211583)))) (node (node (node (node (lf 1597575) (lf 3391829) (lf 1597575) (lf 1597575)) (node (lf 6375596055) (lf 123155772080156) (lf 6375596055) (lf 6375596055)) (node (lf 125908377182341) (lf 8265105231896812109908) (lf 125908377182341) (lf 125908377182341)) (node (lf 131407143297191) (lf 6494001586253917896712) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 7526974222789667537028) (lf 3408255) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 127005338427555) (lf 8855274919476792344620) (lf 127005338427555) (lf 127005338427555)) (node (lf 5302214727) (lf 9150621013826612281444) (lf 5302214727) (lf 5302214727)) (node (lf 7449960551) (lf 7453205263087864905748) (lf 7449960551) (lf 7449960551))) (node (node (lf 86321931657363) (lf 15301959780) (lf 86321931657363) (lf 86321931657363)) (node (lf 1062944631225090188) (lf 8265096207105371308084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 135804653068439) (lf 1130493676490096662) (lf 135804653068439) (lf 135804653068439)) (node (lf 16712130775) (lf 8191264186018032074788) (lf 16712130775) (lf 16712130775))) (node (node (lf 119307817394313) (lf 774702705905336344) (lf 119307817394313) (lf 119307817394313)) (node (lf 34638576115739) (lf 15435874394) (lf 34638576115739) (lf 34638576115739)) (node (lf 14832803997) (lf 1130522265135022122) (lf 14832803997) (lf 14832803997)) (lf 3211535))) (node (node (node (lf 4630683653) (lf 3408225) (lf 4630683653) (lf 4630683653)) (node (lf 10625473221738958618640) (lf 8486421093999130017820) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 15637995717) (lf 8855464092651374805076) (lf 15637995717) (lf 15637995717)) (node (lf 8121032805) (lf 7969885227341442498568) (lf 8121032805) (lf 8121032805))) (node (node (lf 1302667) (lf 1035911486239457304) (lf 1302667) (lf 1302667)) (node (lf 401445) (lf 963864884297777196) (lf 401445) (lf 401445)) (node (lf 1843407) (lf 138004682154094) (lf 1843407) (lf 1843407)) (node (lf 16175194349) (lf 8191102048734865047574) (lf 16175194349) (lf 16175194349))) (node (node (lf 6641530511650192507012) (lf 1117004866834595916) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 11745452199) (lf 1116991671688183860) (lf 11745452199) (lf 11745452199)) (node (lf 66526426865689) (lf 1130496975293464602) (lf 66526426865689) (lf 66526426865689)) (node (lf 893021) (lf 8781650069469870669862) (lf 893021) (lf 893021))) (node (node (lf 85232590957989897477251082) (lf 123155503644696) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 4094074925) (lf 16107044970) (lf 4094074925) (lf 4094074925)) (node (lf 122609909481630) (lf 1130531062570352702) (lf 122609909481630) (lf 122609909481630)) (lf 3244315))) (node (node (node (lf 1122439) (lf 3391851) (lf 1122439) (lf 1122439)) (node (lf 2886000675) (lf 1008892085552283676) (lf 2886000675) (lf 2886000675)) (node (lf 1044953874094915720) (lf 9150593984532266614870) (lf 1044953874094915720) (lf 1044953874094915720)) (node (lf 59930564976683) (lf 6051225687487578062860) (lf 59930564976683) (lf 59930564976683))) (node (node (lf 9731940489) (lf 1116987274916986924) (lf 9731940489) (lf 9731940489)) (node (lf 90068884532267570048622602) (lf 8855473077860397006892) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 6107586627) (lf 1130522262853320712) (lf 6107586627) (lf 6107586627)) (node (lf 13651122103079349665842) (lf 7969759136447480545306) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 963853893275631750) (lf 9060565082) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 1080961229026328720) (lf 123157785346106) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 136903762026649) (lf 1130511269347491872) (lf 136903762026649) (lf 136903762026649)) (node (lf 210014640652350) (lf 8560262138778398425162) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 33537051025429) (lf 8412679151501408124952) (lf 33537051025429) (lf 33537051025429)) (node (lf 17181311136) (lf 8855446063959214129210) (lf 17181311136) (lf 17181311136)) (node (lf 7181475939) (lf 1130525566756962392) (lf 7181475939) (lf 7181475939)) (lf 3260715))) (node (node (node (lf 1269899) (lf 3408249) (lf 1269899) (lf 1269899)) (node (lf 6778429477) (lf 102266124582956) (lf 6778429477) (lf 6778429477)) (node (lf 1679437) (lf 1080990361923141722) (lf 1679437) (lf 1679437)) (node (lf 7584194605) (lf 8560081960708442816524) (lf 7584194605) (lf 7584194605))) (node (node (lf 10134659219) (lf 1116991672695062580) (lf 10134659219) (lf 10134659219)) (node (lf 33538124898317) (lf 7822257255745224917044) (lf 33538124898317) (lf 33538124898317)) (node (lf 9003002018649834406036) (lf 1130534357749841932) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 9224480056518695862450) (lf 7969903254934091546656) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 1677893641) (lf 126453166194790) (lf 1677893641) (lf 1677893641)) (node (lf 93091568025196665124454420) (lf 14227816532) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 12765570287405265141786) (lf 1130500274633703462) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3285391)) (node (node (lf 121506840682637) (lf 7895981168451274506268) (lf 121506840682637) (lf 121506840682637)) (node (lf 55531042021443) (lf 1035940071327088716) (lf 55531042021443) (lf 55531042021443)) (node (lf 130307497435301) (lf 7305604282303086018568) (lf 130307497435301) (lf 130307497435301)) (lf 3547567))))) (node (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (node (lf 990878240020267148) (lf 9150359765465805717532) (lf 990878240020267148) (lf 990878240020267148)) (node (lf 15369543875) (lf 8855446073854818779212) (lf 15369543875) (lf 15369543875)) (node (lf 9003074085041038983332) (lf 7969714090555602108424) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 24740957921293) (lf 3187075) (lf 24740957921293) (lf 24740957921293)) (node (lf 99517413499013) (lf 123156845821996) (lf 99517413499013) (lf 99517413499013)) (node (lf 12249124504285601103884) (lf 8486529217773582450784) (lf 12249124504285601103884) (lf 12249124504285601103884)) (node (lf 16175177933) (lf 5903633724897170210836) (lf 16175177933) (lf 16175177933))) (node (node (lf 12013723795) (lf 14227767303) (lf 12013723795) (lf 12013723795)) (node (lf 90673421238057828838834188) (lf 9150422829054728552500) (lf 90673421238057828838834188) (lf 90673421238057828838834188)) (node (lf 52232775721031) (lf 1130494775867523092) (lf 52232775721031) (lf 52232775721031)) (node (lf 2040053) (lf 8781695102167609573408) (lf 2040053) (lf 2040053))) (node (node (lf 5972959257) (lf 1117024658312331376) (lf 5972959257) (lf 5972959257)) (node (lf 134152566636692) (lf 131955623329876) (lf 134152566636692) (lf 134152566636692)) (node (lf 6241869853) (lf 1130514568285077542) (lf 6241869853) (lf 6241869853)) (lf 3482023))) (node (node (node (lf 1597587) (lf 3359063) (lf 1597587) (lf 1597587)) (node (lf 14966595743) (lf 136349911810076) (lf 14966595743) (lf 14966595743)) (node (lf 12027736546106338197510) (lf 1008922871206723668) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 9076870068535266164902) (lf 8560036922513145774088) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 385041) (lf 1138695) (lf 385041) (lf 385041)) (node (lf 1035923583015338118) (lf 8265060173910305767468) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 7449862223) (lf 1117019159479009382) (lf 7449862223) (lf 7449862223)) (node (lf 131957436235982) (lf 8560262109091584475156) (lf 131957436235982) (lf 131957436235982))) (node (node (lf 117110136283283) (lf 16107266160) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 963869282344288308) (lf 7449485359) (lf 7449485359)) (node (lf 9076798002144061472918) (lf 1130512368188047382) (lf 9076798002144061472918) (lf 9076798002144061472918)) (node (lf 8121032793) (lf 7453277330577507614758) (lf 8121032793) (lf 8121032793))) (node (node (lf 972865490711134344) (lf 7896017195049270280216) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 11584834534455803985946) (lf 126458870415456) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332690034767) (lf 1130507971886301232) (lf 53332690034767) (lf 53332690034767)) (lf 3178773))) (node (node (node (lf 13221568645) (lf 3375461) (lf 13221568645) (lf 13221568645)) (node (lf 10805829785) (lf 8486457122796149047324) (lf 10805829785) (lf 10805829785)) (node (lf 15638143175) (lf 1080980466318524500) (lf 15638143175) (lf 15638143175)) (node (lf 15638257893) (lf 8560199052099731406856) (lf 15638257893) (lf 15638257893))) (node (node (lf 1695879) (lf 963856091224653852) (lf 1695879) (lf 1695879)) (node (lf 7046733833) (lf 94565114265644) (lf 7046733833) (lf 7046733833)) (node (lf 16175079629) (lf 1130488177992351752) (lf 16175079629) (lf 16175079629)) (node (lf 132507057856689) (lf 8781695096670051434518) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 7822230220957885309060) (lf 1117009264881107028) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16040583343) (lf 1026919678201331764) (lf 16040583343) (lf 16040583343)) (node (lf 119311441764505) (lf 1130514567479771162) (lf 119311441764505) (lf 119311441764505)) (node (lf 2056429) (lf 8560199070791429079082) (lf 2056429) (lf 2056429))) (node (node (lf 6862900449933387776138) (lf 136349643374616) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 12819325103) (lf 7896161328929044070458) (lf 12819325103) (lf 12819325103)) (node (lf 1585320401457348696) (lf 1130514570432561222) (lf 1585320401457348696) (lf 1585320401457348696)) (lf 3522845))) (node (node (node (lf 1677860873) (lf 3375473) (lf 1677860873) (lf 1677860873)) (node (lf 12013838499) (lf 1080949679992946716) (lf 12013838499) (lf 12013838499)) (node (lf 58829979639883) (lf 1035945569153761366) (lf 58829979639883) (lf 58829979639883)) (node (lf 13355938164705535475754) (lf 8781343810401557757964) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 11879456905) (lf 837768496066019380) (lf 11879456905) (lf 11879456905)) (node (lf 783720904639398026) (lf 102266661453876) (lf 783720904639398026) (lf 783720904639398026)) (node (lf 14430134467) (lf 1130485979237498892) (lf 14430134467) (lf 14430134467)) (node (lf 2007219) (lf 8781559990880253329434) (lf 2007219) (lf 2007219))) (node (node (lf 13745439023113) (lf 136348770959450) (lf 13745439023113) (lf 13745439023113)) (node (lf 12550840499) (lf 136351925076026) (lf 12550840499) (lf 12550840499)) (node (lf 9150593986187843240088) (lf 1130525562998865952) (lf 9150593986187843240088) (lf 9150593986187843240088)) (node (lf 2105593) (lf 8781695136252470034526) (lf 2105593) (lf 2105593))) (node (node (lf 85837127663781805736280076) (lf 83569997987864) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 5570617411) (lf 7896161338824648720460) (lf 5570617411) (lf 5570617411)) (node (lf 15504007363) (lf 7453115184498247565320) (lf 15504007363) (lf 15504007363)) (lf 3424565)))) (node (node (node (node (lf 1138821) (lf 3195211) (lf 1138821) (lf 1138821)) (node (lf 2214846487) (lf 8855247889082935050268) (lf 2214846487) (lf 2214846487)) (node (lf 14295867589) (lf 9150611993433217990732) (lf 14295867589) (lf 14295867589)) (node (lf 57731273252903) (lf 6125057697579801018376) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 80999653353768227677749252) (lf 3416479) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 810742502000967812) (lf 131952938975276) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 130305886871693) (lf 1035951066711900256) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906480301) (lf 6051225691885624573972) (lf 15906480301) (lf 15906480301))) (node (node (lf 1220629) (lf 14362402902) (lf 1220629) (lf 1220629)) (node (lf 95119232770189) (lf 8265060178308352278580) (lf 95119232770189) (lf 95119232770189)) (node (lf 103367511432038939215151174) (lf 1130512368053829652) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 2023543) (lf 8560036937906308562980) (lf 2023543) (lf 2023543))) (node (node (lf 119307280507029) (lf 6641602569237720039448) (lf 119307280507029) (lf 119307280507029)) (node (lf 991257) (lf 125358687682646) (lf 991257) (lf 991257)) (node (lf 6241820749) (lf 1130534359494672422) (lf 6241820749) (lf 6241820749)) (lf 3227913))) (node (node (node (lf 872488965) (lf 3391835) (lf 872488965) (lf 872488965)) (node (lf 12819095703) (lf 8486340029205837201436) (lf 12819095703) (lf 12819095703)) (node (lf 15503777987) (lf 1117009263874228308) (lf 15503777987) (lf 15503777987)) (node (lf 66527500755045) (lf 8560054936911655288840) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 647215) (lf 10201653272) (lf 647215) (lf 647215)) (node (lf 7046750245) (lf 9150503889449974857772) (lf 7046750245) (lf 7046750245)) (node (lf 1958095) (lf 137998776573974) (lf 1958095) (lf 1958095)) (node (lf 1080995317645164718) (lf 7969714098252183502870) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 99516071190661) (lf 102263910252602) (lf 99516071190661) (lf 99516071190661)) (node (lf 4228243495) (lf 8855401024664405458996) (lf 4228243495) (lf 4228243495)) (node (lf 66526426882133) (lf 1130525562327777302) (lf 66526426882133) (lf 66526426882133)) (node (lf 9445854497302812360920) (lf 8191246172719034187814) (lf 9445854497302812360920) (lf 9445854497302812360920))) (node (node (lf 32437539397651) (lf 8855247886883911794712) (lf 32437539397651) (lf 32437539397651)) (node (lf 1126004372998078634) (lf 126459138850916) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 6376087639) (lf 1130525564072607792) (lf 6376087639) (lf 6376087639)) (lf 3162391))) (node (node (node (lf 11074183301) (lf 3506533) (lf 11074183301) (lf 11074183301)) (node (lf 10805813393) (lf 8486466129995403804700) (lf 10805813393) (lf 10805813393)) (node (lf 1613961) (lf 1026938369496268886) (lf 1613961) (lf 1613961)) (node (lf 136905372803301) (lf 8560289124092278980616) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 7600842271574581133446) (lf 11543863340) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 860169) (lf 1008900881645305900) (lf 860169) (lf 860169)) (node (lf 1843345) (lf 1130494775062216712) (lf 1843345) (lf 1843345)) (node (lf 17248952497) (lf 7969714100451206758426) (lf 17248952497) (lf 17248952497))) (node (node (lf 10256777027746147745798) (lf 1035945568885194763) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11879702701) (lf 9150620987438333214772) (lf 11879702701) (lf 11879702701)) (node (lf 14564384921) (lf 1130531060154433562) (lf 14564384921) (lf 14564384921)) (node (lf 1941725) (lf 7969903271426765963326) (lf 1941725) (lf 1941725))) (node (node (lf 837756402512576650) (lf 918817892907712536) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 17248542897) (lf 963872580879171642) (lf 17248542897) (lf 17248542897)) (node (lf 15101321433) (lf 1130534361642156102) (lf 15101321433) (lf 15101321433)) (lf 3277089))) (node (node (node (lf 684626317392527492) (lf 3482023) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 15235080355) (lf 7822230229749414133804) (lf 15235080355) (lf 15235080355)) (node (lf 99740291233317385855918090) (lf 1035951066443415642) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1941613) (lf 7453223273088327909388) (lf 1941613) (lf 1941613))) (node (node (lf 1450129) (lf 98965106933812) (lf 1450129) (lf 1450129)) (node (lf 1417261) (lf 12080332852) (lf 1417261) (lf 1417261)) (node (lf 48933972254741) (lf 1130494775330652172) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023603) (lf 7453223284083444187168) (lf 2023603) (lf 2023603))) (node (node (lf 2214797335) (lf 123154362876000) (lf 2214797335) (lf 2214797335)) (node (lf 12550824083) (lf 123158993305676) (lf 12550824083) (lf 12550824083)) (node (lf 52232909905995) (lf 1130496975964553252) (lf 52232909905995) (lf 52232909905995)) (lf 3162371)) (node (node (lf 88521223397517) (lf 1008889886529028120) (lf 88521223397517) (lf 88521223397517)) (node (lf 14161584323) (lf 8486457149184428113996) (lf 14161584323) (lf 14161584323)) (node (lf 107598678076773038304280644) (lf 7969660047360073564168) (lf 107598678076773038304280644) (lf 107598678076773038304280644)) (lf 3391803)))) (node (node (node (node (lf 1138823) (lf 3457357) (lf 1138823) (lf 1138823)) (node (lf 4228112411) (lf 116558702215196) (lf 4228112411) (lf 4228112411)) (node (lf 15369543813) (lf 1117004865827848268) (lf 15369543813) (lf 15369543813)) (node (lf 108203214782563847118798886) (lf 8560027915313891016712) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 112710479093893) (lf 3539325) (lf 112710479093893) (lf 112710479093893)) (node (lf 1026919682631049348) (lf 8264979109117012951084) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 121509793800333) (lf 1117015860944126048) (lf 121509793800333) (lf 121509793800333)) (node (lf 7584211051) (lf 8781343814799604269076) (lf 7584211051) (lf 7584211051))) (node (node (lf 83417800140907063963435012) (lf 15033491552) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 792728653582860428) (lf 9150503893848021368884) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 119311441649815) (lf 1130488178931875862) (lf 119311441649815) (lf 119311441649815)) (node (lf 974951) (lf 8560081973902582349860) (lf 974951) (lf 974951))) (node (node (lf 88520954912905) (lf 774702704831594520) (lf 88520954912905) (lf 88520954912905)) (node (lf 34638710399003) (lf 136353804124246) (lf 34638710399003) (lf 34638710399003)) (node (lf 15101305037) (lf 1130512369530224682) (lf 15101305037) (lf 15101305037)) (lf 3260685))) (node (node (node (lf 1409392645) (lf 3244383) (lf 1409392645) (lf 1409392645)) (node (lf 1318945) (lf 7822338307344378200092) (lf 1318945) (lf 1318945)) (node (lf 127008023044291) (lf 8855446078252865290324) (lf 127008023044291) (lf 127008023044291)) (node (lf 8121032807) (lf 8781442887394336833544) (lf 8121032807) (lf 8121032807))) (node (node (lf 1302673) (lf 963853892201398296) (lf 1302673) (lf 1302673)) (node (lf 319497) (lf 954857686116761644) (lf 319497) (lf 319497)) (node (lf 14966972615) (lf 138001460928574) (lf 14966972615) (lf 14966972615)) (node (lf 13577312605488510992432) (lf 7453223278585886048278) (lf 13577312605488510992432) (lf 13577312605488510992432))) (node (node (lf 117108525670533) (lf 1026932874555457612) (lf 117108525670533) (lf 117108525670533)) (node (lf 11879702695) (lf 1035926877187555380) (lf 11879702695) (lf 11879702695)) (node (lf 66526426882073) (lf 1130493676758532122) (lf 66526426882073) (lf 66526426882073)) (node (lf 1153058410180968664) (lf 8781559997477323096102) (lf 1153058410180968664) (lf 1153058410180968664))) (node (node (lf 50031738707987) (lf 116558433779736) (lf 50031738707987) (lf 50031738707987)) (node (lf 4094124085) (lf 15435907174) (lf 4094124085) (lf 4094124085)) (node (lf 123160269340830) (lf 1130514569895690302) (lf 123160269340830) (lf 123160269340830)) (lf 3293463))) (node (node (node (lf 188423) (lf 3457383) (lf 188423) (lf 188423)) (node (lf 8264866511433774596240) (lf 1116978477548650524) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 1777801) (lf 8412724221582542372950) (lf 1777801) (lf 1777801)) (node (lf 1117024664621465828) (lf 7453151215494289850380) (lf 1117024664621465828) (lf 1117024664621465828))) (node (node (lf 2214731785) (lf 94567328989228) (lf 2214731785) (lf 2214731785)) (node (lf 58827831877675) (lf 8855464070661142249516) (lf 58827831877675) (lf 58827831877675)) (node (lf 5839167571) (lf 909801899371872264) (lf 5839167571) (lf 5839167571)) (node (lf 811091) (lf 7969741122048971030554) (lf 811091) (lf 811091))) (node (node (lf 118208171548823) (lf 125353654517850) (lf 118208171548823) (lf 118208171548823)) (node (lf 16174686381) (lf 112162668904506) (lf 16174686381) (lf 16174686381)) (node (lf 123709622493337) (lf 1130496975696117792) (lf 123709622493337) (lf 123709622493337)) (node (lf 7986733119) (lf 8781560015069509140550) (lf 7986733119) (lf 7986733119))) (node (node (lf 33537319477275) (lf 8265096191712208519192) (lf 33537319477275) (lf 33537319477275)) (node (lf 17181425840) (lf 1035930175722438714) (lf 17181425840) (lf 17181425840)) (node (lf 9445746397716005191840) (lf 1103509465611436106) (lf 9445746397716005191840) (lf 9445746397716005191840)) (lf 3162411))) (node (node (node (lf 352267) (lf 3424627) (lf 352267) (lf 352267)) (node (lf 6778298403) (lf 810742498040643628) (lf 6778298403) (lf 6778298403)) (node (lf 113263389532298) (lf 125351439925338) (lf 113263389532298) (lf 113263389532298)) (node (lf 7315742765) (lf 8191102043237306908684) (lf 7315742765) (lf 7315742765))) (node (node (lf 1812127763) (lf 1035926879402246196) (lf 1812127763) (lf 1812127763)) (node (lf 59926672416811) (lf 12080463924) (lf 59926672416811) (lf 59926672416811)) (node (lf 102762974726248130400518164) (lf 1130512367516958732) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 1859795) (lf 7453340377673756033056) (lf 1859795) (lf 1859795))) (node (node (lf 5972893719) (lf 125353654567012) (lf 5972893719) (lf 5972893719)) (node (lf 4094074917) (lf 131955086458956) (lf 4094074917) (lf 4094074917)) (node (lf 12765570287955625000986) (lf 1130525563267301412) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3227907)) (node (node (lf 121506572230797) (lf 1116976278525526040) (lf 121506572230797) (lf 121506572230797)) (node (lf 15235375299) (lf 8412679180088710447180) (lf 15235375299) (lf 15235375299)) (node (lf 107598678076773038304034852) (lf 7969669054559328321544) (lf 107598678076773038304034852) (lf 107598678076773038304034852)) (lf 3244351)))) (node (node (node (node (lf 1204363) (lf 3424597) (lf 1204363) (lf 1204363)) (node (lf 6375858207) (lf 125354795368476) (lf 6375858207) (lf 6375858207)) (node (lf 8412670172895966150788) (lf 8412679184486756958292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 9076870068535266394310) (lf 7305658325498614562824) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 7527046280383705464964) (lf 3441023) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 95668720124038) (lf 9150422824656682041388) (lf 95668720124038) (lf 95668720124038)) (node (lf 6375989323) (lf 1080989262411546724) (lf 6375989323) (lf 6375989323)) (node (lf 7449960527) (lf 7453223277486374420500) (lf 7449960527) (lf 7449960527))) (node (node (lf 99516071190675) (lf 15436144742) (lf 99516071190675) (lf 99516071190675)) (node (lf 1062946280693858444) (lf 8486457135990288580660) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 9076798002144061571270) (lf 1130494776001740822) (lf 9076798002144061571270) (lf 9076798002144061571270)) (node (lf 16577781975) (lf 8560199067492894195748) (lf 16577781975) (lf 16577781975))) (node (node (lf 720660063086346376) (lf 8855211858086892765208) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 34638576050203) (lf 868442) (lf 34638576050203) (lf 34638576050203)) (node (lf 14832738461) (lf 1130525563669954602) (lf 14832738461) (lf 14832738461)) (lf 3244303))) (node (node (node (lf 4630814725) (lf 3440993) (lf 4630814725) (lf 4630814725)) (node (lf 87046200935750735069642768) (lf 9150503880653881835548) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13356277897) (lf 9150611997831264501844) (lf 13356277897) (lf 13356277897)) (node (lf 8121098345) (lf 8191246156226359771144) (lf 8121098345) (lf 8121098345))) (node (node (lf 1433739) (lf 1080947482513244184) (lf 1433739) (lf 1433739)) (node (lf 3288637449) (lf 8265105209906579554348) (lf 3288637449) (lf 3288637449)) (node (lf 1974479) (lf 1130480481410842632) (lf 1974479) (lf 1974479)) (node (lf 16175194345) (lf 7453340372176197894166) (lf 16175194345) (lf 16175194345))) (node (node (lf 7822122132367603810436) (lf 1117004867103031372) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 12819226795) (lf 1008905279691817012) (lf 12819226795) (lf 12819226795)) (node (lf 66526963769369) (lf 1130500273828397082) (lf 66526963769369) (lf 66526963769369)) (node (lf 892989) (lf 8781695105466144456742) (lf 892989) (lf 892989))) (node (node (lf 85232590957989897410068490) (lf 125354526933016) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 4094074909) (lf 16643981418) (lf 4094074909) (lf 4094074909)) (node (lf 1843297) (lf 1130534361105285182) (lf 1843297) (lf 1843297)) (lf 3277083))) (node (node (node (lf 1237127) (lf 3441003) (lf 1237127) (lf 1237127)) (node (lf 3422904355) (lf 8855446047466539712540) (lf 3422904355) (lf 3422904355)) (node (lf 1663051) (lf 8486529212276024311894) (lf 1663051) (lf 1663051)) (node (lf 61030076801099) (lf 6125012663782550487052) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 10805715085) (lf 12080021511) (lf 10805715085) (lf 10805715085)) (node (lf 90068884532267569981440010) (lf 9150620983040286703660) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 6107586579) (lf 1130525561388253192) (lf 6107586579) (lf 6107586579)) (node (lf 2023669) (lf 8191120065332397817882) (lf 2023669) (lf 2023669))) (node (node (lf 963857191877664902) (lf 9329000538) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 1466419) (lf 125356808634426) (lf 1466419) (lf 1466419)) (node (lf 16711950553) (lf 1130512368859136032) (lf 16711950553) (lf 16711950553)) (node (lf 210014640521278) (lf 8560289160376162697290) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 51129237069837) (lf 8486466127796380549144) (lf 51129237069837) (lf 51129237069837)) (node (lf 1597507) (lf 1035930175990972474) (lf 1597507) (lf 1597507)) (node (lf 7181492323) (lf 1130534362850115672) (lf 7181492323) (lf 7181492323)) (lf 3309867))) (node (node (node (lf 1400971) (lf 3424633) (lf 1400971) (lf 1400971)) (node (lf 55528894341157) (lf 112161729380396) (lf 55528894341157) (lf 55528894341157)) (node (lf 59928551710789) (lf 1117019159478976602) (lf 59928551710789) (lf 59928551710789)) (node (lf 7315693645) (lf 7453340366678639755276) (lf 7315693645) (lf 7315693645))) (node (node (lf 10403094675) (lf 12482723847) (lf 10403094675) (lf 10403094675)) (node (lf 59926403964941) (lf 7896044232040197341236) (lf 59926403964941) (lf 59926403964941)) (node (lf 9002984002601856041108) (lf 1130485979774369812) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 991349) (lf 8191264183819008819232) (lf 991349) (lf 991349))) (node (node (lf 48929945329673) (lf 1080990363735162982) (lf 48929945329673) (lf 48929945329673)) (node (lf 99517816152213) (lf 123159530176596) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810525) (lf 1130507971215212582) (lf 1810525) (lf 1810525)) (lf 3293443)) (node (node (lf 121506572181645) (lf 774704903854850076) (lf 121506572181645) (lf 121506572181645)) (node (lf 55531042086981) (lf 112157300310092) (lf 55531042086981) (lf 55531042086981)) (node (lf 9003074085041039229124) (lf 7453178234893030866952) (lf 9003074085041039229124) (lf 9003074085041039229124)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p34958 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x4c00d802504c61ea46c78d5100b20ca40ea9003206a058c037818319c5400e67e80ad0ee20f346b580250f5235440ea90391b4a1d1c18e82631b1e0ca402c802901aa40b403980cb046608bc23d8de31a66376c81280f70ae2400a81cc0ad0ee20ce439c830b05da09ac81bcd8f055635e23b8c7470e720c6c18f807f067e1dc216ac0ad0e8e1ce405980b906aa0b5418d9031863e1dc613282ec85ab02b41aa874501be0f72056c11b1b4a02b416a83cd1b660bd467e80df0236369416a83cd1b6602b417a8cfd00f60bc46bc804b013607bc6a881d1015a046c6d282d5079a36cc17a8cfd00f60bc46bc804b0136027c3b8848b1bb615c47cc8de28ee336cc17a8cfd0ee2122c6ed5003837602c43dd881391121e723b8cdb305ea33f40fc8d1501ea01dc23e8f990922378c6e2902504321dc216ac0ad0236369403b8d6b205a400c05b80bd046608bc1158de31a663544812816f205203dc16a80d501ae33f46718041013e11f424584911bb637142b8877187c606ec23587bf10ca204a16ac0f700ae01dc39c877501620b4c16a81b917b21ee42d487710f9208fa3bac0f700ae1dd206dc0db206140d60679033893640c611e80b113fe1f22817c739205701f40e55029a052075403d8cfca0071d1439c89fd87960ce41ee48d181ee02c43bac79b0f3a1e7c3b887750ef21f243dd87b3047e06ec2d2814c8f5308ac805477d81fa05623b7c8890f5102b6056873920060f2a056c76f11a202b437986e9016e08cc117822b044a378c6998d5101ee1df46ed8fc31b9e14a42868abc90bb226c439411b8e7201fc08d478b891611da3b7c7490de61ba405b80bd019608cc117822b044a378c6a88d6b0b5e15c48148ddb1f8611dc29489fd091608121fec89d052f223c42e416b8e7240aa08dc33f05d102b68168d6b015a354410a8d3300be082c3c58a8902d6046c0c5815882371bd4370811b07060a461488013052d046e39c86f50dc2046a0b5c2151a661ce437a86e10022009407e8293023735e41c2827d14e606d453540ada05a35ac10580ad015602943c58a890e7201f40e581cf03da07440f78011004a03c40828d1519fa34cc01b808f0f221e543b887790ede1eac1498d7904fa09dc08b811b001605ac0b383fd1bbe338c2288dc4a05b082c39c820d041e3544699807d205704140e749ff910e1e6a3becd511ad640a481280750e9215c44ff81bb040a080c3df8049013e1df423e881308d60f8c2488dc4a05307440e981d51a2a33f4813c04901354096251849f2033373c7e18ddaa00b1ce406180c507951e2e801901920461ce41e582250e8e1d1437886e107ba40141ae878b0ca217fa811c739204302dc05c83caa00b1ce437a86e107160e3c4678a7d150a29a44c88383023e04ac4fd81cd2009407e030901d8686406e131829ea033194c3a286e90dc21cc280bc8a110db1adc3c3c78710d9405615b8d8ea0271d1c37886e1008a011c30250118e221d747bdcf7b0e511e2e208840715c62b2c46e8aaf08f211946ed47859132227c3c5878510ce215435b82b10c2d403e073835ca01b1d2437986e1082613ea805c739201301f40e75007887a3792802c1b31aa1400e1a183391b6640061588d8e9fff1c2c207859b09f53ff638585450e6509b6136826f0df93f662cf8fd89ff71c1c2ac864d0e5d1e263c488849ff3163411c85c89fef06cc0f24fe98e221d7a2e5c7430b963fa44464ff59fd617227f9cfab00553fc62e4870309ae20fc40f84f29fdf04ac383836707053fb62e38feb903a3fa6447883c9fcf1c2c27085470b3a04b427e4fe58e160d9c09983829fc71c742a68fe18ece3f7e383873290ef21dc36e47c38f86207e440881e8c931c1c324871b0e613f7640d882d913620b27edc82d113621ea413c89b104d1f9e39c83b107660db4173435b91021f9a1a9c35b06a6033a7ecc24f012a0812371c6f10dc63e4a26fc33d05cd100626c84df0802002c3ff88870edd3f5e3ad86b51132226c4334fd58e523f4e2e38fd190fe220441f4fcf8e1217fc3a784fa9f9b099c13283b49f970ec41da807f04ca0cfc1734fc980ba039c0374fc58e9a16547e24fc78e9a165c7e2c257044a0f5a239c37f020204f21f9c3f308e53f0e04084b107e611ea7e0c70d07013efe0c580fd02791cde3b28736876b1ce41da4fbd896e08c428d85b48fe7221c3f94fbb8176032c12b4fb990123ede43287b49f6b0d9c1c04fb3844e16e27d8c0c1018e00aa7d7c7010bee3eb63a1884b110222427d5c26704d21bf27d4c71d0b653e9e3b387369f4b1c6c39a4fa381fa04fa7d0c55f0e6d3e7e38387369f3b047c140802a8a4f0cec3574473810212c423945218a4e1bb42904f9b99b615c466f4f97887614822dbc08107da3e5a2d9c5b7019616ca7ccc2270ba612b42dc4f97891212a423946e589ce13a437d86e507023e56146828500553e4e2cf87509f23161423286751f1f15d47c6c743105a3e2e44d888a9f1319d423286689f0f21f4424c88f10913e161828f838e861f8443788929f031614232857a9eff16042bb4f7d897a133c0674f7b90f63de644d88989eef1bdc37686250c3e3dd61a2829e9ee73dcc61b852f18b53dce299853918453dc627184e500553dbe2ad89ae9edb09ac19e82a69ed716042d28f6989b615d2394c6ff0e51) (ReplayFast.packedGroup 6 0x1fee3fd880ca1ff01ec39c830d05d143f636086aca0f341e405850fb84ca0a3a87cc79d016143de6c8839f1b4d43d603f8d04a1e7101c7ca4d658e7201fc18582ea82e305c46b250f1873e06e23cac05501a6023c03490a90f2943be07b814aa1db0e7c16c50eb8b02136c2d28576a1d301846a450e780ee0b62351c6a30de21ba4873417f82fe05d467f50e78956187a872c33505d9341639c8d048fdf223c3f750e380aa035c107823d0296339682387cc839721943ee417980fa1ce40e58749201603fc104808302d6339467f81791a35438643c90cb900e109a841c7df10721e62809c07b01c20c448414d0584d60cf41764d01846e0f623bfc7df001620e43bf4cc1866e0a7a4ffc74310fa223c44648a58dd21bcc29481930a3d067639c8b9f124a22940ce824b048e09540e58ba90b523e646a64923816207364ff8068833b06740e689c3124634040b5817319fd248e4e1817d033b067449281cd0e72331c660816b044233140e5824b02d2270a0cec925039a1d2437086f50e721bcc07289230496091c0ce8a2303960e0c27e8d0115ee04545c2492392461d2437086f50de6270c0378045008e404c1c2850117622bdc5c2827d02263412452d0e1114907364528739219601f407f81cd03da43820b8c1711a360614662417182ea05c46654d659a5a35940b68cdca1c31d1486e50cb914a0f0c3a283d7114a0f0c86590e1198e248c15b82c31a6e352469c50e18e8a065c1ec50cb914a0f0c3a290cb1a2e270c0b98cc700ba010c03780e701ca0f6a865c8a507861d1402f80fd02b20324065822304620f6c6a68759203a3542861c3e5084942ee19d84af203b1b0c356501b8e722d8a3c4c7891045352619b901a914b1ce45b190cb12461b8437a86e90e721bcc4528af707020e0c02790bb203a430c69c8d3f056e0ce466383cb1f92066c0c682331a92148c68b8d4d0a122e4a452c3b706c20e943f887fd114a0e2c5df90e10712270a870c6e10dd21d1439985510ac62e4c86a8ba8a19724943a287391a82432c1ec83890442270c12581caa1bf2274417c88f105d21fe440887ea1bb0f0c1ec482b90562114451481d911e207286dc74507b1436623d8db6a1af0bb46c950d58e3216b43af50d39b6e12846df50cd80fa1ce486650d184560f2a867c33507ad433617582e9004a032480550cb80fa1b8437a87450e722bdc1ec8383044203fc0e750c98e8a0f5a0b5c22902d5410603e873901fe07cc0e64d0381be4102672c16d02ce340c81a8ce4a18f0d1c25786bf0d59226644d88991fd1431669e86611a8d10ce0728432a1870ac469c4f9b9f36331a860c4af019d428e251849f214542fe15f8d6ca17b037483b50bb81fe1ea2813c0b7017a409a85cc2db215702c440987d88faf221c3eb5093a156424c67850b781ba01ba85acd9b1f86365a859c477212e11f40178090a1630974309829aa15f34846848cd1215b059c0a550ab86060bd46b750a990f21e3a830c73900e201d403b8d391af608ac830509ba136015c0a68505048616fc2d985ad1b15429e0b6823ca14b128425290a39b0e3f0c6c150a180ae02c481d8152a13703c407b909aa13f141428685bd1b151fb644d87eca13b18343098dcca1371ea469c509981960f2a84bc0811f8611dc2458cf6a12b1424628509385e233b2848cbbd0d362eda847cd870c26371a3c9c8890f25423669c8d470c263f0c6a24f8b8dba1d0c7c58872a117421c3af50898dfe3fa4843c7431f162262842cf79108d21762f886dd10ba211a841c04b0135420644487d8a0ff09441ee505b896e416a83ecf9907b941ee10681d50162024483cc79b110e1e4283bc07b0082026a83ac7390d2e2f7a839c7490082010c103478b89521e2a838c4a1094a371a3c1c80d01621e0c3d247798ef241be3cf80b0a0db02c4213879f20d721e4403506980b2016c6c1506784b20bb23c5c07b0f1541961f2850d0855418e3098426a0c3402c19f905f804a0bb282ed0351ab1416e28d85bca0b3128425290579b563f0c6d450558cc20f942b8847082d701f40b550539f86372a828c0f101ee1ea469e4fb781ee3eda826c73920990d361a680b0a09f092c037504d844a0f2a825c4a9019d40de3a290370f45412681d80b09f6f3edc058504790f21eca81dc7b310f21e7a7dbc7a11f6e052a3f2c2c9059633823d1c34320751e062868c50869b1e8c1a687810fc941163308d2aa08701d403b8d3ca08301ec0fc902691a3015c46849ff93fe1e3281fc8650f7d40de11283dca003096c03b8491091637146ed803f07c6002a3bac609085502b60568d79058a0b0c6f2845919c50b5681b80ad8eea02b41888db320020b5406480c320350b563ba80ad062236cc8008775015a0c446d9874507ba0b2416a8ce2a07308540a5503583de40ba219c19100dd0b563ba804b00ba01ec16a86f50de21ba4370834304c6033c03782a1032e10cc1c1861f0c8e0a52816c74507b9400e02e806e8eeb1dd405e903e8eeb33f40568771079a35ac06a833900e61d1c81c8da5063a400c81f80c3046608bc1158de31a6635440ea877502c605b40b290348eeb015c812902d0eea02c4194829f1b1d40fe0568771207b0ce481dc739079540d668a8ce3009e3f22801c747015a40e418e8da519fa1dc41e68d6b01aa40b419c807305aa)) (q (ReplayFast.packedGroup 6 0x1a648a78d9ea04b44d40ec90f52086082c02a8d6b220a089c6f1902501621e8443287f90789428e85184a7094a089c82951579f86375217bc2f71f150a9e105915701621e7c43c8807054d43660ec90f51b2644d482180cb017a0154019825b00160b6c1ef866121b141c68388dcf093a376a8b2cdbb046234928b1c79b016145863c58db6869b44dc1928d9283b31d141a6822f04460f6c06580c9203a07628afc0d90d8635628aecdb10c3236a28adcd3f21fa353a8acc0cb019240728abc49f094636dc8a8cfc31b6907661a6822f03b2446e88d8331066635fa88dcd8f065e36fa0ecd151069a088c117911b019202f439c81d91b1e35ac6df8de322ae36941768265055a35e28abd1351aa201d41058055204a02c43ce88890fb21eec06580b7017a0e7c12e82d905de40a40dc81bd000215c46ed847708fa41ec8aac78b19f907668a8834d045e446c89a81d91b1636ec6a691551b3e0e7c8ab84a1094a414e8298dd4a2af45546cf825d226a353403a820b019602f402a80b10f3a1e7c44488790fb2201c16f86611baa3f0c23d8dcb07be418a8aac0c9017a1ce4176914184ca0ab46bb41d9869a088c117874503b20f6a870c5711b5507662539151226a082c06580bd00aa07640ce8d392282410c69e90c5016219847e1847b0f3e42348708d44a28344d4859cd65055a34da0ecc34d044608bc0ec87591ab5076625391510416015403a80b103b21e6c4438791069a08bc3ac8075019202f439c8d9305d243fc177914119e936063ac8d9283b3129c8a8820b00aa01d4058879f10f2201c3ce8889101e1f643dd879b110e1e441a68223045e032c05e81d91f8611dc23d847d07be0fb43c591551b02455c67b81d52165360603a8d8119de00d40ea8090a2af0154831515580aa35548318d5e83b301d4253820b0e7245343ac8d7f21ae32dc6db85710cc22f6416d846f08e20e641d0875303b1453639c914d1ab5454e3308bd8a2a30d34111822f223644d4064873901ae03640698d351ab6359c6b58d5919d643fc3c58d57229b358c1cf86610ae22f628a5c0d90d86348a1a6c34d056e347a0ecc683000e0fa41f58f8b03b206ea88dc34d226a1ce411982311a4a345c68f82b3055a0aec6918d1d1a623594690839f21fa34cc88d869d16c5446e1a682311a3e0acc69182bb1a6243f489a8d17046634941568d1d1aca34841cf911b00ea0cbc1138d1b01ae082c02a914b1a661bc4374873905be2f7c3ec862911123f0c3ce8d2b094202c28a5c231069a347c1598d23057634c487e8d33226a345c1198d25055a34746b28d2100ea0cbc1138d1b01ae082c06580bd00aa198434f8d2b01623f0c23d879f1a4e43861ef90e0a1fb032c06490fca237032405e873904b209741768d20a1c7091480950a38942129488d434d856e0d3284dc6611b25418611382331ab521d644788750db941366dd904d1acd35b617782d88d3335341138d34869b1a646aa82271b16428c064904d1afe44d469c80750416032c05e80550e7235b46c786ad0d6641846bd82e905de0d5c6be80d9064a0d32830d1351a72032434c8d55209a35fc1cf8739048e05cc4d94d6d8d3235541138d8b019241343ac8d7e8d33082c02a80d702da1a6411982b71b16428c81690e31b1e41846bd8d65058635b2830d061065a02c43cd879f110e21e43e487b32135438e06580c90d5a1b041678d8ca05b08dc816469982da035c89a820b00aa452c15986991a82369c07b90ef21c61ebc0e881d5110e33d43c68069202600cc6b846998416452c159816d046e032405e80550e8a1ce419782ad05761a64174914d01ee43bc87187b303a2075443c87f707b60f141cf8cf1202635ba8a6d135019202dc69f91151a9d1a668a582ad05661ba489a80cb01921bc434c819d1a7e34dc6b28d3d06ae1ab46a890c50cc23f0c84686290d2e2ee234cc20b02da035c19782ad046e032c06480550e8a01d407b90ef21c61ed43d9886510f21e843fb83db06ae02c41e286ad073e06cc89f8b9f0d322e828a5c237029244d411a816d0416032402a8d391afe03dc877914b21c61ecc67781d103a621e468387f7204e45346bd832b229f0e7c1e2514da1fe0c3c85f8d7ca29744d469c807502da035c10580c9017a015439c81d5047a45243e7839f10ca35ec3cb82e905de00bc047514981ee01d48a281b8a1af032405e873904b2097486b5147892202728a2c7bd0f7621e444487b30f9605348a1c23f0a0a16fc2d95141805e0754047513f9b4a35946bc513d8d6236ca89dc05500d144e68938dc6a26f0cac1918da6a26b088411590daa267032c064849d0942372c6f191318c3a1ac2897cde3225b19846ea512b8f9608f2820c02f006233bc8208d06a2530ccc6d25127898611da892c0cb017a01546ba8fc308f635cc1ef87758a1a1092153c0cb0192030c05e8db71f8611ec6da802907be14343ba82a6a247187488f8d73058e3732890c6090541447e06580c90c361ac288ec4a72049446e6b18fc31abd446643287f8a22f0c4488ac6cd06b9444e39c911186724342887c0f7042a01dc1cf81b921de443682387bc9027002c05888130ee5442e41c87dea2131b043545105a20a35426b2c2651ac9441e40384248a2b017c118851502b544161cf8da4a20711ec6d5510184ca0c6a406c7a50852) (ReplayFast.packedGroup 6 0x356c19681d303aa02c46868cf50f3a404c81388891ae20bbc3b987d921b1449689a81d921ea410c16c82dd04b635e46bb8661224944868908da4a27340946d881d90196032406180bd22da40b6816847aa25f11f423b512782ce01a2881c1670299370e6908ce71a3a409c6b6c25b1ad91dd602a816d0299109e89a81d921ea410c812820b00aa36c488f80b10f36221c3e4910322da109c6d28d9b224e355c89c913d07ca1e74444880f0ee61e6c44387ff204a0bdc89a81d921ea410c05b80bd00aa07440e990131a1235bc0248033228e02746ca847d08d6100c0d882770015109e6d8910322da44d40ec90f5208640941058055223e02c43ce88890fb21eec1cf87751b860b641778427000e0f940dc8d6303a2074c0ea8d11204e33e26e1c1d90192030c12c829e884f44d40ec90f52086409410580551b62447c058879f10f2201c06480c3084d32be02a80b10f3e21e440383e1084f109c30482a48eeb36c4881916d073e44d40ec90f5208640941058055223e02c43cf8879100e1e74444880f0fb21eec05b80bd0446089c65787751b8634bc6f18dd507c603dc33081b905ba11b40e882ef08fa02340508cfa8eeb01543ac8dc51bb634cc1f18774995f089c1118db1220645b41cf913503b243d482190250416015488f80b10f3a22243dd8773195e00b40288053009a44bc3ac8ddb1a6635e41f280f704b6002a897cd2f1a2633ec07b81db037132be1138db1220645b41cf913503b243d482190250416015488f80b10f3a222440787d90f7632bc12c82df225e45a41f29158995f089c6d8910322da0e7c657913503b243d482190250416015488f80b10f3a22243dd80c3017a00ac07881bf22ce36c4881916d073e082c89a81d921ea410c8128055223e02c43ce88890f76030c65780bd005603c40dc81d1228e1e7c43c87b3101e1f648b78dd519f60f948b94caf9b62440c8b6913503b243d482190250416015488f80b10f3e21e43d9879d1112203c3ec87bb08421bc4379801507be0fe48a4839f22d245bc6578223044e34bc65d8dd501ee19840dc81bf05be0b742368587078215cc3aa917584c2097c8b8c6831f1532be1cf913503b243d4821820b00aa02c43ce8889101e1f643dd8739195e08c465d8dd522ea359a657c39f226a076487a904304160154058879d1112203c3ec87bb0e7245c46958d1b195e45d63308bd905be0b7423687550ada15cc002826104be1a0c0dc81d71f1545c61cf913503b243d4821820b00aa02c43cf88790f661e74444880f0fb21eec07b81b903a2451c8b88ceb1ac645ce33082dd011a11b28b8c20b00aa1e0a8b7c20b00aa378c11382311ad61e0c6995169873e108437487390de6168c8b482230a521d646998ddb0a1a15c45e7516d83b243d489a916b833a43146a851698786082c8b481d1228e45ac0ea914d1ad545ae67c8cfd0ae211c63308470a28f02dc05e9146a2d30e7c0de91678ae245663ac8ddaa2931bc421091030de60fe400a913503b243d48219025041601546d8911f01621e6c44387c9016e02f46d291271aae44e4248809d03a244f6890912983b243d41059128a273076487a8d57226a34f41058cf103aa1d646cf91298462429c6905127844e44863ac8d9ea23f0cac8945103a04a36c489a81d921ea410c10580cb0192030c05e805508f6447c6d283332205447e812913503b243d4821820b0192030c02a832b220702c4816c79f10f2201c1ef802900aa448421350259b6210840ec90f5226a082c02a84a5094641c46a88da5015a378c3c58dbf044e08c467e839f1ad634cc0ea8dcd82da45226d8d15905ed35a60b9814c8c3b41846dd82251acd0bde0ec82f70c3a40dc6d3461d83b20bdc06580c9017a187482c8db30d5a44c46d4849d224e36aa30ec1d921ea0bdc6c8832b226a34fc1cf8cb52086082c06580c900aa1ce4058879d11121eec3ec880f0c3a36a47e18dab0ff244c46d9866117b20b7c16e846d0eaa15b42b9800504c2097c34181b91a630f047c547f986560e7c0038009037e11a416f461da26a076487a904305ee3644195820b00aa02c43cf8879100e032c05e861d1b621fe421383df07ca440a3fcc0cb01921824305913c8c3b1e7c43c87b3226a0bdc69f81d90416015488f8db30c3a35643ac8daf0462348c3c1c16d21dd187611383238eb236ba17bd13503b243d4821820b0196032405e805505ee1ac4356911f0c12187419183250f06088c11387f901621e7c43c8807101a0b346f08d3120ca14346ec842b07be11ea406c2cd1b991fe606580bd0ff2372c24f91388ff3032c05e84a3093a449c6ea478385ee076488f902d059a35a2191c2f703b2032c06486b10c3a1824816913521ea410c105805520c21e0c6ab8d5b1abe359c191822f0946346c058850d10191e0e816906105ee076406580c90d621874304913521ea410c105805504460894692834d1b6a36ec28684a30f0610a217bd02d226a076487a90430416015481b834d0ff241846ad8d41196e36fc6c98dbb0446428c69280b101ee1e7415388890cc215c43dd87d9101e06fc0dd846f08e20e841cc85930ea600241f583e905ee0b6a3fcc1d921ea40dc1a6902d0e8a409485187f907b5428e25090a28ff3089c81681d9206e43d41a69025226a410c105805501621e8443287f90eb2))) (q (q (ReplayFast.packedGroup 6 0x124237847d0139429e39c839f17b62f647e190a38eb244b2814cd6b1b7e40a41cf82ef037e001416c5061a242364a82ac7591b491e963d280b0815f06bc17b913503b243d4821820b0196032402a80af0446089411384271a1e0a9c689839f01621e7444487bb0fb2203c6d881b71f861184350905501ee06e282ad027208b1d646ea50278b0e0e7c33085710ae61fe416e82df08da32ec3aa83c122e91a8669785711a5511866f18571203106de6e787591b9502be0d781d90416032c06486a1046608c40578d0f036e40043bb8fc32262434c1cf90251b9a1182812cd33094234aa6e6c0551b991dde1188233035e44d40ec90f52086082c02a8d5f1a4e1ddc07b816d2289400687a8d972262370a687cd0f06560cb46da91311b7d343e87a8d931b2e44c488f41b7815e1a841188233035e44d40ec90f52086082c06580c900aa02c43ce88890f761f643bb8fc322621e3c0db81b9000a03dc16f90451a6506de35080af0f1e1e7c43c87b30f36221c3e482330b46082c0db839f2286356a3c7c79b110e1f240ec90f52252355a3bbcd271b2e36d407b90f0815f1a841188d0f101202bc230d0a31ad502be0ec90f5035e370c05781b303a20bdc89a9043019602dc02a81d303aa118425090971a56344467c816d2026409c6ba82ef0066096c16c87db10f21e3c034446183aa02bc0d881b30e7240648148cfd08ce11841778311178a0b746bc90010fb621e43bb4dc3a16a12846d24d0f8d4208cc0ec90f51012343c6b6d11f228d343e3508231101206cc0e881af05ee44d40ec90f52086082c05b80bd00aa02c43cd879d0f3e221c44488790f921eec3ec880f0f661e0c5ed8fc31a1e35ac8308d630ff2198423682dd08fa023417780a119d5343e0d881b303a208c417b913503b243d4821820b03a60754687816d0eea14142d985bf0485343e67f8ce72026370a5edc1d11abe074c0ea8d0f19ee404c8138d6d1ae51e0e89a81d921ea410c105805501621e7c43c87b31aae1e0c690480983a206bc17b81d90196032435891311abe075467b901322451a860d782f7226a076487a9043041601541538d130d4208d46d880ad065a02c43cd88870f9220245ed8d2f214e359a5edc80903b243d40d782a7226a1a8411a8db1015a0cb417b8d132086082c2b890251f86358c5ed8d2aa04b06bc89a81d921ea410c1058d5f1a4e2f6e0b688d0901344d40ec90f520860bdc0d78d130416015415386a1046a36c4056832d01621e7444487d903a206cc4048bdb1b9520260d981d1226a076487a904305ee06bc689820b00aa0a9c35082351b6202b419680b10f3e21e43d988070f3a22243ec857110123f0c6b18d2b03a607546888cf92026409c1779124901306c41058d5f1a4e16bc3ba46a183b20bdc0d78d1321ea0a9c89a9043041601541178427073e0cac05888090f3a22243dd87d91b6206e400282df0d42372c6f18fc322591a860d786a09a27032c064901d223a372c8999156901307440ec90f5035e0a9c117842706560e7c89a904304160154058879d11121f646d888091b96378c5edcd671f86074c0ea8dd51a2633ec330902705de0b72404c4270d4315c43ac9018884f36d46dd8fc30ae236da153d0b50ae2367a0d7d13503b243d4821820b00aa36c481281af1aa234f489c832d016106be2138db103b243d439c86a1035e20245ec8bdb0466364c6df82a71ad319846db4bdb8d4206bc39c880917b241546d88421226a1bc43748235015a1a7434b8bd717b6192c30f48098d4206bc82a84270416015486c8809046641846e68d2490131a8482a90251b6244d40ec90f52086082c02a8235015a35a4058832d101240b607b8d209ad343643508d6901ee40b286cc6a120aa40946d881b121b208cc404913c8d4341542138db10842076487a86e90de608dc11282270c3a364c6df82a71a4a14a42868db70cc215c462841af835e415421390251b6244d40ec90f52086082c02a916722d202c48a484210dd21bcc29482350d4202b28b4d055226a076487a9043041601543cd879d110e22243c687bb0376000407b8d1b030601a28b3c1af20aa109c8128db1226a076487a9043041601540db8d69016220248a4c233228f364c1968dbe9013076487a91350416032c05e8055046a02b41968d571a42367c28685710eea366c3da847b10ca0f7c40484249ad3109c105879b0f3e221c43c87c90f6635a42d1823320c2450e8b2816d22861dd26b4c79f10f21ecc3cd88870f924154213820b1ad2429c816d055204a076406580c9018602f46978571205a34aa82ac427204a36c489a81d921ea410c1058055029208bc8b28d931b7e0cb4058879d1112203c15390551b6d0a9e89a81d921ea410c812820b00aa109c6d88dbf1b260cb405880cb0192030c05e902c835f109c6d88421226a076487a904300aa1ba437981b3035e451c11b8223044a089c30e8d250a52364c6df850d065a314433082a6a28f43641198db121b202b4117842103b243d437486f30a5244f4350c32d1a42367c28686a118a144f686c822f05ee07640e88427204a44d487a904304160154058879f10f21ecc6b481d51a3a1dd42868cfb20260b0c6bb4d1d99ce404c1618d1c9ad3082c02a861d1a3614346b450d983a2109c8128db105ee44d40ec90f52086082c02a8d931b7e) (ReplayFast.packedGroup 6 0x1ce468285229a9335241a2833b0642033405f8571043201d46d88fc308ee1e2c23d83df19e6130c35386091a4e1de602a84a30ef23772679c0d901a633ca6eec055219537366c882b31af536c61a2833b1ad335746d54d498ae202bc6a44d5d8566361a6a9c3cb1b6d352625786ad0996175625786ad0d861afc2ea42a78e7201fc176801b054d1246040849108ed0a9e3a3873900fe0ba417680cf04ca0a9a693cd831a3b0acc6d44d13884a01a45e2c50502c6056a265c08108ee11ec26589cb803a033a2eacdab059a3762291c2ed2282362a284c739068e0f2a248c4cb019d0a9e071831e83b312bc37886e900fe34141a081af8d5a1ac435f862482db1ce46cd807f1a0a0d041768d8704ca0ab46ba40af8192032c89a80af01b2034c0b68d3f19d21e2c80e916c82db02bc06980d903b2032c064873902da089411381af212e0a9c1f189cb092236ec6ea8de3073e454a248c9cb054e02bc06980cb035e425c0b682250e72148c5ec84910eb235a2248c2a70e72148c06480cb03b202bc06c81af07c605b41118d3309222f3c28485ad1bbe17545ea449183b205b411180c9019602bc06c81af07c6373c11384908a47272c06480cb03b202bc06c81af07c60a9c069909702da089c11282230dd21bcc1cf8d251b7e36dc3308bc50a4642546dc4bc582da08940d789cb073e11046da49cb8192032c0ec80af01b206bc1f1816d044e08943c0d0f520c1124637486f308c3110429143e38d5a44c43618da8854f02bc06980cb035e425c0b68227044a0364064842707c6118482281af02da089c06480cb03b202bc06c80d307c6118487a82a7044a109c1cf82230f021ce42b886611b9611046ee8175048e272a1f1c3e30d5906be0b68227044a088c05780d303b243d437487390de610842948491035e41845ed839f17b22f3c6868661178a1e3a686cde30a1a34ca5edc6f30dd210842948dbb1a4a36fc67a850d0f1635a462841af892205b41138225015e034c06c8783178a1e3c2b881af1b5d2f168aa875910131e2c67d478fa08a376a0d7c1d921ea02bc069816d044e1dfc1128783073e088c3c080f70922029c89a904307ca15c46f18cfb0cc206bc8718d768f0736ec67a857122c11e06350878b19cd1dfe6cf8cf10ae21e2c6cd44918de605b411386e9044610842948225015e03640ec90f50196032439c86ad2296124436190f71b5e14345e74491815e036406580c90d5a05b411380d307c71b0c6798daf0f16438217bc6c31b2105b605780d301ae076487a80651aae33ac3c58d6302da35ac330877f1abe0bdc1e1822f0c3a346c2b8817313ce11040d342f7815e035c0698ceb0f16358c0ec90f51aae05b46b586610e72356c17b839f07c62f646ae846309222f123bfc0af01ae034c675878b1ac6076487a8d5702da35ac33086e90de610841f282f7078608bc119861d1a3614a42b8878085ef02bc06b80d319d61e2c6b181d921ea355c0b68d6b0cc203646ac80a7226a410c0618d5b229a0e7c6b382311a3603dc0d78d491aa506be02a803304b61dfc16f416d815e035c06580c922be1ab2057c1d9226a032c06481af015e35147e1913122d902be0d782f7226a076487a90430416032c0648055015e05b41118225044e343c68980b10f3a22243dd87d9101e2024898878303761e3c816478390123f0c83087831a3a03dc0df83bb073e0e8465b8dbb1b6e1984238846f00120fa41f585930ea645c416d47839a661e0c6df48099a4e365c6da878381ee1dde1cf81be82db02bc0d7913503b243d4821820b0196032402a87391a1a08cc1188d0f101205b43bb8fc30f061e3c3dd88890f3a02c481290d3073e2f646e6869f1ad51e3e0dd81bd01ee0e7c69247838192032c0ec81af0466343c89a90f52086082c02a8dc30f1e02c20b6c8091a1a08c411980af035e44d40ec90f52086082c06580550e721e0c5ed8db11f86409486980f7073e2f640df869f0f7a35ac43c816d0f6643ba6d8cd5f20e2075484b4bdb8f06202406480cb03b206bc68682331a1e08c405782f7226a43d4821820b016e0154058879b0f3a221c444878d0f761f64407902917b63f0c68e80f7037e0e7c6ad8db702da43c42384d1d9a4a34ac3fc847097b736d41cf8bda8f07202406480cb03b206bc68682331a1e08c487a8dc30f05202606480cb03b2343489888090eed343605781af226a076487a90430416032c0648db11a1a343c11780ad065a355c690905102da34740dd90a78f7622248954d1d83b243d46868db10192032c0d78d0f015a0cb46ab82f703a2429a686cdb103b20bdc0d78d13015e44d487a904304160154058879d11121eec4078d0d045e02b468e81bb000e03dc6938d211f8611c46954d1da1b23f0c17b90b5226a076487a904304160154058879d1112203c3cd88870f1a02bc68e8d1b1ac605cc89184709a3b3f0c0e8913503b243d4821820b00aa02c43ce8889101e1e6c443878d015e0bdc0ea8d1d02da448c2388cf920260b0c6ba512380aa43c60018068a1b307440d782f71abe075467b9013058635ca85ac1d103b243d46ab90a783aa33c480982c31add34363ce8889101e1f643dd9043041634340de81bb000e41841cf8db51b7e3f0c2388db69a1b082c05b80bd03a2418481490a71b6a356c7e181d303aa36dc6868cf50cc2)) (q (ReplayFast.packedGroup 6 0x359c1538d689acf359c19b82a70baa376a6b3c42109161bc437482a71bb612e4682c33b0d5a1ac4360c6c10c490a9e019832b00ea085c02a80b10f3e21e4403879d11121f643dd848b0ff20a9a019c48b0066020467dc4b3015e16e40b6c4c108ed00ce24580af02da33ec01984a520e212846e1806300fe341485282b31b560cd4676403399f60ccc10b848b00ea02bc02a80b10f3e21e440387b3006643d46cd89311b2e416c25b8d210b7a03dc2828513029a05d46ce493187ca0a9e25681b1815e01546b3403399f60ccc10b848b126200cc0d8848b042e0ccc03a805501621e7c43c87b3054e347605780551b06416c25b8d1f0b7a03dc2828513029a05d46c442a786660154058879f10f21ecc05782a7019a16f42828d1d20b6144c1598d4980aa36b4691817502a10a9e0578d1d096e0a9a0d8c333042e35a403a805501621e7c43c8807015e0f940d88d7d1a9203346b3c5bd0a0a10926a4c07f0e720bb413290be83630f9402a80b10f3e21e440380af1a9100ce03f807500aa02c424580af0e720cd46b28d7905d20bb4177801b04b206c467680331b8d33b625b846381de033a019c79d11121dcc3cd88870f2201d402a8d7319ee00cc23141b180ea0154058879d11121dcc3cd88870f2233b401982ad1b0e33bc1f281b099db1e7444487730f36221c3c8807500aa35d467683e5005e06c60d8808e92630ccc03a821700aa02c43cf8879100e02bc6cd8d7b1ace365c82d84b7126234826b3c0af00aa0f946a4c6130856141425685bc99f7122c0b68da500fe34146c782f7205924c62de80f70a0a428217bcda500fe34146c782ad227d05b610b807500aa12e467d90f5068a44c43568d97126205b440388790f3e02c419282f699f702bc25c86bf0f063732498c93103b2365a498c421093a07646cd4809864a0cbc6be478386820a9a0b6c0af097216f42828055218605b235fc4b90a470cec80e44c981ee4282245c6bf0916132429184cb1b7602bc39c8d4889971e0c03a821709951e0e06988088997378c1968fc31b961294040805501621e6c44387910f0636bc3c584a9099633ea3c1cfc31bc6372c252832d00aa02c43cf88790fa237746f1832d1b9601548588d8a8a47122c2648d9f010234146c5878301020cd429144c98d7e122c6f180af0de21ba439c8dd50992034406b80d901a6359c6d78cfb079a01ec6dd8d791b3e19841cf893120a20cdc06784ab1b9635dc30f8de10c162f7a6bbc3370d9a0d7416183111aed414639c80d91b5e378c6c5904520a21a6c3068be30d9a3782828c6f10dd21ce45ef84430c4141166c58de30de21ba439c8dcb0c52409e3098bde9af30cd487f44c9891637540578739099236ec6a4c2b72096362a264c6bf0916378c250807500aa085c19980b10f3a22243dd87d9101e132487a8d9f0cc20e7c81389cb85be00140dc44c98d7e122c6f184a100ea085c02a833301621e7444487d91b1613246cf8661073e097416f44c98916362c35f8de3094201d410b8055066602c42648783856636ba3bcc65f1f15132603f879d11121dcc3cd88870f22122c03a80550e720cd487f82e905da33ec1778259005e118e6bc808f08c606c60d8800a89171afc0578d49091613244e5877901a61e0c1a1877f206d1de624586bf1a9213244e587ff065a020488e821900ea0154058879b110e1e4482290371b4e1de43c144cb85ea132a822cd49099237760578d27866e1dfa4e5c21900ea272c19b905113960cdc69349cb9bba272c693c759223a0cac02a80b10f36221c3c88db3010245543bcc2f50952132e8978d788993352435f84c909961de40698783067241423bcc6bf1a92132426587ff0102033423d83df06423f0c88e821900ea0154058879f10f2201c82283391a4e1de430982c91af9411635f87ff00aa109c8318d7e89970204066847b07be0c847e1911d043201d402a84cb01623776069875922a9132e3ac879f10f2201c88e80551b9e16bc21244c99a9202bc264877f20a1132624586bf208a1ffc1968d491f86447410c807500aa02c43cf88792126349c04080af0b5212a4265847708f600741ef80cf1bba132434e869b1929424e4e58d488eff02043bf50458d7e35243ac9044899712a42655045a08a272e04080af0eff12a407789cb08f5122e057873909161dfc87a8d9320970d0c1e5477f89161dfc825833f066a35fc82ac2b31b4d412e3bf8d4901021ce41768029204b12a423d4dbf8d2e1a6c83a81b314c51ffe0568dbe8eff0adc6bd448b9a92020435f911d043201d402a874709160334190847708f611f4014801507be0fb481290f5066e36546c8803501b21dfc05880830f360c6c44387910ffe024c20190930bd60a4a812c48b204a0cd482550518f1633ca825c6bf0eb241166c7902d856636ca812c6bf20a9122e6a486bf204a122c87a9054a04b0204057873901a2034c3bf82ed0036412a245c6bf0786446c6a4911d043201d402a80b10f36221c3c88759091535e601780928917020403a87391b4a0ba417682ef0052099423c8d7908fa122c019809319f935262b88d49204a36dc1a183391ad140962b886bf22b1352635f8571015e1ce48ac8d528923020425a847b003a124435646bf9a9240942578d490d5a1b0c35f8daf059a3782812c33b068a36bc1598d8a8a47) (q (ReplayFast.packedGroup 6 0x5c610b807500aa077c25686bf223602c43cf8879100e1ecc0d781b11a3a077c256821700ea015405786bf223602c43cf8879100e1ecc0d781b10f36221c3e485b90b7e16f4282806509923e642e7818520b6346c0b88242830b357c6e48185047e0ab40e881d51ae6404c67b41af815e16f42828055035e32b21acc35705d1077e3e885230916085c03a80550fa2148c88d80b100061ce40ef84211f860d643fc839f21462f623fcc063015e18463ac8d9f01de200a1acc21700ea0154058879d1112203c3ec87bb00061ce417b901901de0e7c12e87f908d624bc0de82d908fa02340e882ef014233f20efd11b000602bc37886e90e7218a40db81df0c26256463d8bd7073e1d6434b8d9f06b231f20efc79d11121f643dd8217000601d439c8de3197a0bdc077839f04ba2f640de81bf05b22f5c3ab902901ea03ec07c82ef078219dc3088f8b1a2a077c6818cfc8fa312bc88d87d1095606da3e8c6f10dd21084314848b042e01d402a80b10f3e21e43e880cd0182000c39c8d310c262f5c1cf87591b3e419c14d4d31842e01d402a80b10f3a222440787d90f76000c39c8de3197a0bdc2549159073e33ae12e87f917b206f40df82d908d6197433187570b2603ec07c8d30900701fc19a80ce88ef020423b4359866a1ce403f82e906b2033a284c0eb04ad122e6c587591b1d11b66bd8d7919dd06be210842508520f7c1f28dc3211e376a019ccf51af2364a001c0af091600cc00180d101ae036406983311ab233ac19c807b095a36c2001c509100640dc401850921ea000c23680331b6a369c7e18d67069a434c0d748038a1202bc39c833707960d2423680030a120cdc1f180af1a4e00cc86988028a13122c2848d528eeb03dc3ba45098a123556057903c8a1335543498003006636d42848fc321a53556245846d00661ffc2918d538e8a41f2401cd0f035d1b062a485248a13446c0d7432d86720f2a0d7c003091602bc23685bd0a0a00cc03a80551b6a416c2898d251b7203dc10a8175035b02c481d814c8007122c057846d0b7a14142dc803300ea01540d681af065a1ffc81b84a51b4e200c1988327041a0614058879b0f3e221c43c878d100e01a40018424865b02bc01983450d62186c2848da7059a36f20d7c1ad08da00cc245807500aa06bc3ff84a50362362440388790f3e02c41068d591f320acc6aa41af88da10840d786c1093a122c05785b900660c8405f834702da36da190c421065906be37886e9064206ba401c5cf1b711b060d68421091602bc23685bd0a0a01d402a86c101621e7c43c8807084a0f7c1f28dc31ad11b06019848b041a0cb41a383319f32356a196c6f10dd206ba0d6c421091602bc23685bd006601d402a8739035a349c19b8f9906621ffc83886c1065a35d405888031aa535d639c820d0796356a401c3e50a0a01543cf8879220d1b0687a87390d810cc619b901c835b10842368033091601d40578055054e1ffc25283310362201c43c879f016208340d68f991ac6356c19c877e835b00cc210846d054e1ffc2528075015e0cc402a848b0362201c43c879f016206b40da820d1006221c3c881ab0e921ce422f8d751a0a020c017809108ca28c47cc82048363129421080af0b7a141402a81b107be0f946e1908f0851370e040847a86630c841968331223635ec03f80ef1b63401406741b1894a06c25f1cbe10d362f8a5f0c73920ea2f826c4c327066235f2360c3cb1b2500ce24580af0e7200cc06880d701b2034c6ac8d05073e33ac03d8d89095a35dc84b8f991ac6357c03186c11ad636b63308b629b13122c01980d701a633ac03d80d91ab234141cf80d1015e11b46bb878b1ae935de0308337019d33ae7cc8cea9aeb108437886e90e720a9c3148f991ac635ac6aa8661204d35667cc8d589a0b3e646ab8d7919d533ee6d28d7919f90a9e37886e91a0909863dd87d9101e0982019c2a7006517561a28490854f020467d848a8067085c24580af00aa0a9c24d85bd0b7214142df85d50066371c82d85131a56374407b8175029a1ebc44387c91f32090c6b14d67868a44c2019c033054e0e7c233901a99731ebc7cc88871ad605c43e4824292671d14406cf9907b51b0637886e906761ab43588ced0d811756210849d20e236c42ea42a780660cac10b848b00ea02bc02a80b10f3a1e7c44488790f761f6440787b3054e20341308dc720b612dc69585bd01ee1414289814d02ea3742406c2a700660cac03a821700aa02c43cf88790f66122c1f38cad12660d1489886b1197236a430d880c995b02bc1f385bd0a0a01546e78cad0a2603dc0a681751bbd32e619b834907c524ce24580af07ce16e42de850500660cac03a821700aa02c43cf88790f660e7c68e84c9195a24cc65884cd0d4d32c615982bb22b924ce19d8932995b373c82d8d328993085c03a84c892670f9c0578739203a373c031890319d90f9e25b84b91b9d0a9e019832b00ea085c02a80b10f3e21e4403879d1112203c3ec87bb073e122c2d180af054e098465c846d0b7a141421287d90f7601d4003800907ce06e416f82d90b0e0f0432d8f8e88db12b42454261873e0cac10b80750e7215cc2b687f90cc211b416f893305ba11f4341800504b6098412f82ef0eaa06e40e883c1011a3e2c6568cb10096028a153cd67054e376c1a285d49acf) (ReplayFast.packedGroup 6 0x35c069912108de19846b1903519f111c6001819d1aa234e485990c480cb126c001819d00aa019403b80b10f3e21e43d9816d0cc234ac8568d1082db0154238406589360334060805500ca05b403c80b1207642ba25ecd2b1a2201dc0188167124506de39c80c1015e06da248c21b1a6634ac245c6611a4111c669990ad1a2911be6b5903519f911b66d286131af511ae25982f688c7000c1f4cd5105ef1d646a641df8a1a440a0ecc32f1af506c603e902f039e006407f81b1019d06de0e78025198106c607080eb041101a600180af0e7235046c9807d00d105b600180af0e72351c6cd8069a0be073a003c21b043e34bc0b58d4c8007001c06c800302da3554001c00701b2035c0d8806900ea000c00380a9036e06c41f487ff015e076419b806103be0bdc069877f1b6e11bc4088879100e035c1988bdb07ca19846dd8d5b00aa019c4f384250326141c6dc43e9815e000c00381d9066e1dfc0db80d10e720e7c5ec892f1aee12b485180af0006001c0d880d103b21ce44978d77095a035c6b58de3095612b400380030e72019c4e488a5097a0fa20ecc1b70006001c06981b103b233d43ff8d7f0f1636dc33083e30576110c6de43e39afe1ffc37886e90c5236d43098c7a83b306dc1688003000e06c406b8739073e2f640ec84211f860f8c3ac866109163e646b143e383b206c46c781b10576110c6f241d98e72000c0db839f03621bc4374862917ae06c4001873917b21a7480a41b7800e03640d880d7036e01a66ac8068836f001c06981b101ae34140198781000e034c23680d71a0a06c467d80af000607641f181b700c618421f1c6f10dd21084309862912b218420ecc00303621bc437484ab0c5206dc3098c7b0d2e12fc0b841b1895e148c86440f98e722d6a003c0f9000e06c41f180ad206e076415990a487c706c400380f9015e01943a28347218e12441ee8f990fca0d466d5849f1b5d0cce3a28323901a378a0ecd0591b65001e1648006837f0b346c641b181f24322003c0f9000e05b681b816c800f03e403a80551b4e085c0df8db3066602c43cf88790f66001c6d484ab1b4e36cc10b8322800f03e46d3821700ea01540df8db3066602c43cf8879100e06c487a8006836336cc03484ad036106fe07c8da7042e12bc0df90f5068a001c1f141bf81f212bc6d38217196a000c03a80af00aa1ce44048d7d01621e743cf888910f21eec3ec880f0f6607646d490570f0606fc6c890f719d636ba0ecc0f91b4e085c21081d9000f001c6c84323864606fe05785bd0a3614142898d4880d3369c1918db2800f01d402a80f9226e02c43cf8879100e1e7444487bb0f36221c3c682d1000602bc39c90f7125a06fc0788007000203dc2128069178a348a0bacdaf0a1a348a0b8cc810d3a31f20b6c2b71af903e600180af069205c403090f5066e03e424d817520020f8c0b687ff01de033c34f895e82db447400180af0e72122c1cf816d125e33b20bac49b066e10843bf852320e103e60b88337015e03e410b8d75079a3e640c240f982e20cdc0578739079603e40b8833721ea01841a4800300ea02bc02a824307c6343c058879f10f21ecc0ef817508c60d420efc7ff01de1dfc0ef80ce88c71ce423143519b023692121c4ad095e090c17b875909150bde2558db4848712bc2558dce81f305c419b80af0e720f2c0b8833721ea000c03a80af00aa03e42918d6d01621e74444880f04860d440b8833701f2148c0308003015e1ce417b8463873e24bc23140f982e243d403a805501f212bc6b680b108d612b46dd446b8f3a222440784af02e243d4256847081f305c419b90f5000601d40578055095e35b4058879d1112203c07c82439b261ffc3bf846f1b6d03e603a805501621e74444880f0fb21eec0b8833700c2000c39c82f7073e2f6465781bf037a1d643ab8dc5000e001407d80f9197a16dc16c9159078219dc331824308d5132e2de86c10b71077e0ef8db682eb0cdc87a8061000602bc39c848b0b7a32b46938175073e2f64497866119da371a0bac50500aa365c28d85131a42367407b81750299122e39c8dcb1b3e378c7e1839f22a637521a8c79f10f2201c3ce8889101e1eec0b890f5000601d4057805508e216f42828d27084a0d44003877688e3000c03a8de31b3e132c6ea846f87ca11c21f5c5ad18a10fa639c8bd50b5a2f3a1a8c79f10f2201c87a89311b350bde3ac82f6830b085c10c8dba82e302bc39c832d000602bc0b880ef030a126c29190d3035e45420c2c17101de000c03a80af00aa06146dd8331095a083429185bd223606bc28280b11b6a1e7c82d88791a4a1ecc3ba418582e203bc65b8d7f000601d405780550e7208640c2852322361ffc058879d11121eec3ec880f035e36d40318fc31b6e077c06783351b260974330847117b20b6c237800707d20fac1d083990ea61a0c0dd82438b263e2a0efc07f2136257a0d7c7ff1afe1bc437487390842184c314895912b631ec5eb80cf0d2e0cd463e8d9306a20b5c562418582e235fc03a8055095212ac2578db71b6a446c3ff83e50c2641b20b8c003015e085c0b8849b030a16f42dc86bf0b7e06bc0b6905b0a26077c34f8b9e83bf019465c8cac82db126c057816d0b7106be24d80af0b7210840b6d071010205b20c2c185223a378c25284a122ae06da0c2c49b0a45))))) (q (q (q (ReplayFast.packedGroup 6 0x1ce403e80af039e0064012819d00ca35fc87a8d930cc23dd43ff406580d2415401ac069000602bc0328fc301e2018487a81b70baa00d41088007096616e42e7816b0ba634d201acfc30102117c00180af0e7200d480c8d45039e009c23d84b308e100d604080af0e7200d40558003015e015469f8d172086354406c84a501621e7c43c8807029e370c1ef84250a0a14342de8d4c806b000c057805502d634fc8218d5101b21294058879b0f3e221c43c878d100e053c6e1802707be0fb46a180351a25053e001846b1aa103c60348065010202bc39c82f70157073c013902480cb000c0ce80ab00ca43d428d816b092202ac03290f50a361ce403e80af039e03fc03485b702d6447c02a874501e234ac6888d9b0062059c03b814f016244744068dd4829f01540e640f18156019487a851b0e7201f405781cf01fe01a42db816b223e01543a2807901e202c424f84a1064503c6001819d21ea06fc02a879b110e1e340788661029e3422078c79b110e1e3402a814f1a290196034800305ee05ac032821b0422001c7cc8d1a80cb01a40ba80651aba415a032c0ab223601a40ba82f700fa05ac2db8739015e073c01280f101fe01940b68179093e12841994179a19a0bbc03c873900fa02bc0e780ff01e240bc0e885b702d60154058879b0f3e221c43c87910f6605e41599041011e33bc18790be82f3015469190ad1a1505b639c807d015e073c07f80f1205e07440b5846f02da118a0bac0ab00d2000c0ce817521ea146c0b585b70922146c39c807d015e073c07f816b223e10848388055035a05e425e8d9a82f31ce403e80af039e03c40b5911f0842000c0ce80550dd21bcc03c81bf01621e7c43c87b3095a16f42dc85050a4a17440bc814c835b146c39c807d015e073c07f80f102d610848388003033a01540d6807901621e7c43c87b3037e077c3308d0d220634520efc0551a12077c6cf41bf891634ca0d6c0551b3634ac6888dd500ee059c28681ac82ff36ac6c886611b6505d6210806900060bdc0b58175000e12b42e7417580d202ac88d82f70e7201f405781cf01fe03c401286e902d616dc21086f300ca132c055911b00d20bdc03e816b0b6e1ce405781cf004a03c407f8065084241c402a817f01621e7c43c87b30a4602ac034911b05ee05ac39c807d015e073c07885b7084241c4159817482ff1bcc37484210a521bc431480791bb634ac6ea908f0a1a253a0bacdab1a4605d403c90a080cb1ce406682ed00c902ae00180af0e7212bc19080ab00c20d146b38d4500fa40bc0e780cf01fe0d32055c4af00d2000c057873905ee01f40b5902f039e074400c80ff07d20d040df80ab0436084400385cf1a4633fc6908d1b0b7a144c01890351a5a339c0bf82f50f2906fe0df8069126506fe03484af06420bdc03e816b015e1ce40e78019004e0d446be8d8308c218640df435180d212bc19082f700fa05ac05785b70e72073c00c80f1004e2024159835088c31ba4379846108710d460348dab1b52348c1a88079214232c4282843887d302bc067834d8e920fa2190c4af015e1d2439c834d00fa40bc0e7801901fe0c841a280cf07d303b40718208864312bc210834d02d6173c03485b706420d041f48d688b9f000c05786e90de6086c10880071a3616f42dc85d10a4916de05780d701b2417467943e987ca127403c88090e7201f405781cf01fe03c40b5805501621e743cf888910f21dcc3d98dcd07d2148e68f8d07213e440a1f4c73900fa02bc0e780ff01e2015412e800b00620acc685434d895e01a40018d3f069a0d14358861b059a353a1a6c06905ef000c69f82b31a7106de89b834d1b21053e018912680d3000c0ce80af0e7242ec0a78d410ffe01f40e7802700d219840d8d0251b6d01a60a78069066a364a0a7d0bb015e06dc0a790f5066e06c4291414f836e000c057873907d2053c0408fc308f6351401381ce829f0fa485d911b036e000c0ce80af00aa1ce417b807d02d640bc0e781b103a203c407f83350b6e16f4282816d0b9e19846c38dc71a56344412e85130062059c6e8814f0f5e1ed444388650f4e1f4c08c829b09de18346e0843d1bb1173e0b58d9b1a42086c237416d815e16f46998d151b1e373c10d803102ce144c0b68ddf0f5e221c3d3811909de0aec8038dc48b6f0cd4001800708c611bc238c75920a511be39c807d015e073c07f80f102d6000c0ce805500f212843308d091a42059c0a587b510ca1e8405880d701a6355c81a8cf088c7000c003873900fa02bc0e780ff01e205ac02a8da51bc605b403b911d0f6a21943d0846f01610bde00180af1a8a354428d806300fe0cd467682f687d342ec88d81b7000602bc02a873907d216f4282846308be020423d8029004e0f7c8058d511a724234252842b101620e43ea90e5000601548588d3c88c706dc05783e90b7a16e421090bb0dd21bcc238816b0d810fa685d81b7000602bc231808108f6009c80583e888c742ec210911b036e000c0ce80af20e2118c0d88335224201dc851873900fa02bc0e780f102d6000c0038d331a1a4284237c0d701a611ba0d8c7490e7206c228dc00322d506de28d80cd018e42ec87a81b70a47000c0ce80af1aa21dfc862451b895a0334057877f0006001c85d911b019a03040ce80af0e7211c40b581cf004a03c407f82ed00ca) (ReplayFast.packedGroup 6 0x1ac2058c5730ada3e2a042c07f0e8e1ce481882e8806b113c24c40338f4202c2003c007219100b63fa914e800f1ce400380bd0192082c0198d411a8e34e403c8059065e00d48b58d511aca35e417484a11a6e33a41778039010a00b406a87590d3102160018cc70902113c6a140358692456c15c8d388067000c019803519a635fc0428d931aca35c422482af1b79021601a80850ffe35fc6db800319a600cc37886e90cc211243108dbd0c1a2eda042c035000e43f46de82b91afd00d60198003006a111466d4035a176446c01980070e9200d411380851aca35e4102844500ea000c6678ce31996333465f8059094200e40ea80d5144641ec2328a1a810b42ec0198445010901a602c910e806b42ec019844500d100ce03a80070416032c83482a720e2446c01a8db71afe1ffc6da90d707ca184c0788d2501ee03e43308d93006635946b8803900161dcc444879d100a02c483280d50c3903e63748d7f01960a9c3ff8db50c261bc43148bb681e335fc06582a70ffe36d430986e90de218a43a48149044645946ad857107c619846c980331af207541028a52806b1ba400380cb054e1bc431480c9017a1ce40af800701960a9c37486f10c521d2401a822701f203c46bc8205000605ac0b38d83199e182c22c8d8c82cf05ac0b38459213905ae39c8b61173a06cc51041678006335465f8ccb0c26075451040f98dd21bc431480030e921ce46718d8f1b9e11646f2860f16c22e7488281b31af208145104035806a001c06582a7016e032406180bd0e7203e4034823520c20bb4009824700dd057e6ed908f16c22edc1cf86971b360d645dc40f18e7203c41cf8dac810b000c668839f02bd00d6003874504460f62003c00700fe1ce419a82ed0036000c01a8cc701ce033c85d8d511a821d642568d4c806b1ce4003807f066a0bb400d8153000e0b4404280331aca35c401c8d7f00b242ec86987ff1b6e01d488d873900fe0cd417682591b6a0f9430980351a4a03dc10a800b0ee622243ce88050162419406a83311b7500d60018cd3000e1ce403f833505da006c0558034810b1ce4003807f066a0bb400d81530109053e0a7869d2121054e07784ab019d021639c800700fe0cd4176801b015602120a7cb9d176e11945b94085a1761e3c39c800700fe0cd4176801b2176053c22c80850dd21bc431481531b1e360c6c58d8d0ae2182c5ce41538de61ba42948153173a2e2c84e8d0d1b9d054e39c85710ae615b46f18cbb213a2edc5b0865f0cb20e741cb87551f15053e0558068810b1ce4003807f066a0bb400d8085015703bc049c4ad019d021685d8739000e01fc19a82ed006a01a60018ce30eb2337a01ac02500361ba4379815902c2065428f402da0f2024a003c6f10dd21ce4016800722d6085c10a81851b6e35fc6c987ff1a4a416c33086291b6a0f8c30981b517bd001e0348d410436001c01a8d1680d3085c10a81851a4a00d682d8034805b01a482180ab217645ac0a78167005a36dc6bf87ff1a4a198407b825d00b2000c6698421173e109c25b85bd0a0a054c3da88650fa60a6c30684491b7900b60348739073e00b46c38d2b1bb6016412e80f716c61d6434e8dd5053612dc2de87d50a0a20e43db8152805b01a4210839f02be039c1cf873911fe240c5ad8b6308ce15c40df866108d203dc6c78de307ce09742de85050992054c3da87b310ca21e43bd87dd0f7a002c16c81b9005a021417781d1013633f20b3c14f21761ba4378862902ce36dc6bf8db50ffe184c3308bb682cf1ba485d86f10c52053c8b58739073e059c6ed908f16c1059e0a790bb22d602ac07c84ad0dd21bcc265415f80061ce46d68ce281f30e7c07c857102da378a0a7d0bb22d6000c6688d931b361114078cda519661bc437487391b2e18a42368b61173a2edc1ce83970ae615b43aa865f0cb23e2a055c0ab217645ac0b580f1088a057a078c15f01e2064402f814e81e31ba4378862902be039c02f87490e72059c6db8d7f1b6a1ffc0d786130cc22f7c0d98a6320e603c20b3c6e90de218a41cf81671b0e371c6ed86130eb22f846ea84cd0b71059e1cf86e90de218a439c81670b7211640ba866117be42746c1860b1b1905d637486f10c521ce46c78dcf1bca183c5eb8bdf08ca13045e14167873e059c33087592089059e37486f10c52373c6f1857108b2059a0b5c0ab2176057c25684ab08b205ac3c78db682d705ac6dd8de3073e05b6330904482d71ba437886290ae2090c0b383e30cc21ffa0b3c739073e1d645eb8d8f0c1e37920afc0030de21ba439c8ccf19a6336c671839f0cc22f647cd905b0c52409c66a414f82b2004421940af80be057a055d0bb01563e6483040ab9b3642ec6d284a11af601640018cd101ce017c03490430e92355c05580af01620354678807b008236046cf85b909820274078c20301b3063403740af9b4a12846bd80590f3e21e4403906120b616f46cb850507ca11b421540ab9b4a12b46c08d9e80d301a419583291afd01a60ec8d9280cb21943d6403589720a9a001c035000602bc3d1400380060204057873900d2073c013847b019a02aa001c035015e1ce48258003033a019401a80ab067e0d1c0bf80ad1b9a19846ae40ab8e7202bc1e5803480d30bdc032cd55006b000c0578739006a350403e81cf004e06c400180351a82)) (q (ReplayFast.packedGroup 6 0x1dce117875781fa05623aacfad08491b8e208868b0dc60e723a9c82d0ae91d163cb8743899208f239bc82d0b4e15d239ac03904b6023c84182da8e670bbc1f8d0bd035f027c2cf8202835b06b411981af1e650fbe1f883ef0df902b605682cb0e63116479a472f8ec63e7a370c3d10ea11b7607281970d83010c801469f83b61a7a35fc4a10ae6171a351c04520051a860bc82de8d3f03d408d44dd843223420dbc32b036d100626e84008d3304bc7ce411b8656046a324c76b0c91198e2cf8fc68c3b16747e2461b8e723f2a037c20f00dd054e03181528007000c7cd45f58e0e3e822f9c7010be5109638085f4837301d40dc42db80ee0b6a0ddc0750375023e039808e80b7016c212442980b610a20dec0750379053602b814c82a3015c0a8414b80ae052a048c07301210df6382837c89ef1c0c27b44f58e0613d2279c70309e50b7e03b82de89e31c0c27842dd80ee0b722fbc7010bed17be38085ee8be31c042f841cb8e0e072a06cc05f01b1186644088768c23220442a4607910220a2302c8811095124644784908c07223c40a460190f21eaa2ffc88722c517563fe87f08ba31ff43f545cf8ffa1f8a2dbc7fd0f8d15ce42288428a47211441a451b908a208a289c8451031140e42287c48a0321bc43044ff90de215a27ec86f102d13ee437884c88eb226c23a44df9136216a265c89b10a1132643287ce88e7222423944bd9112200225bc8970e85128644a8742892322343a1448b91161d0a23dc8930e8511e6448874288eb21cc36e400b8ef6002a239c773001511c61cf821706560f12237c0f700ae40e20efc20d03bd11b60308cc088670174219446b8e363fea231c71d1ff9118603f84de88731c1c39b442b8e0e3e92213c04f08e50fa63838fa6814701ec051409f80f6027a1f3c7090c010e163868384853f018414f43e3810211d21efc08108f10a8e03082a28543018415042a580c20a92176c07f05d90b9603f82e485cf01fc17342eb80fe0baa1d8c73907610ece383872e875f1c2c27e415980be05620b0c05f02c1027603d809c813701ec04d40a180f602820aec05f02b9056e02f815a873b1c242ff43878e12181a1c1c7090c050e06384860486b31c2c28143518e1613fa1a6c70b09f50d06385850086671c341c143318e1a0e1a197c7070e610c8e383873486431ce41d9430f8e720eba0e4c07d0391071e03e81c6806b117c01a416780fe059a17bc70d1f690ba60308f6c85b3000c67142d58006337a153c00319b90a6e0018cda84c3000c66542438006331211ac00319c106b602e849b019e0d1c79b84a5035908461778371051d082e111805f03161df20efc07501ea074c0dc41d990de1f820e7c1b50479073602f8223032205620e5c54d0e3a1cba0dfc1bf03aa074c72b41bf9cda076c74e41b780ee0e7c16f87df10721e6408d8001011d046e03b8217073e046c0dc41b580ee1f3c3e5886511121f743dd89ca805b01d410b839f065e097401641b199ca08f20d7c4a3035b1114796419d80ee03743e687db047a0b6c0e882ef20ed05fe10b805921dd05d60b181718082017485b402d805a0b7a0a7c0630871046e16f81cb0f7d02b61648e2080770ac415b8e30806b001c8898007079a0ce403c87490e720f2c065820b045e08cc01d8d651af2046c10282ef06ae1ab4056814f035e00d40b8819c806b001c19c87390796032c01d811b06ae1ab403c83cd041608bc1198d651af20bbc0a781af015a00d40d6414f800605d46624035800e0ce439c83cb019600ec08d83570d5a02b46bc823300063e6c01a81af029d00ee01d817f173d06be37886e90c421124314417f8076067400383390e720f2c1178233079a0f0c00187490dc21ba43a28f9b0d4215c4826816f13862d8c0d98a23040604ac0cd8af70e660e2c5df403b800e00ec0bf866121760b520b8c171035e06cc6df8a66835f1ce45f1417182e21a6c63d41ad8d2e05c20c2c0451f91036602180d882ff35ec15c84591b4105d60018cc719963e6c6668cbf01ee00e40ea80d5011e06ec3c8816d910e1ee201dc0030075001e3a2800707ad00d63a48747006901be07981650295001e003807d0e72436c11081cf004a01bc0b3c73921c901be00390db0e7201f411081cf0022006481780eb03560674827800319b600ee66886612176338a003d0c90076001c87a916b02ce353c87482c51a6d00ee01d800721b643240018cd321d20184072874721ea05b418e804100de01ec1258247013a12ec6bb403b80764322016c7d9111200b201dc00700c2436c85d90f51ada085c01d817521d21d1c0b6831d008203ac0bf416d81d60cdc030835d02da06120bac39f042e000c39c8cdb19c612843308bd902ea098201dd0db01d6001c87a806100061b8437a873919a243a46b781ad008210cc0378d2102c6065c02b80f721de0e0468487af00760dec4438ae715de1e9c0d98116835b001c87a8cf1000633446cd90db01d60cdc3a486e10dea1d1c8748d6f063a0e041ae8185008641cc0238d091b2a12640ed837b090228320c2c0eb066e0184037824719820a94010864b0d4635da0bfc06f1982096486d839f0656085c00390f52086092c83b82ef21da05e63ec817591121fd41e2416d802633020b5c223019d059e19b861b2211057e21a852481f342ac16f40f18682) (q (ReplayFast.packedGroup 6 0x381410682ab0572384c72380691bce075411e80310f9501a603d9013019e0744819403386720ca412e846f05721ec47238031a1020b6c177911480170ce4194825d00ee01640188083079a00cc11780690e6a036410080ad041a3a7477780f5006e0ae40c28f01032a114c2248efd1df2002c77d40ad8652017402c8065023201dc2ff849b1196033a034c08301b206fa019c3cd00d200cc05682b908b23b0a056c1df00cb0ae422c8f0080670ca412e807700b2075475680f708de1ec415c90811e020b6c229844901123be41f08efa80630f340328091045e017419c832904ba01dc02c807b019e126c08d820d006200cc0e8874280cb0194048c2b90ef5019603480ad00ca34a469587970121019608d807b00ba0ce4194807701f608cc0b584dd01ee01940d6823e82d737546e982ab0f2e3c7208dcd611ac61e5c1558eee81f70ca403b8059019e126c7db40ad865209740e8816d20260bbc16d87db208e11bc048c2ab1d6d01a610682151d5900c602e807700f642f406782ef093642e2000c03b01de00bc000802d9bfe0ae422c8ee4800b06141558ed2800300bc194825d00ee016401d8031005a06e40b5806919ae38e4702839f023606dc00281b505be000407d82fd05fe1e4411f87dd210202442c5903f21f2122c39b81bc80d31804194873504ba1a7c034825905a606340c280ad1ddd05ae041832904ba07540df8e051dee0e7c16f87db208e05fc06c8eac805b0ca412e802d042e0ca439a860104ba1a7c034816b0322061436e8e9e805b0ca412e81db042e00b436e8ea282d71b747444031805e0ca412e807700b200ec0b580310372067471c8de71c0a0e7c034807b036a0b7c6fa823f0fba420402f85bf207e43e40de849b0b4e39141188fbd019e38ec19d84a51c9106760ce8e7f015a39b20cec02f033a03640dc86a11dee0104194825d08e21d0c3ee44718e660b6a0cec1b90d423bdc194825d08e2411c0ce445b88b6068a350c25d023601a407a825901b20b4e0568e9c84b302b47564031805e0ca412e8031042f00e471c403182d600bc12e80311cfe046c03480f51cb2036472b403182d600bc01d804100620b4c0fc82171d4609643508ebf032206141988f1b06f626b2350c07b00ba0ca403b8059042a41bc24d8171048e033a018c04102d600bc01881f9042e180615c84591ea10966823843308e1085e12e811b00d203d42198e8882d700ec017832904ba01dc02c825902d606e410b8e391bce0e7c03d82df0fb6420482390f902fe126c6fa805f019e08c472284a7203a392210bc32904ba085c73f81bf073e0b7c3ed904702fe036472c421784ba0ca40e890bd05de0b6c3ee91190fb6411c0dc82171dee074c75180d908e1085e194914e82d709640e8802f0652097403b805905a638e46f3839f042e01ec16f87db2102411c87c817f093637d402f816a85a700bc194825d00ee016402e82d31cfe0e7c10b82df0fb6420482390f902fe126c72c82230322033c19088b285a70ca412e807700b242f417782db21020b4a238c46f1d7d0b4e020807b00ba05c42198247019e126c87c8217042a3afa12cc1d1006200ba0dcc217041a3bda0b6c1d1217a026c702804903a637b2018c03b065209741a780311cfe00e61cf82170d4100c680990bd0556384a017c03b1daa00e471080311cea05b412c8ef1041a06e4069802f047a1f34854913a84b300ec1e6816c84231b3c3648750837307541e68ef082db3b5479180391c4200c473a80d3005e44ec795878d0fe611c2018c0391c42361c6c2803b01c200c419c82c31e16404c025879480633b5479180311de23cac0b680391c42035c056403182da00ec01c8e211e463b5410881f91d4200c416e80f5000a046c3d3825904b6045c7858371037105b601d80391c4207440b642118072388401d816da0260b0c78540758b361d42002c39f065605b43eb8075000a0b7a0dcc04b06220a3a03ac39f042e06e201ccf231daa00ec3988e7504223bc403a80d5041a075401c8f0b030a063475c81df847a06b63bf87cc80eb00ec79187311cea3b541088ef1041a075406a80ad1e5600e478580751d42080407a8037035a1d1404782d3214e077a0d6cea1006e011406a80e70f3608f43e684c90c02045c1b8828f004206b446480328f373a8401b80e705de023c46588c90f2206b42ff403981aa00e2056c32b073e02b2108ce751e461b74750821105bb0f34795421183b600dc07a832b073e085c34f81b904b2096c3de87c11e1618048858045022e084416e47318076361c6c2879b0f2e3c2c16287308f373b547918f2b073e115c22c8f311e6a1c9c1f4832117c91e661e480ce807300e417d8745011d02ae19c823301551e5e020833901ce404c3cac31106ba027c1e786871f251e3e1e7875088e704fc0a381011f81073e2a184e11ffd02b610681ce807702b4793847300751e2e07e816088e702b479382b908b23d2a1f0c3e108e51e0e0ed87348f030394801477fa08e11ba056c2b101591cd617d873489df166c1d7400b89de002a365c6cb0d8a1d42249c5230ae907fe07181ff092602723bec7ed091516ae3a583dc829b3f3414741198f9208f2032c5ab0b4e053488681ba80170f8408c806500151dee22c8e828eef02dc1e547759eba183c7aa44ab8956053a24ac495013d) (ReplayFast.packedGroup 6 0x1cfc5a0869b0c6a1cc680b875c8d9f1d042968ff087271bbc7e081330b8a043c38e87410e1e1d9c1c983c107761b3c3998731152a0246300852d0b5a1cd41e1881d01211cc6387871d0b8a04cc3778fc10ece0e4c1e083bb0d9e1ccc13a810f0e820a2439883dd07ae06641e183e90c56180438e873f0e1e2f443a188471ef21d7c2d48bce8e63043c39f834906ae1d143988bd10c621cec3a147458ece043c39f83c307b206641f4862b0e762d7c3a1c5db0be11cee3a0873f109e212428d88690e6a2f4c39bc69b0d6d1cd626b852d09e51cce13a873f178e2a4c14485ad179218c42ed85f1108e3de486a875b07861a6c1eb835717951b3e38785c50dde3f0413a876707260eec1e086cf05121cfc5ae8b5f04aa18c42ed83d907ba17c41e18357108e2d947bc869b0eb91b3e3b38a970ac6095421c83d907ba0ce41e580b722290e4e3b386ef02661454087871d07260f641ee8339079608bc3678a19143a0f0c3988a168997185c26588468e631d0430046cf8ac6145c21c460189ae18021c9c1330dde14542e2810f0e3a1d0411b825503320fa43158393145628a451684d70a5a16b47fa84f287271bbc09985150726285a364c8490be10e4e3778fc10a2a1c743878a1909ae0ee413a89fb143a0a243348a1f07261cfc39d85db10b919a63a086c88b8b1c6c37785c5077619a428a8a208d9314b42d690d50d43172434fc573114519a61db8af48c0314b486a84f3103e227a2ffc5630b32175a2e2c71b16c1169e125876707b20f7419c83cb045e15940d1451788b2069a28ac12b06651376202802a899304cc19941478b2a0d320a0c14700220502252c6970eb9126e1e190d4892b03fc0e44485869a11c637b839c88df0f5c19783c30e1e1d721f8c7670ea10f862eb83dd01560f621cfc5ef05ff181442f42df8ec61d4216ec47b0f0e1aea16dc0e3013d0b4e37c838084bb146c250425b8e3a3f7a12cc5a90b021722120c367076908fe40e88490bde1b5c27841ad8ce206b211ec651073908661b38384842f0d9c199421588320d02106c41303fb13841a841df88260d620dfc47b0a0219aa0dec4e1075d06ee43e81b98c7a1ca20dbc553069906d620c8380835f1c343a841ad8d2e19a20cec7690ea106563b6825107b1064641e85c682ff104c7e741758bca00aa0b6c5a90af105ae4188153903e13ca08dc5e50bc600aa08cc4df091503ee29c84f3021e03e610482370b9903d636f875080cb160c03240d782720e12069c35707b9034624583610fda0ea2054c9ff0e51029e1b3830e80f30994173407380f201cc24240a582720cc2049c72910fe217a048c83d1a021722047c5dd0cd5019e3b6875080cb13642bd4059867e0eb486840558b3e3f64067807b040900ee026809c8073089c076809280670784047402f8e1a1c2414a402d80820272004c68f09310016148829306d20cca000c03b000200147918009056e38b2004c163030a0242002c001005e019c0008005001237fc02c8ecc8013001401780d10012000401d802d0066381401c80d50672029c6f34033805e034400081630d8100b6052817500c90016002802d0dba37fa016c033000b00240008163007600b40028dfe805b0024000803b079a02a40b18039030a05d40168055023102a61e68457007100ce004803b079a1b7401c402f805e0adc004402f801200040b1802f006637fc70280a5007205bc3b98df4814b38140bd8dec80b3115c0c38ee2806700ec07380090002058c360803300b101de2cf809e80b33b340bd8e928067058c0c2832902ea06fc01987351d3e05ec77740339cae05ec736402f80120ca412e8001007600cc0178dff079a00e2017c02f1d26115c0c08ee280ab06047a740338dba00cc6ff40398652097410b4033879a085a017c163030a05d41e68329023200b473f87831e3500b612e82ab00650026000802d1c4200240c18ef0801300b47108d871b0a000401d800901a639d40be8ea11a06012418a8038801300040b1802d1c42062479881731d7200ec0be8ea101fa1454799822302b6145c79684a31daa0864282805505ba01dc195802f0f4a00243fd805a805f01dc195839f01f100b601d800102c6039c36080011d4200b40bd8ef0805b00ec0008163030a3c2c7508ed504b605d473a869f05b9000601d802f0002034401680591c5a035c0698ef51cf2366c6cc82ad1e26404c02581fd014a002a048c2ab1e25016601680fa807307fc005402d80b200bc0168001005e00ec01c809101ea02a436e806481eb024407a8cd90536012406881ff014a1e3a07ac45905560ae46eb8dd90f2e3c7a052c3150929024605280910153379c06a83cd1c0902461e6806580ca035404840a58672034405280a785560ae470991171c8d029603d833904ba02a405280a701a201741e6811b02e2115c0d1822f015605b40a9817f08b205ac08c82ef01ea074c16d87db0fba41ac81f84c9037609042d285c51eaa1dd4214417f80820fc201cc02f04ba000405382170c020974053803882db01048098311035d04661558e9e800301640008e2d01f700bc15c84591e8d02b61ae876b07b101a602f822f019d00060008059856e00ba019ce6f0d3e3a7a018c23102b1002e1e98750800300bc01d8001005a03bc19c832904ba01dc02c800b006637d402f822f079a)))) (q (q (ReplayFast.packedGroup 6 0x203e1dc86ff0fbe12823f4c4fb0fd1197603d807f06ae19723fdc07b00fa1fea406c10f040d202e38f815e901316542a081bc900f3a640ea8e52900b1c4c49048018bba17c23ffc0bf017a02043fec3cb000d1fee2cc825104091fce23285748fdb14ec3f5c4d909e51f6627984d912291f5626b853109e515462ee82d708ca19aa02ac055003e02f40ac81610fb21f542a8892a8fb31d9c49547d5817a007c0b080550fa91df623d87870d691d6603f807d075234ec3be465d8d120c6a1ccc86d08f5064e23d84fb0bdd01560c9890300aa0e643f688c507760f0c2bf87d90fd61fec37f88cf0fbe12dc2ea83a90cb70b5c49245798a02199a0c9c3990fe60e6403f890300aa1fb446283bb0afe1bfc06080bf010201f435687fd122a24940c9865d0ffe3b6c32d84a10a461d642bc47ff8cb2198425084b70a4617541d486db0eb215da32ec07b0e9e01fc18d8349077615fc37f808100fa3b9c770865d08f61e1c39386b7124d064e00f80bd02b2058403d807d10021ffc7748e67031e064c74b81e11da12006040807b00fa3b8c731818f03263a4c0f08ecc8fff01fc03e86610a9e3b723fec90300aa23143fdc1b312291fe608c86668fdb01543f688c48feb421c3ae47f38e9e01ec03f835706350e8e1dc83a28fdb0e6448180bd017e0f2c3f647f18fe2260c33e88d68fe319c433b88d88fdb15fc3a687ed0fc51f663a687d88fdb0eec37f83d904160cc413a87ed0fe211ec27d891d0fe6177449247f38c7a17c23f8c7eb0512233c49286ff07451fb649287df0ce6233c144891c8fd70d7c1b0833311c51f8e1c588e28733007c05e81590732153c0b04399922a02f400f8161073206f402a890302b21f8c3b682550bae168c37f88c5121a0eec2c381b309b215dc29184a1099a13043f2c9270cf624123f1c0bd003e05841cc81bd00aa240c03e87e3039a23140d987db1c0202fc010807d056e0a7c76b47e3817a007c0b08399037a015448188c50fb606cc03d807d1d2a3b3c0f08e64873302f405f83cb07311f8628d84f28fbf19dc49243998fb21d2c1cc47d984160f621ccc3990eda24621ccc01f017a0564087805512060e6409988c5121a24542c681b309b214e43ebc4f3103620b43e8c5a90aed0e6647180bd003e058402a800f028a13841a6810f1206245437f858106c20edc03d807f118a06cc2078413120a247433f84a108f2140c1ad81e906fa023413a831d119d01563eb86ff003e02f40ac87d102c23f9c48180c1017e005c03d807d049601543ec8201040a043c2bf890d1232241448a84d90a7213cc28d8925010201fc03e867508ca3d0c771839909411f7612583d88fb7243429c89188fb301ec03e8599049a08123ebc01f017a0564125801f017a05643e8816100f601f4102874d0fab096c49547898f1213ca3e9c07b00fa092c10047d180f601f40c7819304011f3e05f80b306b91f363c3847a82a7054c23c47cb84ba13c23e4c6c307b902a637f80a88f8f1c742a88fe0809b013404f47c58cee1a74248889d0f690e8e33b82d709161fb41d147c184e209cc37e47bf8dfa09cc1da47bd9ed614cc2d287bb905e1ee641e85c88f6f03bc269430d81c20c3404f47b58e2e1d723d9c225019d1ebe3d78e35056e3ca2351c0e50d451ebe16582b10592389a3d6c6790e851eae44c887a8f3b017c3ce47a78bba10923d2c6b70f471e1c44147a18bb6177c5d8479fa1be15da3cec0630a411e6e02781428f2f15cc250479580fe0cfc0674109821240223c8c229020a05823c7c20f209205423c6c6670f070f0c168830e8eff148c45188330a021a5c33287458da61d6a334c3150bff038404f45a78b3e0264104439387261bbc19985ff07760edc2d38a088bff19a41c987450dde0ccc2ff8b008e8b1d9c2b1825503460f641ee822f06591cc605583dc8bff17fc334c3bf0726169c50945ff8ece1c6c1c98b610dde0ccc38e870f0dda2bfc2d687310e9e17fc50583c114d619a41eb83570e8a2c14433869b0b8919a650583c114d616b43a083c321aa228445187870ae61d141ee8237048e094c2e48669079614ac57e833f06a23ffc18d841501391d1639f834906ae2c1434d87338c6a1ada2ffc5ad04960f641e190d5114615cc2ff47318dde0e4c199871d15fe16b43b3871b16c21cfc38786df0dd21d443988a6b0782282c12583d907ba444410145ff8e8216742ff8afc8e631a243468b05160618b439d45ff8a5a171a2e2cf790eb50e4e1c985178aca0fa21c9c3930ece092c1ec83dd06720f2c11985ff06920f0c09687330b8a043c38e870f0c56195439f85170d361cc228bcbd317961dec5ee43938ece1ccc2e2810f0e3a1cfc1c983bf1456145c516877b145215741f4862b0e3a28ac2d6870f0caa1cec51945178ece145a1c9c7670e660e4c087871d15fe1d1457e877b1602145e12a83d907ba0ce41e5822f0a2e1cae2b184388a2f095439585168ef71d042d686010d9e1dd61e18d008e8b0e4c39988e711ca1d9c2e2873f0aba0fa41f0871d15fe2c042d6862b0e1e1cec32a8b048e771a6c7eb473387260eec1db8733025a28221f0c2550b2a0f82399c393076e0eec50485c507261d9c1dc83b7021e1c743a0870f04960f641ee83c306720d241e582330bfe1cec1ab873315d61804576473b94ea29c43008a6e8e67) (ReplayFast.packedGroup 6 0x2a2107c3b5079506c613584608297083c0d8814a8d5312cc2dc46a78d4e033435444cb8bb61eb434d84ca91cb37bc0b98e8a91b314c429a85371871235e33f85ee91a323444a285331281234629c852f129501de05a800d00ee026a467c59f0411232e2cd8340919307bc04e48c58b06136427847978f2e1732459c50d116d229e1ce88a58dee0d0244dc06300c21c7c31248998f461ad244bc5e10739225634d86149127018c02f86f70dd614a214dc6fb0dde14a201ac03505351fae2c187ea9123177433985f0911f17841f3488d8dee1bac292486590ca389a313c76b1071188e31386eb0c450856270859b0429222e388875a91131a141ce460980be017430448878b02422a440c2950d1a1d4243cc71d0aa121de26b84f090e7018402e8e4b056e3ce2436c71d0d5f018c02f84e10a49142e356862683f707ec031805f00ba1b0c29086af1c9637e471f850b121d1abe0fd8fe103f61b0c1f4871b00be018c29080c7018a018432a86af056e3ce47978ebd1e7a142c4a6869b12a11b0e06380c30b711af60bb8df08c130b54304817b0c2705bc6f4460980be0b5402e8df102d237aa16ac18302fa05cc74341fb8c121d8c43980c3018e15342dd887708aa1c1c031886d065e1bbc48f86130d861af41ee805d05aa058c06180b504ae1d440fd833310b9182606180c70a9a16ec22a860910da247a43bc06100be017471281731d79182606380c500c6018430486af0c263cec797860b1e79184e3098f590c1a3d6a309c60f0c263d9a439c565115d21be2e2883a90db031c062806300c21c6c19786270ec61ab2432c2a91c692186346828905a70b4c7e0485d915e0e24470485b8d1a0e1a42bc5e10c492156030885505920b0c784485580c2017470e82bd1c1d21460a1813d109b16741a6484b84da0a7a0adc18b02b52116280883290872644046898890731ce43a848358e261ca2414c683090512ae255845c904715647ff48138bba17ba402c6710b52201436b86d50cca0ff43ad48058b5219c43bf875889db1b5c27684248c03162430043658bc20d923f1c513109d1f7e23d84fd090d1f661b5812707091d662c085a90ae91aae34a85df0cc9196e34780990635175620384170055000603885d50002196c3b389210d5624743ac85db0cf201ec03f87ad0bde09d413e831d11c61a3c7e089050dde0ffc7ef855912191d6603885d50002196c355891d0cf224843ac8767109221a405f80bd07961f4e1eb83490d6d1aae03889210eb21d9c38389030ffe01ec03f868d08d2249418d875111c619c41a4857f0e0a0edc1cc465b8cba249a1d0c69d0c2d0006038865d0002195c23487e312550006038865d124e24ac49088050baa02fc010829f120601c432e80c100021aac3ac807f00fa3bb47a487e3074211a432d891c8eb31a54492465b8eb20eec1db88c511c60e3c32d88b08eb3176c33c86ff01622452000c0c1017e020403f807d00021a543558f628cb704ac3e945d580e2197449385d50c6a24822eac0710cba175438d89270c7e24aa2eac0710cba249c31f862b0aa224aa2dac71b0aa31d9c197446980f601fc34682890639119e3b3855d1fbd01c6038890288c7206c4138510875309541ec43a78b2204443ea43658c8e0e721b1c6750aa10c9638d832e83d31d9c1ec408980420a7a043c35d07b901c6038892b010e245448c88cf0fbe0ee43b3807b00fa160404488c503d216742318205040e244411b824b0272169445888e30a6a1c1410dc7970b9107a604488c51232160446787df077201ec03e890d0e063f8c48881e9040e043c12e873483d3246448885a5121a1364381859f120a3e4449241bb8a9a096a044c9190ece02f4059801f001e01f40e881b30112118c3e3890d1162095c09f823902223a32044c9190b02233c3ef83b9018202f403e85b5122243ac2d285231a961282043c071125624543b380890ff6231404388ce8113152c12d40878366030405e807f00fa24442de85af0cb63b7a038c055119e06ec3ec88c5122a06cc2c387df114e0ee437f808100f601c403f807d096e16dc2e785d51046238c0f4892505ae39841d48edb1d560e9c182808701120d941b1846708d20c9410d881283d306cc2c383b904ea3f04198835f021e1d6417d81e890471f7c1dc83610cb61d6240cc25507b9203e7bc875c8fb71b5c198810f09e91f663fd891883cf146c27841e58d0a1d420ddc8cf037616fc1dc86ff00f601f43ef88c503ca1f6c48685890942146c2b981e71162092c100810f0fb1079e2c4807b00fa203c11b81e70401203e2c485cc83cf043c3f6891483cb01ec03e859d040a081c125813911620e3447141bb919e0ee437f80550b1a06ec3ef890d096e122c2db882d122a06cc875891109c2079c407858d03a216fc05e80b300fa22c412b823903ca05a4754480f89c201ec03e85471cca02347ff890483cf1634295853f11623ffc482808d03d2079c0878237034506ee467858d0a72203c28d8819001e1f8c0dd86d509e6043c0028330837714e42c683b90dfe1f7c48e84910375206629c858d103202fc010829f00fe0ee437f87df124a12dc16b85cf104618fc31b892712421a142f083e7073a09d42088307011a2412411cf2505620aac182481987721bfc31587df0922205e43e88158e221ca2408c6f91f81)) (q (ReplayFast.packedGroup 6 0x30226b3cd2b192532de2d48831113e05b465b8fe8963b1a7469583fd0f69290e58d8a6f163a2c7c33b8a429a7f0b9c696c3c9061d32265be858116fd290e2d485ec948329042c0858714852906613858d14812f4e33a85ec8c333f4c40a45ed9a560ff46ae41e783ce213a246c5911a7d0dd63818c7715aa32241de8cb081f71c4426c870308be2f545e9816b01f620c43158375091a18642ec839c86f735843818ac7167231dc6418c71077a1a0413f87110a7234b4250847b1ace146c27d837506f613b42f68f8a9acf2b1c59c8c8318e20ef46b2c71108c1358e3818d5515c60ef465d4d618b0616246384d478cfe0ffc3e54ced8e723e4a032c4d90e06177c34e87171a56019442f889d0c3233b43ae466d879a0ec2032c5df09b21c0c417829710ea01946a3866c9abf06ac16883b49abb1a7438b875a9ab713643e54d59877a2a426abc3ff047d352e1de8d4a9aab160c3818bd5197a3e32676c3c306be0c3a5fdc5830b1e16245fd4ac188be2b1c5678cbf158215346764d2d8e06354c340827f08f20d6c302881f06fa1b6436d8d2d0be1354e563816b159d351e1688d469aa302340f54d4f83560c826a6c5391749352e13f8d0a9a93130c6a24d4783560d7c1da4d45895211da047c2d1011d13de27b884e9a8716b43ad4d418b1e11ea69fc589143934f63898af482eb0e1c1f3841b02e934ee37c861a8f971c0c3e54d398e3e10d428f4d378c0a17c431585509a6b09542eb4d338dde1542698c47b0a0234aa697c70304fe342c1be86db1a5b1c9c2794d278ce6349a695c5df0d3a1992536c6770cea29b2605cc0b0d0219fc5554c0b95aa1a0c6054d2984fe23fa693c6770cea2aa2692c28f070128ee32883e6946f28ec6928a370b16290a692c58d0b262faa51dc58f0b12164451d4d2380960272525ca4b0b262fc2690c7e906f9347e29c8a1c9a3b19d43398c0e89ef146c27b4817847e205a68dc5e10c860f9a68bc5d5073934563b186551f3d097612e84f69a270ffc43b4d118e3e187a687c5ad04353436187822b0391342e2ee86731a133eb42f8410b87ea042c7d88dc28913166c24484a9069a138c6e14d0781023dc41a683af07da3416092802a8127024c3554d018b5e15d267fc7190b5e422a67ec69f0b8d33ee2548dc299f316bc62c4cf78b923f443944cf58d2e16bc4734cf3804e370a627c5ad189d33c642f860510252d2637f8701169133be2cd840f1ffe0d042ad813c99db1c743e38fc30a3e148427384e91b86032c0ac4ceb91462f8a674c027002a050a673c0150529339631f881499bf007466f4ce38e0e1d943a8437b89ee13c41bd84ec811f19cc0474ce196aa32e45a14cdf818e370a07dc4d90b3e2f54418882f103e20f407d4cdd876e0efc5094cdb8716321266cc71d0a3d335e155861699ab13d4669c51b109d33461fb83ed073909ce139826507cd2c8e58d8b23164132f626c853917aa32f44184ccf8a722ea241ac6331069333631b8814999710441b24cc78e5213c431583fb0739331629c85a917aa33064178190820b08a408281c8997f3dac7ee8734997b207c1bc84f2997732c4641416b97aa136429c816a99731dfc59e4cb7878632d60d583b097bb19142f08bdc9967176c31686790325225e322889699633e345ea4caf86be0ec2656c29717cb21a435a4be38e2e1a6c3ad4b2396461dfc58e42a98f5a1adc154861697c3194c1ce4bdf8e3a153428f4bdd8e36187a533ca67022a311a5edc6970d3a32425ecc6970d3a310a5ebc5a90b5a306a57ec69715f92f5626c875897a713643ac85391fb620525e8c4d900ca3f7427842df8e0e0b7a57fc76b15fd02be05781a6979f006c06282ec87e31c1c1f8466d8bbe1a743364bcb8a36221440a4bc98d2e40425e3d0d516592f16145838097871a6c3da478f88220e0202bc0570f1d2c16295832281271c443198092941f283c1dd8b0485ff0bfc2f84b038ce2328a08cc1ad0ce20462580c87d0e512bfe1ab83d68c5318a432b41bf8ce606fa57ec69d169903461db80d0837f17740df4a97995619e46504a958a7214b4598494d90fe2052265c62d0995225638b889491ff19cc4a64805877623fa3f6c5830fd91dfe34b8804806f19c43bf4033806e00ca0b6c58102d901ce33d8072836f16540db46a9845a1aa2549c76b01a5056e111815a8f4f19cc3d346ab8ce21aaa3d6c62d0f591cd62c4873480df015c03745f58eca17d23fec739018a030c00e80c71b861ff2436c54510d907fe02481fe8fff1ce43ff4a6b849e0f6a531c6fb076928e608987d4945b0d241ee4a2b8e321d6a514c5d704163e5a506c5430699282e1a686ed076527fe2a78520939f18c413d86810e85272e19b82a49393009400882949317098c15149598cf217ba4a7c6f90c491e2e1b383b0815f02bc3c581a88143038c050492f8b0624ba4a6c3ff0f4d24ce49989410cf619e460549419266327c33f8c14926719c433a8673181924c655b867d188d24be2c8858f147124b616a8df702d237ba491c595075d244648885830b1e273a488c9d50b0e262a0c0c1811bd1241633c87ad0be21774608414b9062148c30288a30be21b4c3af40f782de03dc0ea80d5029500b606e802c9207010c07e818d027d23fe2c38ff687df1bf41f785e98bd200aa473c7111ef61d6a230c5890a72) (q (ReplayFast.packedGroup 6 0x124e6038c9908ca16145e9848b18b620b424942158e0a0fdc10a83bd0ece2b4a10ac68b0b3a12642b683f7197632fc34b856903e6085465e856b0e3231722b4c56908f61e1c35a862b19b30e7469d83868adb1224353456b8d160d0410a86f71b0e0e743158fd68ad315a47b0856b1dcd15a62b4856d1dd532fe2ce8c9917a6225c62d86a717b632442d785ed1aba2274248856d1dd607cc65ec35906821cb42384cbb8ce219dc5684cb189aa0d3262cc74b07b12f4e27085450699176634d86330d6915ee2ce87090d0a189a25ac4131ad503ee04080fb09661aa42dc80c904661f9a07dc37101f512263458cca87ef1c243458cec823316a43bf8aad17a62b7207dc1190af603ec6a48a8508be1dfc54741198af63f0c07d870508be0ef433b811918b20fdc23b84b517ba1744244858b08f614046958b9c89132fcc6c78bfc87ef167438487390d1610641fb8751073a1cb424445d18b0232f208ccd4901f615ec33b83bd0b3a1c1422f8cbb08f612dc28087870ba232f466d8697023232c433283df0bb21b641fa83ed0682043c1be827505e20e0c31586b6997b122c416847b0a0216a40b6875903561b5c36a866b21160b446b84cbb8b16160466d8b6d1963073c1fb868b08320e74315869717462e2c2d6853311cd15ee2bd8a8698db2afc58ec4db0b5e15f601b85748af7352407d83bd0cee15f4382848b105a3de423d850108be2eac2bd8b988afb337c2ce87390afa0fc434583df005200542ac8d0695c32e64560c58516dd15f62be8fe7175a29761c689bc8afb2e6407d8d491756020422f858514ba0f0c560847717ea033426d85af0fce00dc0d5857c958303ec33b868b08be2e342d785ed19962e9a52ec58516de1a2c6658677163a2e9a2bdc697035a0dd433282d107861b5c19081ab0af526761a286ac8927136c680437b8d2e1c643ae43758d2e1994369875c81f72a346a4849301f60dec5c28ba91b222b5422f837515c12036382847908f60d6c0ec837d060e020c406448f821e08dc101437b9a8a124c07d8ba914ba1ce41bd83bd0b3e117c65e8ae307e22b04247810f0226233c125899c86f7117c6a4849301f62b545d48a5d0b122b84382837519622b1a1bac5890e0a0dd423c848b04fe181441687ad17aa31ec1bd8bdf8c9a16d2533c565085529766a48ad50e0a311c55b83bd08be3f0c67c8c2b091612842d48f79105a15cc52e85751ed61354610871f0a3e14ac2e34a558c9a10aa07dc0fb07da10441ef43eb8a5a05ae2d685c681f7352407d84931a8a3f0c22f868b17520fac498816b14aa19f45638ae30b522f5444b852319d62b6a52aca671956320465f8c6d0ca611c45ef416b926229540b5867d140604546a9416b94aa299c0b58c8087d71a2c5d48fc31b22117c57083eb19762e7c52a870508be32c265dcc4919b2225c35343eb9b22117c6b040fb9a92124c22f8fc3175203ec6b18477155612d45708cf90e0a33646cb848b19763de4416876717ba2f5463d865303960fac5f14cd999f21c1455b8d9b077a421a570c70515c20ef466c4d9b98922f7452e4d6397521c2439c868b0b3e1d446b187671b3332ac33e8ae29ac733e422f87671892358c6414a5d985629746204cd999f2311c6588c8081f735242498ba919b203ec22f8aab0e4633e45c28d63173d03ee22f8cbd19f21a2c6b089310cfa03ec5634cbd99f20ef455b8cbd158d35866b08539170935863828cf908f221fc3458723106a332c6208d6318f533e62c485811855336622f8c47190235846aa866f01f62aaa1f7c73900560db41f74c158b5a3fe2555caab182a1a0c57044939a8a103c2cd8d490716124c5d48cd9068233e44118c829af308e410d4cf9821e2b5422f88230b021c145718ca1077a09fc23c848b06b620b46bc837c99b3352456a845f173e135438285811b2e3662249c49308322f861f683de8927124c6a245c589161c5c34d85ad0b892aae33d867d155529762d48be28927124c52e868b1f861c145f08c8119062b1c44b867d077a31ec24587170d363de43ad85ad18a231662708cd897c329742cd8be106820d340878c591b3619f41de8cf89b3715645714cf98e0a122c416847906b61a2c22f87590db60df413a83f7036931662ac8caa97c3138c67d4a5d8b361a2c385858114aa366c64144939f861c1422f8c71192a2b3c64b867d077a29741ef8c0507ea161466c8c5909b612842d7849294bb3254567867d18e23f0c3458d9d14ba161c44b8c8f192a124444e8be117c6336467c4d9d8d16166c3858d9b99da2f841a683f7193f1cb41ce4be18dee2f8256acc9f0cfa19e456a4d998942148c3ac4c9f993e1a0457043f787ee33ea6cbc3bd151936562c5858117fd29562c6858114a9364e2ae8d149b230efc1de8a029adb0ef413f8d6c989f16a46274cd98a8a33626c7c5ad0bd936366c685850b0230226c6cc750b16300a6c5c35b0db20df26c4c5a91ab9361e2d785a918b918be587858516650e7e2ee8d2b0c5e0e7a6c2c1f30681360e1da83b1067e0b9a6c0c38d137d35fe5d28d7d8b022e6a6bdc70b0d0e166c3134d798db61d626bbcf870e5135d636d8d689ae706ac6b8c3c3064135be37c830e9adb11e46b4c35b0c0a0df46b484249ad71a142f08643073935a61fd810f068129866b48a3f0b1629826b4c5930b1a) (ReplayFast.packedGroup 6 0x32f46b18822806f16743f8803681d716e4449403781f61b2c67a80f9025a04dc09c80370df20db4075828f070503ae67089a90c5623bc14783c307021d2c1eb83d901d607b41ae8335064100de07d86cb19ea03e409c862f025a33844d4859d006e0d344d787bd09260f0c31f88ee892704dc09283b100fa07b42498c588f7b34ec5978b151ede2cec5a887190b5a136c23287bd196e181c0b78510935f03e4096803701f61b2c67a813919c226a409b87390c56191c47783c307620c3c03e8b3d0e121c8437e403781f603e409681390d9633d467089a9006e26bc0d5862b07620f0c477462f96662ca45878b3f0c5e2d042328b1c978f11942e844938bca178c2498fb11ae12cf62f2849305cf031417349af8dee00dc1c181ab0c3526a64d389a90a6e2ca2477cce111de205443d8f79178e2f2486a8b2e806f03e437d86f709aa03ec3658139025a33d401b8b3d134e32e440a863f071e26ba65cc0371ac20f0c1d881ed1972316662c839c997300dc59e8cb9134f14fc29989a681f333d42ce83410df636140d5833301f136166c18203040e004c127809e81f303ec365859d06b20d0437b84d50a5633d465c839d070603e401b8b3d0a56205431f838f1edd00de5998b29161e2cfc5a08d8508ca16bc01b40f990fa221441785731b0a34ec6b083c30cd203e26c2cb33161e3e0459f4cb98af618ac4778b3d1a76205443e8883110a358441787870ae60f0c65c85cd0d7608dc1a483d49ae302d42694d6f81c20d726b0c87b1ef221f44178bc71ac243545934d61a1d63e045854cb9965e43ac59d4b3d96aa2d4c59e8b1708ca32e2670cb53167a2c5c2328ce099eb16743458cf51ade0e741c386f90bc635826b7c59d19ea358c22a834c9ac71a2c2ce86f70df6138c0da8d618c3607cc6404cf58d1616741ac83410dee11541ce48f78f22067a477cb3316522cfc5a18cf5168123a634b88e68d9716cc07d859d0d0a35ac3658651073a0e1c37b86f90bca178c1a0861b07be049409b813900fa00ac7d880c511de23a447c88f111ee1ac46a9c5a90d3a11947b04d4f8d062c4a69dc58b0b022c32365cd490d95341e1d8832100fe33ea682c07d00fe0c82681ccfb005634060e28d8299f70db41b7802a997f01f403d8206993f162c2c08b6c990333ec24c4c7b866a0b9a636c71517192b265cc8ae116de122c4168f8095570e344e14a2b8d2e222a505c5b30b3a282c5e940fb882603ea506c70508ca17443bf83bd15c9282e20e840d0b6613842d1859d1f5207ec2a283af024a27d40158fb1017a16e24fac7090e720db42f286fc81f703ec2d9896189c21674506495d88ca1dfa420c5590ca6282a3f8c4e114191cb62d28cc11ed515ee55586750cee19c455640fb882603ea1f7c71f07dd085644c88148233177c34e878d0f6903ee10a80fb06e20e2c08c857b0b861cb439dc73b190219dc564473b8ce219f4563472d8b3a19bc38487390ea232f409b8bd30fe21cf42d481fb09260e741c0872d051e0d341b68fcd04ca13540d581f3061e15dc24c83c30a462aac45186750cee435455145c39b3219dc3388ae48af7167439c856b0d9611be23786750cee2aba237cae30d06305a08cc11908de15b61de8a8488df04641c582150e0a167439c857b0ada170c39d869708de16b438c875b113a228424887871b1a21043a586530d7216741a485510dda1bbc37583dd06820e0c0f6861a908316741f8446f8b3a1c1439d869717462f4c5f9858b08f6122c3c38f790d6a1ae431583490ece11ba39dcc831b2a2f4c24584a118a23de42b985ad17c6171c63d852b0c8a1c6c44b874b0765170e382859d18023204642858b17a6122c6298f790b5a35745158c7c8adb03ec1b8859d0d160fdc24c807b012e15b45d181fb108115b638280fb0af61a2c2ce849900f6025c39d837112ba1a5c2d6856d08f61e1c35a862b073a124c4b2886d129115b607d868b0b3a12642b6809700f60fdc2e085c317462f4c65e89491a06124c64f8f0492bb025c03d83f70d1616744b08c851083124c65e81b503e6053239dc59d1902320c4ae8bd3112e124c6288c7b073a16b438c873a82330e2c10a80fb0b0216a42bd89f5077a365c42081190efe11ae2328a7e82332ab457284650ece11ac08c48418b3a1ce43458c6d107a210441d82970f0e3de465f86970eb61d8435a86d3078618ac333839d05a235ba65fc3f115c927d62bd85a90b021c1423d848b094214047bc882d0ae631b44fa85d11aba119465f86970eb61d843698ceb8daa0f0c3338f7f19b70b446a74cbf983228ac60949f58b021c14250857309163de42d4859d177a2f8c2e585c70a56061c1a683590dda04b44fb89f50c8a0c8a636c59d0d1612642e3852b069a0d6437b86fb03e6186c0da4bff8cee19c45474a6b8b3a04b42ad83588cd31d2c025809f0cd229aa568c7110d3618cc7eb473b8c561cea560cac70d062ffa365c6850b3a1c2439c84990d960e741c386f70df2361430d4a2b8c8a1c6c44b874b065d15ae34282de842b08545cc44938b3a1bdc2f285e31a0a0d0210ac41317520e2c2bd80fb0b3a08542498741077a2b445698aa717a61194636449399761c142ce84930d2e2b0423d848b0a023de4416856918122f4c5fa85af145515a634b84651f120dd433282d107861b5c19081ab1f01)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xfae01b8371012a1d9c1fb8b1d10820c942108c590ece1c142488479107a207c1f587c518550fae3828479103e124441e876703960fac3e2c8f907d10fae1f58c508843123c01b8371012a1d9c1fb8b1d10820c943828675091612447bc882d104e137c41e81cb0f8a193c2108b7d0ad2290a210ccb908422e2a3e2c767039606ac3e2894908ca05b24a4cc1b0b5a15446ae871b18511f160d58b310f89108629684d7084120a612581a288431c642d6875b0a1e3574349869708422f7463e47c58ece072c1f58b8a891f00dc1b880950ece0fdc58e8841064a1d9c1fb8b750ece0fdc414876703960fdc53d85b50f8a06ac5b4857b0e0a122c7bc89490d2e123c5f98bfd154f16b45f1448f8e0a122c7bc85a9091e1c3c3ad4a7b8ece0fdc32781ab0b6a1f1662c87c510530ef453f47c58e0a122c26f88291a661f12414c7050942148c248889d105121c62b9887094872f1c61649499802362460948f98a56072c2b28b8509b213cc08989e10b4a171a414c5d10b521f442328d5d17dd123e3828479103e13642d488290e961d3c1d9852b09e6123c10d482990523362477c1fb0b5a2522419c41707050c964768037012a20cc3b383f70c9e210447c89310e0a290c24884a10916227429184df064a23bc2b48b9891df02543b383f716dd0c9638280950ece0fdc4988a430916137c01b88330c9e210447c832511dd290e01b80950ece0fdc58e48f992621c145678c9511f20ef4248889d0aa21bbc38d83b1191e0f0c5e148fb86962a9a477c93111dd23e661a858f180923be6398c071922119469548418ca60252327c6850ec6193c56086ef065d20ce04a803703561d9c1fb8931175220cc42088ed877a2a1a420c1ab17321c1426c8ac890672c743828ab3077a1244250848b113a148c26f88328c8b19142f0889707ce175421a883584c61892419cc2717d63e042b484db186e30743b1864f039520a61fd8b051ab51e364348867052e3de43ad87610da61e321bac86910ce0a5c7bc81ad0f060dd2259c5890d7d06c625983e2812b06c404a8aee89fb17643d18834861f220c27f8616812b06c41878b53012a2c5c2328a7b168600dc5928a77163a33842d48bd50bda20cc5a784fd1ad60fec41446698bc2298a187c095036200dc5788b1d0cd20c3c574846519890c3e01b88ed161223ac23285a914862c8c3238d6b0d0a308c20b8407035633ec477816d061e148c1e188a31fd119a653b8b2111f623e442084d90a721c4465e8b510b8e2b4441e883f10762d2c40e882f10fe3de42f0864709e6231466387d11fd2043c1fd874f03560f0c1c18669040d32f629c8c23035633043e8423d8d0a08f261cc1130fd9308e3288685158233641b6836f0ba906c604a838b03622e8a552cd11141b0d1414f41b188de00dc58e81b1077a2aec5698aaf15c6119450685a917aa1a142f6883315be13f41b283fb090506c601b8b1d154a308c5df852b09b21c1423784a10a4632f401b8b1d08de122c26f84a10a46302459f84651f2206ac6b385a30362361a611caa5006e2c74382846f0942356c1fd848b09be3de42918c23187232f65bc8cb988ca2f5261ccc0908ca15a46b38d6b1931308e2508573192e16a42e34aa5806e1c142378c2318711f1655287c517f931ee1328c7a97a717841c14b1587f613cc0878bd303561f42531c4351a2106c658a8647086a1c7c312851f0362298a65bc6851a351f163e2869d0bbe1e325fdc685070d2c765fd8b1c98b331643418675151931665ba867714fd308e6248bc717e12f4e58a861b1b060e04009874f167929de5368d4f14ed2f4626c8f7e967f30245058c751f02325a59ec203040e037c04f4b3189b23e0258ecb1d0b1616045f44b1d97d616146134ac1962a186c1f34ab9958219d433b8aa48fa313643e84931926219d433b8aa6926330143418ace897717942f18d0283df24c43388677157105363898b82812b025458a859f0d1610441c0814d012e013c1034095812a070e2cf868b002a025c20d8c80812b07bc075809508221a2c1c090fb051e0db41874095882207bc04a80eb838a070c03e85e50bc63ec40758d02812b0f1c0e1807d0b3e1a2c1c0828f003600a464080950976033a58ac6f90bca360a587c5890b0631d2505cc7509b230e24fad0d5172d07be20881ee9363135c3e549af80ba017c0d348f3985a43ac61148f18b062f42477c27305cd22e667d830e916b092c101879103450b9e1738d0289d7017c02e81a483e701f40108d8283df167c3458037091223cc64084eb012e07cc39088f113ea006448b8143051e0e0437c8d83035607bc30488b7117222d429688ee83e71a2c479859f190213ac244824b0e4223c44fa805d00be069c0cf845503e60e7437c8d8291e700a400a85e31a4923c62cf868b190213ac03d809713ea340a477c5830f7913ae37b86fb09d60e040e2861a806f104c01b489391e623c468148418b522ce2411c72d08ca2bda3ded0eb0b4a3302365c59d0a560d6409689a916862cc429a89b08c5f177c34a866689271c545764037806e03ee1b380f982720cca01bc0370b3a03e4295834d0dee194c420874b073903e601b859d01f218ac2ac8841069a1d2c23840f981f6167401b8bd30e7215ac07c862f0642282c2ac86531ec90c862d685a9164d03e62ce868b07ee) (ReplayFast.packedGroup 6 0x211a0b5c7011a15045e66985f6812b0d14425407789ae118a032c68b0f1d00de43885c68067019426180650d16332c03b80330e4602541b380370a2a045c6388ac3184e31cc39d8c6f13ca2f6c0b886330a7a253208bc3670a2a05ac1b38515006e2f6c65d811703860e3c4eb41c386ce14542c184d903862664566853d09f9070e1b3851502e21e4c29e89bc82e321ac0e1411786ce30dc64889f10b06136429e88f880cb01dc0198723012a0d9c1f581f3006e2c7449881170ca21a145688ac1003600744a2893512aa25bc0d582e709b211945988065106225ac3c985e11136234208bc07700661c8c04a8367022e14541c789e4822f01dc0198723012a0d9c08b851502d70e3c4f7411780ee24c40198723012a0d9c01b811715662fac61b846514f5045e0198077126200dc58e8723012a0d9c26c8515022e05ac3c9853d13a2119453d899882d71a5c418885f10d6227c2b488fb0c7e1ada08bc38f13e101de03b84c300ee1a2c66580330e4602541b380370a2a045c0c885a90f16311c62089d90c661a6c29f88e6822f0d9c28a868b199605c40b5873b06ce14e408b8ce50d2e21f4441887b052e1e1c7bc8119158a070e31f8ace82e30d9c28a868b19960d9c2d4878b03de2f64445878d113e21fc0b8863f0d6905c64ed8c430a7e333203bc0330e46025401b807706ce05c428a8191871e279a0b8c3670f1614540b2c38f13b101de0198723012a0d9c38480770ca21a1456089490c4d01de01b80330e4602542bd8077022e0d9c34b81650a2a05ae1c789d482cb14e410a411786ce14541c789e881e705942e44077806e00cc3918077012903561b3851480ef0d9c2d4878b0a2a01dc3bf863f08ca23a429f89cc80ef0e3c4ed403380662ea4019807707ee1a2c6658767194e02544c28ae3190621042d4862b0ca232ac2e1834b0d36405c5f14077806601dc04a8367190616a401b8c4919f214544fb853b0f8a064203bc03701aa194c03b8b3918562ae41b38fef0e06279c29d876703960ccc628810f0b5a1dec25940778ca600dc67c80d500ee2c4c59087670a2e072c4d68b2d0a76208a03bc3670ca600dc67c80770ece072c7e083e91842186c29581ab0f7901de1b3865319f213647e0833307d2186c087852b03561f5a019c033173200cc03b83f70d16332c3b380951596259463f83670cee210434e862b0ca205c46424077806600dc58e8ab900ee02544b38acb185e25941b383eb0976045c0798c84822f0d9c4b289670e121ce434b851513d60d2c29d86b910d2219c3c6881d052e3de42d6811918aa31fc38f86fd09aa13a427384f31f2a043c1c2407781aa01dc57740eb907a05aa03bc653006e01dc3b18ad1039623ba03bc36707d607cc3298ab90e7203ac4a18ab1185a0d2c25d86970d7221a4433878d052e3de45eb8119039601dc61440eb86ce194c3b381cb1f820ccc30d810f03da0f641e18601171500ce01980eb0d16332c08b809515a625cc64983670cee210434e862b0ca232640b8c34b0d6e21a42478866822f1d9c1fb40eb806600dc58e893101d602546048a0b12e603cc4ba897306ce0fac25d846515a61c2439c8c990d2e0dd42be8d8706961adc31a8a43192503ae06a8af10ca624c401b8b1d0e121ce41b381f307d603ac4a28ab317d612ec5688465186e0dd434b834b0d6e18d4619871b0dfa13542be85af183a01dc0e540eb8ca603ac3b18ad1039607ec2d7894a81d713641b38653006e2c743b3832f1f820ccc1f4870f0e36186c08781ed0a562f6c1ec84f30786203c40d40778e961912019c03700660fdc0e1868b19961dac3b385c3012a0d9c03b8abb17b2311462585a906961e34399407786ce14541fb87670ed6170c3458ccb0822167c01b85a900ee1dfc34b845f0f1a12640b886b50c5633641ce85e301d6159c25540778b52160465489f91aba14ec67e4033806e00cc04a846f00ee2fc44a384650b5217b2079c65115a101de26c8703006602541b383eb03e61c242d4811701e619443428ad10c4e006c00e80c3018e24f446d8cdf00ee0b9c2dc84651f223a0417e8f44822f1dfc2328b7881e70d9c28a8c1913f211945ea8831103e022e19287ec8067035401b86530ece072c2d9864315d60c8453685810e722c2457c8d450ad6193c0fb81ab03e207d43c887d10a46228c6ae8ae90bd6074423280331ebe3a0477f8ea51d821904045816501e621643b7811696131dfc582c46515d1190e3b38367065e3f0419983e90e1e186c0f6852b03560f641e185810b521d7c44e882f0f8a05b42328b688bdb1dfc2f68c4b0c862b461b381f307d612ec3428c23047a0f9c0e290f28c8b1c2438d86fd09d21912567c34b0d6d085631f821494f71a5c1a5863f06ea1ada521c71f0dca1bf24a4c1f5066523e63c9885f113e0462420c3670d162b040e283eb03e612ec1ce83e708163e523c5c5a909b216241b385390f2620c444f87d11fd206ac1e1878a8f27207c3c94643988a190c62547c589b220744178b1509e11e4e19284f2891f0a5c7bc811888430d9c30d82f687d704d41468384864b043c19940d587d60ef454683eb077a1cfc2478371012a1d9c4208325039616cc5428465006716a43bf85ed151e1d9c1fb87230bd61ce46a2856b0c9e3d7c0fb81f503e219047408ea51dfe216406a87930065)) (q (ReplayFast.packedGroup 6 0xbdc30d81ab0fa220c440f808b138d17b6047856d06ce0ccc2c483670a2a27ac29d82f704ea1c3408785ed180615ac1798c848bdb0ffc27b88fe85e71a5c31d82f28afb1a043398ae28adb023c5c4456b8ed60dd217cc82d17a1072e0e583f685e71a0438082f30922122c685886909be1adc178832485e70bcc4348849052e200417c8324891f33c4192446f8c7a0fda235c7011ab2128429190eb174510863408673156d0fde3948f8710010dd63438cec85cf181c28842df99a623fa058c753108d023e01980b1011e2e920fac80f10cd023e04780b11751023e7f180b105be023c5cc83f7171a1c0426d85af1f222dba047c2df0ece02c4383803306ce108419981ab027207d40f68b1d10720f741ec86910d8e0f0c1f4852b173211bc5fa808f18390b7e0588a8701622e34058859f0e720b7c3398b990e3216bc173827f06ea1d6c44e8849100218ec5d543758d2e2eaa173c0b105ce167c39c82df173209ec1ba43f791da2bc21bac67316522d041fb85af08cd0b9e39c859f05be1d9c05883671fde108419981ab021e04e40f683dd07b20d241e1846b05ce160c5bf42e785ce0dd4639446b88d62e34237c71909b616bc3cf875e88d7313417389e5184e227440e87d486f7009468041bf9abe06fa1bac6970ce60c1e45087870d710b9e626837b18e5025e04b88ce82db18143d640b19fc611ac3b38707006605b42b68af30e0a02c463b8c610b021d1432440b1806611ac0b6856d15e61d9c38382e71afe1c142478c4f01622e6a173c66f19da349a058c7390ba212445e3889d0eb61a5c32f80b117ee1ccc631416d88d600cc0b685b305ce16045cf803308d605b42d982e70b022e2c1738739060e1ccc64f43078b5a1c6417385810e7a2a145d0827f08cd0b9e3b3870706ea167441c866f05ce2e7c5c98701091620b4248889d21d63dac2f681ab01620b4436c846f15190b9e38087070ece0dd42ce88390cde1ce42ee82e70afa2f1c2e880b1172a1ccc5b542e797161c04383876706ea167441c866f08f6076427d8491113a20f417383710e721c642d6875b0ad62e843998d4916da0a4413e87a71e3a120433085c7060e14d44cb43758ece1c1c1ba864f0e8b19bc6768c0a8c9f0dd43808767092211e444e881f173e1dbc1e18649184230e43ee89e08c93124444e876f0786122c416876721d617b40d5807f219e1f9a1bac7010e7219cc2ee849108f222741ba87330c9216a45e385d11aba02c45fc8aa30e3609fc69b46498e0219cc23d84fb0c922af460d8d2917e519265b68b7d07fe14b44d843758e0219cc248889d0bba0dd42be85d101622e521bacb8b0b5a15ac5d042e78b3a0dd20b6c46b0ece1c1c019873902da0c84173859d107219bc327873315ee1c0469d8491113a1d146ae8649166d193e327858115dd0b9e380873905ce193c39981c308f2207c3b0874515ed1d6632a85168e8b1c042ee8bc70ba202c4585464f87ee1c042bc849109162274416875b15ee1c042ee869716762cbc26d80b10eb105b6380846b0ece1c1c1b38421066607b4087813903ea0f741ec883906920f0c337816d0f1a193c58e8491113a1d123c6cc510c0230aa235cfe3006611ac2b6864595e60ef4544456d8ece00cc1b38421066606ac09c81ed07b20f0c5cd8c4f091e1d7c44e882f17a243ac60f446b8e7e00cc2d9856d02da1e343de8645077a1efc6a4827d0b520a442358f1c8c8b19143e2c27b14d119162d486451a920a443e246a18d421d7a3e2cb051e391e3639f856d02da1e343decd9715ed1e3639f856d02da1ce42cf82df0f7a1ce42cf82df0f191efe3c687bd86ee1ef434b827b14f11ef61fb85a90e7e1d6c44e8297064a0be4534478d8b521cfc32283bd151e2a0c38c84668c8b16a439f83f715f2119e34b863b0eb64214400437588ce1bb41ba416d8ece1c1c019836708420ccc0d581f5027207b441c83d907ba0f0c3c686450d221b1c2a8870f0b521d7c44e882f21d62f440b6846517cd1e362d4876f113a20bc5e88b848edf43545c946458e720b7c3b383dd06920f641e185a90c8a1dbc44e882f17a223ca3b7d0d5172919162d486970c89190e31585b48adb190c2b64761964e2c6c586852d1a251d1686a8b8a8e67167c16f456d8ada2bba321c73f0ece1c1c019836708423f041998275021e07d409c81ed10720f641ee83c306921ccc32786910d8e154438786430ebe2274424874511fe2df23a2cbf30ef62fa2327c73905be193c5d0473398a21dec615464f8d2e190c322c78d0d71190e2d68b8a81631604245882d0922227438c90d521d602c41e181ab195d19062c085350f763daa2f6d0eb1ae6435217fc5a90e06124417f889d0e8915f62c087010922122c44e882d09be16a42ee86970ec233ac3ad430184ea3f0217fc5a90b021244245889d105a137c3b087d10cce0f0c66d42f38bba1adc179830105fe0c922bccad50ce219dc3398ad6884b0fec212456b97161c643ad8697173d15a638c86970abb21bc2e444bb8b5216b462944b39f1a43aa247c719171d11be13f880c87ef1c645764375825a15741d742df8d0e0b7a192c5dd0ccd0bf639c87bf1b050b9e2c485811635085623d85dd0af107de2078a6a83e3211433241cb84ea0bda047c46507fe231447888210356140404783b48387349c6054171905a) (q (ReplayFast.packedGroup 6 0x226e06480cb0d59224e03d8081093121be37686ef0219037606e809e90b3178c206839c908b160c6ad484191ee0802418c3cd000d20ae26c84f49047055c0d346d9883a1b62410c5e505060f9a139c27305d91e6e104820501fe1e6a408c05102851b2e6c386cb18e9071601581c51a0d203e27383f8901b055408648018b5a1afa3afc28d0ebd034616b80d0860b0b5c18247ed8e720672396c5810e591f9e20684e306811f5e03e807f07691efe3428a3a8f7b12b42dd42e5866a0b923d7c38915f505f6472817d02d237da1f6c22b20110f7e1ef85e307da0e023d4c357063d1e9619f82ec8f3f1c4405447998052009480487a901961e366e180068ef31bec199446f8e3211ba3b7c3470d611d7e7ca87250ebd1d8634183088ebf048c199475390220f9a3a2c3e70df2178c2f283850e7b048c015472586d20dac01546d9881a1b62118c231034d1b6e6fd850d1c811b6609c86b88d9716b462a46b98fb20e141b4802a83830704100419d8b320672348c12b0661197e29c8b588c931ebc16782cb05723872322c59919c5040608081030df9072e38881ca8013167c00445ed923e18dc49445d18cf63f5a1e3c3c70f31107e2cc8066803b003400e805d00c6107c22e407980f2029a26ec5250062147a259c6ed1ffd11be38b8c6a88d71bbc7ef4409871629a21fbc5830b1e2db21b7c6970f4a20521adc84917c90bfe38c82fd0eb5072e38c8b9682cb130401940fb945a1ada07cc55f0765023e2ce83ae811727b429b8c568067022c04780331749023e019808f011603e4650816501f6072a0b2c38b168d03e607c808b006635fa07cc3f705fe3f9c01980f906ce0594045836e85ff00cc07c86e706b60d9c1af816501161c4437f8b9b1702136417f43f7806603e4373835b06ce059404583f70b3a1bfc5cd8b8f06de04b412582030c8a06ac25943f7811600cc07c816506ce1c445cd835f0dfe2e045c784d705ff2bcc32282ff1aa903e604580331afa03e401981cb02ca022c1fb8fe706dd0fde07c803303961c2c2ce85d102ca022c37f8b9b171e1694322840881f303e40e5421b8a66086a0e5c165011600cc0e583ef87162bca1b7cd8115e50d6e693859f0ba1072e019808b0396059210dc53f13b9072e5c0878b17350596019808b011e2ed2045c1cb1752072c0b2836f06da0d7c37d808b0b3a0d6c29583af069a043c09b83fb07de086c46988d509b90fbe04581650df616741ad852b075e04dc1a681cb06ce0db4202889286b711ac1ad808b0b3a072c0b2835f0df62a1c2ee867304fe0fbc57087111af60fdc31c8baa88d70d6c0e5816506ce11bc53a435b811e072c5d6408b8116072c0b2835f08d62a1c1ad8b7f09db160c5cc435b8bba19cc380827f077a352c250847b091611e45bf87250a3613ec23a835b09da34ba235c1cb02ca0d9c57841cb88d60e2c0e5808f177d11ae0e5816506ce2bda10dc27f077a34843d341cb88d6072c10d816506ce0dbc1b686ef0df6197c7f386490a7e22b42f6464982ca0d9c3248a688cbf05941b38a6902ca086c1b386490c9f14e4575464988de086a2f6c59d0a561abc1d7834d026e13720e5c1cb08d70e2c10d41cb82ca0d9c534816506ce086c249808f039611aa1f7c7011ad9086e0478a91011e1c040b2835f06ce177404586fb15f61674339827f077a35a423c81bf8b022e8a0b2c16517520fbc0df8fe70bda059452e821a837f17b40b283ef00661c2c2ce85d104362a1c380827f077a2e345cc84db0c9218e45d58d7b16de2b845648465037d1926636859d07ee2974295812d116917b60b2808f175917a638f86fd0afb179c2f4440989b6128467f8523078632d42bb43ef81160e2c10dc16515e2086c0b2851507630e3c4de439f87f632c21bdc4090681086e0b2808f04362d0a17ec82b0a21086e07c808a83231b6c2bb416582ca0e2c0c841f3846e086a0b2c19102ca15f4299853f0a7207cc59689ad1fce2c820f9c2fd032205942be85330a7e14e41d886810a560dec0f9808f03960e7c7f38aea873f2694455870b0b3a13840de81cf069a04dc4d183fb080a11941cf83ef1355072e0e589a70d961674125812d03ee105416d82088afb059457b857d02ca29a22bec19108df1c44235c67304f611ba1d8ca7114de3f9c4c742fd832205941c58aee839714cc54a8b1883230594047808b032211ac38584e10b0216742be87010b522bec17e81ab152209fc1de84790942148c0e58f7e85fb15f438083b1076a0bf41e182d10e1e1c7c3af908b113a0ef414b8ae315be1a74192446b8322023c0b285ed03562bec2358b968bdb16042be870107620f0c4fa889d0922356457d446b8b0215f423541cb8dae35d20c8c08f1745059607c808b02ca1e2c28a81cb0321174633786270af115b633983f68843150c0de41cb8a721c44339863d03950596045851502ca1084045863d0ba214fc2b645d18a2a26da2b6c71106020fda17fc77905fd022e019808f176a023c5d6808b011e2a42045c56d0116023c2be85ed177e1c042c483bd174619242e8866105fd192613f87010b120ef425b85cf1a960b2c18245ed811e2bea045c3670e1a15b4047808b192e0bdc13a861b035617b464c856b18122cfc0b888fe8bdb023c5878c9705e62b4a045c08f1522023c5df808f0ada0d9c28a85890bda) (ReplayFast.packedGroup 6 0x18f400b414f88ca19d40f88574802f24ac00b80c1004618ac3218879029d182e37786f90c3d145e4038e8e83b739a476481db1d31142e15d82cd058e3c2200bc2cf002d03e60ed8e6a802f18ac07c8517002e0084682846d0a15005e06080bf017a005c05980710cba022435686228ae30a3c37c83e68a2f15c4059800f0c56145a2dec76500e103e631580f90166003c28bd0030a2e24aa07cc60b01f202fc05e807f00fa18ac10785bd0dde2492305c0f9017e0084315829f0a1702fc05e807f00fa10e410740f98a1603e22dec0bf01821ac401082a10c1a183c305450b80f601fc68280710d1a0c6a07cc7f701f225ec3188981018202fc05e8017016601fc03e862b011218ec4c3892108731bbc4a740f981f21d8c31584571f3d03e606080bf017a005c059800f0c56022480185650b7a10e431585bd0166003c801856501f2142c49b83b288731c6c31584391f3e24de49b874b0e9a113c44949378d4e24e44ab89370c5a24ea4abc08112ae25c44c18d5312c5255e316896912ee25744ab493992fe25b44be895b12ba24e23fbc9930ae31fdc2b849258aa22602305c0bf01821ac43054921841e257a305c0bf00420a840408e2100fe2754714860b12f91fde49280bf00420a84060807f0d621fdc4ea860f1241275670d86611c511fde05f8021054202043fb89208a17030405f850a9327190c49545bd818202f42dc854b0b79257e68289928ecb01fc03e82408ae31d94495807d1bfa01fc71580811c76030405f80bd0c561c6c2b8476593aa24822b8c32f0eca1d8c35685b91c8615c4330895e93ab030405f80210d620a84306ce430c1a387a0bac68b02e9109626a86d7084a25224e8c68b0739273609081550a8e0692452c59b083222940da4803863a0c7c5e78802936335dc40949ad8b1a162452249ab849604b42d349a78d1a10745e249a5863a0386070809c93470f042c68490932f06141ee49938cba01c24c7c38b15e91f8e1c58af0890f19fc24387e30bed261612885d692e7176c0c946d191a2254a352c6a50da125be26687d287c733441f148e9869223a2182c3b9060908fe11f8b0092d70b8c1da40a38092028a4b3c3691f81223e3468289111d219634683e685670acc4328e168567259c15982ad1e2d259e78782bf1e5125962d4888a92ab1c542d28fd485fb135c38c90d50b5a14b417e40dd8e9e0c6a020c04101b9253602582da8163160c26c85dd07fe235c23280b080a301441a647f389b61fca4a5c68b070d25262ce8340928f07840e98e5e91cb0d0c14f48cf8b360d6241bc7030b2212423fbc7f71e5a182c79b47f78c1e18347ab41d59caa3a440ea8e9a8fa71fdc3e947c58f8a2bcc13c8a888f8b09f43e247f78c6e18f431f8c9a8fa71f4c651863519391f4e318863b1951022604480ce8f8305bc0c181871bed1eb63e082ec8ae338fc2b88e3a8f0b165446746138aa6248a16ac17b046e0b5430946ab808a0a54147868d073909ae135833d053d199e1f280450172400a30bcc87187614e464e44a7894e171a30ac6890631170607e815c8b630d14152454b8eca152a2b7c7250056047c19944e9871e264a252c5e7086e189224fc4d70a5e2f2c27943c58266156c1a8439b8d2e0d6c448425f8d361d0c12f8849072b0f0c43487d286571bbc7e0430f894a0a661e188e4852f13a4292425f978642143d6421f84960f520bcc3bb0921016e2ef86970e221bfc3c2830f094a28ac10f839b0d6e21a443582970c221aac33386150c2e0cac283829902f20b5c1e2805b0fed05e6195821f04be21d42b7849f09220e540bc449f8a0e127c2e085b1106e016e835805a87371c4434b85df0562185c308886b0bb1097e1cd825f02f305e4873430f8bbe1a5c388836f0e520ac4187494585621ada474c5dd09f6140447485f081f71a5c38883d907861294450878701f5250e1ab893d8ed60f6a49accad0cc903e63b280f8842b1c0410a46278d12189a498cca10cfe305a24ec26d05450f96131829e80b712741f2805a923f104c346836491ef23dc48b48b7916e07ea47ec8f103f62386494838b11c123ee2c585c691f306cc875479d91c20e2c3ce48f78b5a07ea479c1fb11e322ac48b48b78b5a22da3cec79d122e22ac0fd892891df104c11e48ab8b5a243a3cec71d125222ac47080c700be01741c688af0a8e069c7d9879c91d73eb446b48ab8e3a245c02f805d0032003447988ef11fa23ac29c88f11156050c0be48f180be017400c800d11e123be47988f700be017447781a7115d23be02f805d0032003447788ae91ef0e3438e892891e71c7449488e1071a153c45748f1834e23be47781a48d5f150c35748ef849605122a6c54d0f391e263c4872891db19cc42482970e8623a6192827505a20c62473c6890ed60d5c3684877903a21da472c34907ad0aa62ed8679113a227c45088490c221e1c15448db8d1a22941c048d58a0a23444a3852d12e5132e38b84ca8a971c742a5400981320022192c673064912362468a40902719cc40941b58d1606d2039c58b00e52086346882091a71c145a4415b81fa056a3ccc7390f310f863b683e08fdb1fb4019434f86aa0d3c067454b8a960eca467c5530bad23161b58332900b155c49147c38b0e136408884f30f86201245ac5571a691eae3d58814915b0c7c18e834f05d9)))) (q (q (ReplayFast.packedGroup 6 0x1ff400c800d0c8a04fa51dc05d10aa0aac503c2b11c2124f634481ae914f176c31685ee8f631c0465947ad8e2a243a305c3b90776281a27ccf25056e38ba04ac6f90dde1bd437d8625012a182a264c55b097b132437c86ef0dea1bec0998fe50e160d4427584bd017e01544258001034a114c21f8624897b132437d84bd09f11ad619f87ac8c871e4449e451794fa0f0450944f992fe15bc2028a44897b0da426444858d1610642cd88a68767194c209855907661d2c3a6848488531a5435a43218dd61bb42ac817e83c3156c32141018e16040427c857483b7179413183e683a7145c0ed81e103a6397210ec32114762cca0a8c21d0a1a0544214421f9486087a201c7b1097a100a10fc21f131529761c58af68eff1c043818c3e86b3154c2ca8358843f116410f4667991a328c650877f18f1087e10f8263008a01743338333053e02fc1a2860b085e1c924cec4af1339292e0988350948b3dc41e24667808a0a542f086aa8bfb1d341ee421f88a629148748a4304c609ac333901f131610fc305804506660a3c14a85fd08220c6c10f802c948b0d141f24a438dba43a480f83d4948316142ef8695029d125e24b803a94230eec1db8a108be7176c13e85f2947716bc59440758e1601d208ec11d040128b652585910b1e28fa515c045000928a60ee88368a6328a429889c70a5e26e2298c5310a7a2e5a514c9b716f614dc5c440ad819202dc11782230159283e1f6820089ef163c1ff84f711b1282e04c868f190127e64fc8c0f0d062b624fcc6810cfe2aba2f9c6310be527de380867902f127d626c8788832316a40c849ef80f60c5a4f6c8211a2d07c622181f0832306cc2c3819093d713840a347df83c21f7a3dacf790f6927a65d9867317791eb637786e70dea1bec3d649e7941e0edc1df8a32820f041c0b04131824204c401549838cfe260a17dc0ed05f50e8638b83a082bf1c7c0af4429894610a24eec7191a850c1633b83048fe716143f949938b2a264a4bfc55b13b922d63b688b4929f1db44bf40678b2e019a2f3c71f0bcd0dee2cd837a8c2b0d5c30a44a58e3e1292106c54304191ea634487a883f307e44a744678ce6119a1f0c55707c1123e339848e8fa3160c3e840dd85220a5413280dc93cb037c01d48c99fce0722422c0df119115d60278ff288d708ac3ca43438ece11aa152c343054908fe2c583ff0a7208fa23fc6ff0a72136425088450a4611fc2ba49e18b3a04b42ad81de8f67162c2e644398c5610e20f2c70903c91b7e34483570dbe1ea20fac69b03e9089e11387b293bb04c420a835093b319ec35a49d78ca621e24d1c71d0645054e3818152932715541d747318eda1cc40ca4985880a0d324c1c58f1aad0c1e183875c930310d438f84e10a3d25fe2cc898492fb1a3c41c42fb895e0bea4bdca29028d22d62ca88b48fd31934533436f8ce20dba1bec5f10fd20df24bcc97719521a7465549778d2e1a6c65343a18bbe0e824b8c3c1011a164c7c1830890271a0c4d1435b8cf21a5c1ad881283eb07d435a496d8b360d324b4c52501fa13721bec361076e0df24b1c58d1af111ae2358fc0927b01040cf41e38a4620bc250883d03c61722468c52d03011fbe1a9893c8dbf0a4414a8689220112e61c7863d137d0abe15786de874b12e43b741919fd222743f7882f03220e92460c3c107762a7a12ec70304b9190632088d11181004e0098025027d257e3b688388d7f1a5c192447f88fe1afa4adc2050092080a3b4c04f0096081a317c2d70c5d034e3b4825501a5255e08d82890ae1253e06f87bb809202720afc54f02bd15762d4855c8aef16042d487bb0aed0abe15c82ae8dbf0abc15b82ab1c2d019e36f86e900cd24ee012801105250ab608d8382842b19cc10a407180e23cfc79082ad1ca101c60388e29058e3c4249bcb3514e6273c59b48f587061be41c248d987fe235a419c5e10c8e20ca2f3c5e7086e187a42bc43510ad190646c88f50a7a14fc60e42f58b4a1902178c2f51cfa39cc1788e7a924f1d2c1eb48f591b2317446c853b1849233e25d8c729127224c75881731c11224e0c1816f1bf11ece7dd85ba81a31c1406842b58f820ad20dec547037918be338862e8d7b103c467464388260d4437b823c8ae31a341c043478ed606ba181c11d0b4d060626b83ff0b1e13c2071c28702760e1204dc0e3013505f60be81770312060217dc3470f650bd617a8f4105f63c5a17ac30305ea3c52285c74d041109b6136846c80cf1a3c0334335866a142a023c04720050cee077833b218105467dc815088531434214450b86160d720b0c22f02c110ee027813e85770aec66481731a310aee0c1816f19850ad615a8e0702e63aba15ac1890d790ace306831c855f0abc78782cf1c1d0abe16182c51c4d08b6116902a80e30abc15d8e18802f0acc038850b002e0acc038850b1c2101c615982c1058e0abc70e4017856a383a007c643002e1a14315865d00e2003c01087650ae21f5a0f8c43b0739005e00b863d03e1183e09c889283e307c430788f4924b10444e849218822252a321c643124d224e2ce8cbe8f2f162c3cb480789ae14bc27947f78d161fda238c41308e206da3fbc59b0832224a3b1c4130fe11ac62ca855303bd190e31f80168c1f0e2c00b460d801e008414a41f18eca005c038865d08d207c431f897883e3) (ReplayFast.packedGroup 6 0x190616b86be8c131db440c40b58d2e02d22aac2510ff615544a741938e02064a2fcc1010c3517b64248890864b211c26f83248bd3138428140578682015c27284e3050e0a0401545d59c9a05cc76245cb8b4a172a2e6c58112a916ee117852880a7014c00241c982721de2080c1c9092a24ec10c400d801a04022bec00d149515d6006857482630034098456f801a27b217dc00d05f511ae006846a8aab003439842ad801a0ab22a6c00d12ad1436006857c8a0700342f444eb801a1fba19dc00d0675046e006811a8947003445c4089801a02221a7c00d069d10e6006856e838b00340e243e1801a1d121e7c00d0ebd0f1e00683c6875300343924353801a1b6219ac00d0d710ca60068cfa862700346834175801a05d217cc00d0ba90a6e0068794852700341f04039801a00e2055c00d0155097e0068352847f003434c4211801a3e520fdc00d0dc9033e00680ce83cf00347be402b801a00aa0f1c00d1ee107760068f7683af017c3f541c789ae14bc3c9419992fa05920c0c68f07e105462c783ff047e1b4c36a81e711ad05164c18b008187169406187eb0d9e206c0eb82f8818707740f18bd0816b1e1c33c88e90d6d017e087821680bb23646698180803b21c44ec401b801a04d439e400d803a003400d805d0abe0d0a02ec01b003a29e442e401b803a07ec2d1854d11e10036006801d0ece06ec48740198c5a097a006c199003a1d9c06180b500be01740e3800d0032006c7ef817d056a1bb409c8257027b29cc0a3401b838e156400e4019838e00742ac85050332007400c88b7122d006600e83e90c561d9c7ef871b0dda00340e3819904ea1ff42ca8147035e17ec337801b02a100360e38505033200743b38019001a23f42aa8fdf028a1bb4128813d1245071e0cc885d003a23dc0cc801d0ece0064006855f1fbe05143778251027e0cca0ccc01d0f8e29e44794151803a1d9c45e88bb04be22fa0a2c01d0ece3f7c3778a7510ba00743b3833302a21d3c2ca8644828737ec0c18eb281ef05cc0b78e0a81af0bdc19640c789ae054a062c2890d1a1d4a031c76d075101863b6907e803b28ec062854f11c2299c00e874d1486245c0308217021e06641ec83c3121e18044844061920203142a78a43122e243c45588e114ce140c521891700c2043c48488c30e6a206c489882d11f10186062854f12521eb429588e114ce140c00e857f1486245c031806100be01740cf8333046e33dc21c85ec818b23845338a4300c6017c0628a6b0289031649488e109d6043c02e805f034e08dc5338503003a15fc521891700c603144ff85a30b9220f440e890909e6135436a815f0bd9031611b8909121e1cd440e883d0b990076521801d018a1e7435788fc818b00745338a3a80af29bc1c2402f8272035c37d894880371dac3fe800d0036220449e8292803b0a6c5218917115601740308057003a0f4c324829b1486030c06385bb028a1154439401d9486015c05a80c30286095c3fe80c700c20174006801b01ee00bc4408751003a19242fc8293127a0ca200ec01b001a00bc06280b504220c4c0cc801d06b903de521829b016a1ff4063806100ba215415780f706ae071c0d783298d1e134a0e3ca43053623f207bc7fd018a02d41ae86c7035e23f202bc05714860a6c0a188fd0652054407b8567152903de0618a43018e16ec3b588fd122e02d4030805f003226bc15b84a320260f3c19a80a7038e22ac73b8ed91de603dc75e44a380c2017422a864882a31ff406280b5001a006c0a84329818e030c03085bb11e208ee16182b71e1905460d783dd062629ec1ae40578536290c06180c70b76054448b805700ba22ac70441518536290c0a88567018e030c030805d033223f43868331042216ec4788e25056238ca108c7fd018a02d4006800b07a60c4c1ae81e500090546521829b028a031c061806300be01746fb8e3d121e14342dd8e4a828b235436840578536290c06380c30b7608dc14d81431486017c02e8609033e050c11b8a43053618244d78163122e018c030805d003200340a2870d0db619044a988c7047622bc02b8e1f08aa1b0c0a84057915e190445487fd00c2017422a80570c9218fc108895080af1ff405a806300c2017422a8649055e3904108833509f2128c1948056915f018402f805d115d1906030805f00ba1904457cdf3057211546fd46db80c2017471282b908aa393a320c06300c2017c02e850d1c3e115415c86da8c13018c02f805d0032003409f86410ace24b46fb8e3d1166392a14dc14300c6017c00c800d0c1227fc09f885d05360cca361c6371c4d0a6e031805f0535182652186c28bdb230c48485ed0b1a14e467b41438286092c51d41438032003454f8a45028618244574881801a006c440828e948b290c54f8a4511f92a7e2818a3a8d0f1a1c1a34a9580be017415a88ae94e329c41c248818ffa003400d802f1101290e5218a3b92520e3c457485594760adc42a4a7b83ca0a4a521c56114e9140e02f805d0496290a0f5c84f011a140c0f54a798ac629d602f805d04aa069a539c5590d8b11347cf401d8d0e1a14362801c94e31bec4914a6f8df60d02536c0990d1e0c7a535c6c313fd08fe33f823e94cf156c09984ea91d719fc2ed88ea948b017c02e854f034d290e095819e90db04e43bc89488aab155443688fc8c8b)) (q (ReplayFast.packedGroup 6 0xd440bf85e30db121560268833871e27123e3c04d0c561f1c4578855051224823e3c489111e15ea3afc543130108fe02688e9038e1584007825500c6182419c823f034e10dc0ab81e6847f018c3048339001e18ac035829f06663f0410f875f00da10bc11f835c8ebf1d7c3114437815e0d1611781a6838f18fc0e3429f8e1a003c3158900838f235c474862b0c66071c33488f7086e0d1414f82851f8118ce1468832838f01347b988e911ae1224315888f0af618cc37f8479172a2e1c244804d0c56223c2bd870d001e1f1c0e3828d1201235e31f804d11ad240604a88fd885e0ea2478c63f11e1201e26a854f1a711c9e39385390a7e26da39ec8070e7a2dfa403c5390a662dea363cbab0a722e1a319c04d146e18cc40384890c721b1a319c8070c6623f42c4859114b523f6619858d148d23ce334899d11ed23a631f88e891e318dc53248e9809a23861c58af891af18f45d94835877e2892403c8071492163461b48078b12164452f47ef8c6e2ee23e4c4351042178455288f68ebf12bc35647538a8607f22adc41317f50ebe2ad83af0ab62614098473d8a5e2e32373c62b01891b0e34487ef0c290866143812f043107ce1b386c3042d01363d6804c83ab1b9c04a40f983aa251c07c8eca829b1b54389814d16e6351c5d741c38e26235a026c1f303861a14007862b009a1abc1f583e1050a1ff401383ce8e4f26f429e8b7e809b013425f46af8df20da41b582a785f208f20f9c4b90386041c47841c3899a07cc0e188ef0bca1be4342804d054d185e30b8a0107762a6230bc3c1077228ba153c62b10b2003c46184be83e7070c47e88f08387070c0f9876b0e72013430b81e583ca130c2d041c38986013415381c311e6242441a45f985ee0d9c2fc41f38e4e07ca30bc63d0e46185a0f9c04d098607cc153c4bf09a21a14007862b0ea60a3414287fd004e10e480182a709d716841a342a78de20a9c273c44b047912fe31b898e83e7013425f84c3146e070c27385a903e5139e0e1890f120107ce35786ff03e61cf225fc63d0ebd0ede09c886d070b0ccc12fc415080a0ea212ec25d07720edc534425d94fa0ef4573404d899a01320f8c02709ce13720edc6fb06d6137209acfc1066204d41d441c180360e120d4c233045e1482026c4c3001e097401984eb035212fc342825f0c5635ac65b8407009a09140ed82850422006c0e041db8bc21a140f88cb71ad6105c3b5828f03b61f2431146af91e60ee447041a984ba06a447844eb817202dc05d824f079613aa083c76b020d06a63b584b9020f145412586af03520f642a781068d4b0ea400d8332896b23a42c6859316dd097625a825d11fa1a9426184088a1b143431246a5900e12d62448d6b080e105c12e8685196e0a1425a862b0ed61a9447b828509a2003c39187270872400c2668912922f0e3c4db49138ed6159c15385a103c9210e42189b4921f2424479443b9f820ccc49d843a920318f45284807900e20d631e8a1e83bb20d40ee480784ba201c47ec4c90971238631e8b5e900f097426181c311e623f447083c10dfe128428d880704ea2402484c6ff11fa0b14480c2cb12e123f631e8b70900f1c3431583311f82043c04a8807086a18f45c748e9942a162c50e425d8c5623c425a84891ad632dc1fd8417051e098c47b825d081324bc5b48593142d097620488e907162bac5048aed14ee14bc12e48f78e3e215a363c9ad0d8e30c2479c63d151123c631e83ee91d30ef41e08a0891c318f45c048d78e2a2e42242c419090923563f78318918f0a140f144e589ca084203ac68f00e9190e2ce8fe7025a092c1048643040517a638585e8837b04c40de48c38db20cca3aec7110eb922fe54783b916c922f654783c114491f1e5e983fb0f8e0cc23e5cb7d0b0a2da212ec7cb04ba135c08a8aec81a319dc068407981920f2403c46a5a1d21a9414f44378e1a003c3158095086e0ea245dc40b13a10cde174833690ab18dc42a48b38096013c104485591662152457c637115e329433a8c128dcb10644e844858b3a18ac34584851296049437248b98aa6155245bc58b210e2772459c6710cfa2b6a457c6710cf63042402c1e3100922ae12a860911530f64055c0ab0bad221e31f88818c6e2b7243bc00f0c560e0c47a88738bc6179436c456f8d1a15ba438c0c910bb02dc1ae433785420cdc18c4855994a19dc56e481981720334269480582622012372c62b10b21c24007839d0dee1bc437586e48ffb003c31582f902360e723f7cd2306351f1e087825c8f5b2a4c007862b05f7239c17d8afe8f3b17940984797939a00aa3cac67508ca34c23c9c53f0a66277a30bc6370c2d1d7e31b8c868e8b156c0d1425f8ed6003c315825f0d4a033a39ec76b21ba4222398c70b0dfa1d241d74725897e1344067471b90ee227236cc13b0db1014602883ae8dcb15d41a042fd82920bf236dc68312e11b66093802a8da715842aa46d18cf61e5a363c9ad0b222962361c23f1f81140e27385028d7303fc09f435b87f60d6a2bbc69713b106460d981910eea15da263c4e10b2a131a2a0c54113d5131e404854112f506461dd819085b716641288061032a2a4c196822b098e08144ad82da8353092c0958331152628ac0d446af849604ac1988a931456067a0e4c1390392248a34cc0990b3e0812322c5a9110d) (q (ReplayFast.packedGroup 6 0x285239dc14501520eec50b46178cfe19e45bb425f84be0f12071c0e31f820a041d44429871e26fa0f7c331021e07ba10dc38f125d07be0e1873d009a1234394887d110620743c381ef0152086c30b84290fc107be39d87eb03dd2656340868317ed263e14282a69223070c026838f122214c44db89f51375022e045827b0a6f14dc29f8533132914de4cc8537157d25ee2679002854f046c15347b392f62abc33d8ae4803b00743d949858b3e282a4c1c7d909b9260654b8673160505b60b68478914b1c0c4528da28eab1c043aa43858a8613841c2835092fb319461f8735191925ee341867d183125ce21884d292e3322c33f8c06926b3204024809a8cbf197c5ae492f8a6626e220ec41d126923b66ae869d11da227224ac70112e503266c18495019234fa46cc3ff19aa23620edc6ef086a076a118c13b129502be11880ae883b24bc33c899a826f107409b4923924605dc0c38eb292b73c1c0b78ec6914b31244528bcc92af1bb437583f892a7254c33f8681154125564d2831892a72ad43418bec92a31a0433f8a7e9297078c3e349478e0234222ddc6ef0df608cc2dd41f58e2e07d249ec93d0cfa19ec33c8aa8927b24f456b8683181924f633f8681155924d6497899e92131d2c484492f8cfa1a044f948c18dde115422181da8d4b3f0419885cd0a8611ca09ac13505020a1c352460b8c16230451a492d815a05620c7c18f0a5123d67e082af06d211b20c7c18f0a3d1f9e10888590e9e1f9a05dc0cd01760d723b0c3c1011a1d822eac5030055060e1a6874f0701056e72681830baa056c781401b870623d42f285e300351dc65f080070ee2408c691492984f61b6a491cf0302de3b12489c5d5031205dc6fd42fb85f62a4a03cc0790bf1243e3b280008fef25b43fb81e29213249c1ee81f907560c5a461c88f07a90ea61d488c28933166c24c48fb9c4605dc6f948f7831205cc75d48f19c9e0adc79d48e985563892195c32b0aa10bee32e82fa828703dc0a148d7838602a2467c67d08c1231e21b83d8918b43a480f83d69177009c00a813e914f11cc198488f8172032412b4661861631ea27cc4f9111e0ae445344f9859e0adc27c8f3f0cc23cd2164c2c905860adc78448a793aa3882447ce471c5e198472841dd8dee1bb40ee4087819a02ec7dd8086897712ec44748a585ae2aea447cc5b0b5e233a43ac0cd213100de01b86ba90c33f04199804f1f45054e26b877b02a521761ee83d9065a0ce442e44f78bb613da3e5c7150a6602a21f5c67107d50fde1fb87ca8bdf28742c38b98894f327c570414d829a02a21bdcb5916ba2d7c0a88b56864f35345c042138fee04cc1bd40db8cf627643d988fb0d76129c193821301b5106e03f807b0639102e144840a847f191c11f42b38d1201fc03d82b288171a2c7e086f906d60da41c0840b083600aa272c12d0fae11d61b6813086bf0a2423488611f82101c20b83a886031774424887511220d7c180439f8bba17bc1cf847486f710640da837b09ca232a1b6c36d05c6221e1da8d2d09290d663bf821102e908261ac8209050229c2439c28908261532238c65108e121b61c789c280a7103402947c987523f02307c6470f911036436860f081a0f3a09bc40d0751049609b81250235029e80f826b014d014e052813900a621b22e6c6ef03b610b41d443e188d21a341f386f907c10fae33a8b7687c30fac1f041b5836a1fdc43988a48a9b1f642a685710df2038a0a8c53902a106662cf819886a714cc2e6405b8ce2016a0bac77f02e900be1a9860f005d156e328855a9103191c47b48778cf2229a190c65306411dfe2f188ba8d6b1bfc3bf43ab87561ad21bdc4e306f5059e3a3831f02ce0c7223fc58108fd15762c0855c90ab19c449a42a98c760aa20a7c585029d0e6e33c839a80b718dc02d454d88d21532251cd0509450f3e1e781348b8327a433c8671176105762e088c502b91f863f083c1077228c2420c3bb13f51f8654d83bb14051b5636a87e086a7183c1a944dd8e3e10d4270854309b91f1e10481b68dcf09d42b644ed99121624276430f8d2e21a444e830f0d6d0ede30783b68cd314fc4dc4209882a101436c81e30c25035e21a871f09c225a40fe404d91ae013406b86e7097d035e31588d7009a223c474404d91d2235c06b804d0f8e221c1e088f1041219a23e3c8d701ae0134319829f0c7e1f1c1048fc104360ccc30d807909291ff635189968fdf04b42ce82028f8f0134334c63f1065086e10d8a330772281210dc3bb07822a7206bc63f01ad022e10d808a897b1a5c4ee423f91ee283433441c7801e104c35881b710ee049c271821081af0134470804d10aa1fbc04a80d7047e071a04ac12b0e1a18ac28a824b0662025414f8435008a012c42042098c5604ac28a824b066203141b4836b051a1ff43a5874f07b20f7410483391add08fe42a84c911d1035e47484bd10aa035c099880881af21542b0804d0e461db412a8063098215541ee823f0fa60ce41a4804d0c561bfc06287c7121223c4440835d12e202dc13a80d6897b23a442a88c70ac212f448748c7809a2154315876d118d243e2b0804d0e46155411f87d2918f158412a806307ba0ce421b80c5201d00be09c802f12920a3446341c98aa607222ffc3110bfd242631b8c12920310444e885970d161bc40d748af8826) (ReplayFast.packedGroup 6 0x14147e082f70c12018c21a85bb0659022629b84cd000612dc2148fc106620bdc37d86ef0df20da410482610a8e08c40db80b3017a02fc06086ad0112113431045478e461c44204873a8a6f1db42828fc106620bdc0438369000214dc12a86090ac222a43a7808a8a6f3f0437d82f700020da43e387230662259c26680030cae229c021c043055d14162668503871612dc3b6825511c213a607d8af6899f023473940878e4616f417b8086896f0e2c1c789a084ef035413b44af88321fda0f9c76503e511c6342847087c30a241f04477851215321d9c50503950c8619083b281f719c407d40198cf20062011c0230a05111e32388f2883f0d5c36144078eda24021fbc34b0db50fae3d4833103f22a4a1efc62b07320bec3e943db81720f6a045c08b11590f6e3bb83da87330cc47e0812f053d0bae1a586ba84c315240ed420180820802045c0490115097e27085470af908ce2d48ac6824b1bdc09289488383133c1ae419d8d2e0e620cdc16f04c103c638483e70de21d42057c31f13ca0f72001c0af0036000c1fc838b00360674078804d04be2be2001c1c1033a03c40c1868d00360134384859900c21db412881950aaa107c4af834922260cb429583df11c2080c11983eb07ee066c001419d8382006c026819d080e111c1c582ea888f00cc12e8c59094e1e7a203c19d038200cc00d804d0716097462c8af11aca2baa1fcc7e30716193a0cec1c1117206721fbc3f906de2aaa0cec04d003607040ce85550a5609443b6857b07ee11dc203844707f111de57c8a8f088f0ef43cf444381f62dd21f5c0fb173d0b762c582dc83070fac0c18bbc880f03ec54640f1996e03c430a43f981f62bda0cec19d03810d062ce8571024a236a175c59d0ec627844d442d3882600ba078c65111ce12bc078419d8d0a1c240ce86f10f7d070600d80af038208361c58aea8383070400d88e1030601341c5838f15ee2684106838b04bf2bdc57487110e521e8c2bb41c180360e2c5748a0904be29a40e087a884bf006c1c58af70cea32dc57a8713009a0f0423084cd0fc5083629c87e30eda095407d41c189a200ec4ce41838ce219ec5ba40af80360134209855b005e0e2c57c8ae915ea2bdc4208aee81471164057408b92aa1eec05c82ec80370d7c045869105ee006a049c455129d006e00d80a3005f191c5e9401b8146267404585bd005e019400d402f8df2178c2f281c08037028c04585bd003600bc02683810e963f04460857b0306024c58e8723117e1c520c1c25110b9028e2de808b080e0f3a045c2f70b7a1c8c043868b08220b4a043c6ff010e022c28b8fc1026e0e3c20480a30c7a25443cf84910a5622740f78183136907be09b8fc106d21be437786f50df60cc438685ff085a063c29285a31206082c844888b07861a4c1ec83d50ed609b431488f483071bfc48b81db11d62702051c331014610a45c08b5f143e2a245b887110372153c341808d13320c9c1628e70826f0cc4264813b0d49022e043808b009a145c7e0833103f6102437786f906d20dac35782f907020e0c2bd874b0f3e2174295820b08861492045c4e10fb2083420985430276046c0c140878116021c09b86b5145a27e430584a10a360cc4087825f037207bc4be425f8d6a27e451684a10a36266c5c441ef972e2de45c488d1175904de043808b1f820da437d84c90f8e29844fc860b026e1c045da4137894215cc5cb8a27138e2eb4055c5351829021e0458087145a182c7e083690c661abc3d98bbf05d625e435388a516ce11ec2808bc1152218bc5dd40879f821be437d813707021d3c1a08133010d022e388808b03de097c198810f015606e439e8517009a0fe405441b9899a06e21fcc953093e265454141b98eda06e2055c57f146e1db412a860900c61584055425f81163f0437d825e83df022c7e0836b06d21be4264863305f21abc1c081ef0e9606e612a885c81170fe404587110852145c22384090dfe124443e85310371111e33f868109d1022e1fc87110dfe3f041b486fb0f8e111c21483b1096a145c1988951092212dc36c813b10fa173c217829f0e5207543e58537011614fc32589e30696210c18444479f820fe437d83690f8e10a41d88951096a145c25c86ff08f2235c302808b0e861e4a1fccfc10c66021c198810f1221021e37c836b06d20be41c0874f0e960e0c35786fb0682060c11886d9088e021c23b83f884df09bc08d80bf054126763288bfa83fb151c0fe4845805a21140d04769981e31e42328ca08bff047c097802a864b0c94448410186ce0ed4696810088031da459e42778a2a04ac125833106d60f741ec8a0f0097012c2ff403f807e09dc2004093809a2c74359857b012626944ce8a8a934b1acc2bd804d163a26945468a7f10822a12049cb6116b62d5c32f809316c521062ef8840934b18fc4cec6ff07720d2c16e49319a3a24c242acc130cfe326a420c69508ca215228bc517077221022c3c58714ae161451f45878b26161c60148fd871e2622319c6330c8e23f40ea47158a6202a41c7871513710e6637f839893372e5c51383a7138d26665d28a1f077611824cbc04d17622e145d4815116e9259e151898b12cd08261c789b281c7154c104823100520da4071409388ca024a497cb81142e27dc5c348eb87fe23aa39dc5310c2e02a439d87e18776))))) (q (q (q (ReplayFast.packedGroup 6 0x17ac2bc81458fc60834388825d08c104de4fe83d8825303fc40840f580f215d206dcce910223202057c89b0675025e37480f4811304a404b40798052339a039c8850ae6220c3c3887d0c0601cc06d403f8c7a00fa02fc55702661af201fc05f007e0e5c03c84c90762073c10d8079007e1324436867300be073c1cb87110ada09d417b8179041101e61cb803f00be01e40e7838b01122bc203cc03f00be01e46bd8397015e12fc3cf81ef026d01e61cb80af097e017c01f859b0e221c040a284790942122c05486050a4614ac03c81d7173e288c5d48b6311f2073c5c941d78e0205ac1b9839e82f30ec405788fd077602a43e5866880f32bc43e581cf15d900fe1cb803f07f21c3439e805f0e4e075c33980790a722df44868a170b5205e41dd85250cbe1a3c39c836705ee085c10c81f3110e008c33088ed170501e61cb803f03ae19cc39383f90e1a1cf42f5891902f2141c39c836705ee085c03c821903e609d4443802305a22e9c34e832483af333c5c2403f902a21f41cb848d0e22017c23e87010732110c05481d716fa2e14483890b0ada26c401f830083af205443e881d0e22075c1bd82f70f1609d42b68b9e888717ac26185c087330e5c02f84c307310e5e260805e86f7205443e882f103a0e5c1dd837b16b50e5e40a887d105e284c50d85a90fa20e5c3d541d79732075c2834399902a21f410687e311c219e4417881d07162bbc504837b8fd628a43e8435b83661f420fec2b1099507be52e87110ada0af41b74179891a1c4439187010bd602a4245852b0e4e1cf47bc81ef04ea05ac5d484611709051666e8398826f20d457c40af8bde16342c08a1a80bf18f42f58137010e07f41408275015e05143808483096a28545b784c90e222da429c872910fa212440e844306b617c40bc86d706f6017c27941fd8c7a17ac09b80af028a25442418a1509921c445b78b6908c20f0453f40af8c7a051409b808704ea02bc26481fd079220cc1cd886c87932bfc549865d0a5d07f609b80af0992051425a81fd071e13d2057c0af026e051425a808704ea07f41e083c90502144c2218151132e0e6c282444395fe2a4c32e84430a5f089444787248a2704dc0438145096a07f405783c107920a1c140870d04ea0ec422185070e720d9c3b28217023e1c444cb8bab00b615b45d385d50e79110e3868aff15261a241ab825311aa1e942d0862687932a1c0a8852483fb021c13a81fc815f051405741b98b5a29320a2c63d028a04dc3b6848304aa06e4549835b08862dda0dcc06303720f242fc4483871e26d20a2c63d028903ee12a80fa87bf0d2436d4145899a04dc04382750a5e07f41ef8281050e0514264894b071e22c20a2c76d04ea051412a86090692120c1ff8b8701f62e12241c67f0bee213c424851310d21aec2418ba108ca2ef20a2c7110cfe20cc48b83ff028a14f42fb89c310920c3a011c027004514be2c98409099223f2292ca810782285a27ac989078226421f5c7430f6a211a1efc0790a2d07f633f816b1f5e0ffc1c78b850992270a09bc14d0c7a0e2c04382750cfe2bdc44888471092137c434813715ea0a442bb84cf11c104de695846515dd02be50b81511439022e1ff84f4811314cc576408781160224001872307de10a417b808707be13245c08711015e1cfc4cc8b5e815f000c045872307de1c4421484c91702021c1ef81fd01122dc45d28bb30cf61182045c1370c7a022c0a682f70fc22d5a045c0af026e1cfc044800307d60bdc043838f0a0e0544282808b10d21494264820907762622292c741125e2d62283ca1d07762d721f5c0af01121f8c470838b15ee257457740af83fa18f4057814c83fb0fac04340af8ed604dc04484b70fc605441c58aeb14120f0453483570d1218543d48a9315ee3514057826b005a07e41238aef059207f43de85a908ca391225fc67314b904de31e8003026e021c1f5835b097e022404383eb096a1bfc388849108c221a40458505906613245c3408b9f820da417b83310d760d24484808a897f000c0448137010e0fac1ad872305ee12d41d884c912320dec50e8bab13ee1e7c44e852b03de1cf209bc14d0cfe04dc4708639011212d437f877d0d2e297209bc137097e133e32582fa897f18f40a681370006192c050838b0f8a28242678a688973176c302861119ae1d0a0a6c38b15d104de04484b50972000c39184bf0662259c0a683eb0fa6195c1ad82f700023f041b486ef0df61c4405487cb0a5614fc09b84c90a0a17fa09bc2f700021c9c09b89b886b719e44a0414d8006022425c84bf05ee00041988fc106d21bbc37d89670c7a0ec426483eb0bfe0d6c00187230cae022425a814d0a56141639e842d0a4a240c15744bf87161f8c25b84bf096a1bfc574867f02a212443e58aeb10d22bb4270850512fe238436f8a9304a60272282c5d915e912e60448087096a000c1c589510dfe11e43028ae915ee24dc3ca8af487332b9c1dd8a0886b719e44b8426d86b6035a130c34b125102f65f18507112902260018723099a022405e87d3073212e205ec089099a000c1f7863911c102262668089017a1324470876d04aa13241c584e8817b022412a8537000602f4130870d1f82182403185610df61bd437786f9086e09b422284590c4909861f7838b15d62ba424981450a5e2bb205ec0890a6e) (ReplayFast.packedGroup 6 0x4a2040c08104e502163bf8175010a169c07f8698810b0c0c2cf87090d1a091435180850cb60d5c00583d3069e02bc37486f1046a0b64418832f0962187c120408586061a8c04c877f051620842cf868d0616021419e864884e7104400440858e12021413986e103890c0e125830284c31c04130433b8e120e043a386fc8603289c08a8b8885eb0e2c57642d39d663ad4120c04d12f1084e08d89d08403063410041c98cfa2b3a0dbc289003506d634e867307d506b61458283005506ae5138a911aa22de20b8c5070e4e2e2429d8bac82db2bc45758aed0092268206fc0df1a45059633c816c829f2a440b28b67002a04962618bc082070c045f140a5977e17741ff80a5177e217c5d185dd0ce2119434b8664814b181431d8958802b0ee45df869705ae00545bc80a5176a0854079c585174500565df82d70d2e19f41dc84c1175a00545c487030b121fe410a85df176a02c62448bba802b13045d68bbf002a073c5da8b970c820ff425e40a5814a2eb41dc82d7016211945d140b18d0606b428085191712040c5d140578162015c5c440a592ba2e8a02bc59d125603cc09c8a9100ae0fec0e480a5084209d45cb87a717461b2c0b887f281632e8c26c80f31522177409280b1029e18ac31d869311ce2f02092c5a30b5e16a45cb8bad0a92253a079c5dd0ce609ec0798b8911fe211c41684df1746119459883630cd606ac5b382d1048103ce13d82ef08fa19cc2ce813901e6217c43186050a4610945d18f81014a06ac20040f385de2e8c1b18b67039200ca04dc513174501be1e08462807b135c38b85890b5a14b44ee837b05fe227444f88a3103a181c2b987350a1e172401e806f0846100a024c52d0b5a162426b89dd05fe2274451881d0ae603cc3ea40159746073c5cb84891776104449581030a262eb400a89e1081a049424289c715f608f429a870517820cec34d8a91077a118a00ac103175a073c5cb84110d16289c00a8477036a084c14689c7013608e422f82f4802b289c0818bad039e2e5c2d7859b09122eec38b892b15f61c1400a8025002207bc25789c70a5608e41fc82f50aba19645df401595f6289c0818bad0a26073c5cb859b09122eec208868b036e232c6778015009232020dbc3bf0e0a1bdc11e8bc10b8a19c45df4103820613045bc4103882615045cb85af08e22f0449581e3152206dc27186b10206135428e8a2705a609d410883f70e0a2bea169c2d3177629045df451d93c210343d789c68a331c0c6a045138b0213045d64509886a1c7c4b445078e4e271a282c5190a3a3eaa281c2171f9a0a520cdc19b048513fe30e85fc83730efc0dc44f58cae1f4c11a44f38ed2199a22dc11b0f1d078e25f81e3036d0c0e3bf830302e9107e20f83d8833f116c0cf44cb8cf622da0dcc5a9037105d6410802b051605d225fc68d0bca0a0c1c041e38dee269c0f144198b523fb43f5425984b23fac3f5434188320d0225cc69b003912d6055869f154d0b2633e82c883c31a1432888ef03c221643ce449f824a1b9224cc7170d4112362d486188293052441444538cfa18d434d845288c719f4229c7cd159d0aae2d681d38b8e1a7c5f140f983a60aac07c42c986961cda11dc2c9047623a215bc2b71c950c6e2d5831a87db16241f6423384fa08ca221c5eb1301107e28483d684ff0ef4340827e85cf162426b87190b5a0b9a19dc40f067600221fcc3bf12c507f633c81fc87db0ebc1bc815285cf0b9c0bd816f08c61cd2173c4d70b921b3c41f816905cd0af6687817b018d07f631d87170d3612e443586b7057a07f21d7c5ad0e32343c3ba908a859308ec70a42c385860b245038e0e85870af415582c31c390c9634e873f07d61e0c19242df85be022a1cfc7010cf217121ccc5db0ea90e5e5088b07077e28d2044c24b01110dee38d89dc86e71a6c3be433b88be1cb2180d08510ed026e04d849884ff09fc119c7010601086e57e8af6841b01fc03d831a84132a4c129841e817b214c44e80bc83ef01fc4f741ef83c60eba094c0990b3e169c094820482a300fc09681ef0ed607dc13b863d099a05420fbc1ef025a00fc1db870d0bd6167c2b581450d0e0b6c1d88917009a21b437a87110a721b9c7e041ef807e07bc0ca8555078614ac2b088330c722f2443641ef825a00fc2f5820903ee18e40f7883283ef17ac0968209007e07bc0a8c12d007e0edc24183b102a2245a0f7c69103ee07ba104c12d007e0edc2f581450e4e04b42f5803f028a20cc33c8639041221b20fbc12b0496035413b85150e9a142c1b5820306220fb41ea41ef8256092c13b80050e9a22ca0a2c12b04961a4404485a7000904b6026803f028a04b41288a930a0504b625b803f049607bc0968fe703ee1fba0f7c233028a00fc1258a930b3e02644d585a7040a043c47087e3041a19e42c481ef07f600241fc849f0d521c4419d821b0f122bb44038af486771c4433c881501521e2443e83770dae1b220a2c4b7007e1b4c01f81450c8608ca180c4791b16251a119c7e3041a05440a641f78f221d120a2c4b7028a07dc01f4145898200fc0a2824b096d086e40a888309fe21f442487110bb61d0c34d8cd68413205434b889883df1f8c10683f90b12205a0bcc453118d051601f803302f21dac1ec87e307f20f0c0a287ab0ce61a0411941d799e640220bcc03f0066)) (q (ReplayFast.packedGroup 6 0x2bba021c069008626e42708097138e05444df88b10a8605fc2f288af00f9010e04b89c702a226fc00989bd011201a4458804d0826010c3e5858b0b1a26d424f89888087025c4e38151137e010c25b409780d2156403480971372004c4de8f9f0e5e0c8c215874d138a1bb44e0834d154e0fec44e884910ee0c844df40978a8a268a044c9c30cee19c40654069802626f427689b700d202244e388791372025c05089bf0d0219e4065c99105f62712050c66f0b5a135c29685c7107a20ec40e8f7909e20fec44b89c11aba270a04bc52d0e062002044c72300fa05444df8069136e004c4de835f13221c44044876b138a18fc46740898e2205444df835f1322006c03489b7002626f446280891102270431b84610cfa1a0c41984c3136902260a889bf06be264400989bd136e14e4034870309da26e41d7867710d901a603489bf011205444e340898e7e26dc381801309da26f443c89b90a5a15443b381530dde0fb40878333134101a64db8013137a010c4d08379096e271c4eb87670ef626e2021c01306be26441e083b9131200cc4d94013801a004c2fa89c680630bdc10b861b01fe0222014c7011f5e12840c982750a361f6a009c0130eda01a401f8429003623143fe8275080e120c06286ff001a26244c883df0c91004e391807d001b00342a580b3001a152c2a4870d0eda01a41c7892b002600a47e086fb0dea1bbc1b481db093a08c40214029801a152c3b68549071e24ac00980690ffa23142138029019e244a014c0fd04162184018878480270ccc198836b0b9a076c3fe898b050e05f44968648801b003406580a100260ccc22081d4802701a42fa807f071e2e5c0148b89074e206c41380a10a561db400988bb012e05cc0b780d900861ff402786490d7203941e680f70572380a072c52b06262d9c3e18ba28087010c23940d988da23941eb40979712135c1d98096814300a4065815d071e01a42fa807f0a622e2408880a105f60d7c5e08bb50c763a9c48986dd1245028603485f500fe0e3c5cb802917120e9c41285b70222164429880cb02ba130405040cd976a2efc1798bc0814301fc54883c101422de40d5808d02de396a014c0cb02ba00343b68553005204ec4bd80cd02b60a7c7e088c5019f0ae416788fa819b00a40c38177031237c46fd8249001e079c15c8231053a37ca065c38f0bea1eba006c5f5001a02ce25b87ae801b02cc014800d02ee02cc06585530bea04ec4bd896f02b5032e2ca855303be071c09d897b02b502ce006816f02d217d4034807f071e2eec5cb8b890b220e9c41285b7016613341af8bc103fa2ed2059ca91078213040d5400d871e17d4034872102ba243c006853100fe11bc5cb8b8909ae0e9c40d8827012f14442d78ba2801b0034014c7790c2500362a9813b046225ec014824309561f24134800c80ff0e3c513407b871229a2034c19500c20ce43fd82510aaa1db403d859901de115c03483c7019e0b6c42e822b040a0c4418a80f1012e11042fa807f0de213d485d861e80ff1d440d782bb00fb12dc4e3407b8182033406581e680e3289434d8a2080d705840d1404797860a6435b404585ee085c10880ff1b05010600b8263047e262c00bc0170f7e179465b802f05460aba00bc4471242000c43c8979005e010400b85b100890106020802f0176149c4e58070808b01140238e51057e3c82023c2cd05823862022cf4d1c6e0b1c78c4041805e1a3441088650bc20cdc157402f90f201144908003008e00bc03f807b00821a3418e4041801e01ec03f87cf05e22372017c047008a24840018879089e0e0c1c3802f10b6178c035807d0dd61bdc80180af0022073402083f3036214a2020c0410d4e03d45dd406b90f201142278383005e248442d804100062eec023854f00d60ab40aa888d07e61a9c07a40af8e9616ac1ec833906b901f607380e50b55011e022899d0f7e10fc20b8451111a011c08d815509a2400a023c045133a105c22887bf087e22342198685196e2484001887900fa01fc00f807b01660c74023826f01b2080407c88cc808b02bc0948045025a046c2278888825b02bc10f8881008a197409640af889e087c44080af008a008409682890d561be43eb8000825b0084487828e815f02bc09480450236084c2b7839d088a01b42a7874f0e9604b445584d2825b12b405d8521039a16aa07ac97901e904a622780af02aa00942a7804501b61aac222888c8217016c57b40f581d218d45e040e99ea63a147b1848116f1036e013801f004a10e2057c04501d2400a023c38707ce105c02380b3023502661d687a48113050409f804f05ed021630680f481031c0433c848a801704b41f740098132167c040808501b6002c14585fb001212a4044824b049e09141a780cf0cb60b840eb82070216009c1fa80ae8217002c04285fb1309022600580850bf60024141828b01b6169c34c80ff02160224057c45510a1022600580810d3202142fd800908b212a422a84c501120d3c11481a681131a6432d846b07a9002e06d80810b3e02643468a6d0682002c2d3869901fe02bc044845a81b7020420540af8b4e1a6407f80990b3e1a3406d400b8d1a1c24125800b0de61ba437886f502ce1e647e0833b004a20441034085810202642cf868d07c220843bf8175060602140088341115a0e1c07881c507a2) (q (ReplayFast.packedGroup 6 0x11ea017c92b01c601045c44017801a2ed40b180b3076e2e2400b8bc1005e1304020c0a501f100be4958163016604d4009800d076e005c32b842f176a110c5c48701175a05c42768097172e1c7c22a81f0802f004c325835715262bfc5dd8061046e0f0c5d18bad09da05c42d48498801b058c059835f002e00343288647178200bc5dd40318e0620dc1ca87f4805f1a6c0b1800d0c561db45488ba30cfa072443488671ef22f8c2d185af01262e5c03f84c7078220dc5c44017975a058c05980170b1a00c42764017802e2f04017867b02c6004c315864717761c5c34d8fd70b522e8a017c163002e2f04059802f0e06058c0098b791712191c1db81cf177601fc25a8b96805f058c00b8bc1005e004c315864712ee058c059835f152201bc020402f82c6005c5e080b306be00bc315864717761a6c2318a90805f058c009401782c61944009c013002e0ec45d6801307d200bc2ac84ec805f004c00b85510e3a2e3437787670b6a010c0178045150e0ef41e083b915e228745ae832b02ba0ccc4b387fd173216cc32485af112607b433640458b6a01145d3402f8026005c2da8ba7008600bc022c2fb175607f45d280c5008900be009801700862a1c017804587122bc2017c5510e3a2e341f4852b0dd61bbc1998559021e2dfc06386810d062e944928b6e802f00bc00b8069008616d42a8876707d21c7429580450e02013c195855904ea01c403a82fb00f6025c5c18019170d01d6038804f005e1d9c1f485590aa21c7437783330b6a010c0348017008a1c042958707087601d403b80cb033201ec04b83af07722d6203dcb9103fa2e5203bc017005e0fa402785590aa21bbc21d8333021e010c03480450a561c7437485b50e6601dc5c88b6b16f618c427b4077808601a401785510e3a0fa42958013002e0114380804f0ab201c403a86ef08761d9c04b83af077200cc5ac40759506025c5404071809e00bc3b3832b0ffa0fa42ac85b512ce004c0218069002e01142a8871d0dde1ba4340867900e201d417d89510e6610ea03ac679172a16b431885b311e1013e0218069002e00bc02285510e3a1ba43b3804f0cf201dc17d8075172901de340807b008501d633c82fb0c2e2be403a8077170d01c654582fb1771013e021802f0aa21c74077804300d2005c01780450e020fa4295804f012e0e24575404f811200ba022c3e90aa21c745c7804515e601dc2ac8b80808b154438e8b8f07d214ac37783330ab2043c5c08735103a03aa017c017005e0544214402f802e2ed40178bbb0bb601a4021801303fa18c45e082fb15221a0413d8947078201061dc807f00662d9a017c017176a1c044958069008603c45df8673005e2f043b582fb152201045cb871f086a07541998fc1009e24ec462850c808314d41d782e707820102017cbbf01e201a40218697005e03d40138049047201065c48031876e01fa017c6b3125603c45df8017176a18ec03482f3152200bc44d85dd0ce61c7c21a81d506663f04087875704ea077440585290be214ac2a185a3109e2e2436a8466805f1a5c38680131bca00bc38f843514c6179c0ea86230dee04d47e090e9203e230c425402f8d2e01a4021815d01ea256c11b80278a6a16b42b44017802e130c03880c50b7a005c1ac836b06660364009877f12420a3414283a902e20f3c0228517008601fc11c80ad091201a401380f50b5a02ac050883d1712170c41b402788221224353877f0d16004c017802702860b4c026817312f23832013c88f098a0d743318934802f036403880c50b7a010c00980f901ee07ec0178041002e220414280fd02e202b401386af06fe0b54057402780e2036407c80f7002603142de81fb01fa05c400b8285051a01044408043066600c411b80af0d0a134415380270246095c7dd82250f1a13aa057c38f17762f0431a84b8806301c419980d901f203dc00b8285015a03142de81fb01fa0a340208881005e010c00981430336192405780b70176149c018813705ca1d2c02683e301fd00c603880c5002600cc03880d901f203dc06285bd03f603f401840b7866603142de81fb01fa005c142828d0ed60a9c09b8123006102be2de88710d0a0d1c15381230b4102b606280af06661d5c3b9820b015a0f52057c0c50b7a1be41b586af02b20be405b8223015e0e7207fc4f9177d03f600b82850a8622ba07bc0d900e203142de80690086004c0e5815d01ea16b407b8535081a104c03f82390d420f0c07e813b024e046c477839d0e96249c438841e81fb0ccc198836b0fcd03de07a81710ace03dc087816902f60cc40be8eaf051a1e0207cc48316f103de1c78a9117121a0c17380c681eb0e3c5cb40d980e2031403485b50aa21d9c1f4832110f21bbc375852b0666249427380cb821e15ec072815308322e2a038c0690086032c07885b50aa21d9c1f4832110f21bac387852b089608f41c1839d030603643a7868d046e08e44a683dd07b21e6c1a483c3144a01c418340f18166010a06cc0d901ca0b9c077c38915d903965c38b8305562dea06cc0cf07122ba43688af8819f1c0c3828aea81971a2c0218411073a1bac2a880b28143070c0268cf680ef14ec2d68719147201dc40e816f0f7101de03b8a38812f0b9c15e4069802613b42c6858100d206fc044c55907d101a60218723071a01fc0a88429081a) (ReplayFast.packedGroup 6 0xdc376844d028d029e1a58760806f024c52a8037163e029c1908b44814f295401b80ab16222bc405385ad0ece3e7c3158fdf0e1e19fc32a8b4d04363f5a055c03714aa024c58f876709663f7a01bc0a701261d9c7ef870f0dda29547cf83430caa194c13a80371ffe2dfc6218c3b0b5a02aa01bca5516e629545d3858b0ece3e7c32986551fbe1bbc199834314aa259c05380930c56096c2d68bb9175e185c5c1813302ba27043fe8535008a0ac401b40ab88ce3102053c76714aa096c5c840938ece3e7c3158fdf0e1e295412d809316560d0c32a865304ea31a462f8c670bda0182049c0230ece3e7c3158a5509ae01bc1a186550ca609d404780931922326c26088550146304a049c76714aa3e7c3298baf0ece29547cf862b00460d0c13a8fdf09ae1c3c33c80930146241442480611821028e1ff811700e9024e3b38a551f3e18ac011834304ea3f7c04784c10126224464740938e1e1d9c4248061191d023e39a881d107a162429685ad0c0217241e1823703d101be52a8af480d709543b38f9f04b611644634027854a272c1eb40238ece096c68a806b00de023c0138093022a2864512802309da029c50e40239a2a009c0358093022a28943b3825b1432023c7ef86ef021e0ccc7cf80230ca6028a011c02309822852049c027011e01bc0358d150ece3e7c12d8b7b170e285c1df80a5012602ac260840881571c1413e8164814b13b45bf839f0127194c5c0402780de34543b3810f14aa096c2aa802709da024c5bd8b7f136e14d4072409380de1554276810f1a2a009c047806b0ece096c08989b9015626f2047c06f00d634540878a55170604540898a21004e2702037c06b0e0a345408787671fbe1bb452a825b011e264c2778351094e0fec0378b9114422dcc5dc8ba7173a0efc33d87df0b9501be3b38fdf0dda043c277899306a2023c0358d150e1e3e7c12d809307f6129c382806f172a28945bb84bb17420efc26d8f91177901be315806f16d616b4081865316e101be34d87050cf60dcc0dc8fd680d734543b38fdf0dde043c1998f9f0c561c3c3768a5504b62bd457c869b00d6264c2778ae9043a1742035ca550ece3f7c377810f06662bd468a8af90d36096c5768f9f0c561c3c0678aeb014a16443298af3055201bc01189dd14d22ba40338af0804f1d9c7ef86ef04b6009c125843707ba068c035833901ce1e441178011023a0d7434c830d041d02ae089810f014e2714013824b07860bf40d140a78b5a14b40e940a58ece3f7c377833314aa3e7c12d8aeb15da282457a84d70aaa2bc42d6852d0caa2be434d82ff029205b2051caf3022a287a035c76700d60f62050c60900c60ce40e0409d8eda03ea04dc4e112d1024e04583891379022e0458bad06422e940498bab09921fa43b38af1174e025613e80188127022c6c98bac811713243f1408992861b7c810809c81072a240a88a9081030bd45cb407f848e208a03ec6850e121fb203dc52d06f501de20981e280eb163c04540738b0620aa038c4690b7901a64708b5480c319c4187405f8b06030a02ec8a907b9015e33d82ea80a70a344c7404f8b1e2362022c8f711f5010e2a180d680831cac2b180a30bad00be2f880298b2607aa013c7670fb90036439800c80470ffc2ed862d10ee017442480bc803b162c039401786022bea00ac0b300f9003600e807c800b00344e38afb000a2ed41af801515f600344e383670a2a0bdc10b8285019100561af8a9112562d9c00b83331f8204bc08f8285002a0a9c5e0401786be2a445b3892b0d5e00545e0400595f600340028a91001a271c57d802716ce085c1b3801703e62efc33985dd144e3f945c48591021e0bdc13a8219014e1c340118b7909822eb444382d10052211c40d85f10e6a18ac3188b97094a2eea014c6731ef2137c08c86bf1776133c5e040238ce61ce447f82df108e135c7bc84df172e008c08c8bba804f005c5138391077613245c48591004e2de433f83ff005e2f0431d8028805f2a4c57f8209048e094c43a829a804f13040928bad144e16441dd8081105a0d6c5d140178bd61a4413a81070bd62f0431d8017028a03cc5bc4017805e04ac2f58145049609dc5bc850b07fe020c24340058bd6271c17780170afe009c0208a2702561a4412688b3000901062c9859116f2017c5c44027975a13b42c68053144d005e4e380170c620b2c5dd8027012a289a013c68104f60bbc38085eb03a20f047c282d1177e0b5c0808b66802f271c0138017144d00be2648b88802f0f0413d8016804f09ec095821716ce0ee400bc16b177d00360b180b30e1a00340098bb50e02005c5488681003a014c5c48027019a1dac3258bbb139e13ec0178b7906ea2d9c1dc847a805f015c5df4027829e163c07c401d801a2ed400b8a9100fe00745e0826116f2026c1798bbe803b005c548807f078200345da86810e02058c009864b1776273c27d84cd175a163423d401782c6005c00e84cd0791007600b807f001a2ed40b180130c5602cc5e08657005e2eb42c6823900822e2400e8b79039e2e5c0138bbe803b2eb40b1801d0a5614d45df826d172d007611c801d0d2e2efa020c01700fe058c059800d176a2f040178bad0472044429d8bad04b22e8a017c6790e02004c315892b0e1a1db40718b890b2200bc3478597177e20e405a8b670776)))) (q (q (ReplayFast.packedGroup 6 0xd62028543005e06a401180351fce073c0438037003224aa01bc4051fce11d201ac4e112fe3f9c0e784210e9e106c4aa805907560cfc1e582e3101a00aa011c543005e06a4202841309c225fc7f380070e16008c38f815f0ebe3eac0aa802b1f6201542dc80351011008e2268022806b04cc1b682948047150c01781a9082613844bf8fe7039e00d4210874f004627fc28f81050dde0ccc14a850304ca408419688d4804720242a181a909c225fc7f385b9018221d41c282951392008a01ac543005e06a4202841309c225fc7f38007039e1c2c0908133010a1bbc14a8265006a065c016803706720c6a01bc4e5079500d6209813309c2150c01781210c1a1c2c00380850dde073c01a8521034e0e9401c85d311ce206201ac133082613844bf829504ca04842a1802f035210147f38007039e1c2c0c58505119213941078089116a2062017c543087e00bc1128344805f00bc21f843d082613844bf8405006a00dc012826704c6099446483b5065a192201bc4e112fe1e5a01ac021017e0f2c3b28294805f10fc21e8435005e008405f82a1055d00be0e78fe7086200bc018840509c225fc194803503de04c4015874f02aa043404c8954806b13844bf84050652009417188c9076900c6810832d00760a6c18b402f887e150c03f40078a86073c27087390e8e1ba437886f50e921ffc39887f100a210145f0800710ea408c0178fe7037a00d43dd8955063e200c1358030806b2f8400387390ee2098c1968031806a10fc0d4402f8a861ce40e787490fe22f84003801910ea1ba427086f50de21cc4806850901361dbc21e843f11ce13d2014c43f08a20a5a013c5e3101d008e13382651a1a3f3200cc7671f3e1954013834304ea00dc3b3802900321a6c7cf8653004618ac7ef86ed04b62e3c0178ba5154e023c4508b810f0e3ffc4ec8b70805f009c1a18275006e1d9c01480191f3e194c12d8b8f0d363f7c52a890f0c561c3c2aa806b143e26fc01780410eb500be44e88a1103a1e1c1d381c91702038c5444027804e1d9c7cf802f0ca62bca017c02903fa00da014c7671f3e011c018803d006e008c3b38f9f0c563f7c3768a5504b6176c022806d121e0d0c0ae82750ffa00a43e08bab0aaa00bc5c384c109ae013c5bb402f944a17ac0718fff127a2a3c45e802f16ed00a6036834304ea29544878045006e176c2f5803100461d9c7cf862b1fbe1bb44f88555131a01844ed859501c63ffc02e841d133e274c11b85f1078200a2030c031008a27c401b85db007a008c3b38f9f0c56135c02784c113a501160138af9007a295401885ad0b7e008c3b38fdf0dde096c4b383430666057404787fd138a01845c382b5008a04e411382b6806300f401b80230ece3e7c3158fdf00da0d0c264806b00ce09d4276806f0992023c0188c4680df01ac5d5406d804e2be2033c03d00461d9c7cf84c900ce194c0478c3c80cf1d9c7cf806b0ca6322a01ec76704b62e52018c6ef02d60c941c9402780ce01ac01380311a2a2e1c3b3825b172a00f40118fdf0dda028c0488baa804f019c68a803d006200dc01187671f3e18ac7ef86ef0dda295412d814706a225b442680a3097616cc329802700de1124036819707ba0f641e1833906ba022c22f8b9517662e8413e861702963da2045c3c30e0a0dc438786ef12ae13944f38933175619145d0406f86e208ec13a829100f213944998bb316ca1e841be40679a2a00c41c489c480c32e544e28535175500f63b38f9f0caa00f401887671f3e011e3298bb2807b00c468a876704b62e541fd80370be6211c7bc8bbd0d3a27745d5838900d62712018c0310ece3e7c329803d071226fa020c5af173500f63b380371f3e010434d83fb0c5619e443b884710923de4434804680631d9c7cf86530082019c03583fb0e0a00dc3b3825b00c2022c01883bf03fa287a018c4ed0ece3f7c7cf80370d3618ac38787b100de029450f803d0061022e34d83fb0e0a103c04585ad0206287c5b883bf0995019e3b38f9f04b6092c0bc4061812a2e3a020c0370ece3e7c12d8653008207f45c7404180821d9c7ef86ed1f3e008c01b86530e0a00f403083bf06ee006450f8555109a2e943bd8b8080c300dc34d87671f3e18ac7ef870f012615fc030403d8d361bb433c867b16e23ffc0338b81007a2e92049c0370d361d9c7cf862b1fbe1c3c37486ed069a06041f8866f00c2028c2aa840880831d9c7ef86ed1f3e18ac01b86530d361c141b8825b0f8a00645448389077a118c4df857f01460954020406f943e2a245c0859108c501863fa8491072900de3b38f9f0ca61d9c7ef86ed00c201bc0518037004629547cf80930c5609fc5d740a38afe0d34276409380c200dc3b38f9f0c563f7c3878a5504b62e445d78ba7151616b413e8bb71122119c4238bb91ef2126c57f406f8ece1b12030c7671fbe1bb409e80610ece29547cf86551771018652a80610cf619f45b98a550ece3f7c0338a8a80c31d9c7cf865300c229545c140618aaa00dc01187671f3e18ac7ef8a5504b6024c037855500c2293c26b8233077a28040338a3d06ee028a049ca55175d01be2c8858314a501861df8232806f1d9c7cf862b14aa024c03783430ca609d401b8c3b00c222446204061806e295404987671f3e1954621862b1fbe1c3c4248061188100de3b38f9f1fbe) (ReplayFast.packedGroup 6 0x3457d40018052000400b8723001e01a400f814d001218fc00389a100061db412a84e880072bac504859315e214e424640018016007c0018275029a005c391800f00d21bfc0048a09000e268447183f714d2000403b802a803f005c005848915ea1c8c007810b00d1003e00580170012282400389a111c6194426681e105f62bc42768aeb14d214e426183c10e220534341804d0151002600b80071342007c578800f15f6092c00589e115d6002432887110ed62a4c3718a6900fa0534341825d009a1182004c017003e2bc40078afb000e268400589e115d614e40e888df00d2002432380208013005c0078afb0c7e007c57880071342002c4f08aeb0a72074446f8d3d15ea1ca4441801d0f0e053400482c914d1008631f801715e2002c00385e10912008c0a6801d0e522064387849307ca215a007c017000e003a00bc38b002d007e00386d31341005e00b8389001a2f7c00989c10caa194c4e281fd137d005e0128bc1177e007c5488017175a00bc0108bbb006200b45f140318c6a1a5c338889f114218443c38945074100be346802e804300945e08bbf004200be5da827d0c760e6a010c371004a2f0400b8021175a2efc34b801f1522247c3078365171202041fd807a805b16a4014402180422eb2012c01f15222bfc3d682fb099e0f0c3288bbb176a09f40da8bbe803f005c5d68ba30b020e244e3801f17821dac382802504960f641e1802d16ce0d841d18bbe805b0bbc0194025802e0e244e3801f17821dac49580250e7200b45da81e103c900b63828017175a2e8c2c083bd003e2f045df8a2704f205ac16586db09862de2012ca27002e2eb45d1858116ce06cc0688bbe803f005c5d6801f00431604014401f802e0d2c33e8279077a0bbc382847b03b20c24010863b0c6a2ed45dd848916f202345138bbf0066007a010c7050cfa0ef413c849110d2015c5bc8463177e00940588020802f00b4513802f171216441b88017099a2f041df8389138e1c142608b790cf6146441b847903b2227440f80311522018c5d183c309b201cc03a83fb176a1a341b28bc3177500c613c80a6805f24ac1c48293138d00b61c486d3138d00ae006808100521bfc1c5800b0fc614cc47185a5005601a40f0865105f62bac2618a69029a1a0c23f805f04ba00cc504402b8c7e0d4a008c01101b500a60148ba100562e8c0168b9b03fa2f7c5ce402d80562e8c0068653002500ae0148ba1122a1bfc1c58151071e18fc5778b9b1376132400d81b716fa09d41468285150a036c1a582f9023600ac3238b9d0d360724435886710fe3de440a875d0a720f0c0318b98805724541ac839d16da1d2c36d8277143500a648a802917460e2c0a8838f15de2e6c4dd801b00a60a3406d40298caa1d640094027842e4082012c695177d008e0328002804305ac5da401f858a2d9c1828a90802b006c142828d0ca20a9c06d8012801f00642b289a0801b159400c40078712058c00a80130c9a19543298af515f207f45794001801a00040038014801b0034003854309c21c740dd874d084225a421e83228003001c007801f0eca1374000400f801e0a0400684050db20e12007c00d082a10140038983121e0cd40038983121e003420286d9000e0084007400d8fe20034003874d07ba03b427f400d801a001c02185410a86073c0c2801906ae0d54011865710e60052007c543027617347e0400d801e25840e78087000e010c3a985410a8600641ab8355001a195c360802392e61172007c7f10e9e25840e7800700860c6418f82e9005a0b0a003c1cf09c23f9c4bf80070fe21d4c1e2874f1a8a003c106802304be12fc1b6874d0e9e009406e8d2301be0f6a012c31f0f7607e41ed40238e9e10b4013807903fe0c7a007c00f086a10c421684e112fe073c7f380e10a86001c3a98d4502420f142a0801906ae149c011804d004a00043f28d0512720f0c0fa88e0804b021c0d6800a804724ac12f84bf12f2195c3e980e8801f073c2a180070ea6351409087f10e9a13841e2854112fe3f9c0078157020a3efc0c6845d0d9a1edc06084ad026e063c4ab802e801f073c00385430a82148425683570f6d001e20984e112fe3f9c0038543039e008c0148087003213244988031072e161c007802b004a00d43a7895504e217a401b87a913ca250a01ac035084100de1688036806b073c7f384e112fe00a401884130046021c2a18019099224c41cb800f005600942c383fb000e2bfc01a82d104e217a401bcbb5177e25e410a403595fe021c00c83970b0e25543a583d91f7e202c5dd87d3092a2ed2015c02b03dd003e031800e80571d3c01589548063150c00c8fe7039e00a40438023080a104c1fd84e112fe341418984a30652041416882e309ca202c40288450f5213cc4bc87d3091e2efa015c74f115a0bb405c84968053008c202841309c225fc01484a304ca132414a4029800e008c018840509c225fc2a1870b006a3eac015813102aa00a40d240359fce150c01a8155024221bc116902b13fe088421f81a0806b1c740e78fe7004600c413a8405082613844bf802b0502002c49883970e3e1c745dd8fe7039e161c20983fb07322ed2018c54309c2341402a880b0001003e469800f03ee0acc49f898712ea0d2416e402f80560ca44b540239fce150c0e7802f0352008c01a88750061)) (q (ReplayFast.packedGroup 4 0x141c78001000e002400584c902a2287c5d9891b028a09dc31f8b710eda0c9c5d2801d1029002e0058001002e000c002801b051a06dc003800d0256092c13b850b0096027c01383d4801b005c00180050002001c02684c9036e002451289fb142e0d2c511809d1a3e0dba005c0170006001400080710012001c244801106b2002c5108a2500b6288a005c12b0a2a0354125859f033e080c11481088013001c00b8003000a0004264800909da002c00d81b7050a09d4026800d0af6003c5408a8f150e14e427e8619151616b411f8a82801f1c4427686ff078202a4363873d07ee114c11f8b72801b0134244871109da00341e0800f170e2eac5de8bff08c1003e37f834b0cfa114c0ce8bb6801b2a3c545805b1519002e0008007099200240018017000a074401f832717662e9431f881510f63de45d8869712ca00a2004c017000600140e8803f0002001c0048bb30c7e02745d84009836e0282003c017000600141c781511066004c21486471382016c4e140038006003400986550c9a27145dc8fe300322e542af855917562e1c024869d1779000e0068fe317be0064009852b0abe1564329800303fa001c4df4003800613b45d789c117222e9c5c18679012d001e0fe869b171e2e940248b8080071c043818b808003005c00389a10002) (q (ReplayFast.packedGroup 2 0x287c00584c1064e2e9401484d90f1606445af400b802e000c00281510002001c3b5838f137e002450f86ff010e2dc413a800d0016034c30483df0105003600b8003009a0012005c151174a13241938b710ed6002450f891d0dfe205443e881301062bfc5498209067e091c3924009828a09da003c0170006) (ReplayFast.packedGroup 1 0x2e00040018005000e002403880148013001c00b8003000a0e3c00081510ed626fc2648b810012)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34958 : (runProg 6 (evenMask 217) (s34958,get4 s34958 0) p34958).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H4_R1_H1_R1_H2_R1_H3_R1_H1_R1.H2 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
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
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z493 := (m.sepC 10 (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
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
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z661 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z685 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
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
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1073 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1448 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1450 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1677 := (m.upC 32 0 [36, 40, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1888 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1930 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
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
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2306 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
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
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2455 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2458 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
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
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2723 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3080 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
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
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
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
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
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
  have Z3914 := (m.poolC true [26] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4105 := (m.poolC true [13, 52] [2] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4352 := (m.poolC true [26, 50] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4390 := (m.poolC true [28, 44] [2] 1 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4622 := (m.poolC true [44, 47] [2] 1 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4656 := (m.poolC true [47, 50] [4] 0 1 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4680 := (m.poolC true [49, 52] [4] 0 1 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [11, 26, 50] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5878 := (m.poolC false [5] [57, 60] 0 1 (by decide))
  have Z5886 := (m.poolC false [10] [57, 60] 0 1 (by decide))
  have Z5898 := (m.poolC false [17] [57, 60] 0 1 (by decide))
  have Z5906 := (m.poolC false [20] [57, 60] 0 1 (by decide))
  have Z5910 := (m.poolC false [23] [57, 60] 0 1 (by decide))
  have Z5918 := (m.poolC false [30] [57, 60] 0 1 (by decide))
  have Z5930 := (m.poolC false [36] [57, 60] 0 1 (by decide))
  have Z5942 := (m.poolC false [46] [57, 60] 0 1 (by decide))
  have Z5950 := (m.poolC false [54] [57, 60] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 15] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6005 := (m.poolC false [3, 36] [57] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 9] [60] 0 1 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 15] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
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
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6160 := (m.poolC false [9, 46] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6176 := (m.poolC false [10, 15] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6200 := (m.poolC false [10, 30] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6210 := (m.poolC false [10, 36] [57] 1 0 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6220 := (m.poolC false [10, 43] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6228 := (m.poolC false [10, 51] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6236 := (m.poolC false [12, 15] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6245 := (m.poolC false [12, 20] [57] 0 0 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6280 := (m.poolC false [12, 43] [60] 0 1 (by decide))
  have Z6281 := (m.poolC false [12, 46] [57] 0 0 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6288 := (m.poolC false [12, 51] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6296 := (m.poolC false [15, 17] [60] 0 1 (by decide))
  have Z6300 := (m.poolC false [15, 18] [60] 0 1 (by decide))
  have Z6304 := (m.poolC false [15, 20] [60] 0 1 (by decide))
  have Z6308 := (m.poolC false [15, 23] [60] 0 1 (by decide))
  have Z6316 := (m.poolC false [15, 30] [60] 0 1 (by decide))
  have Z6320 := (m.poolC false [15, 33] [60] 0 1 (by decide))
  have Z6324 := (m.poolC false [15, 34] [60] 0 1 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6328 := (m.poolC false [15, 36] [60] 0 1 (by decide))
  have Z6336 := (m.poolC false [15, 43] [60] 0 1 (by decide))
  have Z6340 := (m.poolC false [15, 46] [60] 0 1 (by decide))
  have Z6344 := (m.poolC false [15, 51] [60] 0 1 (by decide))
  have Z6348 := (m.poolC false [15, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6392 := (m.poolC false [17, 46] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6420 := (m.poolC false [18, 33] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6436 := (m.poolC false [18, 43] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6444 := (m.poolC false [18, 51] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6464 := (m.poolC false [20, 33] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6480 := (m.poolC false [20, 43] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6488 := (m.poolC false [20, 51] [60] 0 1 (by decide))
  have Z6489 := (m.poolC false [20, 54] [57] 0 0 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6520 := (m.poolC false [23, 43] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6528 := (m.poolC false [23, 51] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6588 := (m.poolC false [30, 43] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6596 := (m.poolC false [30, 51] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6608 := (m.poolC false [33, 36] [60] 0 1 (by decide))
  have Z6620 := (m.poolC false [33, 46] [60] 0 1 (by decide))
  have Z6628 := (m.poolC false [33, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6640 := (m.poolC false [34, 43] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6648 := (m.poolC false [34, 51] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6660 := (m.poolC false [36, 43] [60] 0 1 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6668 := (m.poolC false [36, 51] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6700 := (m.poolC false [43, 54] [60] 0 1 (by decide))
  have Z6704 := (m.poolC false [46, 51] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6712 := (m.poolC false [51, 54] [60] 0 1 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [9, 30, 36] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [9, 36, 46] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [10, 15, 36] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [10, 17, 36] [] 0 0 (by decide))
  have Z7221 := (m.poolC false [10, 18, 36] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [10, 30, 36] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [10, 36, 46] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [12, 18, 43] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7387 := (m.poolC false [12, 36, 54] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [12, 46, 54] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [12, 51, 54] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [15, 30, 36] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [15, 34, 36] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [15, 36, 46] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [17, 18, 36] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [17, 36, 46] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [17, 36, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [18, 36, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [36, 46, 54] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h20 h27 h28 h63 h64 h84 h91 h94 h96 h100 h104 h109 h117 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u104 := posOk (f:=f) (i:=104) ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mpr h104)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u32 := (R u96 Z1606 96)
  have u36 := (R u100 Z1818 100)
  have u40 := (R u104 Z2030 104)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s34958 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3633,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R Z699 u94 94),Z4932,(R Z699 u94 94),(R Z699 u94 94)⟩,⟨(R Z1734 u36 36),(R Z5729 u109 109),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨Z2608,Z6775,Z2608,Z2608⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3861,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z895,(R (R Z5212 u27 27) u91 91),Z895,Z895⟩,⟨Z1931,(R (R Z5832 u109 109) u117 117),Z1931,Z1931⟩,⟨(R u62 Z2790 62),Z7024,(R u62 Z2790 62),(R u62 Z2790 62)⟩⟩,⟨⟨(R u65 Z421 65),(R (R Z4314 u27 27) u91 91),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1087,Z5333,Z1087,Z1087⟩,⟨Z2187,Z6108,Z2187,Z2187⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7477,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩,⟨⟨(R u28 Z562 28),Z4704,(R u28 Z562 28),(R u28 Z562 28)⟩,⟨(R (R Z1336 u92 92) u94 94),(R (R Z5467 u27 27) u91 91),(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u62 Z2351 62),Z6420,(R u62 Z2351 62),(R u62 Z2351 62)⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3712,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u71 Z733 71),(R (R Z4961 u27 27) u91 91),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1765,(R Z5757 u117 117),Z1765,Z1765⟩,⟨Z2661,Z6812,Z2661,Z2661⟩⟩,⟨⟨Z297,Z3884,Z297,Z297⟩,⟨(R Z966 u84 84),Z5258,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R u7 Z1993 7),(R Z5858 u117 117),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u63 Z2840 63),Z7101,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z470,(R (R Z4352 u27 27) u91 91),Z470,Z470⟩,⟨Z1129,(R Z5378 u117 117),Z1129,Z1129⟩,⟨Z2237,Z6188,Z2237,Z2237⟩,⟨(R (R Z3069 u91 91) u127 127),Z7566,(R (R Z3069 u91 91) u127 127),(R (R Z3069 u91 91) u127 127)⟩⟩,⟨⟨Z594,(R (R Z4784 u27 27) u91 91),Z594,Z594⟩,⟨Z1464,(R (R (R Z5485 u27 27) u91 91) u109 109),Z1464,Z1464⟩,⟨(R Z2396 u109 109),Z6488,(R Z2396 u109 109),(R Z2396 u109 109)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3761,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z781 u32 32),(R Z5013 u109 109),(R Z781 u32 32),(R Z781 u32 32)⟩,⟨(R u104 (R u100 Z1849 100) 104),(R Z5779 u117 117),(R u104 (R u100 Z1849 100) 104),(R u104 (R u100 Z1849 100) 104)⟩,⟨(R Z2687 u36 36),Z6867,(R Z2687 u36 36),(R Z2687 u36 36)⟩⟩,⟨⟨(R u71 Z326 71),Z4042,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u20 Z983 20),(R Z5281 u117 117),(R u20 Z983 20),(R u20 Z983 20)⟩,⟨(R u104 (R u100 Z2067 100) 104),Z5960,(R u104 (R u100 Z2067 100) 104),(R u104 (R u100 Z2067 100) 104)⟩,⟨Z2911,Z7280,Z2911,Z2911⟩⟩,⟨⟨Z489,Z4554,Z489,Z489⟩,⟨(R u71 Z1171 71),Z5400,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2269,Z6260,Z2269,Z2269⟩,⟨(R u62 Z3193 62),Z7641,(R u62 Z3193 62),(R u62 Z3193 62)⟩⟩,⟨⟨Z626,(R (R Z4808 u27 27) u91 91),Z626,Z626⟩,⟨(R u62 Z1520 62),(R (R Z5506 u27 27) u91 91),(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨Z2455,Z6608,Z2455,Z2455⟩,Z3447⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3806,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u1 Z830 1),Z5040,(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1873,(R Z5803 u117 117),Z1873,Z1873⟩,⟨Z2735,Z6920,Z2735,Z2735⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4254 u27 27) u91 91),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1051,(R Z5307 u117 117),Z1051,Z1051⟩,⟨(R u121 Z2112 121),Z6024,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u121 Z2950 121),Z7342,(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨(R Z545 u91 91),(R Z4638 u109 109),(R Z545 u91 91),(R Z545 u91 91)⟩,⟨(R u57 Z1242 57),(R (R Z5426 u27 27) u91 91),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2286 100),Z6326,(R u100 Z2286 100),(R u100 Z2286 100)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7841,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z663,(R Z4872 u117 117),Z663,Z663⟩,⟨(R u1 Z1663 1),Z5578,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 Z2535 121),Z6704,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3531⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3647,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z704 u94 94),(R (R Z4937 u27 27) u91 91),(R Z704 u94 94),(R Z704 u94 94)⟩,⟨Z1743,Z5736,Z1743,Z1743⟩,⟨Z2613,Z6790,Z2613,Z2613⟩⟩,⟨⟨Z264,Z3868,Z264,Z264⟩,⟨Z908,(R (R Z5216 u27 27) u91 91),Z908,Z908⟩,⟨(R u104 Z1951 104),(R Z5839 u117 117),(R u104 Z1951 104),(R u104 Z1951 104)⟩,⟨(R u126 Z2813 126),Z7047,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z430 65),(R (R Z4330 u27 27) u91 91),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1102,Z5363,Z1102,Z1102⟩,⟨Z2196,Z6124,Z2196,Z2196⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7490,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u28 Z566 28),(R (R Z4736 u27 27) u91 91),(R u28 Z566 28),(R u28 Z566 28)⟩,⟨(R u28 (R u20 Z1408 20) 28),(R (R Z5471 u27 27) u91 91),(R u28 (R u20 Z1408 20) 28),(R u28 (R u20 Z1408 20) 28)⟩,⟨(R u62 Z2360 62),Z6436,(R u62 Z2360 62),(R u62 Z2360 62)⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3719,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u71 Z742 71),Z4969,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1790 u36 36),(R Z5763 u109 109),(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨Z2665,Z6817,Z2665,Z2665⟩⟩,⟨⟨(R u7 Z306 7),Z3939,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u20 Z971 20),Z5262,(R u20 Z971 20),(R u20 Z971 20)⟩,⟨(R u104 (R u71 Z2007 71) 104),Z5866,(R u104 (R u71 Z2007 71) 104),(R u104 (R u71 Z2007 71) 104)⟩,⟨(R (R Z2873 u117 117) u127 127),Z7173,(R (R Z2873 u117 117) u127 127),(R (R Z2873 u117 117) u127 127)⟩⟩,⟨⟨Z477,(R (R Z4362 u27 27) u91 91),Z477,Z477⟩,⟨(R u7 Z1141 7),Z5383,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2241,Z6210,Z2241,Z2241⟩,⟨(R Z3092 u64 64),Z7586,(R Z3092 u64 64),(R Z3092 u64 64)⟩⟩,⟨⟨(R Z598 u92 92),Z4792,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨(R Z1472 u61 61),(R (R (R Z5490 u27 27) u91 91) u117 117),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨(R u63 Z2404 63),Z6508,(R u63 Z2404 63),(R u63 Z2404 63)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3776,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u96 Z794 96),Z5018,(R u96 Z794 96),(R u96 Z794 96)⟩,⟨(R u100 Z1854 100),(R Z5784 u117 117),(R u100 Z1854 100),(R u100 Z1854 100)⟩,⟨Z2697,Z6873,Z2697,Z2697⟩⟩,⟨⟨(R u71 Z330 71),(R Z4105 u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u28 (R u20 Z987 20) 28),(R Z5289 u109 109),(R u28 (R u20 Z987 20) 28),(R u28 (R u20 Z987 20) 28)⟩,⟨(R u104 Z2071 104),Z5970,(R u104 Z2071 104),(R u104 Z2071 104)⟩,⟨(R u104 Z2920 104),Z7293,(R u104 Z2920 104),(R u104 Z2920 104)⟩⟩,⟨⟨Z493,(R Z4590 u109 109),Z493,Z493⟩,⟨Z1182,Z5406,Z1182,Z1182⟩,⟨(R u100 Z2273 100),Z6280,(R u100 Z2273 100),(R u100 Z2273 100)⟩,⟨(R u126 Z3198 126),Z7687,(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R Z647 u109 109),(R Z4818 u109 109),(R Z647 u109 109),(R Z647 u109 109)⟩,⟨(R u96 Z1582 96),Z5545,(R u96 Z1582 96),(R u96 Z1582 96)⟩,⟨(R Z2477 u64 64),Z6640,(R Z2477 u64 64),(R Z2477 u64 64)⟩,Z3469⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3827,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u65 Z847 65),(R (R Z5193 u27 27) u91 91),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1888,Z5808,Z1888,Z1888⟩,⟨(R Z2743 u61 61),Z6932,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z367 71) 104),Z4270,(R u104 (R u71 Z367 71) 104),(R u104 (R u71 Z367 71) 104)⟩,⟨(R Z1073 u117 117),(R (R Z5316 u27 27) u91 91),(R Z1073 u117 117),(R Z1073 u117 117)⟩,⟨(R u121 Z2125 121),Z6040,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2954 121),Z7394,(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨(R u28 Z549 28),Z4652,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1270 121),(R (R Z5454 u27 27) u91 91),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2297,Z6344,Z2297,Z2297⟩,(R u126 Z3304 126)⟩,⟨⟨Z677,(R Z4880 u109 109),Z677,Z677⟩,⟨(R u1 Z1677 1),(R Z5709 u109 109),(R u1 Z1677 1),(R u1 Z1677 1)⟩,⟨(R u121 Z2548 121),Z6731,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3568⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3665,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u7 Z713 7),Z4950,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u100 Z1750 100),(R Z5743 u117 117),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2629,Z6795,Z2629,Z2629⟩⟩,⟨⟨Z269,Z3876,Z269,Z269⟩,⟨(R Z912 u84 84),(R (R Z5220 u27 27) u91 91),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u104 Z1963 104),Z5844,(R u104 Z1963 104),(R u104 Z1963 104)⟩,⟨(R Z2821 u117 117),Z7055,(R Z2821 u117 117),(R Z2821 u117 117)⟩⟩,⟨⟨Z453,(R (R Z4336 u27 27) u91 91),Z453,Z453⟩,⟨Z1114,Z5368,Z1114,Z1114⟩,⟨Z2212,Z6148,Z2212,Z2212⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7500,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z577,(R (R Z4769 u27 27) u91 91),Z577,Z577⟩,⟨Z1447,(R (R Z5476 u27 27) u91 91),Z1447,Z1447⟩,⟨(R u62 Z2367 62),Z6452,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3737,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u71 Z749 71),(R Z4975 u117 117),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u100 Z1796 100),Z5768,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u20 Z2670 20),Z6833,(R u20 Z2670 20),(R u20 Z2670 20)⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z3992 u27 27) u91 91),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u28 (R u20 Z975 20) 28),(R Z5269 u109 109),(R u28 (R u20 Z975 20) 28),(R u28 (R u20 Z975 20) 28)⟩,⟨(R u71 Z2016 71),Z5898,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R (R Z2877 u117 117) u127 127),Z7199,(R (R Z2877 u117 117) u127 127),(R (R Z2877 u117 117) u127 127)⟩⟩,⟨⟨Z481,(R Z4406 u117 117),Z481,Z481⟩,⟨(R u7 Z1148 7),Z5388,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2246,Z6228,Z2246,Z2246⟩,⟨(R Z3119 u92 92),Z7619,(R Z3119 u92 92),(R Z3119 u92 92)⟩⟩,⟨⟨Z606,Z4797,Z606,Z606⟩,⟨(R Z1496 u94 94),(R (R (R Z5495 u27 27) u91 91) u117 117),(R Z1496 u94 94),(R Z1496 u94 94)⟩,⟨Z2423,Z6528,Z2423,Z2423⟩,Z3424⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3784,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u96 Z800 96),(R Z5030 u109 109),(R u96 Z800 96),(R u96 Z800 96)⟩,⟨(R u100 Z1859 100),(R (R Z5792 u109 109) u117 117),(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u100 Z2704 100),Z6883,(R u100 Z2704 100),(R u100 Z2704 100)⟩⟩,⟨⟨Z334,(R Z4224 u109 109),Z334,Z334⟩,⟨Z1023,Z5295,Z1023,Z1023⟩,⟨(R u104 (R u100 Z2075 100) 104),Z5984,(R u104 (R u100 Z2075 100) 104),(R u104 (R u100 Z2075 100) 104)⟩,⟨Z2926,Z7306,Z2926,Z2926⟩⟩,⟨⟨(R Z518 u27 27),Z4610,(R Z518 u27 27),(R Z518 u27 27)⟩,⟨Z1212,(R Z5412 u117 117),Z1212,Z1212⟩,⟨Z2278,Z6292,Z2278,Z2278⟩,⟨(R u126 (R Z3210 u94 94) 126),Z7785,(R u126 (R Z3210 u94 94) 126),(R u126 (R Z3210 u94 94) 126)⟩⟩,⟨⟨Z652,Z4852,Z652,Z652⟩,⟨(R u96 Z1642 96),Z5553,(R u96 Z1642 96),(R u96 Z1642 96)⟩,⟨Z2487,Z6660,Z2487,Z2487⟩,Z3501⟩⟩,⟨⟨⟨Z194,Z3831,Z194,Z194⟩,⟨(R u65 Z854 65),Z5199,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1897,(R (R Z5819 u109 109) u117 117),Z1897,Z1897⟩,⟨(R u62 Z2774 62),Z6955,(R u62 Z2774 62),(R u62 Z2774 62)⟩⟩,⟨⟨Z387,Z4286,Z387,Z387⟩,⟨Z1077,(R (R Z5320 u27 27) u91 91),Z1077,Z1077⟩,⟨Z2157,Z6056,Z2157,Z2157⟩,⟨(R u121 Z2958 121),Z7417,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z553,Z4664,Z553,Z553⟩,⟨Z1288,(R (R Z5458 u27 27) u91 91),Z1288,Z1288⟩,⟨Z2310,Z6368,Z2310,Z2310⟩,Z3318⟩,⟨⟨Z682,Z4886,Z682,Z682⟩,⟨(R u65 Z1695 65),Z5715,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2582,Z6749,Z2582,Z2582⟩,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3677,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u7 Z720 7),(R (R Z4957 u27 27) u91 91),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1755,Z5750,Z1755,Z1755⟩,⟨Z2645,Z6805,Z2645,Z2645⟩⟩,⟨⟨Z293,Z3880,Z293,Z293⟩,⟨(R u20 Z921 20),Z5230,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨Z1975,Z5850,Z1975,Z1975⟩,⟨Z2828,Z7068,Z2828,Z2828⟩⟩,⟨⟨Z462,(R (R Z4344 u27 27) u91 91),Z462,Z462⟩,⟨(R Z1124 u94 94),Z5373,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z2228,Z6174,Z2228,Z2228⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7521,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨Z585,Z4777,Z585,Z585⟩,⟨Z1455,(R (R (R Z5481 u27 27) u91 91) u109 109),Z1455,Z1455⟩,⟨(R u126 Z2390 126),Z6470,(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3756,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z771,(R Z5004 u109 109),Z771,Z771⟩,⟨Z1817,Z5772,Z1817,Z1817⟩,⟨Z2677,Z6850,Z2677,Z2677⟩⟩,⟨⟨(R u71 Z321 71),(R Z4018 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u28 (R u20 Z979 20) 28),Z5274,(R u28 (R u20 Z979 20) 28),(R u28 (R u20 Z979 20) 28)⟩,⟨(R u71 Z2023 71),Z5930,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R Z2902 u40 40) u64 64),Z7221,(R (R Z2902 u40 40) u64 64),(R (R Z2902 u40 40) u64 64)⟩⟩,⟨⟨Z485,Z4536,Z485,Z485⟩,⟨(R u71 Z1163 71),(R (R Z5393 u109 109) u117 117),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z2254,Z6244,Z2254,Z2254⟩,⟨(R u126 (R u121 Z3157 121) 126),Z7627,(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨Z620,(R (R Z4804 u27 27) u91 91),Z620,Z620⟩,⟨(R u62 Z1509 62),(R (R Z5500 u27 27) u91 91),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨(R (R Z2451 u109 109) u127 127),Z6588,(R (R Z2451 u109 109) u127 127),(R (R Z2451 u109 109) u127 127)⟩,Z3441⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3794,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z811,Z5036,Z811,Z811⟩,⟨(R u104 (R u100 Z1863 100) 104),(R Z5798 u117 117),(R u104 (R u100 Z1863 100) 104),(R u104 (R u100 Z1863 100) 104)⟩,⟨Z2722,Z6911,Z2722,Z2722⟩⟩,⟨⟨(R u7 Z340 7),Z4244,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1044,Z5301,Z1044,Z1044⟩,⟨(R u57 Z2089 57),Z6006,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u57 Z2946 57),Z7329,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z540 u91 91),(R Z4630 u109 109),(R Z540 u91 91),(R Z540 u91 91)⟩,⟨Z1224,(R (R Z5421 u27 27) u91 91),Z1224,Z1224⟩,⟨(R u100 Z2282 100),Z6308,(R u100 Z2282 100),(R u100 Z2282 100)⟩,⟨(R u63 Z3231 63),Z7830,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z656,(R Z4864 u117 117),Z656,Z656⟩,⟨(R u96 (R (R Z1655 u92 92) u94 94) 96),(R (R Z5562 u109 109) u117 117),(R u96 (R (R Z1655 u92 92) u94 94) 96),(R u96 (R (R Z1655 u92 92) u94 94) 96)⟩,⟨Z2507,Z6668,Z2507,Z2507⟩,Z3519⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3854,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u20 Z875 20),Z5205,(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R (R Z1922 u109 109) u117 117),(R Z5826 u109 109),(R (R Z1922 u109 109) u117 117),(R (R Z1922 u109 109) u117 117)⟩,⟨(R u62 Z2783 62),Z6976,(R u62 Z2783 62),(R u62 Z2783 62)⟩⟩,⟨⟨(R u1 Z404 1),(R Z4298 u117 117),(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1081,(R (R Z5324 u27 27) u91 91),Z1081,Z1081⟩,⟨Z2171,Z6080,Z2171,Z2171⟩,⟨(R u121 Z2962 121),Z7462,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z557,Z4684,Z557,Z557⟩,⟨(R u28 Z1300 28),(R (R Z5462 u27 27) u91 91),(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R Z2319 u61 61),Z6400,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3322⟩,⟨⟨Z689,Z4901,Z689,Z689⟩,⟨Z1706,Z5720,Z1706,Z1706⟩,⟨Z2599,Z6761,Z2599,Z2599⟩,Z3610⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3642,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R Z701 u94 94),(R Z4933 u117 117),(R Z701 u94 94),(R Z701 u94 94)⟩,⟨(R Z1735 u36 36),(R Z5730 u109 109),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2610,Z6780,Z2610,Z2610⟩⟩,⟨⟨Z247,Z3862,Z247,Z247⟩,⟨Z897,(R (R Z5213 u27 27) u91 91),Z897,Z897⟩,⟨(R Z1945 u40 40),(R (R Z5833 u109 109) u117 117),(R Z1945 u40 40),(R Z1945 u40 40)⟩,⟨(R u62 Z2792 62),Z7025,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u65 Z422 65),(R (R Z4316 u27 27) u91 91),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1088,Z5334,Z1088,Z1088⟩,⟨Z2188,Z6112,Z2188,Z2188⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7484,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨(R u28 Z563 28),(R Z4712 u117 117),(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R (R Z1337 u92 92) u94 94),(R (R Z5468 u27 27) u91 91),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u62 Z2354 62),Z6424,(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3713,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u71 Z736 71),(R (R (R Z4962 u27 27) u91 91) u117 117),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1779,Z5758,Z1779,Z1779⟩,⟨Z2662,Z6814,Z2662,Z2662⟩⟩,⟨⟨Z298,Z3885,Z298,Z298⟩,⟨(R (R Z967 u84 84) u91 91),Z5259,(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,⟨(R u7 Z1995 7),Z5860,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨Z2857,Z7139,Z2857,Z2857⟩⟩,⟨⟨Z472,(R (R (R Z4354 u27 27) u91 91) u117 117),Z472,Z472⟩,⟨(R u7 Z1132 7),Z5379,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2238,Z6192,Z2238,Z2238⟩,⟨Z3071,Z7572,Z3071,Z3071⟩⟩,⟨⟨(R Z595 u92 92),Z4788,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R Z1469 u61 61),(R (R (R Z5486 u27 27) u91 91) u109 109),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2401,Z6489,Z2401,Z2401⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3762,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z783 u32 32),Z5014,(R Z783 u32 32),(R Z783 u32 32)⟩,⟨(R u104 (R u100 Z1850 100) 104),Z5780,(R u104 (R u100 Z1850 100) 104),(R u104 (R u100 Z1850 100) 104)⟩,⟨Z2693,Z6868,Z2693,Z2693⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4062 u27 27) u91 91),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u28 (R u20 Z984 20) 28),(R Z5285 u109 109),(R u28 (R u20 Z984 20) 28),(R u28 (R u20 Z984 20) 28)⟩,⟨(R u104 (R u100 Z2068 100) 104),Z5962,(R u104 (R u100 Z2068 100) 104),(R u104 (R u100 Z2068 100) 104)⟩,⟨(R u104 Z2914 104),Z7281,(R u104 Z2914 104),(R u104 Z2914 104)⟩⟩,⟨⟨Z490,(R Z4558 u109 109),Z490,Z490⟩,⟨(R u71 Z1172 71),Z5401,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u100 Z2270 100),Z6264,(R u100 Z2270 100),(R u100 Z2270 100)⟩,⟨(R (R u62 (R Z3194 u61 61) 62) u64 64),Z7674,(R (R u62 (R Z3194 u61 61) 62) u64 64),(R (R u62 (R Z3194 u61 61) 62) u64 64)⟩⟩,⟨⟨Z628,(R (R (R Z4809 u27 27) u91 91) u117 117),Z628,Z628⟩,⟨Z1553,Z5537,Z1553,Z1553⟩,⟨Z2458,Z6620,Z2458,Z2458⟩,Z3454⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3808,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z840 65),(R Z5047 u117 117),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1876,Z5804,Z1876,Z1876⟩,⟨Z2738,Z6926,Z2738,Z2738⟩⟩,⟨⟨(R u104 (R u71 Z364 71) 104),(R (R Z4256 u27 27) u91 91),(R u104 (R u71 Z364 71) 104),(R u104 (R u71 Z364 71) 104)⟩,⟨Z1054,(R Z5308 u117 117),Z1054,Z1054⟩,⟨(R u121 Z2117 121),Z6028,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z2951 121),Z7384,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z546,(R Z4640 u109 109),Z546,Z546⟩,⟨(R u57 Z1253 57),(R (R (R Z5427 u27 27) u91 91) u117 117),(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2287,Z6328,Z2287,Z2287⟩,⟨(R u126 Z3301 126),Z7842,(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩,⟨⟨Z664,Z4873,Z664,Z664⟩,⟨(R u1 Z1666 1),(R Z5581 u117 117),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u121 Z2541 121),Z6708,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3534⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3649,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z705,Z4938,Z705,Z705⟩,⟨Z1744,(R Z5739 u117 117),Z1744,Z1744⟩,⟨Z2619,Z6791,Z2619,Z2619⟩⟩,⟨⟨Z266,Z3873,Z266,Z266⟩,⟨Z909,(R (R Z5217 u27 27) u91 91),Z909,Z909⟩,⟨(R u104 Z1954 104),Z5840,(R u104 Z1954 104),(R u104 Z1954 104)⟩,⟨(R u126 Z2815 126),Z7049,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨(R u65 Z431 65),(R (R Z4331 u27 27) u91 91),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1103,Z5364,Z1103,Z1103⟩,⟨Z2198,Z6128,Z2198,Z2198⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7495,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨Z573,Z4741,Z573,Z573⟩,⟨(R u28 (R u20 Z1409 20) 28),(R (R (R Z5473 u27 27) u91 91) u109 109),(R u28 (R u20 Z1409 20) 28),(R u28 (R u20 Z1409 20) 28)⟩,⟨(R u62 Z2362 62),Z6440,(R u62 Z2362 62),(R u62 Z2362 62)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3722,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u71 Z745 71),Z4970,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1791,(R (R Z5764 u109 109) u117 117),Z1791,Z1791⟩,⟨Z2666,Z6822,Z2666,Z2666⟩⟩,⟨⟨(R u7 Z308 7),Z3986,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u28 (R u20 Z972 20) 28),(R Z5264 u117 117),(R u28 (R u20 Z972 20) 28),(R u28 (R u20 Z972 20) 28)⟩,⟨(R u104 (R u71 Z2010 71) 104),(R Z5869 u117 117),(R u104 (R u71 Z2010 71) 104),(R u104 (R u71 Z2010 71) 104)⟩,⟨(R Z2874 u117 117),Z7176,(R Z2874 u117 117),(R Z2874 u117 117)⟩⟩,⟨⟨Z478,(R (R Z4364 u27 27) u91 91),Z478,Z478⟩,⟨(R u7 Z1143 7),Z5385,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2242,Z6212,Z2242,Z2242⟩,⟨Z3105,Z7599,Z3105,Z3105⟩⟩,⟨⟨Z599,Z4794,Z599,Z599⟩,⟨Z1484,(R (R Z5491 u27 27) u91 91),Z1484,Z1484⟩,⟨Z2406,Z6512,Z2406,Z2406⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3778,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u96 Z796 96),Z5019,(R u96 Z796 96),(R u96 Z796 96)⟩,⟨(R u104 (R u100 Z1855 100) 104),Z5786,(R u104 (R u100 Z1855 100) 104),(R u104 (R u100 Z1855 100) 104)⟩,⟨(R u100 Z2698 100),Z6878,(R u100 Z2698 100),(R u100 Z2698 100)⟩⟩,⟨⟨(R u71 Z331 71),(R Z4108 u117 117),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u28 (R u20 Z988 20) 28),(R Z5290 u109 109),(R u28 (R u20 Z988 20) 28),(R u28 (R u20 Z988 20) 28)⟩,⟨(R u104 Z2072 104),Z5972,(R u104 Z2072 104),(R u104 Z2072 104)⟩,⟨(R u104 Z2921 104),Z7294,(R u104 Z2921 104),(R u104 Z2921 104)⟩⟩,⟨⟨(R Z514 u27 27),Z4594,(R Z514 u27 27),(R Z514 u27 27)⟩,⟨(R u20 Z1195 20),(R Z5408 u117 117),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨Z2274,Z6281,Z2274,Z2274⟩,⟨(R u126 Z3201 126),Z7721,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨(R Z649 u109 109),(R Z4822 u117 117),(R Z649 u109 109),(R Z649 u109 109)⟩,⟨(R (R Z1605 u91 91) u127 127),Z5548,(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,⟨(R (R Z2478 u40 40) u64 64),Z6644,(R (R Z2478 u40 40) u64 64),(R (R Z2478 u40 40) u64 64)⟩,Z3470⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3828,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨(R u65 Z849 65),Z5194,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1893,Z5809,Z1893,Z1893⟩,⟨(R Z2744 u61 61),Z6933,(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z368 71),Z4274,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R Z1074 u117 117),(R (R Z5317 u27 27) u91 91),(R Z1074 u117 117),(R Z1074 u117 117)⟩,⟨(R Z2131 u109 109),Z6044,(R Z2131 u109 109),(R Z2131 u109 109)⟩,⟨(R u121 Z2955 121),Z7396,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z550,Z4654,Z550,Z550⟩,⟨(R u121 Z1271 121),(R (R Z5455 u27 27) u91 91),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2299,Z6348,Z2299,Z2299⟩,(R u126 (R u96 Z3305 96) 126)⟩,⟨⟨Z678,(R Z4881 u109 109),Z678,Z678⟩,⟨(R u1 Z1678 1),Z5710,(R u1 Z1678 1),(R u1 Z1678 1)⟩,⟨Z2560,Z6733,Z2560,Z2560⟩,Z3570⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3666,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u7 Z714 7),(R (R Z4952 u27 27) u91 91),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u100 Z1752 100),Z5744,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨Z2632,Z6800,Z2632,Z2632⟩⟩,⟨⟨Z270,Z3877,Z270,Z270⟩,⟨(R Z913 u84 84),Z5225,(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u104 Z1965 104),Z5845,(R u104 Z1965 104),(R u104 Z1965 104)⟩,⟨Z2825,Z7062,Z2825,Z2825⟩⟩,⟨⟨Z456,(R (R (R Z4338 u27 27) u91 91) u109 109),Z456,Z456⟩,⟨Z1115,(R Z5369 u117 117),Z1115,Z1115⟩,⟨Z2220,Z6160,Z2220,Z2220⟩,⟨(R u57 Z3020 57),Z7506,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z579,Z4773,Z579,Z579⟩,⟨Z1448,(R (R (R Z5477 u27 27) u91 91) u117 117),Z1448,Z1448⟩,⟨(R u62 Z2368 62),Z6460,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3738,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u71 Z751 71),Z4976,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u100 Z1797 100),Z5769,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨Z2671,Z6836,Z2671,Z2671⟩⟩,⟨⟨(R u71 Z318 71),Z3996,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u20 Z976 20),Z5270,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨(R u71 Z2018 71),Z5906,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2878,Z7200,Z2878,Z2878⟩⟩,⟨⟨Z482,(R Z4408 u117 117),Z482,Z482⟩,⟨(R u7 Z1149 7),(R Z5390 u109 109),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2248,Z6232,Z2248,Z2248⟩,⟨(R Z3120 u92 92),Z7620,(R Z3120 u92 92),(R Z3120 u92 92)⟩⟩,⟨⟨Z609,(R (R Z4799 u27 27) u91 91),Z609,Z609⟩,⟨(R Z1497 u94 94),(R (R Z5496 u27 27) u91 91),(R Z1497 u94 94),(R Z1497 u94 94)⟩,⟨(R (R Z2448 u109 109) u127 127),Z6532,(R (R Z2448 u109 109) u127 127),(R (R Z2448 u109 109) u127 127)⟩,Z3425⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3786,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u96 Z801 96),(R Z5031 u109 109),(R u96 Z801 96),(R u96 Z801 96)⟩,⟨(R u100 Z1860 100),(R Z5793 u109 109),(R u100 Z1860 100),(R u100 Z1860 100)⟩,⟨(R u100 Z2706 100),Z6887,(R u100 Z2706 100),(R u100 Z2706 100)⟩⟩,⟨⟨(R u7 Z335 7),Z4226,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1025,Z5296,Z1025,Z1025⟩,⟨(R u104 Z2080 104),Z5996,(R u104 Z2080 104),(R u104 Z2080 104)⟩,⟨(R u57 Z2939 57),Z7314,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z519 u27 27),Z4614,(R Z519 u27 27),(R Z519 u27 27)⟩,⟨(R u96 Z1217 96),(R Z5413 u117 117),(R u96 Z1217 96),(R u96 Z1217 96)⟩,⟨(R u100 Z2279 100),Z6296,(R u100 Z2279 100),(R u100 Z2279 100)⟩,⟨(R u63 Z3228 63),Z7817,(R u63 Z3228 63),(R u63 Z3228 63)⟩⟩,⟨⟨Z653,Z4856,Z653,Z653⟩,⟨(R u96 Z1652 96),Z5556,(R u96 Z1652 96),(R u96 Z1652 96)⟩,⟨(R u104 Z2489 104),Z6662,(R u104 Z2489 104),(R u104 Z2489 104)⟩,Z3503⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3833,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z856 65),(R Z5200 u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1919 u109 109),(R Z5820 u109 109),(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨(R u62 Z2777 62),Z6957,(R u62 Z2777 62),(R u62 Z2777 62)⟩⟩,⟨⟨(R u1 Z389 1),Z4288,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1078,(R (R Z5321 u27 27) u91 91),Z1078,Z1078⟩,⟨Z2159,Z6060,Z2159,Z2159⟩,⟨(R u121 Z2959 121),Z7420,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨(R u28 Z554 28),Z4666,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u28 Z1290 28),(R (R Z5459 u27 27) u91 91),(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨Z2313,Z6376,Z2313,Z2313⟩,Z3319⟩,⟨⟨Z683,Z4891,Z683,Z683⟩,⟨(R u65 Z1698 65),(R Z5717 u109 109),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2584,Z6751,Z2584,Z2584⟩,Z3606⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3707,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u7 Z722 7),(R (R (R Z4958 u27 27) u91 91) u109 109),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1757,(R Z5753 u109 109),Z1757,Z1757⟩,⟨Z2646,Z6806,Z2646,Z2646⟩⟩,⟨⟨Z294,Z3881,Z294,Z294⟩,⟨(R Z943 u27 27),(R Z5231 u117 117),(R Z943 u27 27),(R Z943 u27 27)⟩,⟨Z1977,Z5854,Z1977,Z1977⟩,⟨(R u63 Z2830 63),Z7069,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z465,(R (R Z4345 u27 27) u91 91),Z465,Z465⟩,⟨(R Z1126 u94 94),(R Z5374 u109 109),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2233,Z6176,Z2233,Z2233⟩,⟨(R u121 Z3046 121),Z7533,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z587,Z4778,Z587,Z587⟩,⟨Z1458,(R (R (R Z5482 u27 27) u91 91) u109 109),Z1458,Z1458⟩,⟨(R u126 Z2391 126),Z6472,(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3758,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z773,Z5005,Z773,Z773⟩,⟨(R u104 (R u100 Z1845 100) 104),Z5774,(R u104 (R u100 Z1845 100) 104),(R u104 (R u100 Z1845 100) 104)⟩,⟨(R u20 Z2679 20),Z6863,(R u20 Z2679 20),(R u20 Z2679 20)⟩⟩,⟨⟨(R u71 Z322 71),Z4026,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u20 Z980 20),Z5275,(R u20 Z980 20),(R u20 Z980 20)⟩,⟨(R u104 (R u100 Z2057 100) 104),Z5942,(R u104 (R u100 Z2057 100) 104),(R u104 (R u100 Z2057 100) 104)⟩,⟨(R (R Z2904 u40 40) u64 64),Z7223,(R (R Z2904 u40 40) u64 64),(R (R Z2904 u40 40) u64 64)⟩⟩,⟨⟨Z486,Z4544,Z486,Z486⟩,⟨(R u71 Z1165 71),(R Z5394 u109 109),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z2255,Z6245,Z2255,Z2255⟩,⟨(R u62 Z3190 62),Z7630,(R u62 Z3190 62),(R u62 Z3190 62)⟩⟩,⟨⟨Z621,(R (R (R Z4805 u27 27) u91 91) u109 109),Z621,Z621⟩,⟨(R u62 Z1510 62),(R (R Z5501 u27 27) u91 91),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R Z2452 u127 127),Z6592,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3801,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u1 Z817 1),Z5037,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1864 100),Z5799,(R u100 Z1864 100),(R u100 Z1864 100)⟩,⟨Z2723,Z6913,Z2723,Z2723⟩⟩,⟨⟨(R u7 Z342 7),Z4246,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1046,(R Z5303 u117 117),Z1046,Z1046⟩,⟨(R u57 Z2095 57),Z6008,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u57 Z2947 57),Z7337,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z541,(R Z4632 u109 109),Z541,Z541⟩,⟨(R u96 Z1228 96),(R (R (R Z5423 u27 27) u91 91) u109 109),(R u96 Z1228 96),(R u96 Z1228 96)⟩,⟨(R u100 Z2283 100),Z6316,(R u100 Z2283 100),(R u100 Z2283 100)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7831,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z657,Z4865,Z657,Z657⟩,⟨(R u96 (R Z1656 u94 94) 96),(R Z5563 u109 109),(R u96 (R Z1656 u94 94) 96),(R u96 (R Z1656 u94 94) 96)⟩,⟨(R u57 Z2509 57),Z6672,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3521⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3858,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u20 Z877 20),Z5206,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R (R Z1923 u109 109) u117 117),(R (R Z5828 u109 109) u117 117),(R (R Z1923 u109 109) u117 117),(R (R Z1923 u109 109) u117 117)⟩,⟨(R u62 Z2786 62),Z6980,(R u62 Z2786 62),(R u62 Z2786 62)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4300 u117 117),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨Z1082,(R (R Z5325 u27 27) u91 91),Z1082,Z1082⟩,⟨Z2183,Z6092,Z2183,Z2183⟩,⟨(R u121 Z2963 121),Z7468,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u28 Z558 28),Z4688,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨(R u28 Z1302 28),(R (R Z5464 u27 27) u91 91),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R Z2320 u61 61),Z6404,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3323⟩,⟨⟨Z691,(R (R Z4922 u27 27) u91 91),Z691,Z691⟩,⟨Z1712,(R Z5725 u109 109),Z1712,Z1712⟩,⟨Z2602,Z6762,Z2602,Z2602⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3644,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z702 u94 94),Z4934,(R Z702 u94 94),(R Z702 u94 94)⟩,⟨(R u100 Z1740 100),(R Z5734 u117 117),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2611,Z6787,Z2611,Z2611⟩⟩,⟨⟨Z259,Z3863,Z259,Z259⟩,⟨Z899,(R (R (R Z5214 u27 27) u91 91) u109 109),Z899,Z899⟩,⟨(R Z1948 u40 40),(R Z5835 u109 109),(R Z1948 u40 40),(R Z1948 u40 40)⟩,⟨(R u126 Z2809 126),Z7036,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),(R (R Z4328 u27 27) u91 91),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1098,Z5337,Z1098,Z1098⟩,⟨Z2189,Z6116,Z2189,Z2189⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7485,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z564,(R Z4714 u117 117),Z564,Z564⟩,⟨(R Z1339 u94 94),(R (R (R Z5469 u27 27) u91 91) u117 117),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u62 Z2356 62),Z6426,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u71 Z739 71),(R (R Z4963 u27 27) u91 91),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R Z1787 u36 36),Z5759,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨Z2663,Z6815,Z2663,Z2663⟩⟩,⟨⟨(R u7 Z304 7),Z3886,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z968 u84 84) u91 91),(R Z5260 u109 109),(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,⟨(R u7 Z1996 7),(R Z5863 u117 117),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2858,Z7160,Z2858,Z2858⟩⟩,⟨⟨Z473,(R (R (R Z4356 u27 27) u91 91) u117 117),Z473,Z473⟩,⟨(R u7 Z1137 7),Z5380,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2239,Z6200,Z2239,Z2239⟩,⟨(R u28 Z3080 28),Z7576,(R u28 Z3080 28),(R u28 Z3080 28)⟩⟩,⟨⟨(R Z596 u92 92),Z4789,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨(R Z1470 u61 61),(R (R Z5488 u27 27) u91 91),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2402,Z6492,Z2402,Z2402⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3763,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u96 Z787 96),Z5015,(R u96 Z787 96),(R u96 Z787 96)⟩,⟨(R u104 (R u100 Z1851 100) 104),Z5781,(R u104 (R u100 Z1851 100) 104),(R u104 (R u100 Z1851 100) 104)⟩,⟨Z2694,Z6871,Z2694,Z2694⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4064 u27 27) u91 91),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u28 (R u20 Z985 20) 28),(R Z5287 u109 109),(R u28 (R u20 Z985 20) 28),(R u28 (R u20 Z985 20) 28)⟩,⟨(R u104 (R u100 Z2069 100) 104),Z5964,(R u104 (R u100 Z2069 100) 104),(R u104 (R u100 Z2069 100) 104)⟩,⟨(R u104 Z2916 104),Z7288,(R u104 Z2916 104),(R u104 Z2916 104)⟩⟩,⟨⟨Z491,Z4562,Z491,Z491⟩,⟨(R u71 Z1174 71),Z5403,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2271,Z6268,Z2271,Z2271⟩,⟨(R u126 Z3195 126),Z7675,(R u126 Z3195 126),(R u126 Z3195 126)⟩⟩,⟨⟨Z631,(R (R Z4810 u27 27) u91 91),Z631,Z631⟩,⟨(R (R Z1574 u27 27) u32 32),(R Z5538 u117 117),(R (R Z1574 u27 27) u32 32),(R (R Z1574 u27 27) u32 32)⟩,⟨Z2461,Z6628,Z2461,Z2461⟩,Z3456⟩⟩,⟨⟨⟨Z141,Z3823,Z141,Z141⟩,⟨(R u65 Z843 65),Z5048,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1879,Z5805,Z1879,Z1879⟩,⟨(R Z2740 u61 61),Z6928,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z365 71),Z4258,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1070,Z5310,Z1070,Z1070⟩,⟨(R u121 Z2119 121),Z6032,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z2952 121),Z7386,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z547,(R Z4642 u109 109),Z547,Z547⟩,⟨(R u57 Z1254 57),(R (R Z5428 u27 27) u91 91),(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u100 Z2288 100),Z6336,(R u100 Z2288 100),(R u100 Z2288 100)⟩,⟨(R u126 Z3302 126),Z7849,(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩,⟨⟨Z675,(R Z4876 u109 109),Z675,Z675⟩,⟨(R u1 Z1672 1),(R Z5582 u117 117),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u121 Z2542 121),Z6712,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3550⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3651,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u7 Z707 7),Z4941,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1746,Z5740,Z1746,Z1746⟩,⟨Z2620,Z6792,Z2620,Z2620⟩⟩,⟨⟨Z267,Z3874,Z267,Z267⟩,⟨Z910,(R (R (R Z5218 u27 27) u91 91) u117 117),Z910,Z910⟩,⟨Z1957,Z5841,Z1957,Z1957⟩,⟨(R u126 Z2816 126),Z7053,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z436,(R (R Z4332 u27 27) u91 91),Z436,Z436⟩,⟨Z1105,(R Z5365 u109 109),Z1105,Z1105⟩,⟨Z2207,Z6136,Z2207,Z2207⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7498,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z574,Z4748,Z574,Z574⟩,⟨(R u28 Z1410 28),(R (R Z5474 u27 27) u91 91),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨(R u62 Z2364 62),Z6444,(R u62 Z2364 62),(R u62 Z2364 62)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3733,Z35,Z35⟩,⟨(R u71 Z746 71),Z4972,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u100 Z1793 100),(R Z5765 u109 109),(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨Z2667,Z6823,Z2667,Z2667⟩⟩,⟨⟨(R u7 Z311 7),Z3988,(R u7 Z311 7),(R u7 Z311 7)⟩,⟨(R u20 Z973 20),Z5265,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨(R u104 (R u71 Z2012 71) 104),Z5878,(R u104 (R u71 Z2012 71) 104),(R u104 (R u71 Z2012 71) 104)⟩,⟨(R (R Z2875 u117 117) u127 127),Z7196,(R (R Z2875 u117 117) u127 127),(R (R Z2875 u117 117) u127 127)⟩⟩,⟨⟨Z479,(R Z4390 u109 109),Z479,Z479⟩,⟨(R u7 Z1145 7),(R Z5386 u117 117),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2243,Z6220,Z2243,Z2243⟩,⟨Z3114,Z7612,Z3114,Z3114⟩⟩,⟨⟨Z603,(R Z4795 u117 117),Z603,Z603⟩,⟨Z1487,(R (R Z5492 u27 27) u91 91),Z1487,Z1487⟩,⟨(R u63 Z2407 63),Z6520,(R u63 Z2407 63),(R u63 Z2407 63)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3780,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z797,(R Z5021 u109 109),Z797,Z797⟩,⟨(R u104 (R u100 Z1856 100) 104),(R Z5789 u109 109),(R u104 (R u100 Z1856 100) 104),(R u104 (R u100 Z1856 100) 104)⟩,⟨(R u100 Z2700 100),Z6879,(R u100 Z2700 100),(R u100 Z2700 100)⟩⟩,⟨⟨(R u71 Z332 71),Z4116,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u20 Z989 20),Z5293,(R u20 Z989 20),(R u20 Z989 20)⟩,⟨(R u104 (R u100 Z2073 100) 104),Z5976,(R u104 (R u100 Z2073 100) 104),(R u104 (R u100 Z2073 100) 104)⟩,⟨(R u104 Z2923 104),Z7301,(R u104 Z2923 104),(R u104 Z2923 104)⟩⟩,⟨⟨Z515,Z4602,Z515,Z515⟩,⟨(R Z1206 u32 32),Z5409,(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u100 Z2276 100),Z6284,(R u100 Z2276 100),(R u100 Z2276 100)⟩,⟨(R u126 Z3202 126),Z7732,(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨(R Z650 u109 109),Z4849,(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R u96 Z1640 96),Z5549,(R u96 Z1640 96),(R u96 Z1640 96)⟩,⟨(R (R Z2480 u40 40) u64 64),Z6648,(R (R Z2480 u40 40) u64 64),(R (R Z2480 u40 40) u64 64)⟩,Z3471⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3829,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R u65 Z851 65),Z5197,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1894,(R Z5811 u117 117),Z1894,Z1894⟩,⟨(R Z2745 u61 61),Z6940,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u104 (R u71 Z369 71) 104),Z4276,(R u104 (R u71 Z369 71) 104),(R u104 (R u71 Z369 71) 104)⟩,⟨(R Z1075 u117 117),(R (R Z5318 u27 27) u91 91),(R Z1075 u117 117),(R Z1075 u117 117)⟩,⟨Z2145,Z6048,Z2145,Z2145⟩,⟨(R u121 Z2956 121),Z7397,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z551,Z4656,Z551,Z551⟩,⟨(R u121 Z1279 121),(R (R (R Z5456 u27 27) u91 91) u109 109),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2304,Z6352,Z2304,Z2304⟩,(R u126 (R u96 Z3306 96) 126)⟩,⟨⟨Z679,Z4883,Z679,Z679⟩,⟨(R u65 Z1692 65),Z5711,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2563,Z6742,Z2563,Z2563⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3672,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u7 Z716 7),(R (R Z4955 u27 27) u91 91),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u100 Z1753 100),(R Z5747 u117 117),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2634,Z6803,Z2634,Z2634⟩⟩,⟨⟨Z288,Z3878,Z288,Z288⟩,⟨(R Z914 u84 84),Z5226,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u104 Z1966 104),(R Z5847 u117 117),(R u104 Z1966 104),(R u104 Z1966 104)⟩,⟨Z2826,Z7064,Z2826,Z2826⟩⟩,⟨⟨Z459,(R (R (R Z4340 u27 27) u91 91) u109 109),Z459,Z459⟩,⟨Z1118,Z5370,Z1118,Z1118⟩,⟨Z2222,Z6168,Z2222,Z2222⟩,⟨(R u57 Z3021 57),Z7510,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z581,Z4775,Z581,Z581⟩,⟨Z1449,(R (R Z5478 u27 27) u91 91),Z1449,Z1449⟩,⟨(R u126 Z2386 126),Z6464,(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3739,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z754,Z4977,Z754,Z754⟩,⟨(R u100 Z1799 100),(R Z5770 u117 117),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u20 Z2673 20),Z6837,(R u20 Z2673 20),(R u20 Z2673 20)⟩⟩,⟨⟨(R u71 Z319 71),Z4010,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u20 Z977 20),Z5271,(R u20 Z977 20),(R u20 Z977 20)⟩,⟨(R u71 Z2019 71),Z5910,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R (R Z2899 u40 40) u64 64),Z7201,(R (R Z2899 u40 40) u64 64),(R (R Z2899 u40 40) u64 64)⟩⟩,⟨⟨Z483,Z4526,Z483,Z483⟩,⟨(R u71 Z1158 71),(R Z5391 u109 109),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2249,Z6236,Z2249,Z2249⟩,⟨(R Z3121 u92 92),Z7621,(R Z3121 u92 92),(R Z3121 u92 92)⟩⟩,⟨⟨Z615,(R (R Z4802 u27 27) u91 91),Z615,Z615⟩,⟨(R Z1498 u94 94),(R (R Z5497 u27 27) u91 91),(R Z1498 u94 94),(R Z1498 u94 94)⟩,⟨(R Z2449 u109 109),Z6576,(R Z2449 u109 109),(R Z2449 u109 109)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3787,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u96 Z803 96),(R (R Z5032 u109 109) u117 117),(R u96 Z803 96),(R u96 Z803 96)⟩,⟨(R u104 (R u100 Z1861 100) 104),(R Z5794 u109 109),(R u104 (R u100 Z1861 100) 104),(R u104 (R u100 Z1861 100) 104)⟩,⟨(R u100 Z2709 100),Z6888,(R u100 Z2709 100),(R u100 Z2709 100)⟩⟩,⟨⟨(R u7 Z336 7),Z4228,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1027,(R Z5299 u117 117),Z1027,Z1027⟩,⟨Z2083,Z6004,Z2083,Z2083⟩,⟨(R u57 Z2940 57),Z7326,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z523,(R Z4622 u109 109),Z523,Z523⟩,⟨(R u96 Z1222 96),Z5415,(R u96 Z1222 96),(R u96 Z1222 96)⟩,⟨Z2280,Z6300,Z2280,Z2280⟩,⟨(R u63 Z3229 63),Z7819,(R u63 Z3229 63),(R u63 Z3229 63)⟩⟩,⟨⟨Z654,(R Z4860 u109 109),Z654,Z654⟩,⟨(R u96 (R (R Z1653 u92 92) u94 94) 96),(R Z5559 u109 109),(R u96 (R (R Z1653 u92 92) u94 94) 96),(R u96 (R (R Z1653 u92 92) u94 94) 96)⟩,⟨(R u104 Z2498 104),Z6664,(R u104 Z2498 104),(R u104 Z2498 104)⟩,Z3505⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3835,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z864,Z5201,Z864,Z864⟩,⟨(R Z1920 u117 117),(R Z5821 u109 109),(R Z1920 u117 117),(R Z1920 u117 117)⟩,⟨(R u62 Z2780 62),Z6965,(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u1 Z392 1),Z4292,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1079,(R (R Z5322 u27 27) u91 91),Z1079,Z1079⟩,⟨Z2161,Z6068,Z2161,Z2161⟩,⟨(R u121 Z2960 121),Z7428,(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z555,Z4668,Z555,Z555⟩,⟨(R u28 Z1291 28),(R (R (R Z5460 u27 27) u91 91) u117 117),(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R Z2316 u61 61),Z6380,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3320⟩,⟨⟨Z685,(R Z4894 u117 117),Z685,Z685⟩,⟨(R u65 Z1703 65),Z5718,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2585,Z6758,Z2585,Z2585⟩,Z3608⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3708,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u7 Z723 7),(R (R Z4959 u27 27) u91 91),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1758,Z5754,Z1758,Z1758⟩,⟨Z2658,Z6807,Z2658,Z2658⟩⟩,⟨⟨Z295,Z3882,Z295,Z295⟩,⟨Z956,Z5232,Z956,Z956⟩,⟨(R u7 Z1990 7),Z5855,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2836 63),Z7076,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z467,(R (R Z4348 u27 27) u91 91),Z467,Z467⟩,⟨(R Z1127 u94 94),Z5375,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2234,Z6180,Z2234,Z2234⟩,⟨(R u121 Z3047 121),Z7554,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z590,(R Z4780 u117 117),Z590,Z590⟩,⟨Z1459,(R (R (R Z5483 u27 27) u91 91) u109 109),Z1459,Z1459⟩,⟨(R u126 Z2393 126),Z6480,(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3384⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3759,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z779 u32 32),Z5007,(R Z779 u32 32),(R Z779 u32 32)⟩,⟨(R u100 Z1847 100),Z5776,(R u100 Z1847 100),(R u100 Z1847 100)⟩,⟨(R u20 Z2681 20),Z6865,(R u20 Z2681 20),(R u20 Z2681 20)⟩⟩,⟨⟨(R u71 Z324 71),Z4030,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u28 (R u20 Z981 20) 28),(R Z5277 u109 109),(R u28 (R u20 Z981 20) 28),(R u28 (R u20 Z981 20) 28)⟩,⟨(R u104 (R u100 Z2061 100) 104),Z5950,(R u104 (R u100 Z2061 100) 104),(R u104 (R u100 Z2061 100) 104)⟩,⟨(R u104 Z2907 104),Z7224,(R u104 Z2907 104),(R u104 Z2907 104)⟩⟩,⟨⟨Z487,Z4546,Z487,Z487⟩,⟨(R u71 Z1167 71),(R Z5395 u109 109),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2258,Z6248,Z2258,Z2258⟩,⟨(R u62 Z3191 62),Z7631,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z623,(R (R Z4806 u27 27) u91 91),Z623,Z623⟩,⟨(R u62 Z1518 62),(R (R (R Z5503 u27 27) u91 91) u117 117),(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R (R Z2453 u109 109) u127 127),Z6596,(R (R Z2453 u109 109) u127 127),(R (R Z2453 u109 109) u127 127)⟩,Z3445⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3803,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u1 Z823 1),(R Z5038 u117 117),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1868 100),Z5800,(R u100 Z1868 100),(R u100 Z1868 100)⟩,⟨Z2729,Z6918,Z2729,Z2729⟩⟩,⟨⟨(R u71 Z361 71),Z4248,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1047,Z5304,Z1047,Z1047⟩,⟨(R u57 Z2100 57),Z6016,(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7339,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨(R Z543 u91 91),(R (R Z4634 u109 109) u117 117),(R Z543 u91 91),(R Z543 u91 91)⟩,⟨(R Z1231 u84 84),(R (R Z5424 u27 27) u91 91),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨Z2284,Z6320,Z2284,Z2284⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7838,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z658,Z4870,Z658,Z658⟩,⟨(R u96 (R (R Z1658 u92 92) u94 94) 96),Z5569,(R u96 (R (R Z1658 u92 92) u94 94) 96),(R u96 (R (R Z1658 u92 92) u94 94) 96)⟩,⟨(R u57 Z2512 57),Z6692,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3522⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z3859,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u20 Z879 20),(R (R Z5208 u27 27) u91 91),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1924,(R Z5829 u109 109),Z1924,Z1924⟩,⟨(R u62 Z2787 62),Z6990,(R u62 Z2787 62),(R u62 Z2787 62)⟩⟩,⟨⟨(R u65 Z415 65),Z4306,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1084,Z5330,Z1084,Z1084⟩,⟨Z2185,Z6100,Z2185,Z2185⟩,⟨(R u121 Z2964 121),Z7475,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u28 Z560 28),(R Z4696 u117 117),(R u28 Z560 28),(R u28 Z560 28)⟩,⟨Z1313,(R (R (R Z5465 u27 27) u91 91) u109 109),Z1313,Z1313⟩,⟨(R Z2321 u61 61),Z6408,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3324⟩,⟨⟨Z693,Z4928,Z693,Z693⟩,⟨Z1720,(R Z5727 u109 109),Z1720,Z1720⟩,⟨Z2605,Z6772,Z2605,Z2605⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z703 u94 94),Z4935,(R Z703 u94 94),(R Z703 u94 94)⟩,⟨(R u100 Z1741 100),Z5735,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨Z2612,Z6789,Z2612,Z2612⟩⟩,⟨⟨Z261,Z3866,Z261,Z261⟩,⟨Z907,(R (R Z5215 u27 27) u91 91),Z907,Z907⟩,⟨(R Z1950 u40 40),Z5838,(R Z1950 u40 40),(R Z1950 u40 40)⟩,⟨(R u126 Z2812 126),Z7038,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R u65 Z427 65),(R (R Z4329 u27 27) u91 91),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1101,Z5338,Z1101,Z1101⟩,⟨Z2194,Z6120,Z2194,Z2194⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7488,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u28 Z565 28),Z4724,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨(R (R Z1340 u92 92) u94 94),(R (R Z5470 u27 27) u91 91),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨(R u62 Z2358 62),Z6428,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3716,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u71 Z740 71),(R (R Z4964 u27 27) u91 91),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R Z1788 u36 36),(R Z5761 u109 109),(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2664,Z6816,Z2664,Z2664⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z3914 u27 27) u91 91),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R Z969 u91 91),Z5261,(R Z969 u91 91),(R Z969 u91 91)⟩,⟨(R u7 Z1997 7),(R Z5864 u117 117),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R Z2872 u117 117) u127 127),Z7168,(R (R Z2872 u117 117) u127 127),(R (R Z2872 u117 117) u127 127)⟩⟩,⟨⟨Z476,(R (R Z4360 u27 27) u91 91),Z476,Z476⟩,⟨(R u7 Z1139 7),(R Z5382 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2240,Z6208,Z2240,Z2240⟩,⟨(R u28 Z3091 28),Z7582,(R u28 Z3091 28),(R u28 Z3091 28)⟩⟩,⟨⟨(R Z597 u92 92),Z4790,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨(R Z1471 u61 61),(R (R Z5489 u27 27) u91 91),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2403,Z6500,Z2403,Z2403⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3775,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u96 Z790 96),Z5016,(R u96 Z790 96),(R u96 Z790 96)⟩,⟨(R u100 Z1852 100),(R Z5783 u117 117),(R u100 Z1852 100),(R u100 Z1852 100)⟩,⟨(R u100 Z2695 100),Z6872,(R u100 Z2695 100),(R u100 Z2695 100)⟩⟩,⟨⟨(R u71 Z329 71),Z4086,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u20 Z986 20),(R (R Z5288 u109 109) u117 117),(R u20 Z986 20),(R u20 Z986 20)⟩,⟨(R u104 Z2070 104),Z5968,(R u104 Z2070 104),(R u104 Z2070 104)⟩,⟨Z2917,Z7292,Z2917,Z2917⟩⟩,⟨⟨Z492,Z4582,Z492,Z492⟩,⟨(R u71 Z1175 71),(R Z5404 u117 117),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2272,Z6272,Z2272,Z2272⟩,⟨(R u126 Z3197 126),Z7676,(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨Z646,(R (R Z4811 u27 27) u91 91),Z646,Z646⟩,⟨(R u96 Z1581 96),Z5542,(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2475 u40 40) u64 64),Z6632,(R (R Z2475 u40 40) u64 64),(R (R Z2475 u40 40) u64 64)⟩,Z3458⟩⟩,⟨⟨⟨(R u20 Z158 20),Z3826,(R u20 Z158 20),(R u20 Z158 20)⟩,⟨(R u65 Z845 65),(R Z5051 u117 117),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1885,(R Z5807 u117 117),Z1885,Z1885⟩,⟨(R Z2741 u61 61),Z6931,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),Z4260,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1072 u117 117),(R (R Z5313 u27 27) u91 91),(R Z1072 u117 117),(R Z1072 u117 117)⟩,⟨(R u121 Z2123 121),Z6036,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2953 121),Z7387,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z548,(R Z4644 u109 109),Z548,Z548⟩,⟨(R u121 Z1268 121),(R (R Z5429 u27 27) u91 91),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2291,Z6340,Z2291,Z2291⟩,⟨(R u126 (R u96 Z3303 96) 126),Z7852,(R u126 (R u96 Z3303 96) 126),(R u126 (R u96 Z3303 96) 126)⟩⟩,⟨⟨Z676,(R (R Z4879 u109 109) u117 117),Z676,Z676⟩,⟨(R u1 Z1674 1),Z5708,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R u121 Z2547 121),Z6725,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3566⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3663,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u7 Z710 7),Z4949,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R u100 Z1749 100),Z5741,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2623,Z6793,Z2623,Z2623⟩⟩,⟨⟨Z268,Z3875,Z268,Z268⟩,⟨(R Z911 u84 84),(R (R Z5219 u27 27) u91 91),(R Z911 u84 84),(R Z911 u84 84)⟩,⟨Z1960,(R Z5843 u117 117),Z1960,Z1960⟩,⟨(R u126 Z2818 126),Z7054,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z440,(R (R Z4334 u27 27) u91 91),Z440,Z440⟩,⟨Z1108,Z5366,Z1108,Z1108⟩,⟨Z2210,Z6144,Z2210,Z2210⟩,⟨Z3018,Z7499,Z3018,Z3018⟩⟩,⟨⟨Z576,Z4768,Z576,Z576⟩,⟨(R u28 (R u20 Z1414 20) 28),(R (R Z5475 u27 27) u91 91),(R u28 (R u20 Z1414 20) 28),(R u28 (R u20 Z1414 20) 28)⟩,⟨(R u62 Z2365 62),Z6448,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3735,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u71 Z748 71),Z4974,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u100 Z1794 100),(R Z5766 u109 109),(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨Z2668,Z6827,Z2668,Z2668⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z3990 u27 27) u91 91),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u20 Z974 20),Z5266,(R u20 Z974 20),(R u20 Z974 20)⟩,⟨(R u104 (R u71 Z2013 71) 104),Z5886,(R u104 (R u71 Z2013 71) 104),(R u104 (R u71 Z2013 71) 104)⟩,⟨(R Z2876 u127 127),Z7198,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z480,(R Z4392 u109 109),Z480,Z480⟩,⟨(R u7 Z1146 7),Z5387,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2245,Z6224,Z2245,Z2245⟩,⟨Z3118,Z7615,Z3118,Z3118⟩⟩,⟨⟨Z605,Z4796,Z605,Z605⟩,⟨(R Z1495 u94 94),(R (R Z5494 u27 27) u91 91),(R Z1495 u94 94),(R Z1495 u94 94)⟩,⟨(R u63 Z2413 63),Z6524,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3422⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3782,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u96 Z798 96),Z5024,(R u96 Z798 96),(R u96 Z798 96)⟩,⟨(R u104 (R u100 Z1857 100) 104),(R Z5790 u109 109),(R u104 (R u100 Z1857 100) 104),(R u104 (R u100 Z1857 100) 104)⟩,⟨Z2703,Z6881,Z2703,Z2703⟩⟩,⟨⟨(R u71 Z333 71),(R (R Z4196 u27 27) u91 91),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u28 (R u20 Z990 20) 28),(R Z5294 u117 117),(R u28 (R u20 Z990 20) 28),(R u28 (R u20 Z990 20) 28)⟩,⟨(R u104 (R u100 Z2074 100) 104),Z5980,(R u104 (R u100 Z2074 100) 104),(R u104 (R u100 Z2074 100) 104)⟩,⟨(R u104 Z2924 104),Z7303,(R u104 Z2924 104),(R u104 Z2924 104)⟩⟩,⟨⟨(R Z517 u27 27),Z4603,(R Z517 u27 27),(R Z517 u27 27)⟩,⟨(R u96 Z1210 96),Z5410,(R u96 Z1210 96),(R u96 Z1210 96)⟩,⟨(R u100 Z2277 100),Z6288,(R u100 Z2277 100),(R u100 Z2277 100)⟩,⟨(R u126 Z3207 126),Z7783,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R Z651 u109 109),(R Z4851 u109 109),(R Z651 u109 109),(R Z651 u109 109)⟩,⟨(R u96 Z1641 96),(R Z5551 u109 109),(R u96 Z1641 96),(R u96 Z1641 96)⟩,⟨(R u104 Z2485 104),Z6652,(R u104 Z2485 104),(R u104 Z2485 104)⟩,Z3472⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3830,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R u65 Z853 65),Z5198,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1895,(R Z5818 u109 109),Z1895,Z1895⟩,⟨Z2772,Z6953,Z2772,Z2772⟩⟩,⟨⟨(R u104 (R u71 Z370 71) 104),(R Z4282 u109 109),(R u104 (R u71 Z370 71) 104),(R u104 (R u71 Z370 71) 104)⟩,⟨Z1076,(R (R (R Z5319 u27 27) u91 91) u109 109),Z1076,Z1076⟩,⟨Z2151,Z6052,Z2151,Z2151⟩,⟨(R u121 Z2957 121),Z7405,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u28 Z552 28),(R Z4658 u117 117),(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1280 121),(R (R Z5457 u27 27) u91 91),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2306,Z6356,Z2306,Z2306⟩,Z3317⟩,⟨⟨Z680,(R Z4885 u117 117),Z680,Z680⟩,⟨(R u65 Z1694 65),Z5712,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2581,Z6744,Z2581,Z2581⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3675,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u7 Z719 7),(R (R Z4956 u27 27) u91 91),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u100 Z1754 100),(R Z5748 u117 117),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2635,Z6804,Z2635,Z2635⟩⟩,⟨⟨Z291,Z3879,Z291,Z291⟩,⟨(R Z916 u84 84),Z5228,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨Z1968,(R Z5848 u117 117),Z1968,Z1968⟩,⟨(R u63 Z2827 63),Z7067,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨Z461,(R (R Z4342 u27 27) u91 91),Z461,Z461⟩,⟨(R Z1123 u94 94),Z5371,(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z2224,Z6172,Z2224,Z2224⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7520,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨Z583,(R Z4776 u109 109),Z583,Z583⟩,⟨Z1450,(R (R Z5479 u27 27) u91 91),Z1450,Z1450⟩,⟨(R u126 Z2388 126),Z6468,(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3753,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z758,Z5002,Z758,Z758⟩,⟨Z1805,Z5771,Z1805,Z1805⟩,⟨(R u20 Z2675 20),Z6838,(R u20 Z2675 20),(R u20 Z2675 20)⟩⟩,⟨⟨(R u71 Z320 71),Z4014,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u28 (R u20 Z978 20) 28),(R Z5273 u117 117),(R u28 (R u20 Z978 20) 28),(R u28 (R u20 Z978 20) 28)⟩,⟨(R u71 Z2021 71),Z5918,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R Z2900 u64 64),Z7209,(R Z2900 u64 64),(R Z2900 u64 64)⟩⟩,⟨⟨Z484,Z4532,Z484,Z484⟩,⟨(R u71 Z1161 71),(R Z5392 u109 109),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2252,Z6240,Z2252,Z2252⟩,⟨(R Z3123 u92 92),Z7622,(R Z3123 u92 92),(R Z3123 u92 92)⟩⟩,⟨⟨Z618,(R (R Z4803 u27 27) u91 91),Z618,Z618⟩,⟨(R u62 Z1507 62),(R (R (R Z5499 u27 27) u91 91) u117 117),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R (R Z2450 u109 109) u127 127),Z6580,(R (R Z2450 u109 109) u127 127),(R (R Z2450 u109 109) u127 127)⟩,Z3428⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3789,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z806,(R Z5034 u109 109),Z806,Z806⟩,⟨(R u104 (R u100 Z1862 100) 104),Z5796,(R u104 (R u100 Z1862 100) 104),(R u104 (R u100 Z1862 100) 104)⟩,⟨(R Z2714 u84 84),Z6895,(R Z2714 u84 84),(R Z2714 u84 84)⟩⟩,⟨⟨(R u7 Z339 7),(R Z4240 u117 117),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1032,Z5300,Z1032,Z1032⟩,⟨(R u57 Z2086 57),Z6005,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2945 57),Z7328,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z526,(R Z4628 u109 109),Z526,Z526⟩,⟨(R u96 Z1223 96),(R (R Z5420 u27 27) u91 91),(R u96 Z1223 96),(R u96 Z1223 96)⟩,⟨Z2281,Z6304,Z2281,Z2281⟩,⟨(R u63 Z3230 63),Z7822,(R u63 Z3230 63),(R u63 Z3230 63)⟩⟩,⟨⟨Z655,Z4861,Z655,Z655⟩,⟨(R u96 (R (R Z1654 u92 92) u94 94) 96),(R Z5561 u109 109),(R u96 (R (R Z1654 u92 92) u94 94) 96),(R u96 (R (R Z1654 u92 92) u94 94) 96)⟩,⟨Z2503,Z6666,Z2503,Z2503⟩,Z3517⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3837,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u20 Z868 20),(R Z5204 u117 117),(R u20 Z868 20),(R u20 Z868 20)⟩,⟨(R (R Z1921 u109 109) u117 117),(R (R Z5824 u109 109) u117 117),(R (R Z1921 u109 109) u117 117),(R (R Z1921 u109 109) u117 117)⟩,⟨(R u62 Z2781 62),Z6968,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u1 Z398 1),Z4294,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1080,(R (R (R Z5323 u27 27) u91 91) u117 117),Z1080,Z1080⟩,⟨Z2162,Z6076,Z2162,Z2162⟩,⟨(R u121 Z2961 121),Z7455,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u28 Z556 28),(R Z4680 u117 117),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u28 Z1299 28),(R (R Z5461 u27 27) u91 91),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R Z2318 u61 61),Z6392,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3321⟩,⟨⟨Z687,(R Z4899 u117 117),Z687,Z687⟩,⟨(R u65 Z1704 65),Z5719,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2586,Z6760,Z2586,Z2586⟩,Z3609⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3710,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u7 Z725 7),(R (R Z4960 u27 27) u91 91),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1763,Z5755,Z1763,Z1763⟩,⟨Z2660,Z6811,Z2660,Z2660⟩⟩,⟨⟨Z296,Z3883,Z296,Z296⟩,⟨(R (R Z964 u84 84) u91 91),Z5233,(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,⟨(R u7 Z1992 7),(R Z5857 u117 117),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2839 63),Z7089,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨Z469,(R (R Z4350 u27 27) u91 91),Z469,Z469⟩,⟨(R Z1128 u94 94),Z5377,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2236,Z6184,Z2236,Z2236⟩,⟨(R u121 Z3058 121),Z7555,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R Z593 u92 92),Z4781,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨Z1461,(R (R (R (R Z5484 u27 27) u91 91) u109 109) u117 117),Z1461,Z1461⟩,⟨(R u126 Z2394 126),Z6484,(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3760,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z780,Z5010,Z780,Z780⟩,⟨(R u100 Z1848 100),Z5777,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨(R u20 Z2684 20),Z6866,(R u20 Z2684 20),(R u20 Z2684 20)⟩⟩,⟨⟨(R u71 Z325 71),Z4038,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u20 Z982 20),Z5278,(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R u104 (R u100 Z2062 100) 104),Z5956,(R u104 (R u100 Z2062 100) 104),(R u104 (R u100 Z2062 100) 104)⟩,⟨(R u104 Z2910 104),Z7259,(R u104 Z2910 104),(R u104 Z2910 104)⟩⟩,⟨⟨Z488,Z4548,Z488,Z488⟩,⟨(R u71 Z1169 71),(R Z5399 u117 117),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2261,Z6252,Z2261,Z2261⟩,⟨(R u62 Z3192 62),Z7632,(R u62 Z3192 62),(R u62 Z3192 62)⟩⟩,⟨⟨Z625,(R (R Z4807 u27 27) u91 91),Z625,Z625⟩,⟨(R u62 Z1519 62),(R (R (R Z5504 u27 27) u91 91) u117 117),(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨Z2454,Z6600,Z2454,Z2454⟩,Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3805,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u1 Z828 1),Z5039,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨Z1871,Z5802,Z1871,Z1871⟩,⟨Z2731,Z6919,Z2731,Z2731⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4253 u27 27) u91 91),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1049,Z5305,Z1049,Z1049⟩,⟨(R u57 Z2102 57),Z6020,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R u121 Z2949 121),Z7340,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R Z544 u91 91),(R (R Z4636 u109 109) u117 117),(R Z544 u91 91),(R Z544 u91 91)⟩,⟨Z1235,(R (R Z5425 u27 27) u91 91),Z1235,Z1235⟩,⟨(R u100 Z2285 100),Z6324,(R u100 Z2285 100),(R u100 Z2285 100)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7840,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z661,Z4871,Z661,Z661⟩,⟨Z1659,(R Z5577 u117 117),Z1659,Z1659⟩,⟨(R u57 Z2518 57),Z6700,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3524⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z3860,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z882,(R (R Z5211 u27 27) u91 91),Z882,Z882⟩,⟨Z1930,(R Z5830 u109 109),Z1930,Z1930⟩,⟨(R u62 Z2789 62),Z7003,(R u62 Z2789 62),(R u62 Z2789 62)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4313 u27 27) u91 91),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1086,Z5331,Z1086,Z1086⟩,⟨Z2186,Z6104,Z2186,Z2186⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7476,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z561,Z4700,Z561,Z561⟩,⟨Z1322,(R (R Z5466 u27 27) u91 91),Z1322,Z1322⟩,⟨Z2348,Z6416,Z2348,Z2348⟩,Z3325⟩,⟨⟨Z696,(R Z4929 u109 109),Z696,Z696⟩,⟨Z1729,(R (R Z5728 u109 109) u117 117),Z1729,Z1729⟩,⟨Z2607,Z6773,Z2607,Z2607⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34958 ok34958)
