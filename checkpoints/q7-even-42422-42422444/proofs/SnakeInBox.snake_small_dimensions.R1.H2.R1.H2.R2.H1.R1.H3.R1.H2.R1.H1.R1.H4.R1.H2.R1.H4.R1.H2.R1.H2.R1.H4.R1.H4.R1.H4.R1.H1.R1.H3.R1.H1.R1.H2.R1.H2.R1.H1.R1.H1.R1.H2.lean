import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1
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
private def s23046 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 116559775957036) (lf 90117) (lf 90117)) (node (lf 10773348923200854310916) (lf 828737105206640648) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 12175202411205714526218) (lf 2007219)) (node (node (lf 352267) (lf 131956831289446) (lf 352267) (lf 352267)) (node (lf 4228243499) (lf 972854492306014220) (lf 4228243499) (lf 4228243499)) (lf 119311307530437) (lf 3260687)) (node (node (lf 12013707411) (lf 131949851967542) (lf 12013707411) (lf 12013707411)) (node (lf 34638576050203) (lf 7453367393773962166294) (lf 34638576050203) (lf 34638576050203)) (lf 14832787659) (lf 3440973)) (node (node (lf 6862900449933387776138) (lf 131948912394336) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 117111478853827) (lf 7969849224932702535736) (lf 117111478853827) (lf 117111478853827)) (lf 1108016365720846502) (lf 9060483126))) (node (node (node (lf 1335431) (lf 136351522422836) (lf 1335431) (lf 1335431)) (node (lf 10847144912193109417990) (lf 972852292208951304) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 130305886822541) (lf 7986667575)) (node (node (lf 7527046286980976582794) (lf 1026915279752134700) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 1369121227842879504) (lf 6493992585651732906004) (lf 1369121227842879504) (lf 1369121227842879504)) (lf 52232641372183) (lf 3522845)) (node (node (lf 99516339626117) (lf 8855473093253559795784) (lf 99516339626117) (lf 99516339626117)) (node (lf 1548469) (lf 1071939182069088278) (lf 1548469) (lf 1548469)) (lf 69825498701855) (lf 3244383)) (node (node (lf 8117414157133615939732) (lf 6051162634893771505672) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 8412670172895966150788) (lf 999900279326097464) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 13282196226605860044872) (lf 126452293746699))) (node (node (node (lf 4630618117) (lf 12483035194) (lf 4630618117) (lf 4630618117)) (node (lf 837765199679471754) (lf 7231790286609372577804) (lf 837765199679471754) (lf 837765199679471754)) (lf 7449731143) (lf 1941725)) (node (node (lf 1695883) (lf 954862085505450036) (lf 1695883) (lf 1695883)) (node (lf 12550840499) (lf 909808493958610964) (lf 12550840499) (lf 12550840499)) (lf 8191327264458147414166) (lf 3211569)) (node (node (lf 117657878806662) (lf 1026932873683042380) (lf 117657878806662) (lf 117657878806662)) (node (lf 12819243169) (lf 7969786163542802956324) (lf 12819243169) (lf 12819243169)) (lf 7181475939) (lf 3457387)) (node (node (lf 10805829783) (lf 5903633718300100444168) (lf 10805829783) (lf 10805829783)) (node (lf 8486466157489772093574) (lf 118754235842640) (lf 8486466157489772093574) (lf 8486466157489772093574)) (lf 62129856897071) (lf 9150359765465805717532))) (node (node (node (lf 581639) (lf 14227865684) (lf 581639) (lf 581639)) (node (lf 97318390243469) (lf 6051252709085342334988) (lf 97318390243469) (lf 97318390243469)) (lf 1728595) (lf 3318163)) (node (node (lf 3288604689) (lf 1117002666804314166) (lf 3288604689) (lf 3288604689)) (node (lf 9002857885867424759956) (lf 6789149499130388987926) (lf 9002857885867424759956) (lf 9002857885867424759956)) (lf 6510288981) (lf 3350935)) (node (node (lf 5972860937) (lf 1026938369496318038) (lf 5972860937) (lf 5972860937)) (node (lf 14161584323) (lf 999890383050244134) (lf 14161584323) (lf 14161584323)) (lf 9003074083391570215076) (lf 3383707)) (node (node (lf 1335331) (lf 6789149491433807593480) (lf 1335331) (lf 1335331)) (lf 57730333745221) (lf 62129856913489) (lf 954848889352650780)))) (node (node (node (node (lf 286731) (lf 126455380754476) (lf 286731) (lf 286731)) (node (lf 99517413499013) (lf 7305793433487435923464) (lf 99517413499013) (lf 99517413499013)) (lf 927853687049044106) (lf 1859795)) (node (node (lf 1400971) (lf 16107159664) (lf 1400971) (lf 1400971)) (node (lf 7449600047) (lf 675621313334919188) (lf 7449600047) (lf 7449600047)) (lf 119311307415701) (lf 3277079)) (node (node (lf 14161207443) (lf 7896161336625625464904) (lf 14161207443) (lf 14161207443)) (node (lf 105015911276699) (lf 7969885235038023893014) (lf 105015911276699) (lf 105015911276699)) (lf 122060556353690) (lf 3178833)) (node (node (lf 15944730714125) (lf 131949851967584) (lf 15944730714125) (lf 15944730714125)) (node (lf 125908377182403) (lf 7305793459875714990136) (lf 125908377182403) (lf 125908377182403)) (lf 9076870067985174806694) (lf 963880280480464968))) (node (node (node (lf 1597579) (lf 13690830902) (lf 1597579) (lf 1597579)) (node (lf 126455045701766) (lf 972852293282758664) (lf 126455045701766) (lf 126455045701766)) (lf 1062970472097464460) (lf 2039929)) (node (node (lf 385035) (lf 94566456492076) (lf 385035) (lf 385035)) (node (lf 1369155862660481040) (lf 6789149498030877360148) (lf 1369155862660481040) (lf 1369155862660481040)) (lf 122610110881991) (lf 3162407)) (node (node (lf 810733704834072708) (lf 1080973870188331080) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 12685058205) (lf 7010591495007622332442) (lf 12685058205) (lf 12685058205)) (lf 14967038159) (lf 3514795)) (node (node (lf 1302559) (lf 7453115184498247565320) (lf 1302559) (lf 1302559)) (node (lf 98530627489893313900199942) (lf 8191246189211708604484) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (lf 1630361895557480490) (lf 98966515908636))) (node (node (node (lf 10000343173) (lf 125357748158536) (lf 10000343173) (lf 10000343173)) (node (lf 24741897609229) (lf 7969660049559096819724) (lf 24741897609229) (lf 24741897609229)) (lf 16040714443) (lf 8523735135)) (node (node (lf 1433759) (lf 98963160825908) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 7969687076654419230742) (lf 12550824083) (lf 12550824083)) (lf 9076798001593970114710) (lf 3375413)) (node (node (lf 3825393685) (lf 1117004866230616140) (lf 3825393685) (lf 3825393685)) (node (lf 12416589985) (lf 7010591501604692099110) (lf 12416589985) (lf 12416589985)) (lf 15369789603) (lf 3260783)) (node (node (lf 12819095707) (lf 675614716265152520) (lf 12819095707) (lf 12819095707)) (node (lf 48933166964805) (lf 1071975465952804952) (lf 48933166964805) (lf 48933166964805)) (lf 110621361578709332567834702) (lf 8486313007608072929308))) (node (node (node (lf 1630343) (lf 125358687682646) (lf 1630343) (lf 1630343)) (node (lf 6936768500368374268044) (lf 6789149493632830849036) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 14295916739) (lf 3227913)) (node (node (lf 10805715085) (lf 112158642372662) (lf 10805715085) (lf 10805715085)) (node (lf 34638441930775) (lf 8191102048734865047574) (lf 34638441930775) (lf 34638441930775)) (lf 6510288969) (lf 3227973)) (node (node (lf 5973155849) (lf 117656200675414) (lf 5973155849) (lf 5973155849)) (node (lf 15235342531) (lf 7969786166841337839658) (lf 15235342531) (lf 15235342531)) (lf 61029942616103) (lf 13422878792)) (node (node (lf 11208532131) (lf 7969741112153366380552) (lf 11208532131) (lf 11208532131)) (lf 48933703852041) (lf 62129454063665) (lf 1035913683048071196)))) (node (node (node (node (lf 548899) (lf 12080037940) (lf 548899) (lf 548899)) (node (lf 1026919682631049378) (lf 8191237149027105013768) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 42336231399437) (lf 2040053)) (node (node (lf 80999653353768227677749252) (lf 94566456148012) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 16040468655) (lf 6051252713483388846100) (lf 16040468655) (lf 16040468655)) (lf 9002984002601856041108) (lf 3522841)) (node (node (lf 1220629) (lf 963880277863219272) (lf 1220629) (lf 1220629)) (node (lf 855787295844221082) (lf 972859988790345750) (lf 855787295844221082) (lf 855787295844221082)) (lf 1810645) (lf 3342673)) (node (node (lf 1279039888305586188) (lf 1117018060370149476) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 125907571875973) (lf 891813886658396216) (lf 125907571875973) (lf 125907571875973)) (lf 66527500755017) (lf 117656804655190))) (node (node (node (lf 7158066364012550996100) (lf 15301640246) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 90067113590792198824411146) (lf 5682263784414951669772) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 5436465227) (lf 136905775325369)) (node (node (lf 81605370723245044590002182) (lf 94566456573996) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 16174686381) (lf 7969786154746709934100) (lf 16174686381) (lf 16174686381)) (lf 119311441649815) (lf 3309863)) (node (node (lf 7822230220957683957892) (lf 963882476886474828) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 11732412989545260630046) (lf 8781478929385495396384) (lf 11732412989545260630046) (lf 11732412989545260630046)) (lf 53332690018337) (lf 3506533)) (node (node (lf 6375612447) (lf 5903624711100845686792) (lf 6375612447) (lf 6375612447)) (node (lf 127007486189767) (lf 107759119499332) (lf 127007486189767) (lf 127007486189767)) (lf 15906676941) (lf 116558702215196))) (node (node (node (lf 11074117765) (lf 13422805064) (lf 11074117765) (lf 11074117765)) (node (lf 97318390292645) (lf 6051207673089068548108) (lf 97318390292645) (lf 97318390292645)) (lf 1071978770998051014) (lf 1040505)) (node (node (lf 1187857) (lf 1026919679543509044) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869908) (lf 720658409120333846) (lf 1387139475112869908) (lf 1387139475112869908)) (lf 66526426882133) (lf 3506485)) (node (node (lf 5972959255) (lf 116555346870356) (lf 5972959255) (lf 5972959255)) (node (lf 104465954111648) (lf 828753596270444582) (lf 104465954111648) (lf 104465954111648)) (lf 57731139018789) (lf 3482023)) (node (node (lf 14966841503) (lf 6789122469836043321352) (lf 14966841503) (lf 14966841503)) (lf 57729796874311) (lf 132507192058031) (lf 963856087936057372))) (node (node (node (lf 79174032212100) (lf 15435874400) (lf 79174032212100) (lf 79174032212100)) (node (lf 8707709974640019669132) (lf 7010591487311040937996) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 14430134419) (lf 3178765)) (node (node (lf 11879587985) (lf 125351037239350) (lf 11879587985) (lf 11879587985)) (node (lf 1515577) (lf 7969786155846221561878) (lf 1515577) (lf 1515577)) (lf 136903762043093) (lf 3227975)) (node (node (lf 10404098780955983101962) (lf 1035953265466703968) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 46734412128323) (lf 7969849220534656024624) (lf 46734412128323) (lf 46734412128323)) (lf 131407143526599) (lf 786443)) (node (node (lf 11476983971) (lf 7969759126551875895304) (lf 11476983971) (lf 11476983971)) (lf 110514274869385) (lf 132507124990128) (lf 1026906485403975708)))) (node (node (node (node (lf 1204357) (lf 117659824472116) (lf 1204357) (lf 1204357)) (node (lf 1026919682631049348) (lf 8191246156226359771144) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1495237412451287052) (lf 2023543)) (node (node (lf 112710479126669) (lf 918828890439909420) (lf 112710479126669) (lf 112710479126669)) (node (lf 12819226791) (lf 7969714097152671875092) (lf 12819226791) (lf 12819226791)) (lf 48934106587207) (lf 3277083)) (node (node (lf 46732801187861) (lf 1117002666804510792) (lf 46732801187861) (lf 46732801187861)) (node (lf 1548475) (lf 8191327228716233981974) (lf 1548475) (lf 1548475)) (lf 14832803997) (lf 3490133)) (node (node (lf 121506840682645) (lf 1103463281961631756) (lf 121506840682645) (lf 121506840682645)) (node (lf 8412670172896167502018) (lf 909828285167910968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 66528037642313) (lf 126452897726560))) (node (node (node (lf 2483101701) (lf 1032246) (lf 2483101701) (lf 2483101701)) (node (lf 6862972516324592599178) (lf 6272559594774731063308) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 5302214727) (lf 1121531563521802424)) (node (node (lf 1433745) (lf 900818889976905780) (lf 1433745) (lf 1433745)) (node (lf 1466419) (lf 891794095449096212) (lf 1466419) (lf 1466419)) (lf 118211661586583) (lf 3440941)) (node (node (lf 5838921751) (lf 112157300359244) (lf 5838921751) (lf 5838921751)) (node (lf 105015844126878) (lf 891800694129475616) (lf 105015844126878) (lf 105015844126878)) (lf 6510288977) (lf 3309929)) (node (node (lf 4228112407) (lf 666607517010395144) (lf 4228112407) (lf 4228112407)) (node (lf 127008023109831) (lf 108858631127110) (lf 127008023109831) (lf 127008023109831)) (lf 1957999) (lf 126454307012636))) (node (node (node (lf 13221798021) (lf 126457528238156) (lf 13221798021) (lf 13221798021)) (node (lf 103915460059301) (lf 7453160222693544607756) (lf 103915460059301) (lf 103915460059301)) (lf 101553901283135817486237712) (lf 991329)) (node (node (lf 5435957261) (lf 1080962875072053300) (lf 5435957261) (lf 5435957261)) (node (lf 101716973740197) (lf 6272631657866327261206) (lf 101716973740197) (lf 101716973740197)) (lf 5973401673) (lf 3359035)) (node (node (lf 2214764553) (lf 1026937271729553492) (lf 2214764553) (lf 2214764553)) (node (lf 5033730115) (lf 8781478932684030279718) (lf 5033730115) (lf 5033730115)) (lf 130307497435301) (lf 3449251)) (node (node (lf 10625756950164884652048) (lf 8191075019440519381000) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 57729259986953) (lf 131957436039342) (lf 9150485866255372320796))) (node (node (node (lf 109960827576454) (lf 126459138850916) (lf 109960827576454) (lf 109960827576454)) (node (lf 3288719399) (lf 7969849200743446724620) (lf 3288719399) (lf 3288719399)) (lf 1531272257522516036) (lf 3326221)) (node (node (lf 1812111379) (lf 1117018059967332406) (lf 1812111379) (lf 1812111379)) (node (lf 8120639541) (lf 8781478923887937257494) (lf 8120639541) (lf 8120639541)) (lf 1117012018962530504) (lf 3162443)) (node (node (lf 10537361555) (lf 125352782102624) (lf 10537361555) (lf 10537361555)) (node (lf 55531042086981) (lf 7231979461982978293816) (lf 55531042086981) (lf 55531042086981)) (lf 135805726941351) (lf 16107044875)) (node (node (lf 15235113123) (lf 7305739390291907379208) (lf 15235113123) (lf 15235113123)) (lf 110514207752328) (lf 1666396739890462770) (lf 98967589650476))))) (node (node (node (node (node (lf 286725) (lf 117659287601196) (lf 286725) (lf 286725)) (node (lf 10773348927598900822020) (lf 8781478916191355863048) (lf 10773348927598900822020) (lf 10773348927598900822020)) (lf 99740291179273090748661770) (lf 2023651)) (node (node (lf 614411) (lf 136354877866086) (lf 614411) (lf 614411)) (node (lf 7449468971) (lf 5903633724897170210836) (lf 7449468971) (lf 7449468971)) (lf 119311307530389) (lf 3293455)) (node (node (lf 14161191059) (lf 1035930177333149754) (lf 14161191059) (lf 14161191059)) (node (lf 1414162721943142426) (lf 882787995705966614) (lf 1414162721943142426) (lf 1414162721943142426)) (lf 14832722075) (lf 3457357)) (node (node (lf 1286173) (lf 136347495776352) (lf 1286173) (lf 1286173)) (node (lf 125907571876035) (lf 8191210153817619808312) (lf 125907571876035) (lf 125907571876035)) (lf 1071983720075411622) (lf 126452897726518))) (node (node (node (lf 1597575) (lf 12080627764) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 999873890375827464) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1062970472097464516) (lf 16712130791)) (node (node (lf 7527046286980775231620) (lf 1035922479141093420) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 11216124826914795126800) (lf 6789140490831622602772) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 103367511432038939215151126) (lf 3277089)) (node (node (lf 117108525670533) (lf 1035937873914544200) (lf 117108525670533) (lf 117108525670533)) (node (lf 1548461) (lf 7969714100451206758426) (lf 1548461) (lf 1548461)) (lf 12913153249393488019486) (lf 3277151)) (node (node (lf 8117414157133615939724) (lf 6272523563778688778248) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 8412670172896167501956) (lf 1071957873766760504) (lf 8412670172896167501956) (lf 8412670172896167501956)) (lf 61030076604459) (lf 131950456062064))) (node (node (node (lf 4630683653) (lf 112163608428616) (lf 4630683653) (lf 4630683653)) (node (lf 1417261) (lf 7305577262904345001996) (lf 1417261) (lf 1417261)) (lf 7449862223) (lf 1941693)) (node (node (lf 1302663) (lf 963869282746941492) (lf 1302663) (lf 1302663)) (node (lf 12148170915) (lf 81370840432660) (lf 12148170915) (lf 12148170915)) (lf 9076798002144061571222) (lf 3244337)) (node (node (lf 117658348609670) (lf 9150621000632472748108) (lf 117658348609670) (lf 117658348609670)) (node (lf 12685090993) (lf 6789167522324991524902) (lf 12685090993) (lf 12685090993)) (lf 7181492323) (lf 3506539)) (node (node (lf 12819112095) (lf 6789077433839769534472) (lf 12819112095) (lf 12819112095)) (node (lf 8486466157489704943750) (lf 1071975465952673872) (lf 8486466157489704943750) (lf 8486466157489704943750)) (lf 69826572574767) (lf 774704906270769180))) (node (node (node (lf 1122439) (lf 125358553464916) (lf 1122439) (lf 1122439)) (node (lf 130304007577765) (lf 7969714092754625363980) (lf 130304007577765) (lf 130304007577765)) (lf 5839167571) (lf 3350935)) (node (node (lf 5436088337) (lf 109959619084342) (lf 5436088337) (lf 5436088337)) (node (lf 9002857884217955877012) (lf 7010510428015306260502) (lf 9002857884217955877012) (lf 9002857884217955877012)) (lf 66526426865737) (lf 3547567)) (node (node (lf 3825475593) (lf 1035945568885276758) (lf 3825475593) (lf 3825475593)) (node (lf 15235326147) (lf 91266445082662) (lf 15235326147) (lf 15235326147)) (lf 1099008066820014244) (lf 12080701492)) (node (node (lf 2617548835) (lf 7010510420318724866056) (lf 2617548835) (lf 2617548835)) (lf 48933166948361) (lf 62129856913457) (lf 954848891365916700)))) (node (node (node (node (lf 548875) (lf 131952938975276) (lf 548875) (lf 548875)) (node (lf 125906229502117) (lf 7453367386077380771848) (lf 125906229502117) (lf 125906229502117)) (lf 1679437) (lf 1859763)) (node (node (lf 1663115) (lf 16644030584) (lf 1663115) (lf 1663115)) (node (lf 11879702699) (lf 7969669061156398088212) (lf 11879702699) (lf 11879702699)) (lf 121510330671253) (lf 3293463)) (node (node (lf 12013756563) (lf 954873078608461896) (lf 12013756563) (lf 12013756563)) (node (lf 105015911211163) (lf 8191246163922941165590) (lf 105015911211163) (lf 105015911211163)) (lf 122060556288154) (lf 3211601)) (node (node (lf 18143888187405) (lf 136347898544224) (lf 18143888187405) (lf 18143888187405)) (node (lf 117111747322053) (lf 7453367412465659838520) (lf 117111747322053) (lf 117111747322053)) (lf 66527500755045) (lf 109957605818375))) (node (node (node (lf 1335443) (lf 14227767350) (lf 1335443) (lf 1335443)) (node (lf 126455515504774) (lf 8781623031379431981064) (lf 126455515504774) (lf 126455515504774)) (lf 8707854107422429315212) (lf 8121032793)) (node (node (lf 385031) (lf 9150611975841031946284) (lf 385031) (lf 385031)) (node (lf 11879702701) (lf 8191102047635353419796) (lf 11879702701) (lf 11879702701)) (lf 135804653084887) (lf 3211559)) (node (node (lf 954848892909928580) (lf 1117002667207360584) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 12684992669) (lf 6789149504627947126816) (lf 12684992669) (lf 12684992669)) (lf 14967038111) (lf 3375461)) (node (node (lf 2214846491) (lf 630578719991365640) (lf 2214846491) (lf 2214846491)) (node (lf 98531217785703672605851654) (lf 891820485338775620) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (lf 16175177957) (lf 10469425180))) (node (node (node (lf 11074084997) (lf 126457259802696) (lf 11074084997) (lf 11074084997)) (node (lf 26941055082509) (lf 8191020978444014092300) (lf 26941055082509) (lf 26941055082509)) (lf 14966972615) (lf 8523735103)) (node (node (lf 1695903) (lf 1080962874132398132) (lf 1695903) (lf 1695903)) (node (lf 837768498751226002) (lf 6125039690877872898070) (lf 837768498751226002) (lf 837768498751226002)) (lf 1777753) (lf 3391797)) (node (node (lf 5972877333) (lf 963886874932985940) (lf 5972877333) (lf 5972877333)) (node (lf 104466222612656) (lf 7231952430489609371686) (lf 104466222612656) (lf 104466222612656)) (lf 15504007363) (lf 3285391)) (node (node (lf 14966579355) (lf 7969669054559328321544) (lf 14966579355) (lf 14966579355)) (lf 57729259987013) (lf 110620845065368920025317422) (lf 810733703289798684))) (node (node (node (lf 1122313) (lf 136353804124246) (lf 1122313) (lf 1122313)) (node (lf 8707709976289488486564) (lf 7969759128750899150860) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 14295916691) (lf 3260681)) (node (node (lf 11879456909) (lf 116554675683382) (lf 11879456909) (lf 11879456909)) (node (lf 31339772698647) (lf 6494019608349008805910) (lf 31339772698647) (lf 31339772698647)) (lf 8120967257) (lf 3342661)) (node (node (lf 10330573028833030750228) (lf 1026938371241181270) (lf 10330573028833030750228) (lf 10330573028833030750228)) (node (lf 15235375299) (lf 828759093828583472) (lf 15235375299) (lf 15235375299)) (lf 57731273252903) (lf 14228185172)) (node (node (lf 11476967587) (lf 8191102041038283653128) (lf 11476967587) (lf 11476967587)) (lf 57729796874249) (lf 132507192107185) (lf 85769021292572)))) (node (node (node (node (lf 77978150488493595035746308) (lf 102266661453876) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1026915284114751620) (lf 882780300735184904) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 44535388872717) (lf 2007269)) (node (node (lf 81000833945388945089052676) (lf 900814489917128748) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 11745452199) (lf 6493974571253223391252) (lf 11745452199) (lf 11745452199)) (lf 9003002017000365523092) (lf 3162395)) (node (node (lf 3557007381) (lf 9150548940839411433544) (lf 3557007381) (lf 3557007381)) (node (lf 855787295844155546) (lf 999881586957221910) (lf 855787295844155546) (lf 855787295844155546)) (lf 1810637) (lf 3375445)) (node (node (lf 88521223397525) (lf 131949851967594) (lf 88521223397525) (lf 88521223397525)) (node (lf 125908377247941) (lf 8191246182614638837816) (lf 125908377247941) (lf 125908377247941)) (lf 66528037642341) (lf 1035945571099918422))) (node (node (node (lf 1089541) (lf 15435874358) (lf 1089541) (lf 1089541)) (node (lf 90068884478223274941366282) (lf 5903624713299868942348) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 5436465223) (lf 136905708437720)) (node (node (lf 1187979) (lf 1080958477025542188) (lf 1187979) (lf 1187979)) (node (lf 132503030833297) (lf 7010591491709087449108) (lf 132503030833297) (lf 132503030833297)) (lf 135804250415255) (lf 3326247)) (node (node (lf 954862087519248516) (lf 963882478899740748) (lf 954862087519248516) (lf 954862087519248516)) (node (lf 11732696719070564040734) (lf 882793493264105504) (lf 11732696719070564040734) (lf 11732696719070564040734)) (lf 6510338129) (lf 3539301)) (node (node (lf 2080595991) (lf 6789068426640514777096) (lf 2080595991) (lf 2080595991)) (node (lf 127008023060679) (lf 972885278631592004) (lf 127008023060679) (lf 127008023060679)) (lf 15906676909) (lf 117658213859356))) (node (node (node (lf 13221601413) (lf 116561923440716) (lf 13221601413) (lf 13221601413)) (node (lf 103915728511147) (lf 6272568601973985820684) (lf 103915728511147) (lf 103915728511147)) (lf 53331750412365) (lf 1040497)) (node (node (lf 1140957193) (lf 1035926878798266420) (lf 1140957193) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 7969714098252183502870) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5973401685) (lf 3522869)) (node (node (lf 3825393673) (lf 1080980466318442580) (lf 3825393673) (lf 3825393673)) (node (lf 103366442483872) (lf 7969822193439333613606) (lf 103366442483872) (lf 103366442483872)) (lf 1603338648727339076) (lf 3359091)) (node (node (lf 1318945) (lf 7305631303900850290696) (lf 1318945) (lf 1318945)) (lf 44535120453641) (lf 131957436235982) (lf 85768349859868))) (node (node (node (lf 900799099506311300) (lf 16107044960) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 8707709976289488437388) (lf 7231952416195958210572) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1728659) (lf 3195149)) (node (node (lf 792721505079361672) (lf 126450683084854) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 3825655861) (lf 7010591492808599076886) (lf 3825655861) (lf 3825655861)) (lf 136903762043081) (lf 3260743)) (node (node (lf 10404224882845061103626) (lf 125351439925344) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 46734412161093) (lf 972874282441506864) (lf 46734412161093) (lf 46734412161093)) (lf 131407143526567) (lf 1138784)) (node (node (lf 12013854883) (lf 7969786148149640167432) (lf 12013854883) (lf 12013854883)) (lf 119310502125705) (lf 16175186096) (lf 1035913684658733084)))) (node (node (node (node (lf 1335429) (lf 12080382004) (lf 1335429) (lf 1335429)) (node (lf 10846928735012479320070) (lf 891787499989942280) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 112713566560397) (lf 8523800663)) (node (node (lf 6346382602072256233604) (lf 954857685445673004) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 16040452263) (lf 8191075026037589147668) (lf 16040452263) (lf 16040452263)) (lf 52232775721031) (lf 3293467)) (node (node (lf 99516339626131) (lf 109959619280968) (lf 99516339626131) (lf 99516339626131)) (node (lf 12685107381) (lf 972859989864153110) (lf 12685107381) (lf 12685107381)) (lf 14832738461) (lf 3539285)) (node (node (lf 103914654638221) (lf 1103483074781839396) (lf 103914654638221) (lf 103914654638221)) (node (lf 7822338331541218279556) (lf 101162049732664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 108807751488355205487820872) (lf 126450683084811))) (node (node (node (lf 4630585349) (lf 112162668904506) (lf 4630585349) (lf 4630585349)) (node (lf 783720904639398026) (lf 6493920523659648335884) (lf 783720904639398026) (lf 783720904639398026)) (lf 6375989323) (lf 136905573990584)) (node (node (lf 1695889) (lf 918833286473154612) (lf 1695889) (lf 1695889)) (node (lf 3691421747) (lf 7969885233938512265236) (lf 3691421747) (lf 3691421747)) (lf 122609976533143) (lf 3457325)) (node (node (lf 84023517546408279781031942) (lf 1117004865827766348) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12819341473) (lf 87967910199328) (lf 12819341473) (lf 12819341473)) (lf 53332287299617) (lf 3342697)) (node (node (lf 6375596055) (lf 7969660047360073564168) (lf 6375596055) (lf 6375596055)) (node (lf 7896134315035445444742) (lf 1071965570347958342) (lf 7896134315035445444742) (lf 7896134315035445444742)) (lf 62129856929895) (lf 10470015004))) (node (node (node (lf 73735) (lf 13691076684) (lf 73735) (lf 73735)) (node (lf 95119232770189) (lf 675616915288408076) (lf 95119232770189) (lf 95119232770189)) (lf 101553901350691461298487312) (lf 925793)) (node (node (lf 2214731785) (lf 1116991672091082804) (lf 2214731785) (lf 2214731785)) (node (lf 99517816152213) (lf 6493992586751244533782) (lf 99517816152213) (lf 99517816152213)) (lf 8120901719) (lf 3244351)) (node (node (lf 3825475605) (lf 116556689129556) (lf 3825475605) (lf 3825475605)) (node (lf 5033746499) (lf 7969849215037097885734) (lf 5033746499) (lf 5033746499)) (lf 1099008066820260036) (lf 3187075)) (node (node (lf 10805829789) (lf 720650714149552136) (lf 10805829789) (lf 10805829789)) (lf 48933703852101) (lf 1080995317645164718) (lf 900805695837372444))) (node (node (node (lf 109960827576452) (lf 131956697071716) (lf 109960827576452) (lf 109960827576452)) (node (lf 4228259887) (lf 8191237151226128269324) (lf 4228259887) (lf 4228259887)) (lf 1531272257522515988) (lf 3162383)) (node (node (lf 1812127763) (lf 125352782102582) (lf 1812127763) (lf 1812127763)) (node (lf 16711622837) (lf 7305766419586253045782) (lf 16711622837) (lf 16711622837)) (lf 136354006221000) (lf 3195211)) (node (node (lf 12550643867) (lf 1080990361923141728) (lf 12550643867) (lf 12550643867)) (node (lf 97926090784102505085681668) (lf 7305766438277950718008) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (lf 131407143297191) (lf 1106046)) (node (node (lf 8338730055520019054755) (lf 828737103596027912) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 118760746303624) (lf 2023669) (lf 11543167020))))) (node (node (node (node (node (lf 548869) (lf 11543511084) (lf 548869) (lf 548869)) (node (lf 99517413499043) (lf 7969849198544423469064) (lf 99517413499043) (lf 99517413499043)) (lf 12175328513094792527882) (lf 2023635)) (node (node (lf 1155211) (lf 15436071014) (lf 1155211) (lf 1155211)) (node (lf 4228243495) (lf 6789077440436839301140) (lf 4228243495) (lf 4228243495)) (lf 121510599237829) (lf 3326223)) (node (node (lf 10403111059) (lf 918844281589432392) (lf 10403111059) (lf 10403111059)) (node (lf 105016045559979) (lf 7969876227838769135638) (lf 105016045559979) (lf 105016045559979)) (lf 14966939803) (lf 3490125)) (node (node (lf 18143888236565) (lf 8456585312) (lf 18143888236565) (lf 18143888236565)) (node (lf 117111747289283) (lf 855785091249979448) (lf 117111747289283) (lf 117111747289283)) (lf 1108012517094375590) (lf 9060728886))) (node (node (node (lf 1204363) (lf 12482723894) (lf 1204363) (lf 1204363)) (node (lf 95668720124038) (lf 74773770665992) (lf 95668720124038) (lf 95668720124038)) (lf 990904631520952460) (lf 16712130775)) (node (node (lf 253969) (lf 94565114314796) (lf 253969) (lf 253969)) (node (lf 11216124826914795126800) (lf 7969732111551181389844) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 119311441748167) (lf 3195173)) (node (node (lf 117110136348821) (lf 1080973869248757832) (lf 117110136348821) (lf 117110136348821)) (node (lf 1548445) (lf 6789149501329412243482) (lf 1548445) (lf 1548445)) (lf 12913288357932668928030) (lf 3318163)) (node (node (lf 8117414155484147122316) (lf 6493884492663606050824) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 1630279) (lf 891820483728162884) (lf 1630279) (lf 1630279)) (lf 1630363545429098570) (lf 136348502573176))) (node (node (node (lf 4630814725) (lf 116561655005256) (lf 4630814725) (lf 4630814725)) (node (lf 26941055131685) (lf 7453151215494289850380) (lf 26941055131685) (lf 26941055131685)) (lf 13893198023) (lf 1810621)) (node (node (lf 1433735) (lf 1026919677798645812) (lf 1433735) (lf 1433735)) (node (lf 12148170899) (lf 972858890352525332) (lf 12148170899) (lf 12148170899)) (lf 9076770979996205891734) (lf 3309873)) (node (node (lf 2214780949) (lf 1035940072937799756) (lf 2214780949) (lf 2214780949)) (node (lf 12685090977) (lf 6789194543922755797030) (lf 12685090977) (lf 12685090977)) (lf 15504023779) (lf 3539307)) (node (node (lf 14966595743) (lf 7010438362724686807048) (lf 14966595743) (lf 14966595743)) (node (lf 1646665) (lf 122052770775120) (lf 1646665) (lf 1646665)) (lf 69826438324327) (lf 810733698457960476))) (node (node (node (lf 1237127) (lf 14228111444) (lf 1237127) (lf 1237127)) (node (lf 130304007577741) (lf 7969732107153134878732) (lf 130304007577741) (lf 130304007577741)) (lf 14430150867) (lf 3178761)) (node (node (lf 5436219409) (lf 112156629106742) (lf 5436219409) (lf 5436219409)) (node (lf 9002857885867424645268) (lf 747680006884605974) (lf 9002857885867424645268) (lf 9002857885867424645268)) (lf 5973385289) (lf 3178821)) (node (node (lf 5972959241) (lf 1080981565830070358) (lf 5972959241) (lf 5972959241)) (node (lf 13624729795) (lf 1071947978161913894) (lf 13624729795) (lf 13624729795)) (lf 1892455) (lf 1105974)) (node (node (lf 2885984291) (lf 7305658325498614562824) (lf 2885984291) (lf 2885984291)) (lf 57729259970569) (lf 62129856716849) (lf 963856088607408156)))) (node (node (node (node (lf 286739) (lf 136350985551916) (lf 286739) (lf 286739)) (node (lf 125906229436549) (lf 882780299124572168) (lf 125906229436549) (lf 125906229436549)) (lf 44535388921925) (lf 1728691)) (node (node (lf 1155085) (lf 810742497369554988) (lf 1155085) (lf 1155085)) (node (lf 11879702695) (lf 675621314945531924) (lf 11879702695) (lf 11879702695)) (lf 9003002018649834406084) (lf 3326231)) (node (node (lf 14161240211) (lf 9150539933640156676168) (lf 14161240211) (lf 14161240211)) (node (lf 102816351084699) (lf 891795196571336726) (lf 102816351084699) (lf 102816351084699)) (lf 120960373571738) (lf 3244369)) (node (node (lf 1279039888305635348) (lf 125352782151780) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 125907840344261) (lf 882806687403638840) (lf 125907840344261) (lf 125907840344261)) (lf 57731273498697) (lf 109960223260744))) (node (node (node (lf 1597587) (lf 14362001462) (lf 1597587) (lf 1597587)) (node (lf 1035923583015338118) (lf 999873891047030792) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1062970472097415308) (lf 8121032761)) (node (node (lf 647199) (lf 1026915281496997932) (lf 647199) (lf 647199)) (node (lf 132503030849709) (lf 6494019607249497178132) (lf 132503030849709) (lf 132503030849709)) (lf 122610110881943) (lf 3227943)) (node (node (lf 954862087519248530) (lf 954875277631717452) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1564735) (lf 7969822190140798730272) (lf 1564735) (lf 1564735)) (lf 122609909481630) (lf 3424613)) (node (node (lf 2214846487) (lf 7969624018563054534664) (lf 2214846487) (lf 2214846487)) (node (lf 98531217821735768226848774) (lf 972885277557784644) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (lf 16175177933) (lf 102265050841116))) (node (node (node (lf 13221568645) (lf 131954818023496) (lf 13221568645) (lf 13221568645)) (node (lf 1351104630041640972) (lf 666609717644263436) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 16040714439) (lf 8523604031)) (node (node (lf 1695919) (lf 1116991671688233012) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 6789122477532624715798) (lf 1482805) (lf 1482805)) (lf 53332287348821) (lf 3424565)) (node (node (lf 2214780937) (lf 9150548947436481200212) (lf 2214780937) (lf 2214780937)) (node (lf 104466222612640) (lf 7305739406784581795878) (lf 104466222612640) (lf 104466222612640)) (lf 15504007331) (lf 3309935)) (node (node (lf 12819095703) (lf 8191029983444245594120) (lf 12819095703) (lf 12819095703)) (lf 40136939708425) (lf 110621361578709332299202606) (lf 837755296490635292))) (node (node (node (lf 4899020805) (lf 14362329174) (lf 4899020805) (lf 4899020805)) (node (lf 8707655931444491223180) (lf 7969786150348663422988) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 1761491) (lf 3293449)) (node (node (lf 10805715081) (lf 116556688949302) (lf 10805715081) (lf 10805715081)) (node (lf 34638307581975) (lf 7969759134248457289750) (lf 34638307581975) (lf 34638307581975)) (lf 8120901705) (lf 3162439)) (node (node (lf 1269787) (lf 1035945570495938646) (lf 1269787) (lf 1269787)) (node (lf 8338874188302428700867) (lf 828759095439196208) (lf 8338874188302428700867) (lf 8338874188302428700867)) (lf 61029808136231) (lf 14362402902)) (node (node (lf 12013838499) (lf 8781397851398063046664) (lf 12013838499) (lf 12013838499)) (lf 57730333745161) (lf 16175186156) (lf 1116978477548699676)))) (node (node (node (node (lf 1106053) (lf 112162266251316) (lf 1106053) (lf 1106053)) (node (lf 1026919682161262724) (lf 891787498379329544) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1495239061920104516) (lf 2007253)) (node (node (lf 81000834017446539126980612) (lf 900814491930394668) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12819226795) (lf 6789122476433113088020) (lf 12819226795) (lf 12819226795)) (lf 9003002018649834291348) (lf 3195163)) (node (node (lf 5704491029) (lf 963880279876485192) (lf 5704491029) (lf 5704491029)) (node (lf 846779546229620890) (lf 82470352060438) (lf 846779546229620890) (lf 846779546229620890)) (lf 1810589) (lf 3424597)) (node (node (lf 88521223397517) (lf 136347898544234) (lf 88521223397517) (lf 88521223397517)) (node (lf 117111747289221) (lf 891813888269008952) (lf 117111747289221) (lf 117111747289221)) (lf 62129454227529) (lf 117656804900950))) (node (node (node (lf 872488965) (lf 16107044918) (lf 872488965) (lf 872488965)) (node (lf 102816082665643) (lf 6051198665889813790732) (lf 102816082665643) (lf 102816082665643)) (lf 6376005711) (lf 136905708437688)) (node (node (lf 1187975) (lf 1116987274044571692) (lf 1187975) (lf 1187975)) (node (lf 16174686353) (lf 8191210134026410508308) (lf 16174686353) (lf 16174686353)) (lf 122609976631495) (lf 3195179)) (node (node (lf 3691241495) (lf 1026932871938179148) (lf 3691241495) (lf 3691241495)) (node (lf 12819325103) (lf 882793494874718240) (lf 12819325103) (lf 12819325103)) (lf 53332689952801) (lf 3424615)) (node (node (lf 4228112411) (lf 7010429355525432049672) (lf 4228112411) (lf 4228112411)) (node (lf 127007486173379) (lf 972886377069412422) (lf 127007486173379) (lf 127007486173379)) (lf 15906480301) (lf 10469769244))) (node (node (node (lf 11074183301) (lf 13690994764) (lf 11074183301) (lf 11074183301)) (node (lf 97318390292621) (lf 6493929530858903093260) (lf 97318390292621) (lf 97318390292621)) (lf 53331750395977) (lf 1040481)) (node (node (lf 2214731789) (lf 98964503085108) (lf 2214731789) (lf 2214731789)) (node (lf 1387137825643986964) (lf 8191075027137100775446) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 6510288983) (lf 3359031)) (node (node (lf 5972877321) (lf 1117009263874277460) (lf 5972877321) (lf 5972877321)) (node (lf 1597507) (lf 8191183122324250886182) (lf 1597507) (lf 1597507)) (lf 1603338648727339044) (lf 3424627)) (node (node (lf 2214830097) (lf 720650712538939400) (lf 2214830097) (lf 2214830097)) (lf 57730333745223) (lf 131957436235950) (lf 900805693824106524))) (node (node (node (lf 900799099506311300) (lf 16643981408) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1433647) (lf 7453313345080875483148) (lf 1433647) (lf 1433647)) (lf 1744981) (lf 3244301)) (node (node (lf 1204243) (lf 7114326070) (lf 1204243) (lf 1204243)) (node (lf 66524279136309) (lf 7969822184643240591382) (lf 66524279136309) (lf 66524279136309)) (lf 136903762026697) (lf 3293511)) (node (node (lf 87421711769747) (lf 1080989262411497568) (lf 87421711769747) (lf 87421711769747)) (node (lf 55530505183301) (lf 972874283515314224) (lf 55530505183301) (lf 55530505183301)) (lf 127008828350631) (lf 15436144742)) (node (node (lf 15235080355) (lf 7010591485112017682440) (lf 15235080355) (lf 15235080355)) (lf 119310502109321) (lf 16175169712) (lf 85770363551772)))) (node (node (node (node (lf 1597573) (lf 125356405981236) (lf 1597573) (lf 1597573)) (node (lf 10847144907794593103878) (lf 8781541966586139164680) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 121509793849485) (lf 8523800631)) (node (node (lf 7526974222789667537028) (lf 954857687458938924) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 16040583343) (lf 720657311219318804) (lf 16040583343) (lf 16040583343)) (lf 52232775720983) (lf 3440925)) (node (node (lf 117108525670547) (lf 1026930674659786824) (lf 117108525670547) (lf 117108525670547)) (node (lf 12685107373) (lf 8781623039076013375510) (lf 12685107373) (lf 12685107373)) (lf 1826911) (lf 3359063)) (node (node (lf 121506840682637) (lf 1103483074916057126) (lf 121506840682637) (lf 121506840682637)) (node (lf 8412634141899923931268) (lf 1071957873766563896) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 13282160193960349040712) (lf 136348502524000))) (node (node (node (lf 1409392645) (lf 116560715481146) (lf 1409392645) (lf 1409392645)) (node (lf 837765199746654346) (lf 6789068428839538032652) (lf 837765199746654346) (lf 837765199746654346)) (lf 7449731147) (lf 2007277)) (node (node (lf 1302667) (lf 918833288486420532) (lf 1302667) (lf 1302667)) (node (lf 3959857203) (lf 8191246162823429537812) (lf 3959857203) (lf 3959857203)) (lf 135804653068439) (lf 3522861)) (node (node (lf 86871553228934) (lf 112158642536524) (lf 86871553228934) (lf 86871553228934)) (node (lf 12819308721) (lf 6789149506826970382372) (lf 12819308721) (lf 12819308721)) (lf 6510223393) (lf 3359083)) (node (node (lf 6375858207) (lf 8191020976244990836744) (lf 6375858207) (lf 6375858207)) (node (lf 8486430125394151096454) (lf 8191327255104513048646) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 69826572574827) (lf 774704904257503260))) (node (node (node (lf 188423) (lf 13691240524) (lf 188423) (lf 188423)) (node (lf 103915460059277) (lf 7969669056758351577100) (lf 103915460059277) (lf 103915460059277)) (lf 101553901350691461298454544) (lf 3187075)) (node (node (lf 3288473609) (lf 102263037575222) (lf 3288473609) (lf 3288473609)) (node (lf 101716973625493) (lf 6789140491931134230550) (lf 101716973625493) (lf 101716973625493)) (lf 53332287332425) (lf 3277119)) (node (node (lf 5972959253) (lf 1080980467258097748) (lf 5972959253) (lf 5972959253)) (node (lf 13356277955) (lf 891803991053746214) (lf 13356277955) (lf 13356277955)) (lf 1099008066820260004) (lf 3219847)) (node (node (lf 10805813393) (lf 6272631650169745866760) (lf 10805813393) (lf 10805813393)) (lf 57729796874309) (lf 131407076245678) (lf 918820092333621276))) (node (node (node (lf 106507) (lf 136354743648356) (lf 106507) (lf 106507)) (node (lf 7449485359) (lf 7969885229540465754124) (lf 7449485359) (lf 7449485359)) (lf 1531270608053633044) (lf 3211535)) (node (node (lf 10134659219) (lf 126452293746742) (lf 10134659219) (lf 10134659219)) (node (lf 16644513972) (lf 7969849206241004863510) (lf 16644513972) (lf 16644513972)) (lf 136354006204616) (lf 3342667)) (node (node (lf 12550660251) (lf 1117019159478976608) (lf 12550660251) (lf 12550660251)) (node (lf 97926681079912863791333380) (lf 7453340390867895566392) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 135805189808295) (lf 1032203)) (node (node (lf 1351717) (lf 7969822176946659196936) (lf 1351717) (lf 1351717)) (lf 118760746287240) (lf 2007267) (lf 102266124582956))))) (node (node (node (node (node (lf 155659) (lf 125355869110316) (lf 155659) (lf 155659)) (node (lf 125906229436579) (lf 8191210127429340741640) (lf 125906229436579) (lf 125906229436579)) (lf 13893214411) (lf 2023603)) (node (node (lf 1269899) (lf 136355548954736) (lf 1269899) (lf 1269899)) (node (lf 7449468967) (lf 7010438369321756573716) (lf 7449468967) (lf 7449468967)) (lf 121510599237781) (lf 3227927)) (node (node (lf 12013723795) (lf 918844283602698312) (lf 12013723795) (lf 12013723795)) (node (lf 105015911276715) (lf 882787997316579350) (lf 105015911276715) (lf 105015911276715)) (lf 122060556353738) (lf 3539277)) (node (node (lf 18143888236557) (lf 1117024657037197408) (lf 18143888236557) (lf 18143888236557)) (node (lf 125907840311491) (lf 8781505964177399201848) (lf 125907840311491) (lf 125907840311491)) (lf 1108016365720617126) (lf 918836587893719098))) (node (node (node (lf 1335435) (lf 13422362678) (lf 1335435) (lf 1335435)) (node (lf 1035923583015338118) (lf 8191327221019652587528) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1062962225558880396) (lf 16577781975)) (node (node (lf 647185) (lf 1116987273641721900) (lf 647185) (lf 647185)) (node (lf 1369155862660497424) (lf 8191093040436098662420) (lf 1369155862660497424) (lf 1369155862660497424)) (lf 119311441748119) (lf 3227941)) (node (node (lf 117110136283269) (lf 109959619362888) (lf 117110136283269) (lf 117110136283269)) (node (lf 12685058221) (lf 7969786158045244817434) (lf 12685058221) (lf 12685058221)) (lf 105785658228184424395685918) (lf 3342687)) (node (node (lf 8117414157133615890572) (lf 7231754255613330292744) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 56630687899719) (lf 7969885260326791331908) (lf 56630687899719) (lf 56630687899719)) (lf 1630363545429098538) (lf 94568469331996))) (node (node (node (lf 9463472261) (lf 13422559304) (lf 9463472261) (lf 9463472261)) (node (lf 26941055131661) (lf 666609716033650700) (lf 26941055131661) (lf 26941055131661)) (lf 14966972619) (lf 134156258083004)) (node (node (lf 1695879) (lf 1035926877187604532) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 999880488116797460) (lf 12550824099) (lf 12550824099)) (lf 9076798002144061472918) (lf 3326257)) (node (node (lf 1543675913) (lf 112158642618444) (lf 1543675913) (lf 1543675913)) (node (lf 12685025441) (lf 7969786164642314584102) (lf 12685025441) (lf 12685025441)) (lf 15369789635) (lf 3162479)) (node (node (lf 10671579287) (lf 7305586267904576503816) (lf 10671579287) (lf 10671579287)) (node (lf 44535120453701) (lf 130849266532432) (lf 44535120453701) (lf 44535120453701)) (lf 69826438291503) (lf 810733701276532764))) (node (node (node (lf 1368199) (lf 14362083414) (lf 1368199) (lf 1368199)) (node (lf 130303739076749) (lf 8191093036038052151308) (lf 130303739076749) (lf 130303739076749)) (lf 1745107) (lf 3211529)) (node (node (lf 9731940489) (lf 1117004865827602486) (lf 9731940489) (lf 9731940489)) (node (lf 34638441930791) (lf 7969741119849947774998) (lf 34638441930791) (lf 34638441930791)) (lf 66526963769417) (lf 3195205)) (node (node (lf 5973155873) (lf 1117010363385905238) (lf 5973155873) (lf 5973155873)) (node (lf 14161600707) (lf 972868785957175334) (lf 14161600707) (lf 14161600707)) (lf 61029942616135) (lf 442379)) (node (node (lf 2886000675) (lf 747672310303211528) (lf 2886000675) (lf 2886000675)) (lf 57730333810761) (lf 7584161873) (lf 1026906483659112476)))) (node (node (node (node (lf 548883) (lf 11543756844) (lf 548883) (lf 548883)) (node (lf 810742502000967812) (lf 7969876220142187741192) (lf 810742502000967812) (lf 810742502000967812)) (lf 44535388921869) (lf 1108019663920054450)) (node (node (lf 42334217805837) (lf 810742499382820908) (lf 42334217805837) (lf 42334217805837)) (node (lf 12819243183) (lf 7969687075554907602964) (lf 12819243183) (lf 12819243183)) (lf 9003002018649834406036) (lf 3408153)) (node (node (lf 7748434236364146507923) (lf 954873080621727816) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 855787295844221098) (lf 909809593470238742) (lf 855787295844221098) (lf 855787295844221098)) (lf 122059885199514) (lf 3293521)) (node (node (lf 1279038238836817932) (lf 1080989263351119972) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 125908377215173) (lf 882806689014251576) (lf 125908377215173) (lf 125908377215173)) (lf 66528037642343) (lf 1035944471588290644))) (node (node (node (lf 1597603) (lf 786486) (lf 1597603) (lf 1597603)) (node (lf 1400875) (lf 5534689831825006821388) (lf 1400875) (lf 1400875)) (lf 1695823) (lf 66527500640313)) (node (node (lf 647215) (lf 1035922480751755308) (lf 647215) (lf 647215)) (node (lf 16174686383) (lf 7969759133148945661972) (lf 16174686383) (lf 16174686383)) (lf 135804250415303) (lf 3260711)) (node (node (lf 954862087049461892) (lf 954875279644983372) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 69823216705591) (lf 828750299346173984) (lf 69823216705591) (lf 69823216705591)) (lf 53332690018385) (lf 3457381)) (node (node (lf 4228128799) (lf 5534689829625983565832) (lf 4228128799) (lf 4228128799)) (node (lf 98531217821735768159698950) (lf 999906875724660804) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (lf 16175177901) (lf 109961632350236))) (node (node (node (lf 10000375941) (lf 136352864600136) (lf 10000375941) (lf 10000375941)) (node (lf 1351106279510409228) (lf 8781316788803793485836) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 16040845519) (lf 69826438225983)) (node (node (lf 7600842271574581133446) (lf 98964503003188) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387139475112869924) (lf 7305631311597431685142) (lf 1387139475112869924) (lf 1387139475112869924)) (lf 48934106603593) (lf 3473717)) (node (node (lf 3825475607) (lf 1026937269984690260) (lf 3825475607) (lf 3825475607)) (node (lf 104466222547104) (lf 7453313359374526644262) (lf 104466222547104) (lf 104466222547104)) (lf 1035953273856082082) (lf 3342703)) (node (node (lf 14966579351) (lf 675614717875765256) (lf 14966579351) (lf 14966579351)) (lf 48933703852103) (lf 132507192058063) (lf 954848888547098652))) (node (node (node (lf 9740205138888510980100) (lf 15301640288) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8707709976289488486540) (lf 8191147079233580695564) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 14430134467) (lf 3326217)) (node (node (lf 11879456905) (lf 117654187327542) (lf 11879456905) (lf 11879456905)) (node (lf 93696104730989123407855638) (lf 792716003158392854) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (lf 119311441764553) (lf 3211591)) (node (node (lf 85231410240267290920763402) (lf 1080981566769725526) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 1613893) (lf 8781478938181588418608) (lf 1613893) (lf 1613893)) (lf 108203214782563847118798918) (lf 1106016)) (node (node (lf 15235063971) (lf 6494019600652427411464) (lf 15235063971) (lf 15235063971)) (lf 119310502125765) (lf 132507124990128) (lf 85770363469852)))) (node (node (node (node (lf 1138821) (lf 116560312827956) (lf 1138821) (lf 1138821)) (node (lf 8412526040113556504708) (lf 7969885227341442498568) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1495239061920104460) (lf 2007221)) (node (node (lf 81000834017453136398098442) (lf 918828888426643500) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 16040452267) (lf 720657309608706068) (lf 16040452267) (lf 16040452267)) (lf 1761367) (lf 3244315)) (node (node (lf 5704687637) (lf 1026930672914923592) (lf 5704687637) (lf 5704687637)) (node (lf 855786745484361882) (lf 1071939182068891670) (lf 855786745484361882) (lf 855786745484361882)) (lf 14832804045) (lf 3473749)) (node (node (lf 88521223348365) (lf 1117024657439916144) (lf 88521223348365) (lf 88521223348365)) (node (lf 125907840311429) (lf 8781541992974418231352) (lf 125907840311429) (lf 125907840311429)) (lf 66527500738633) (lf 125353386082400))) (node (node (node (lf 1409359877) (lf 16643981366) (lf 1409359877) (lf 1409359877)) (node (lf 102816082649251) (lf 6124985642184786214924) (lf 102816082649251) (lf 102816082649251)) (lf 7449747535) (lf 1121531563521802424)) (node (node (lf 1302673) (lf 900818887963639860) (lf 1302673) (lf 1302673)) (node (lf 1080961229026328720) (lf 855765300040679444) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 122609976631447) (lf 3309867)) (node (node (lf 5838725143) (lf 1035940071327137868) (lf 5838725143) (lf 5838725143)) (node (lf 12819325087) (lf 891800692518862880) (lf 12819325087) (lf 12819325087)) (lf 6510338081) (lf 3178857)) (node (node (lf 6375596059) (lf 7305577260705321746440) (lf 6375596059) (lf 6375596059)) (node (lf 127008023044291) (lf 999907975236288582) (lf 127008023044291) (lf 127008023044291)) (lf 1080994217999302828) (lf 125354795368476))) (node (node (node (lf 13221666949) (lf 125358016593996) (lf 13221666949) (lf 13221666949)) (node (lf 130304007577771) (lf 7231799293808627335180) (lf 130304007577771) (lf 130304007577771)) (lf 101553310987325458780586000) (lf 991345)) (node (node (lf 3288473613) (lf 9150666023434607001652) (lf 3288473613) (lf 3288473613)) (node (lf 1387139475112755220) (lf 720658410730946582) (lf 1387139475112755220) (lf 1387139475112755220)) (lf 66526426882121) (lf 3408183)) (node (node (lf 5973155863) (lf 116556689047636) (lf 5973155863) (lf 5973155863)) (node (lf 4765294659) (lf 828753597881057318) (lf 4765294659) (lf 4765294659)) (lf 1603336999258325028) (lf 3252619)) (node (node (lf 6509830173) (lf 7969714090555602108424) (lf 6509830173) (lf 6509830173)) (lf 48933166964745) (lf 1080995317645164718) (lf 8486403079600620503068))) (node (node (node (lf 109960357789828) (lf 1032288) (lf 109960357789828) (lf 109960357789828)) (node (lf 3288719403) (lf 828739302619283468) (lf 3288719403) (lf 3288719403)) (lf 48933972254741) (lf 3293453)) (node (node (lf 1543675923) (lf 8456503350) (lf 1543675923) (lf 1543675923)) (node (lf 8120639543) (lf 828744801788035094) (lf 8120639543) (lf 8120639543)) (lf 119311374647496) (lf 3342663)) (node (node (lf 102815008792731) (lf 1117018059967332448) (lf 102815008792731) (lf 102815008792731)) (node (lf 55531042054213) (lf 8781623053369664536624) (lf 55531042054213) (lf 55531042054213)) (lf 135805726941383) (lf 16107044871)) (node (node (lf 12013887651) (lf 7231952413996934955016) (lf 12013887651) (lf 12013887651)) (lf 118760746303684) (lf 679987) (lf 1116978477951549468)))) (node (node (node (node (lf 1204359) (lf 126455917625396) (lf 1204359) (lf 1204359)) (node (lf 10847144912192639614982) (lf 909801896888844296) (lf 10847144912192639614982) (lf 10847144912192639614982)) (lf 121509793800333) (lf 7986798647)) (node (node (lf 7527046280383705464964) (lf 963864884700430380) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 6272631656766815633428) (lf 1450033) (lf 1450033)) (lf 48934106488855) (lf 3473693)) (node (node (lf 117110136283283) (lf 1035937872572366920) (lf 117110136283283) (lf 117110136283283)) (node (lf 12685107357) (lf 999881587628425238) (lf 12685107357) (lf 12685107357)) (lf 69825498701911) (lf 3162463)) (node (node (lf 6936696433977169445004) (lf 5460866824533992112136) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 8412670170696942895236) (lf 972878681561825336) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 13282196222757368004680) (lf 126452897923174))) (node (node (node (lf 2483134469) (lf 117660227125306) (lf 2483134469) (lf 2483134469)) (node (lf 837764100167843978) (lf 7010429357724455305228) (lf 837764100167843978) (lf 837764100167843978)) (lf 6375989319) (lf 2007261)) (node (node (lf 1433739) (lf 954862083492184116) (lf 1433739) (lf 1433739)) (node (lf 3959873587) (lf 891794097059708948) (lf 3959873587) (lf 3959873587)) (lf 9076798002144061571270) (lf 3178801)) (node (node (lf 963857191810515078) (lf 9150611993433217990732) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 12819308705) (lf 7969759141945038684196) (lf 12819308705) (lf 12819308705)) (lf 6913040483) (lf 3441003)) (node (node (lf 10805829787) (lf 666607518621007880) (lf 10805829787) (lf 10805829787)) (node (lf 8486466154191170060422) (lf 972886378143219782) (lf 8486466154191170060422) (lf 8486466154191170060422)) (lf 69826572574823) (lf 8486276978811053899804))) (node (node (node (lf 319495) (lf 117661971955796) (lf 319495) (lf 319495)) (node (lf 130303739125901) (lf 7969687071156861091852) (lf 130303739125901) (lf 130303739125901)) (lf 101553901350691461164236816) (lf 3227907)) (node (node (lf 5435957257) (lf 109957605818422) (lf 5435957257) (lf 5435957257)) (node (lf 9002857885867424759972) (lf 7969732112650693017622) (lf 9002857885867424759972) (lf 9002857885867424759972)) (lf 66526963769429) (lf 3309887)) (node (node (lf 3825377289) (lf 1117009264277127252) (lf 3825377289) (lf 3825377289)) (node (lf 13624713411) (lf 891803992664358950) (lf 13624713411) (lf 13624713411)) (lf 1099004218327990436) (lf 3416479)) (node (node (lf 88521290514576) (lf 6493992579054663139336) (lf 88521290514576) (lf 88521290514576)) (lf 44535120437257) (lf 1974385) (lf 918820094346887196))) (node (node (node (lf 221195) (lf 15301853284) (lf 221195) (lf 221195)) (node (lf 3154468903) (lf 972854491232206860) (lf 3154468903) (lf 3154468903)) (lf 1531272257522401300) (lf 3244303)) (node (node (lf 10403094675) (lf 8456585270) (lf 10403094675) (lf 10403094675)) (node (lf 1531963) (lf 855766399552307222) (lf 1531963) (lf 1531963)) (lf 14967087307) (lf 3375437)) (node (node (lf 12550627475) (lf 126452293746784) (lf 12550627475) (lf 12550627475)) (node (lf 97926681115943860034904068) (lf 855785089639366712) (lf 97926681115943860034904068) (lf 97926681115943860034904068)) (lf 1108016365720846534) (lf 1138814)) (node (node (lf 55528894341157) (lf 8191183105831576469512) (lf 55528894341157) (lf 55528894341157)) (lf 1663051) (lf 2007251) (lf 112161729380396))))))
set_option maxRecDepth 524288 in
private def p23046 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x32fe02f8cbe844b019c1124ce38c461d7a618c519186130760448c1c982702246094c158112305231cc6110c710966044825881470214051409f810a027a2aec6130ab90b8e30b82e2979f019c5e7440981161022114c0670451089e0338226848302241204239811208e211dc089047508f6044823c847f022411f448f8c2a123a1dec069077904f6032813c828701940a1407980c601e204ec0850139026e042809a81430214050414180ca050209fc065027d156e309855a8ac7184c2b1455f8c26157a2b0c6130ac1125630a849489231854248448d8c2a1232249c615092501d6031807485c3185c17042e58c2e0b9216fc61705bd18de30886368303021c0c043bf80d20efa1e0c06907810eee03483ba99c3188c6134bf38c2e2fca5f7c36517dd2f7e0258bde97c701345f1422d80ce08b266fc1c118af019462b46bb8ea21aea66ec32304d5335e0c181de8d83019466b419f864a067a319c4f30c4a18ca35ac6c10d6930e603281c11871327e2da8422878701a41e14c958a5a313e236850c8dbf1c9436f46db850a017c0da8c9f0d5a313a358cc950d611ab635687570db51bf637086fc8d271d6c3494cdb80fa035c125803f0121336601683a099af070409e4cd58382033a038c0ef00ce01c41124cd3852e1772625c063009601d2058c0b10bca312a668c44b0b111a0634080b098bb011c0318c5c999f012c5f34ccd8096301a665c02100e3006c0384c39827a006461c407b809a01ea664c5e508b1331e0408c6e998b1bb43324cad80b632b2661c53308b933061ad840498d731ac0584cbf84fe313a65ec6ef0df71d7437d4cbb81120a2c067467b80b602c433d875b0cca01bc0018c5285670acc0674cb981e2077a65bc067051a033a65ac1b500fe03ec1768c6e99671594115c067045532c601a8094995f17941534cad854e2ffc6274ca98862016c1ad8ca89957016c654c3d3075519fe33f80b0994f1c2422c467f8cfe19a403746858d0a02c2202c5a30809329629a8bd8994719a43864ca18cf602c2625cc4b054d314e629821c993f0c041984c9d8a6a117264dc1a9193531ae63582209937193c19946dd8e961b7264cc2910bb9325e03281cf095a04fa374c7570dd11bde37086f6992b1c9434d46638cc602c2630c1eb041d19f633e80b082df0c040588c6102dd2f66058845d17b219ea649c2910bd930f607e8c3c992319a433a4231860208c2647c659123530fe0338c3e991b02041184c8780c6321a35bc7110dc219e233bc6b70e4a19da636c08501d6098463646618cc21c42112c28d0449322e05b80c318e530fe1468c3e9193195446446838d0602c2644c2bd05a1321e0778c72990b0d4c624c0e91891320e0e48338987b019461e4c8185ba083a63fc0cd067131f63ab86ac8cd31d5c3344c6f80ba02c4637813a8db31d8436c4c7b81960ce263bc6b50d820a8a339c75d0ce531b6028809a98d731b435646a980be31da331c67b0eb619c2330c0b10cc61a1232ec6a90d62197433086650dea31aa63cc67f016131ae635806e8de31d5c3784c7783ce0872152c2a5016131d604882a10ce61b063ae86c098e701240384c71809201ca343c7570d0d31be3438c6d8eae19fa152c683054a1b1633086c498d700141d54c49810a065c6244c698532319e03382248d331d2c34c4c5b98b61aa2632c75b0d511a563ae86948ddb1d6c3764c638162318634a875d0cf9317e19c828f06a5317607380708d131a243a586ae98b71d6c33242198112086262cc6610d61315e07e813c98ab0a3c19c4c538d6202c4330868284330a5411e42118422006c10c4c5187ea01da627c1e70435313615080b118971afc3ad867a9893013c04d4c47901a19444074c45816e310e05c83389883019c14c8c3f83d2089261ec1cd027901de031807698770074017820e987303b4038438b8c2a0e2c28b848c986f07cc0fa860e98370c9428d8c1a8ebf184427a86328d971d7c3654c35819a14b2619c1ef006130c6308846509e2049424746d58ec21b52617c5130c8d30b609c82ee8eab1d542fc469d8d3a1c563ac87148c6b184431a4c2b80aa084a614c6110c4618d419e85f2984f1844319471d8e261d8438e4c2586220c4c163823a9847228432a88ac98430b4434e86cd8eb21b3260fc2b5055e033a60ec1f9052e08ea60dc1dd0132068a60cc62109aa04e42514c17864a191a60ac2950471304e149823a9823184c2ad86410919303e00c802d073530361888315181702240f58295047509660f582590471302625d84b5021d301e03180ef00e1301632281df03860d2a601cc0314420f4450b4c0397f228941ea8a1498030a8c5ffc6a90eb61afa5fec3230c8d2fee05d80cb03bd2fe61f383cf14352fde03483bd0c4e0eea039c06301da01ca5fac74b0d112fce18d82c105bd2fc606080c7006107be0f681ef0c1d2fbe034844507752fb622780ce97d7180c30484c28c73188c31c4be98382077a5f3c0ed17cb018c0384be381da018c1fa80728e3f1d6c38f4be181fa04aa31dc6110c752f7e03180ef00e92f7622b8bdb8dda2f663ad8708898f0a442ed44c1898e18142604bd7838a077a5eac46f08e218342ff82df17a70834103803097a3146c3234bcf8af608b25e6c6090c0a16142bf829b04492f2e234846b006108b60f882930459) (ReplayFast.packedGroup 6 0xc7c5e84e03836603ec09d4e01867e0d141874dff8202006c16181289bfb09fc11144b9821212e409f4dfb837204ea69ac513080e34d26fcc0e700e937de39d86c89beb019c1138027019d1a76047869c9be70c643234df1809201da6f7c46d0a0e1e842644ded83861ab26f5c6430c82068c0d0804f013d37a62a2855a9bcf163429f8553082a379638287309bc70b1408f82e29bc30e0c1c880308d3b064434e847c99b3006466c4ddf80a6028a6eec9e116960f345a64ddb810a02242d9820b04e1316e62d806e9bb304546e14db986420b7a52dc4f31b71295e6ec8a5b081a295a6ecc40f08222c0a6ebc6230c69375615b83529ba7077c1a64dd18c4a18d26e7c5ab0c8d36ee6dd86d09b9b1cbc3674dcb85760b426e4c5cd0e4a1a0a3bfc339069d1dce3b986550efd371e2788dc58c4a309a6dec08b010e14446de4c2d8c4230b26e1c46309a611ea6e0c2d11b7f1b4c38d4d1b810a009400b80871a36067a6dec4670a19359630b8d649b771c6423d4c4f8116021c6274db98c4a18da531c18914c536de1468dac9b6b014c04f484590c6214c1ba88449b6707dc0fc860e9b63183c0fc83149b5f020413b86829b5b07a41134dab8ada0eb26d4c4091ae7144c6b94da7810610ec3944da5850a06f463c4da38a5e149a6d0c1c9061606026cfc0f11b3b070c0674d9b81e236660e280ce9b2f11341e04d95851608ea6c9c28b04a207ac11c4d918cae19444944c1188da30426c7c5410aad3636207840d1481362e5248155145d36260748a46998b10cc1e98cc5075908ce2d182329b0f00d4207809299470fa41ef8b04991b15ec11346b599461162356c089052a033a07bc0f701f628c2199c28103ce0bb411186ad06650a8613b82a10d6a32326c2c4410ace0eaa6c1c0cd0176089c00d80749b0312c46bfc1c7020a04fa6bec44b07811e8622287a09af70c2c60a426584ca03ac04f4d79869a06643234d4b865a352a174cb5305d22b9a6bbc53f0aa935d623184cd08f535ce2368508826703fc0c0412d82660064096438b88ce0e2a6b8c46709191e861b283bc8f371e8432a879a874716ac2fa4399873200741d14d6f8c1615826b6c703083135ae2888467091d35a616083149acf119c24943618c1215742ad805906c20e6a6b2c3210c8d358e19082e09ac30e4c2b04d5f8a2a30460bd8508871f0e3c6084d5d8a9200c26adc6a50e1535662a4854700610ace2338506855b0ab41594d57863a191a6aac12505c5354e08c818e9aa30ac41a745ef8c6a0cf42f74d4f852e35360f5823a9a97074c1a64d498a8216a234fc4170e061a7a6a3c05f0dea1bc462c8c79001208726a2c083087a1ca26a1c08501d2033a6a0c019041d34fe3218645084534f6289850c9a770d741f783ba842b0b7402a82149a730eac662ccc500dd34de01d80dd07ca01ba198c6830dbe0cc2360c1050d8134d6294846d0a0d34ce02c8213042200bc09283a09a63042c16081809a5f071c09e4d2d81fe06fc0c981809a5708441948d298422084c16182e09a4f03640208413012908ce12281e5046515de24e813a868f15c42bb860e84c30d1c1a480f11892065c027826504c2027468285170c2a3472692c5190c8d348e1768ce49a430da41b3860e82df0204140816e9a3f0ca416f4c5b98b6087268ec3470c8d346e09785190345346622583c29a2f10d43944d15805604a2689c3430c8d3446337871108b9343e0e7813c9a1b00645f24cd580ca3352685c53f0aad342619b80ce9a0f07445f64d05825604cc08082de9a0714ec22b4d0186ae0ea267fc13f005a0eea67ec21d00220eaa67dc2790ad2178c2e54bed853a2fb267cc44b077533de209809299eb145c24745598ab2191a679c35d073533c6017839c99df18443234c0184f215a42f18c010439329e3948ca699db12b40a14ceb86ba0f0a674c2ff0671339e24b85650785330628b8646996b19a40374cb1889a0d741de4cad8ad632ae1ab83aa98ef0a74136c44d019d09a6136864304d108ce13b8c77046532863848456993b19b436282a08337066c0ce864686c70d8c1b0860e990301441338421013d31d60db872898e701245f24c6b864a068a629c0d7007e092c602c07d18e92fe602f8c528ec3017c635475d84f232b232ec0610cb908c604082308eb710d464e475984f60a9a202c08308091d5e0418cc08eab0a1465a47538a3630123a8c43319551d3e03e8cb08e9b0154640474b87d22fe2037c05b00dd086e02f821a812b01f404a4233810208ca0b8c07f02e105ce03f8172875701841d5409180fa0242201c08308050ea603083a8875f01841d743ad80c20eb210fc05f043d088e02f8222843b017c10e422180be088209dc05d027510060418400812701f4049409780fa025a319c6110c651d1e0328c728e831d643aa47358eb21cd2396c7590e59004e3ab80128d4f1d5c35347298eb6328237cc75b0e8d1b8e3ad86f88da71b8c36946bd8dc61af2350c6e30d411a4637186908e331ca438c47058e521c1239ec7510e811c0e3a887028e5f1d4439745f98ec217e239dc7610e791b86370874e8e731b8439d47278dc21c9a388c6e10e211bae37086ea8e4b1c943a647238e4a1ce2373c74b0e451a8e3a586a28d4b1d74373465f8eba1a922fcc7530bf1004e32f801299cb0c040da82810661)) (q (ReplayFast.packedGroup 6 0x38ae0db81728aef06ec2bb4dab888236aa67bc0d919ed367e1478d9e9c5307142964e278b5a17d2118c28104611d6e071875a8eb303843ac475788721d5a60cc51518312e9e2888ba6957b10c455e40d5807a0352712c1c1027d388e14d8c8c982314546084d2f820a34ba3a7c0d30e9d2d861608b6084b30a5412c4ddb864e376a5f6c09d00a62fb270ec5af0b5a383c70e80bb1826028270ec5af0b5a383c2048c13003a028a707cbd9013e37f600d801d1adf08ec06684089a7315b430c4c1982f6142a609c6430c82300e0bd85090c1a0c525f6c04f1acd2f6605c80bb047600bc2044bc5889e0a5c0674bbd889612a469d4bb5849a106435e8706974f05ec5634ba583d2319a5d0c1171b852e4e3028c2696c30c6c1874b5f851a08aa591c1e904512c7e30585849633037430c465d85820c6c18845d788920a5c2eb46198c321972531c1e71bf927661bc8d8e8b3327645318b228b2b16542cc492387a61e3a48fc5bf124616ec49345bf8b7e16f448f458f909e163c42547838f06300a3c9c31504a230323a5c783144a1d2c51447838f261e0a4dfc9db139e05144df4b13909216662cc887c90870de41bb88429617018c0738bec95d301245f04ad583d6084a563c4670a112b0e2a68030957b0d642068400957307c46094ab7808a0f742a8837c95570c9c6b745d58f4e1edc0ff87a88ba7174c06685d4953709ec07285e917b12a56029809a950b0f6c209804101b210cc1ab8a851c261bbc37886a50e1a0dec2708456950b0f6c209804101b2134c26a837b1ab6115a52fc4d309aa136c4aa4a2d80f201dc05d8a1f803a0eea353c56d1c1d080633a86a70401285e28b8492940f078c70b4259860a09624ffc20f0ac127ae1e68bb093b3062c0c28a5e8f1f1e3c1ef83e5177103560c580d50125273630484929393145c23284928edb0f443b649bd8c4e132204ac24b01291e3e3c78ba4935716ac6f44661829a2c1a22dc66108b51e7e38d86d305ad1e263c48ba707da2eaa3c4c3e30f111e661e683d907ae2eca3cac1e717f11e4e1eb83d907a62f02354c27f0d511e363c68a168f23287c20889aa8f1f0fac5d5478d941e0f2c514478987ca2efa3c1c78307d20fac5df4783976a0fb45dc476d879628323b5c5450ab9161e30486030989160e2c386030b051da60d68a2e8ecb0d6c20047638b5a102230cc011000634e223cc5ab0ab5031e19182b106a5030e2898d648047199437683a8802b1e240348063002a13cc27a83f906de1db43c484cb00ca18d430c8623018e1e343cf8023018615ac58f81531741030e3c1878f0f26118c09c84788047019403189ff139a28b417589ea802b1e24011806500c6007c00a876901861e443b283d307a2273c3b18e1d09e204bc55b876a8ecb1d94031806900ca271c00f80150ec63874278812f0ed6045c4db476580d2019c03283eb16be1d9458647918046018c31a80c70f1a0f4c1e88a2c8f1b01a40328063172628640a98b0a81871e2401180c3016a01a403282fb064218d43038625018e0b8427b812503be1e644de83d317251e263c4806900c61e423c4c78900461e340348063144e0f4c5de479187f61da23c4c06900c6309c31283fb0f111e360638c268047008c06389c88f131e343c884e90f111e3626a84d90f19031e06380c30c4a14b2011c02300d2019426087951c3a2c623cac79509aa1dba3cac065004601a426087949393008c61341579382055c4e849b9829e26ba3c2c14513851e063c08163029a056454247818f022a540a98a828f03051c0af8acc80471e0401187848d13088c344813a8eeb27240a289b88047031c061852d09e212ac31a82fb00461dd43b4478580ca1e142788e1d162526f60a9816315a91e163c084f70c4a1e1431a479980ca018c4ff89cd029e27623c2c78109ee189403480650992182403385850f32007c00a82fb025e26f43c28147029a2a6a4dec06500c627344de89d88f331e7c0348063003e005419f82fb025e281c50c8a2d0f3227aa503c0690f0a051c55a8ac7157a0bb44f5c56b0f051e160348065163e2c2c1ec87688f031e043c249bd828a26f23ccc06500c627341768a068f0b030c06384f30a5a375c3c287988f0313cc27a876d85f61db43b7876b0f02167c3b1479f80ce0194031801f002a27ac5748153028e2d5455582fb025d1e160348067178a2edc2b58b608f031e0432a87848f2b1e5432a87908f331e7c32a879895131b2c16849e7829a056454447758ec601a400f80150ed604bc08b8ab907b22b0a011c76900d2019c03280630046005450a8a251392279c1e58e1d0ad62834278877518320e7a55bc117137d1d963b282fb003e00540a681471c3a0bb4278812f153a0cfc55b4e2186320d3a70fc5150c8d1c7608b8c890da21c646e144a39b7e322223cc4a30e3a11e270ec76d02721d926b7c5b3041635bc16f4c1980d2019c32fc5450b09167e231821f0e3a306210fc1171ae9080e0f186ef0dea197c62c87230406087c17a859e9c372f9470cc01b18cd385e13c8bf88cbb197410e431d863a0c4270ac515034d384e1ab83c9075138460f18e0f850e0872706c519091937e622b8cb5996a1c32023c0471bf131460268c509c1700740118029005e2f2c2484e0997e20ef2703c44d0779381605d80b90bb930de61b8c6697a3) (q (ReplayFast.packedGroup 6 0x17e21cbc5630aba0e5c6ae41318a6604c4289898311b517be64985f48ac332642fa4099863e144c6f3840702f614e428486090c1a30341888561052a106c1cb823b034602640108dec8a6704c428985330c2637ca299c1310a2617bc29989830c5710543f64099813239622f7c1310a2617bc31589830fed17be49281310bde18b428984070116260c2898df30bfe14240be872b0caa1e7435c472b8f4a1ae660f8e268bf717ec16b46919b822e82316c11907fe194432c89790a8222a40ff85ed0b72169439f86cd0e5a0b5c31685548c9b04e438d869102d517be3f08513111d155e20c8de50aad105e1bc808f0e0d04c60988539082e093420b86bd124a254420b8131124a0ffc3fa85ef0caa0c644a78541113607fc496808f11b633bc28188eb062a0aec30385fd0d721cfc12785a5053e16e42f845fd8d9a0b3c2fdc2f10c6917be20b8925026217bc3fa853912be0c64677850312ae0c541898607113a25640ff8635025a0cfc08981d704222a422f7c62911b5105e0988539082e1fac4928951124a04c429c84170f8e0ffc29e87dd0fce15040ff89d90e561cec4c285a48aa719242d2453d8f8619543de45398a2a0c7c6014417924a25444928417119204641ff869f0a02023c29c865512e607fc1bc84190e0223d4366864c8a7304644c683790a71140645886551149105e4928951082d13ce45a8655114d105e2f781190262395449283ff0aa62ed420b86550a7a19142808503062a0ae4279808f112221ba279c6551276235447289770a8207fc30e86cf0d9217e439784631b1e24c41bb84f3120914f649285ef082e2ed41ff8553023214f40478891063233bc49a453d9caa0ffc29e854103fe0c646f98cef0bf617f447382bb05aa1b3c39e88bf0b4a1f8c4a1453d930624fa20bcbb507fe24942f78553023239546a985011282023c448887e8323105c29e8190928325244a0893d0f2e07fc36786d10e5e1c646c78d7506ee24cc27989069aa72ed41ff89250bde154c6a9808f1122260c4c84d53930625225dac925101e195440249838c2237ca383c11908321c0438387150d4211f46a9846102da142244bc8990caa225a2a9c6590ca2154c42e808f12f222460ff83791305154e3288119115a22642a083791122390436786d10e5e1c642a945ef924a17bc4a8c9510812256e22485ec92a300bc00e8e32917f150c2e285a48bdf04c449283ff0fc222fc322850306260c5430388cd118a22ec2a08379111a023c20c86ff0e7616942dc85ee917f1f84447c31919de20823f1c5b90afd1f8632c8e2e83f335bc6fe8e0f1cb504c609881f9111e09363f186550fc107e609889251ade07e445f824d0d7b256c32a8950849b08bc1ff88c11a921d1435e889b03fe09340478947925e1954496489b913a195444d48c192b219544a748bf82621fd64608655117d04c64928d6f03f208bc1ff8131111e251c3f5c7f50caa1faa4a3c88f0fce352439f872d0fba1fc62ea89d88fbb1f7c32a87dc8fcf1fc432a87e68f8f1f2c32a87c6911f1454299c17b1be617fc28444158cb238c2098c9251ade07e46fe8e0f17b208bc1ff81830262223c08c84150a661a7c1bc85390caa22940ff808f176914e64588539011e35b4367469f927219544a3453991621a7c47f4415823208bc1ff85331a921cfc3a186cd0e5a1c54382897706f2276420a847f03fe14e440249778f2e1954472869f112d1e5e44c88e90d3f07fc326c2bb05a914de49d8655129114ce04583ff11aa14cc32a87971142023c525864d0c9228fc5278335066e1124067453392f222b40478a4b0a6e14cc34f8190926b264432a897691ab24d432a8940911f223c464c8c911a9223e1ff88c51a921d0c38288bb06f21064047888d911e195444648bb917a195445d48c591a219544624e5b863e05ec72cc12f034935be015802d1add07e66fe81f9005e38ce1b5835f13fd07e620481f917e1265616a85f708f926162dc85ec930727646f2841891b738cc32a865912bd1fde4ca8655130518ae32c86511309154e2a9862b08fd1fb63fb86550fd9233646d86551199379e239817f0a11115622a8de69caf189c2bf4e5586ca11142044d51864635422c8c59110f1394e00e835f092603fc09449539ca6194c32a89529ca7257432d89569327264c4cb8653130f19444c349979326262432b898a9327195432d8659132d26064c088d98caa196c4c948cb91b2232c32988ce91b3195432d88d89ca300b400e812e8e83118c3a0446f88de00c2727c625097d39361b5835f0ab507e60fc81eb0ab9392e1c68de89c9311242ec4e478a8a25ea279c62509e612fa4bdc6230afd24862de85c512411e0e2de85c512f51d2e3c1874a994f03946534e458bf6191a492c2b10be916fe2df89249c870e9c55d4e4185ea372a71fc6cd05a1235e46b86530cae236a4bac9790ca625d271ec61117f926064c28653130138ee3cf847e9c73189427b4e3783e20a4c12048d791b2194446b4e3581fe04c2266c4dd09be13344894e3392aa19444ab4e318ca21fba717c651119d38b614b85d89bf3037c6fc416f836a05ba602c0d7180936a62248da89bcf0dd46f34da581ca32ba6d1c05f1b490cce0dc8332998b10d46d14b0b81be33123aec0dd0eb91e660428b0a812b00fc04a476d87b21db23c4c7990f11) (ReplayFast.packedGroup 6 0x134626884e31221133e043802706e90b3648c84cf12cd031618f80c50c360c7c28c80c50a7a0b3446540c5818a146418f86130bee0b04092855905c5031618f80c50b8a186e160812505f60b822e2c2cd0a32031418f853d1195031616685c5018a049446b40c5831e146418f84930ade1834234846b0bee0b8c1708bd3040e083405a80c5013e08ec70081a68bef0b3446b85c58a32184c2d58df289db0c441898089058d136e26d84ed12210b1e16382c9006115be04380850349155e06680bb056d150e2d4822f062512ae1878c1d0c1d10563098dce859b0b3428c831f08ce36f45d3817b0a1a111c167852d0aae105424684930956048c2a183750c1615bc4cb82cd08ce14640bd850d174e111c2ab849302460c7c6de82cf0a5a1234255854306ea182c2b784150ca619544c3456f8b5627fa2abc3930aa70d7c20445438c260b1c2a4860e8a7b16ac677453982da0c4222ac6050902309a20ac46509e2123217ac5850b020b5622683ba859f03240e88c2483f316c4725418f8c2616c45e840998a2a14e40fc85b1013105f6232856e826304c428884670a1205b45d3817d0c2a0b540c888c90fd60b3c34f86551162063c47f418d83ae0632167c939114a063c47a41918b5e355a0bec1310a222e9c0c884670a12394c16a8e5508120334224817d12f6160c2a68c6682fb04c423385110a1205f40c882d51caa15bc6f38ba71ca61024224862d0bee04fc05d86151be616bc5f6816d07fe171416785430caa1922167c51108ce0b3c32a85570c3618ac17a818f11450bd645f853d1126105444f42cf8a82154c35e82cf0fbe1fcc22a87da859f07fc2a082f5120e25142c682ce8d7b24f417a87ee8b8b235446287e70d7a1954450853d0b891af645688fb031f023c0c74649916e231c20a88c28c571f943f484150fa9186e4988937082a24122fbc4f51ad60fec64385f28b8b25e445f89708b4b07fc402456f89e2393a2abc8f311de105446f4555805a00740944537809e13ce075809a85ab0b540984375862a0c4414a823a85ab18542d685171be5064616a8131174e18ac0c8813106ea185428884f31be50dd60988191174e14446f386151be616bc70e85ab0b5a119c28483750aaa150472a816d07fe07fc29b808f0a7a22fc2d286550b7219244be8a670d7a085c0f485828aab119c28885090c2a37cc2d685ab0b5e05b4455893f011e23e40c7c2bb02260bcc610818e8a7b1d143a186a10e0a1b3220ac61b0a82171445f83a70b1a1cfc39a856e86eb144423383ff116a25244c881ff011e15042ab836f0926262c09481d7003a1af42048bfb14c1064616a813103222e9c20a4191826219440c842f58a22119c04781ff0aae0dbc1ba8493122a238c09481390d7a2942167c1130a7a15520c8c5110c2a37cc2d685ab0b5e0ffc2fb85410cb224f445488f7011e07fc15d82f503220b3a369c6270c1d1b360478419031e0dbc08884928d7b1444233805900aa124a35cc8650caa2182316c5ab0bd9187e2d785ec8bf7181c31a45f78bee26422a9c8a9112a22bc22a88988a87233c46888bd11a6115445c45019256195448c44c98ca2196443b42d58fc22332126c0e9013506462fd86ce8263064435e81310b5e16b43168191049a1324098819107fe14042a0854303fe154c30f8655011e17ec47586cf05760b5230fc08f11da0aec2fd86cf05ab044c16a45fb8d761cf412785a5053e16e42f9459b8942292a2a9c5ad128d150e2d7889a8a0316ac46044c983221fd220bc13d0991064609885ad0b5e0ffc31681910fd616b432088c90a02150c20b869e8a8716ac4c6865512e514062d7850088fb372c6df847e8323187c23e8553032207fc1bc89d90e621ccc38c86d3022e26520c8c1310b5e16b431685ab03221f9a1b8cdc108fd06462a9861f08fa04c42d785ad0c5a395470e86410bbe0ffc08c808f0e0e0dc41b981910ca219542fd85430aca04b45218a4b149a10fc1d5859b0c971c8c37a45438b5623c44b88917057618742a188bf0c661cfc3a089608bf716ac49a41918262190430f847d0aa60ffc047870706e604642d5891d0bf62644319897912d635d438b871b0e061a840c845fb826216ac2fbc65912f1154e09885af0b5a18b43ee861f08fa04c42d785ad0c5a16ac1ff81190bee23542a081ff0c961ae431185fb04221b3c096873d0aa62a9a35cc6510a6d192e2d685af0caa24dc4bb8df7117d17de2d6885c8a7b1ccc369879688fb04c42d785ad0c5a14f435c86cd06f2150409885af0b5a18b430f85f707fe0464380865109e611f439f812d0b4a16e4324864b18522ad2279c5af09e51c0639581308d9b1c0409846b98d7204c22fbc5ab0b5e0ffc35c87010bee1efc3d287c28bef16bc1ff81190e56194427983790b5e11f439f88bf101111f6366871508fe11f426585f70c760bc4168472b8b5e203a380c5ad0b5e225a35cc5ab0b5e308a30fc1310b5e16b431687c707fe04c42d78e1d0b5616b472a862d0d72187c40e872b06f2150404784190e021bfc396873b13b235242d282450b72160c411864914f629bc1af83a10036089230fc5ab0b5e187c395879d0f961f243d2c8bf0e7e1cb43f8479d86f2023c20c86ff0e76208c45f881e8e5716b445d46b9826216bc446462d8c8207e4609461f8b562312299c2bb0c3e)))) (q (q (ReplayFast.packedGroup 6 0xbc01682cb06c5235e0a2814f147923560408277048a3132469c277054d1bae375867891a307c41498c66919f03f4645813c919b012409748cb8286050405b801900e92326222836507851ce62b48e110d661ce42ce42038ad6080c1d548c79a8e0eac462c00b00222fe2461c3cf1a0523061af8648917f16bc66e48bd81fa050245dc29b045522e60e68142916f045c54448b58862116210bc059042d22ce18d82e29163183430384c2915f2f2c246467f8ada15a45ca463f84f22c6211ac235002917fe0728cc884a7016c33f41318262094c2ff863f0a11094e2f582970892090411e802f04a630bc20441318cba04c2456c40d156d22ae219849f1c2522a60448293019d229e21c835b07510cee19d864687930d5c1e4847706f522962888ac691470bb45c048a1991236fc6ba489f81ba01ba44ec6e906f9226e08b8a8a9133146460b4897828e05144ed489583a237cc19c489384fa3692267c515099d22462d88d608f3307443cc409581ae02520bcc51502f11f6e18d87da911f14446b8488d81fa38923fbc2891935109e1928d78884b109c32084248feb015c607812a8fe70c9c32347f18522366a2b0c5610bd909c61398271055609023c6c085011610aa3c4c7890f191fbe0d084c28fdb0ee42e78e568fd71814303810e8fd3151c1c4855a87370e6c2b147e780ae04ba3f2c1c3033d1ade10686b68f0b1e044e8878513651f0e04587c28fc70744188447388e62da45368249168111ce2398245049629aa239ca65048e2cfa0bcc17908e51f86145823c8fbf013403b47dd8b56157230fc04119ed083e12082970c3d07b630581ed041d1f6e16082e08fab195443a47cb805635023e4c6131c3d1f0e1af80308f4b1e9454c89bb029a2a2a3dfc2b104e51ef628a873e8f4b1e8c4e5815915a51e8e0a2814713ad0e6e1cd85470ab91e5e158826b069e163e14a824089bb1374328858e8e7f0c9420a46b786521ada39ac4d70a191cce14e85dc8343112c1de417582ea06840e0810e8e2b192428647058caa211a35bcbd30b52046c17044eb86ba16a226dc4eb09b51a7e084860e8c370f441f589f88be3157430582de8b77046c01845a985860b1401845a79c0a17c22cfc5dd0be5164e14d82268b1f167c382895489cf378c17182c30061138e09282e489bf14645e58031023a123a26ec4dd09be139a26ec92b12be13744c544df89c6137c48d44e189c21a7a2c4c1010206183a2acc58f1099150e28a85068a831454677447388e61422295c3351a1112fe2628d0f097d133e0bd850c880f0d741df43ff8b2e164c426433782722bd218ac519091d0b3e60f8352846f189c30781a58a962b0a00ac0150ca2069443b422f80b20e7410fc02f0425069632c8015802a21d400a86551115063e35b845681331b8c3384015813200544378099031e1d1400a831f0caa196c4c787410349063e00a8099043e063c4ba421f802a026432a865b131e063e3cb82ce802b00546e38543002b063c3a281a5063e146c39e8981031e150418f851b0e7a1d14312861102f630442368c4f1a6a306c39a8953119614742958c950572045c00a83ff019e0cd4189822f051616a41a5873f05e238fa0c7c18f0f2e06920c7c31f0a361cf44c0821f02f61ccc0c78c1b0c0a182430684cf0622303418a8375066e08bc55c8237080e3064225844f0b1215642d3873f0e2a232c4a985bb1742194c4b2421f843e371c2a1821e8bfb07fc40745438c3606942338732843f087c3a286250cb61954308831f02f614540d28c1108da313c69a8c1b0e7a14ac64a8735119623643d188b307fe0ae42a080cf03fe17f419a873f0a85087e3cb82cf043d1e7615d82f30d21087e32d8655119623644b7895d12020aec2a0862108c617e4389821e8f2f0c7c0bd818e8c370c7c30d41a58c22026418f817b0a2a37cc2db82cf0c4a304423685290a56325439a82c9027a06923c1c6810dce148a2ddc95712d22e8446745598f0616ec4c442cf863e05ec167860d06ea119c28a87410ab106963128e550812131400e84f103491d16312874385f618d23a0c51b0e7b16b467745a78a82169a39acdb106e90b3e28a817b063e357c28682cf09ad1cce0bd831f1a7a357c20382cf0a591cc607681a68d971b2c347426d80d209b2396c58d1aed1c062fa8ccd07f1156600d802b0349063e16082fb0e0102662ac818f01311c1e08b8e3a8d7b0a6c61b420f8ab601641074559831e156234fc4e909aa2422272c4e509a624422acc31f058205ec6068bf3062a19743098706818b02ec2964099818a026434f831f02f6156428a86130e5a189423685290c1e143416486bc8e5b145418f8cef02f60b3c29680c1019a02ec2238c251bd6143419f872b8c0a18d2383c51502f60cdc19f8df31bd602ec5ec8c9518311c16274890c8e0704240a04701981a0b7a366c6351c7218ea35ec409003a069609781a48d23045c34845bb8b7625fa34fc9930a2a0c7c20a4649888e102204cc17b0a2a0264285462b83d636522fbc5450abd17162d5876a834b06840d280e9013d167e27084e51231139e4ab84e7121d1566305854906e90b3e05e82ce89af111c29644d1810a022c21444cd858e0c3a11bc02103f608dc06742cd859a13342758a5f12990b3626b84d1059914f628f859e89af252c4aa84d71215) (q (ReplayFast.packedGroup 6 0x2932560c4bb14952ade21a8ca4956b07442964aa7867a28f2550cc4114692a460768a8f94660fcc546c15114912a262b48a4c950725dc51d4a7b80c603bc0674a6f81020a0463c49bb814e02b42198431086a10dc5218a451496293c04588c90fe226ec51d4a6d992e2922535c1cf027d27fe1e38a41009a27fa533c3ab14cb15ac5264a5f81da36244cf83cf115b00e43254807827e28ba352c437149d166e0f48a350406332a281ca39146a28ec1348245100d080e4cc801b005e07d40f9820303e207f407680ef147609a40f88a39048a29245238a330a762012101c3f3095e0eec05d8074808b0d5c1e784330ee6297c0388551147603942f482030ad628dc14d80450752140c2248a45116a356c456450381da018c66a80cf145e07142cd40458aa201141ab86ef0d4a22b452286f70cde1bd439183cf0c96267c52f8071089228ec2f485030b39192e06f806e8a07159c527856b146e0a6c03386f70cde1bc43b9843300c2039469b8503133e03b406781a9038631e413d8a3e8407192c1d5407187ee29245f18a4106ae0f3c2198ccd146a25740228349147a080c0388a3694bf0fdc5248be314820d5c52788930bc228ec6668a5e87ef03b41d284cb14ca0fdc03c4a65809a2f9a530c0e50bd211721e7c3d3079e0f1c4cf85d794922f8c52045038aca01fc5188083148a020451c8999112615ac5278a370bae38dc55c85030321297e2b38a4112ba0f2c6c2864b8c96167252ac3c507a22fbc5214a5186b60d645218a4107e201ea3cac0810f2928762b684410de231f41d580110d4d27fe1e2807693fb039414383d3120927be07081b1054927764ee8a390d521acc37085cb0b46277e2828a4493bb112c0e880630d5a03b451981ad145e12ec6bf40a5814a15a435486b30dc227742d189c31489277667d89d9886e291a152c5e30ad20964040807f001228e45188c0106160a54121823c84b309e402f8bf9140e0a940f081e7146a090c51c82591af63054183837492f715a4000897a938715a405681a9148e224c5218069088a0d944ec8a3f13861ab451c86a90d661c442ff840b081127660de81b513a3292c2828a309387291c4498a430bc606a413c89c3146206cc0db8a2f149612ec0a149c38ad202b42828a4b037606c45178a33020a07746d08a390d521acc38886e108ba14842e644b9948e159413c8001133219ec2198437086a290c5278a4b137628cc0a68a2f039e12ec25c8bee800300040048c5a937715940e2844b00d215ec51b8a4d04f21dcc4e180cf148e03b44cf83eb13ae29144dd89d093af020c218867a89730ecc25c49d18896071403487731386033c076899f127a2fbc4e6c4bb1b15270e526857b146e09e42b28297147202040f386a917f231f436189bb148e17a421882a3148a091449e8bef146a12ec6678d8b133d26ee0e2844b076614b24dcc3f100e912e609f84b9020e0d1a4d9ca4d1127224c2b383d104fa179407284330d861afc36386f10df21c446c283ad0b9a17fc22e835506b6147c2058a450c92292a1eac1cd028612b452483d5149926962198a4693470cfc51f4749851210dc32781bd0a5e17343a486e70a492686144843707760ef424b84bb096215945258a490c9e06f44cbc5cd198a1b9c3a449958bc2291a4c8c56d06ae11041d7498f80aa04aa257c4af094a183a0abc15713ae2cb40a98ad282af055c0aa8169159926360aa816102ca2a0a4c5c0b717c926264c48249048a29524c4ca51048e2b6a4c3c98715821044523498788261034522498581be32d445a4981886614ec1e7845c92ff00741de497d881a22d42d184038e161bec20148b5881a22d24bdc2870cf51e1608581808f033594192812c82b71e043c2815b136205244e0497987a60f1c509497781de01e2410c145138d1b4e23286d28f1b049419485190add0e4e2d883928b33166441043938a2e0e4c3c649758492091c55049738c0e182c2bf4971806a30123c7c3d90f1d25ae0c38a9092c315ac50e495592aa25844d0824513492586123824913bd257e3038b1e92bb28d42a88a4092b31bc41d543138112021c18c831292af0224043831b1ad125564d189dd049627ba4a8c46d0a1d0e5e2d88396929f00bc01682ca8ab716c42ad494d8b5e33ba4a4c517072627344484947999a0d4a2d2c5a510dd2516308899292871bb437243c997ba229a021c043079102c607280b0928318541958d24927f0a646208c6703e636e249ec4a917dd24ee00d8cf09273013c018811d014524de07681de926b145c1c9848c8fe3113c3f847e383961f8a496c0dd0bd2234a0ecc53503b124ae2538c36923b190432181a2923707a410a49178c2a144432349158c82191413748af8a3222ba488c5b10ac5243e07f81030a11242628c8492920f2dec2b58b48920b110469c490181a601ba47fc297048123ee28b849491f3007403a482194922a3c0c38a98901b21f441081ff1019080601f824b040202520b3c8f902ce05440a789fc82cf23e44e18167139523e60b28163029a2bd247bc029073923d601a809091e303ec0b848ef9b6608e2476c14d151923ae06482b691cf0bec31d48db8032236a46fc1cf0285056e0ad88de91c72164047880891bf074c3c089b90f09085e02c80310712085a058c27d01610a860f282450541236e016839c91b3) (ReplayFast.packedGroup 6 0x9a23a4ca4703ea1d540f98a3703521d2433d4071948e07d43aa81f3146e06a403881bf0386267c5188a3f00fe0a1433d41f581be038c0fa47558aca07cc51b80cb019229342b485dd149d1abe0f98a370eaa28bc0e68a3f050a291c0e08a3301c61abc4cf83d308662a6c30c46af8d5e25ea4cbc3c71a011abe52384330eaa28bc0e38a3100fe06a40f98a3700be070451980e3039a28fc1428c790de2073c52580cb01920f1455b85df1616292424d83ad1b5615942ed8a4e83ab07543578a4e8eab291c21981f3146e017c0d4899714921d5451980e3143e128452581d1039628fc518828500fe31e4378814d133e25ec585c3c507ea29346568a40943f291c3aa8a3301c610cc0f98a3700be06a405b814d133e287c51f81c9146201fc54d8b0b18f21bc41d683c500f12c2e54d8a470eaa28cc50f8a3f03a2292c29a843301c607cc51b80cb050e09fc13c8a4f147228ec58583c5075a1bc4386845d0bbe38b2585c755146605344bb899e953707cc5328a36943f291c3aa8a330866038c0f98a37050a29943444755948e10cc0f98a3700e206fc0e281c3133e28c45258a3f01be12843aa4997948e10cc0f98a37093e05445198071037e070c4cf8a31147e037c3aa497b816e01e23a4c2850e9228fa495c28712f51ff66d982408fef0bfc0b945d7839e07142eb4749838607342ebc269146514c61f587488a0719042fa40e181c203740faca33008a267a0f9c1f30a62267a0f9c1f3019226640fa8503149e08ac2eb8579125507ce0648c67016e006c5f28a2f133e07cc4cf8269829a28ba0f9c1e903e228e40f98a33037e070c0a98a31062e28fc51e8301069209a23a4c43504a509a651c8a35147609a412287fc8e77032c05b83f30dbb287c03a4531816e032470d44c7869228ca0eac0b70192140c4cf8be5003607546338a3683ab2924281899f008a28cc0a88a2f038e28c403f819f016e2f940258a35009a06a414281e3149a25742638bf903aa1edc2fb87b8898f140c4cf80b7149201145198151145e071c5188285149a017c03f8079078a14c40d480cb0aca291c0718a9b156e28ec2ef84c68d5f02dc0e78a4b038228cc0e68a3f149a05944cf80c917ca006c52385e10e9215942b48227146d140e5248d8b02ca070451941f5949a140c51981c103ea362a281c165149207d64ec85b901921abc51b8503145e319c11585d703ea12c472b46af8ad20a1c0d486af145e070451980db0e7625ea357c287029a28cc0e281c3149628fc17682210d5e1b743fb4503829a28cc0a98a3d00ba140c06f8a46915312841d64503838628fc14481c51496110c0df8a3100fe06a434286e1149a070c51f8289038a292c3278443115217342f1850291530324659480b91a2020451c40a580d21dcc06786ad05320a3c51c8a37147602040f38c1301ba385c052873b87d6291a290c287085e112c22285cd1496291c52283eb01be275c290845c8e73037c12946f983e228e424b802f004e00841418a4f0df2341c52584a1148615ec37fc44d07851be613b8b7b147518be0e6813e8bcf111c52545d798ce00ac0a045c9987e28d22cec0f119a91066219803907d6192c33787110cda1c8c33286f90dda037c2eb8a4f0bc2159c6c2845d08b216745858ca906ae291420c84470dfe292c39d851f0b9217341418d488baf10cc01c83eb0c9619bc38880df089e292c2f38cc287ef17845264045808a0fdc5214503869228ea022cc39149a01c403180ed008a292c0e287730896033c14d8a4f196e28ec2f188a91472333c51a8269048a17cc40540458a0601142b280710b3608a2281c0710b36388a022ca4f088601c45f38a3f0c9e0a2451781b9149a0114524849d148e17844cb4073998a291a038ca37149a03b40388a4f00e628ec666807917ca28d41e2804d12ba265439c407387ee290c52685e301da01e466783c507e228d44ae873880e328dc52680ed00e228ec1fb8a4300e628e403c8ccf07e228d44ae8269148e091428185e90ac616ac40543f7808a0fdc5244045949a03b403c8ccf148e0fcc51a8045148501c652680ed0bae01e452383f300e2290a2ebca37149229341a4863b068228f451f82e70c5e20da022c04507ee175a5f3c2991c322f9a2bbc3c507ca0ef41ae8a4081ef12a47144073889a03b403180891bda0a5c51f80cf19aa0a140e281bf145e292c51882ed01ee01cc3458c591822078c10d40739c0615dc24b8a4907e601cc60ac01d05a9304e3b9856b0ad2290c63b8a4e9823333c51a4c018aca0a4c51c828d14760a6c527805d04ea36bc3928c010b9a300e2f18a4c98030334064864f17012fb61498a3901020a3451d829b149e017413a80e5086e1794342867d0dc21a542e585cd0b46193c5228a4b0a0a28c407b8be3860205ca4d0ca4f0bca10dc072856504ea033424b83b3134228bc02e81b90d1228dc1498a391b5e1c942e6864f149612a45f1468983720174176800718f231bc63e800d0445001e00380090d1126861db89a097c735ac5248ce109b92f762f28ca6976b17a4523469f827e041c34f4ba7829a267a5c0c52d14952dee0778b41933e2cfe0788b2d829a28ca58fca3d16330cf451f4adb829a2b3609e8a2e900f125c25088068d8306ec0db81b1145e28c43608a32958f1bb45e7822d148615941d68ac387b2))) (q (ReplayFast.packedGroup 6 0x114519805f01c21a0c362879514720a542908a3e8cf726cc523457d84b2017c0828a3100fe004c63c86f10d063164038857d148615b43538011075e125c0a1457d84b201cc066807109fe0f1467f8a4d09620fb452444ff925629321ebc9d900be038412c8105146201fc00986830d8a13fc51f83d7133e0114519852198061d621ebc25900be0414518807f002631e403980cd005a01c42908a43143a0f5c6768a488a4312ec1e183bb0aca0f1433d44ff81c20a94526425980e6033405c81051462007c01280ad036e06ac0da8a4b146628fc68380451b3e0a64527899f147628dc12c8a4307ab27f4523425980e202960528a4c80e70414518802d003e009403880ab146e15f406780d109fe293c2908a4507aa290c3408a330b3a28ec03981b7149612ec1dd83c513862932039c025003e01c42be80cf0d0228cc6c484ff149e167451d85e5086e03440398a3f015628dc0828a3100fe1a6412c468189fe293c4ec86808d3313fc52780ab151228da340c105146206ac0558a3700be0414518807f0026009400f80710afa033c06886810d3201cc51f80f50d671fdc19c43d58a42291427f8a4f004a007c038857d019e03440398a3f015628dc0828a310212004c016856d08821acc51981ab07aa1d52359c0d1008a36241e78905133d148627f8a4f087a009400f80710afa033c0688073147e02ac51b805f020a28c403f8107002603d444a8a430a423024359452189fe293c21e8025003e01c42be80cf01a201cc51f80ab146e0414518801301ea14845c0489589fe293c0558a370ada25ea27fc57d00e628fc0848107020a00b44cc87330bb215941a38a4312f629143aa876309fe22524bdc025003e01c42be80cf01a201cc51f80ab146e0414518801301ea10e42908a4b07aa06ac51980451b120f3c30c899e87ab0f54463452180be01fc290457d820a04242be8a4308961114287457d948e02ac51b830512f628e42178073147e017c0828a3100fe004c07a80710afa293c22786b3949614860db86810d3214822bec1e7085e0414518801300321a9c2b686b30f2a1bdc0db857d14960d6c2238a4492f710bc0558a37020a28c4009897b036e06ac5258a33089e112c0228a4f1486291c4cf856d079e18624bdc42f015628dc02f8105146201fc00986810d3203d401587f7048115f621780bb07561d444cf83c500e901ce0398699020a28c41968107005615f43c9c1b501ea2f8a3aac4090a261422373cda90dfd1b8625d86fe80e701cc1828105146206d40558a3700be01fc08481070026266434085a31496291c21984311486291425d83471191168e21a8a4680e70c14039457d863a28e2039ca4f020a28c40da80ab146e017c03f80130afa168c3408c790dce1bc42e5849700e6290c4c88dab14820f143ef8ac3133d01ce24b8105146206d425d84b11496292432780728b9701c40a145a3820e04142218441087a292c5218a45181223222bec565149e041451881b5065a02ac51b8107002600ac18e8a3913b21e5218ec241063a08ea2bac6830dbe3392182c1f5148d0bfe2ba857d0c1d0ab617f824084ff2e9c5194013802609d4055c02b18cd02a61e989ff133d004e13a801f004a00ac0388a37050e09e413f8a4f147628e4009823b055a1762009ca3704fe28e413a802b04820a1c5278449148a1134521835b089e292c00f8a4704fe28e413c8a3b050a28fc05780ab015203d40168019004a0bfc163830b060a28c471586970de21e4c51a81e3002600e44cf89ff14cd14866748e2a880710dc52289870bae168c1ac840288db06c455b42238ad20a1c10e86b30e221b842904021805601c4566843703ea1594017899900ba1d540108a37051a07c42be8c371472293404082830bc21a0c39487250e12172c2d18a45088a1024236840b14aa1162010c755004e008403882230102020c51c8a450516111449eca7b1682033a111c28700ba10dc0fa81e118f231f411182eb05da2c7a3aac027004206ec0d681b9149628cc51f844b1b3d1d2621b828918f10fde52183f70ace29321fbca4306ae10cc1e283ab0de21c341fb875a8e77290452183570866018404583c503ea01c4223873b149e1d2451983f900c603bc53d8cb719760a3c51b8a39147e15b40d7895914dd1d265218433078a07d4038804501e2267c65b8a370ada0a1c30c473b888e01c41488a7b07f11abe37b8a410d5e290c21988ab1c2628bc24b849b11be292a36eca6114991abe1e2853b03ea29342f4845f081639522ebc1f5148a261c218845684d3113403882910ee629ea0f9c07104ea09f453d8a3a80e307cc4cf8071078a25ea0f9c071148e073e1f58a4c80e3291c03884351496073c2eb899e839f291c0388431148a10d452586af1486073c52483f31279073e5238071086a292c0e78a2f038a07560a88a3280e31d540388a3304d2267c0ea8a3f039a28bc3a48a4703ea1abc52181f3146e06a405b815114920fcc6258977146a281c51d41d58eaa09a44cf807114661abc52180cb016e1cec51781d507e612c436e41d59492073c0ea8a4a8e7707cc51b8a4703ea0a143578a430d12125c39d8a8c8e93291c0fa86af148607cc51b80cb010601fc0548a4514620d940e381c9039628bc51f8a4b0d12125c24e83bb07e62922134c07114661d2403f8a31038e) (q (ReplayFast.packedGroup 6 0x290c0398a2f015628dc17681730276299400980ab0ec228da110c0071496029c1108a3082e7001c52580a7146205cc110c08313bd05ce0558a3700e628bc02e801318f231f40b98a4f052e32fc51c41738006290c009856d044102ae0038a4b00e628bc02e801301560a4c14c828d053628e451f8a3b149e02040dc80e10d0a1bf40538a310006290c2828757148904362278e28800f00ac0038a3718d228fc0038a370a4228ec0708073145e06ec001851d014e28c4086802b0452319c4de8c00800f01cc517800705da05cc51f40078006290c1208a4f0ada01cc51781bb0942004c07a8305000e31ba0b9c173147601cc51782eb154d09060b98a3b00e628bc0dd80031486128400980f505220c1409d8c6f04820bb45198259868228fa09dc0a7146200ac040813b147109060b98a3b060a01cc51781bb0006290c250801301ea31bc15288d683ab2924585807682e703840398a2f0376000c52184a100262994087413b82fe0902087cd47118a0eba053c003148626940538a3f027628ec0b9807101c201cc51781b300fe017400980f50cfa1a5435940a7827628ec0538a3700e628bc176810e827707545278073145e007c012807105220c1449e81d5149e01cc51781b300fe000c521805d002610bc224844f0d0a29145258a470dee0d6c25080a90751043e0b980e100560964087813b055a28e212cc003134a290a0b9c1d5149e029c51b8073145e06cc07a829d052e28fc51c830104b205ca17fc67b147507561828003148611040538a370ada01cc51781b300fe017400986830d0a316437b81d50d4e004409c83ae854b0bb458c41d58006290c2208073145e06cc009807f014e28dc2b68760814f029c0ea416d868228ca09dc073145e01fc0d9801300ba0cc2087c073145e01fc0d9801300ba15d2053c073000605b4053829b0155029e3f589730afe18240874003814e28dc0398a2f00060bac51e82ed147e0a9409d427f867e2cb2053c27f014e01cc517805d005615ec11288d118ce293c5268a3b14720a642f180e1147e06e46d786c511a50a960538565000601cc517802b008a28cc0d682a5147e0bb451b8c6717da291a152c2ff00e628bc0228a33035a09fc053801f004a01c41d88a91148e293406781f5053a0a3c14c8a4f14760a9451b42ff803201da13fc073145e006413f899f0d0201da13fc00300e628bc0158153029a276451e8a33149e388c13f40a7805a029c1de8073145e0bfc340899e85ff000c0398a2f02a6053451e8a3303aa09fe51b82ed134507560158228814f000c0398a2f003200ac06680bb085e112c22682271496291c5278a37037607d417682eb147e28f4053807502770cfc13f40a7945e0f1434084ff133d000e0398a2f00ba004c07a802d000610bc2258445089a292c5228a47149e06ec04181f50d0a31bc3888497093a292405383bf078a0fbc5208a4d0bc222d2053c0030896292c0398a2f085e06ec52381f501ea004c2228a45010631bc02e86850e221a0c392844d149e02ec00c8565076201d44cf8a4d07d6178422e851f0b99000e523802d00060eec0398a2f014e292c2548a4902761b7c4cf413b808a0752053c1f5005a000c1de8565077611c424b8073145e004c07a8999037610d4637807f000e28c451b810b05fd000e039813b17ea19ac2eb899f000628dc0538a3b1b160fbc18b8a40814f00ac1eb828d0af9000e2eb899f02762fd4335868b18b20f14009869b000628ec05383d68baf04ec3468711078a01141f883f31466291c5208a490a76175c3578a3b07ae09a43524003878a004c001806e8d37227c001c003043504ee0398a2f027606ec0d68a4b146601144cf86df0d3502960528a4e8dbf01cc358c4a91b151a6e038852c82771ac451f83c500e628bc00980f5005a007c012813b092e1a041e1899f0aca362c0a68d3b146629045238a4d1b3e00ec0fa89bb0d351ac61e28073145e004c07a802d003e06e46fd849707861594340899f1b16053469d8a331482291c52689bb007607d41eb869b8d3228ec51b85e90af6094c2f987788d3300043b04681808a2a3a1ebc073145e017400980f5005a1a04146828f051628dc51f8a39037202041eb830518f11a060398a2f003e0094038893c8afb27646468a4e8a430a3405543d78d0e31f409d8ce714c50c5e69b8a4c84b31a6c36f8d2280e7004c07a802d020a28c403f807304b20c5c5278291053a0a5c14d8a3b147e28e451b80e10602017c1eb852114861b8452586e7148a38ac21d8c628a4301cc18b8a4f053628dc29082971472079c0098a65043914860398317149e0414518829d147e0a5c51c830104b203d429086aa87af01cc18b8a4f053628dc14b8a3903ce0a7451f81051462004c2b287930d62087218bc07307ae28ec145828d147228dc2be86ab062e159435443178afa1aac03983d714760a3451b828b1472079c18b86a714850c5e03983d714760a3451b810514620a3c51f828b14720c040838317019a00b41e18c09149629343278569120515f60828a3100e60f5c51d828f147e0a2c51c830104b203d4290c69502e50f5e0848107005626641eb8a370a42290c17f82288a430414518825900fe14844cf805b088202c4523452180e602e468643d781c209640398105146201fc00983d71496110c2be899f1512) (ReplayFast.packedGroup 6 0x231a10ec05f1486293403d8a370ad601d45278773008a28cc0318071043a02a451d82910466291c0678a4508660f44227835b14960eac5ed875a815328dc02f877300c601c411080cf0152291a110ca4d00be290c2b58075149e01145198297053a28e451f86a917fe1d6210ec05f1486293403d8a370ad6080c5da8a3a8407017c5218075149e29343b980451466018c03882910466291c0678a4503ea10cc1e8844f06b6292c1d585350de21c3422b8d8d035701345f2407b80ea22ec527405f80ea293c02f807b043a28d40d58a370406164a0d5ca4d00ea293c1348a3b148e17a40d5421d80f6293403a8a4f04d228ec02f8a470bd202e46d68a37035709e40d5870f0d8a09620d5c07b149a01d452782691476017c52385e901c211340228a3303560ef437f83c515221d6c0f0cac1145d01ee5268075149e09a451d8a470bd203843b98063000615942bd8a3704f201ec36186c718fa1c4410e81e103c628d402581f3806206ae1ae8365148229141ee88b480f701d45278269147629342bd8a3704f2291c2f4825880bf01d45278269147611345268773008a28cc0318071019e09d414d8297053a28dc51c8a3f03ce017c2b2821d18fa1b0c5da875880bf01145198075149e0a7451f81af052e28e404082691476293414d8a3700be09d40708a470bd21d6436186bf18fa1ca465f8431086a0bb45228a4b145e0d943704075949a1dcc031800300f615942b48567146e290c1168a39148e07d421b85e1035628d402581e91b5a00c405c835506ba0d9403a8a41148a0f144be41ab949a01ec2b38a430ad228dc2b281ab0172080c11341ab949a01ec2b285671486291c2f0843703ea15a451b822d14720a0c3b98045146601c403a83c507e20fcc5208a490a761174201870f088a1b1465b8a3b048a0a8a03ac0751b0625fa03dca4700f6290c5268893147625dc0d58a4900f6290c526889314760f442f081f5008a28cc1fa8a4102e60fdc3788a4b0e1a1cec14641ab83561e6c03d8a43149a0f442f081f5088201843b980451466260438687110de20eac1d6835b093629145258221088e07cc34241ab80f6290c5268893147603bc1e885e103ea11042dc8773008a28cc0388583196e06ac1528a4107ea29244c0870d0de20eac1d6835b0936179c52242a580f6290c2dc8583035629343b98071112628ec0778cb707a217840fa8045146605cc1fb86f114961c34223828d916a29120d5ca4d11262a0a03dc1ab051a28ec0228a330896292c523853510e211145228a47017629341d88bdf00f625742128d8d0bee215a146c1ab088a291404180451466112c52581b1148e14d452685e103ea10bc05d85b9053e09f42f988810eee0ec422d807b1b1906ae3b98071035628dc1468a3b01de32da146c1ab146e166c0228a3318d228fc0d78a47086e29342f1829f0b72291c2f987790eee02c20d5ca4d0ee607cc0228a330356292c0d8828d147e0a9c51d80e10bc60a943ac42a78356292c0228a330362110c3b981f300c601c40778cbb14720c143ca428d888629343b98045146601c44f78a3b051e29ea0d5ca4d0ee607cc0228a33051a02b40d781ab147e28c44ca89dc851b29343b981f3051a28ec07085e304b20a9602f877300c6000c36186bf18fa351410e8e11148a078451a8365009600c2146c77300c601c40778cbb14f628e41478a3f051a0bb40038a2e851b1aa435586fb01de1b6c5188505148a10f4528840484b30384153424184f210cc1e8856b14c21c343788c7d19f908ce224829114f5088651981b1035627420f8c0451466000c29a853b14da292a0eac04b00ed05ce21983c7195504ee0228a330866113c52589ff0a6a1b72054ca43146e09e40fa842f1366293c2278a4b01521b0453288c6821f293c2248a45089e292c054835b010601840fa842f000601c40f88a3904ee1b0463c86f1100e0ea2053ca3b0bd203842268445149e291411381e903e228d41198a38805301c42258029051a029c6fa40298052112c51d810f139a0f0a087c02914920fa40fa802f06aa0d741b28a41148a10c411685931472293c2f2897c8053112c5de81cf095229041e188c9007600a45228a4d021e28ec2f48984821f01c40538cb681570cb41a840a7800601c4078807395b628ca00fc00300e204f46c5401384f203842b289d709722912003c00300e204f2001c0031486029c5188007087e10e44ef8a4a800f291c00380131465001e0018a43015628dc1e78025003e043c527800714961fc451d8045133e299431f4013844204ec18280ab146e000c5218073145e01740098019035a053463c899f02a21bc40ea410f80e628bc00c810f147605cc519814d180e267a0b9c10f147605cc0398a2f015628dc18280130006290c2b6868904b1043e0018a43015628dc2b6830502e601cc5178013021e06b4519804507aa267a110c173015628dc0018a4300e628bc00983050442293c2b68689147e0a3c17f422182e602ac51b8073145e004c07a829d052e28fc51c81b905da331a0b9c3050006290c0398a2f092e02ac51b8007149605cc0d681b9146628fc022810d133e293c52389fd068228ea0b9c221015628dc0b98a3f0006290c53280ab146e029c5188073145e0174009802b0f2a2fe451c81e3061635ec51a8d930486313451d41738006))))) (q (q (q (ReplayFast.packedGroup 6 0x1ca2014c29d1b390086192834e800f07243f2400381c6345a000c007145e01144cf8b2d000600040788a3b04ee28e413e8a4f04f228dc0578007145e01144cf8021148600a43328ac7092e12840868a4a805300040788a3b0042290c001827b147e09e451b8a5f154100860018277147209f45278279179e28da001c007145e0004022899f167e000c5238435149626945218007000202d4022899f01e61ac44dd400d858222ca001c003008a267c0038a2f02a609fc51e4003800e28bc0008045133e008400080d1008a267c02d8007145e28fc0dc806718f231f434387290cca02ec0398a41000628dc17687610d3601d4523856500da00340318dfb1486125c6754003808a267c0018039146a07a400080b918cd000e0038a2f147e06e4022899f00b6000406880670e521994001807115b628cc0148d8880eb0bb410d4073800201144cf800300e2029c6c4807280cf001c5178a3f101628dc1768766805301144cf800101a2073c0374021967e28ea00fc5350a4d00262b283ac8003000c038806714860004004844b149606ec517813f0002019c52180090896292c0dd801f145d00260008a4700ce290c0348029146e0084022899f00e2002451781b9036606ec51f8a3114961ab40438d071472293c2f2807b0eb9002600485ca80270d741dd4009801228fc000801300ce290c0348045133e01c400f8a2f036606ec5188a4b010e341c052401f80ce290c022899f0962007a004c00100ce290c0dc81bd03c10006523801300ce290c0348021005228dc13c8045133e03840018071016228e40008a4100760f7c05382530cca020c0048c65148a086c22286ad00e900060588a390112291c0098067148601a40108029146e09e4022899f01c2016c038835d015a31e40418a45088a1ab40678a3f052e293c05f8565134200041e28bee817f00a451b8a890f3502b60588a390112291c0338a4300d2008403880ad017e0ef435680cf077628fc14b89a0817f01144cf805b004203840148a3704f2019c5218445148a112c5258da70d7e291c2268caf149d02c6523801300ce290c0108029146e09e4022899f01c2016c040879518f2159433480a714820d740568e070162293a056c045133e291c33480a71482019c52183ef003d029e01d83df0c95004e022899f017e362c053806714862ef42548a41148e01144cf80ad00ce290c0108029146e10c41ef8a450026232205fc0671486000c038813f0976029e2d18a4a80f7000c03881351599019e5238021005228dc13c8045133e03841e9843314ca1862014c02900f60a6c5278021148e179414f8045133e29342f983eb109900a603d829b149e008452385e5086e0a4c51c8081053228fc13a80bf00ce0384022899f000601c41e280a7146a07a44d98a43149a043c52580290aca0ecc09f8a2f03722fb2087c045133e016c00181bd0a621ca4019870903e5029e01c8245193a01ba03dca4700ce008414f8071149a1dcc067807b014e290c449810f044d01ee022899f149a0fac01085e9053e01ec521857b076202a62f9884c80f71594022899f004217a40708893149e11245228ca90dea1b1449682a91472090c55c4021947600845264075947e0bb4566406580760f7c4c2406387a6192a02fc3e90a5e344432540218042159405480210ee601c42b4856b149e290c148826c80430084022899f00ca28bc001807102a62b6c2638a3c8043017c5278773008a267c0388063004228dc2c1828700ea32ec0678a39060a0a3c04086a9147e31f403d8007145e06e417689d90d3101ee022899f07ca0fb45208a49177a27646d18a4a8043018c02f8a4f0ee601c465b8021148601ec2e44021885e000c22583b507720ec45238a4b027600cc0108bf0827701144cf8a4707d617840fa864b0cda19bc39187110b421174314852f09f62922031c06301532d7c51b407b808a267c20c8a4680c7017c5278045133e01c41438075197628e418286a918ca199403d8a430882018a03dc045133e15dc022899f00de00ec0038a411b160d741f783bc80eb0a1c022899f085e0c140318a43089611145238a4b148a17841f589d7044606dc0de81e7146228fc51c830b1b26078c51a406387b2186202fc77300e20a440678a47008a267c2248a45089a290c65486f70cde1bc4041844f149610bc1f581f500be28dc3258045133e00e42e4405f808a267c00180711b4628fc56d816c808b01ec2b2804500be080c51d405f948e011403d856500be290c03a8a4f149a1dcc031807108660f442f480a90536033c224813b148a1c341ad8958808b01ec03a8a4f043a28dc2bc8573149a03bc51d8a4700be290c1e884330aca01c44cc8045145e07c4530870d0de20eb424b869e808b087451b8a4d01de28ec52385e900be290c1e8843301a201ec2b28061008a28cc0318003035a0884530870d0e1e1c2437886c5075605cc1d6875900160d6c5208a3f0e52291402686f90f85088603d821d146e291c0778a3b01a2159402f8a43149a0114519822104ee234451c4221835a0f44219806104421bb4394800b075508862f483d10e6e19642d0421d80be290c5268a4707a210cc0778a3b01a201ec2b28045146609e4110824080f7017c5218a4d008a28cc03d8a370ad6087406880ef1476291c120827908660f44110c1f10ed2) (q (ReplayFast.packedGroup 6 0x4842d445bb865216ec2d482e08dc307440e684c08dbf30fc2c14245817202dc05d81dd0672091217fc44305fd1b7602a80308da70b7c170810d131d172616185c88d8f0fe466c86c6899b0c64266411982320dc230ac5b50a4108de30a82368d971e3c3b68a0907ba285230dc61b13f60f645c846c780ae04aa361c70510a11b06411865510351afe07e8a6a8ab703fc48e4387870e156a35ec5890255197e2a2865f0d6f0d7417a46b3822e1e7c5d045498a8e152429646b1819202dc15b46519afe1942357c6ff0bd907b630581ec8d5b07543ef856283db07b42ae446f8a8e11ba1c0c38109bd1aae017801d0425131e45284470d510dce1b984c706e62122354c4670a22086e10d80ff0a191a9e1928e148d4b19642ba40c5816e031231ec63d0be914b609386a4839714b40e5850c8d4b047c018404584f60112328c0fd0b3114ae07f812a899b14ac26645018ca2140234dc1c31886077a328c651191d1a6630a88988d1b0bb400a413583ae135409a45a385ee209a11bc465046d11ae19384930b4611ac2348209040a00c2345c1c102851a2602982648407213432d884683eb07d410181530d121a2c207840d14e51a2e5c5841314e9080e1018791081a104c4d4468994ee2e642088b8c8d0f28a40a98b1a8caf213432b884e8d0723641ce458185b216020f9c94f03e517260f882e28a631724298431f8b920c7a198c5c9066102d62e480b482af17240ab41a58b92069211bc5c9046d043e2e4810e848b172412240298b9200a2340c5c91ab119ee2e48938842f172410b46778b9222ba266c5c9099919ae2e487f08c9f172435b452b8b9214aa26fc5c909bd16a62e485a889cf172427342cf8b920b3a163c5c9058d13b62e484ec872f17241cb46478b92378231fc5c91b3518de2e48d428c5f172460f46298b922f4a30cc5c917a9033e2e480ce8063172401845ff8b922f2a2fec5c91799162e192874089af0ad42fa44c78b16212a051c0a31bbe013c24942c985920b04094424989ae131a118cd2f1bdd07963218780807f00fc12481e5012219dc11845bb8b9204842dd45f781fa04fa101c203134d17ae4e7816315ad053e0a9814f13b50dee1ab837a8bcf082c2d985f08baf16b429042d385760b4a2d1c5a305c501b6092806d0c1a24222e6c12500da183424745cb8b5a359214fc12b05c5093e14f808f049d17263b786550ef516e609289088b4b14446b345a38c1a124a2d0c09f033d166e57d856b15fd165e09283291212165630682e080e316bc03845938c1e0c344774591909e21f42c68882880b101451289eb1771161e30586070c1a161435e89728b030164694457f852a10ea202c923080a286a2bec38d0ab515ee28c8494871f180c30284f5071d15e6207874e8aef2cbc57b814d140115d62d2881a888317842f48b7687ff11041ff8b1310f511064438595109d05ce2098041078e0d5c0b9894306f90eb622083ac83eb295c0fa8a5908262c3a2b9c4370bca11720a4c57313ea05244da4573828e054c559415f950e2bcc0af89c48a831124204453181122f12293c07f18e90c260e483090f09148630a8cc0861f0c64187446f88de2faa28ec5fd104513fe21b8bdc89d725d400044e59786178c5b944e1839a07041a644d7892e136c26a8918899f0f5c65e88a6898f136c48984e912cd12e6303860b0b01128e2148a950845126e49a8609112111fe00b88f688e305444d7446f8342161a0b6c0dd02d9116e0da81b315f90a1654e889715ad0a061428281168510f63ea888a8877181c300860d0ff910e6083862e885f182c303860d1b6638dc47f85808437086c2864419887e22a2202c3d112f1100e30a86d287ef10dc2ff43d788721d921eac3eb11590f3e219899681ef112c07b4233811608ca1e1c2b1117d0ece01a8900872b16bc1ca42b38a220aca04ec19701390ec62d7879684e30c8c13843af8ec615021d5c14b0f450e5619187be86e7165c2c8436786ba0d9c2494331863213b218fc05518650c5e094812d00ae223a182c24711e90bfe0de864f1b910a6614c822a85db16bc4a042ad802a16d45e842a78c46391c32f876b05362e92056c1c501590a96195894c814b0c8c05242a396622be40a68a0285431384272890b09b2252a14bc51709190236046898914a50a4e4a78d20851b131407e84be826b04e409a428385f617ec6dc427f96562b840a689e084db0c8417d82df0c0e18da134c43308b10966020837b0dd6024a122cc1f004109062568d7e82f70a740e8851518d605ec19c422d8ca6222a113c6291325088e2f58646844312b446f421d871a2442034c06909d5086e0c081cb0a0d080e506840f141507d652b8b0083cf079c0f48856811b02344c48ad904962baa0f9cd21077507c600d802b025507a642281e706e621220f3c8431089078e07480a083c3046471d41cf8a2610b20b6c3010541059e21d84008047018c219802282af040c237413b99a61ccc187409d81d2013c04e413582260bcc0b586cb1b95043e30b85a90c1d04360158019042503ce28b873c81c316bc49240bf872a285a05ac08b088e3662058c643069502be0df8936815b2fec29640a585620d2a03dca271456193c502407582ce055a039c119094611fa038c6170fe501b61948d5480cf0c7c6af84cf0fc6135a022c435037a) (ReplayFast.packedGroup 6 0x223c203874b0492174c5408a2916ce2efc5e480d3050d05a619084fb0c6a38f4303848705c102c60b480b1056208d2058c32100ea0814104808b052e0d7c44784fb0856026c05881c30c8207d214bc5a90e7508d61558bef1c921b7a0b4c0e1085205a411a8209041616d41ce835d04de1d2c101426f8c5213ea11ac209040a082c03a8321085618e41ff82350fb60b84217858704de021403442358c720824102820b046a0e741ae86a90e9636441248687066d08d6245838509a214b20b4c42900ea0c840b4864101620d4c0e181f58412081430b81df0166152c23585ff05b61234307862309f505a62148209040a01d4190842b05ce05a404285ff052e138a0b4c20b0c720ffc19082e705b60824102861702d209bc044852d0a9617fc1b686a9068e07d410185bd0e2a136c2208234885701d419084fb0136188c1a584b917f6070c31b826f0e0a163a214c20500ea0c841558c6d1bae13ec1d8842905c2319c303860b0d6e161a214c2630412082c2458429073a0f0e1ae8768876301d46eb837589f6223a1a7c4db09d10b9e2ca849082d3145c215415582d22d4c0aa8ae082d305a40a98ae685431f6c19c423f8e72094c0698a76844f089c2b4856b172d089e5a6856716b1083e3b189e50ace27b20b1c14f02c6054c567856b1595056e5a683d316a1026e19082fb06a501d6113815b00ea011c1ca83210b9216c46f8807905f60b8c00680b7056a03b427c82cd1a6208fc2cc847309921f0203ac32102b61724113807501360b045f98e0101c212e411d409b844e026c1d1822702b60a0c04d82cd09f21ddc280409b844e056c19085c900ea083c1a4809b0b5617c2107c20f078501d60ad828309f20b3419085c9044e01d41608bf3001a03841ba82e701fe0d3c095830b009e151a03ac321044e056c2e48283059a13e41d880750542140404d87778bea16b41cc876f83ce0c3a04dc15b0506089c15a809a85430bc40ad828309f2089c2d585c50ac6101c3a584c90541026e16684f90a021d2c04d839906ba16b43b6c2d50bd9026e3a58bef061e079c2d684250bda305404d430f97662eb41f58a0e80eb1aa403a42e7855e0cf411d830e85b3015c1cf429f878602942bf8db882b70754113832102b61db427b88e705ce0b641a485f307460a7c16a87698e961402173c15b0eda13dc473822706420b9c2d586d30586084c280801d0ed21d2a173c6a902b61db427b88e7059a089c19085f50bda0d043b78c3f05ce1ddc3a584c911c11dde16a8d9706ba26aa3b7c6d30586084c280801d05aa1d2a3b6c0e1044d1da65fd83ba82b7056c17d82cd09f20bc43b487a50282050c01680cb09920eec3a582a082b71da4354815a8ed30b7435484f700e91d960a68ae08ec715a44b045eb90e21954442454788e6311a174c05503de183c18f854704250b9e17482e711462bd2173c2eb05ce2bf2174c2e916b5053e0a785ea8ec31aa43438b9e83eb07d442d421f843e0e7a315c35d0e950cce016801d025508b65148bb307be2f02113c227045901ee4f889e91396281403d8332897302e406481de876b12e44af83b50bb10946128862a8e6f23ac0ef46cb923e1cda202c6cb080916de02b805905c913ce2db84f3084916f6443886b106e222c09c85bd16411c5638a876107d60f744fb476194020f7c5c7470f89120e1438744e989d213644b344e786421dcc27345b19be2075417245218b6214823aecdf103aa1f7c171860d092111062208bc916ea17945e04759819a02ec5fd8dd48eaf196c4b44741864230fc1128db91bfe0b92382c6170e09186e30d8a0117360f4c5ca470592ae0b043ed854b0e0915364b2865512dd152e305854b0a9a1cee29682e0866f244c354833711c108b6116873a85430a8448987d9121a246447081d71bb20454326422d85f6221c17d822c8e77264c27b863a8e6f24844944733819a31ea398c1d118fe2ad2392c2df05c201545f04723972e2d642b58ba28e2b2e6c4fd83e517191c16241860e8b7f16fc493462985f6375a1c8c4670e0a0d7c286405f886a017a1c1c5b30f910c9e1058ddb064e2aac16f8383072216a21cbc3870c520e5a387c0bf05c11c16233871511491bf61db86eb89fa12fa32ec4fd0dd518062cb878d0712193a2d0c079008e37c43984591863619741608bf30fb60dd4106852a8ae70ca4092859700b234aa2a4c1431afe22f405b81c10b4105d60a08143020e05d21c9c891072615244a440bf8c1a02fa237c54508dd0dce1b9859081cb03942b9442f8c0210ba182c0d30609007e21a801e86d718241b546e781c61b9a0ecc0e303b10e5e1c383968b9b14642e643878a8e0e1a2bfc3070afd017e06f805e89ff09f427f43b186460ec2011c3d3004507a620581e8800706c4001401f8362007a1b5c36b0ea919ee042867a850f0a1c48246e78866230a0ecc1b103b1193e32786e68d5322f40a082c51ac5131e3548409019604cc26344e3813a0d4a1d0c05707410ca619484e2846f255c16087db023e08da05fc2c30a5a02fc2d444e5999e251a220c44109c9197610385c8846b0bdc41a41778cba2d840bb8235019d179e19385e68b0f18042c346f9864a0d2c1a681db0c5d1bde30582c3058a191e32384788deb2fec399429f805e00b400e8213053d1bae30682c5097d1b9e1948d1f05ca))) (q (ReplayFast.packedGroup 6 0x2c603a80bf00da083c013832101860b84090821f1ba20ffc26e84fd04da02c2061c0750c0e0b6c190858100da083c013863500f502fe036820f0ae501d6107806d1a3e181c19082e502361dcc19480270c6a181c306850109ba13f4375806900e901b610780271ba201b44c985ad0bea030c036820f06421dcc05f87a1023e0b941708c6d00d2109208fc0bf13260ac403685ad018614dc3d08249084902fe4c98773055e030c05f820f004e0c8431383b90c5e138408f82e103a218341a684fd0c7e130a08fc993041e0c8415887730186009c31380bf00da14dc09382db023d049e3b985ad064236e403481ce823f049c36940c380da047c2d680c2824f0b6c30b861905d2183c07e84fd08dd047e05f8773023e083c27e84dd0e96058a08fc027017e083c190812705c20b7c02a81f1023d049e01386270cb9047e313815709fa0a3205fc06d041e009c19085170b9608bc3b980bf0f4209ac08f82e100d2272208fc321004e02fc3d085170b96049c08f8397046e0ef470482050eb108de28b8385046d09ae28b877306420b946dc8393024e01a411bc423084a16d42798c84817f0edc2a580bf080508be3b9820f00da145c2e5865706421d2c387840480db083c0138dd100da264a0b1c559016302c45cf406d80da083c6e8802680db08bc15a820f0642058c0658dd302c6032c036822f0562083c1908c550582164436941d183a213f44584163845e083c19082b1055e0ad43b980cf09c201b40138163046e0d3427e81bf0c7e22c436986191caa143a11bc163045e0abc15a8773019e009c0e881c91caa25420b1c22f0ee601b410780270642058c15782b5019e13841a684fd0c7e13020b1c027055e1dcc15a80cf09fa1b82036c22f004e0abc10783210c2e1d0413880cb17f60d3462a806d0fb6015462b823702c61114111c44b0565058e0b1852908a21304243822282c7111c22484c104d6121c20a837302c615da034c5b700d109c6117820f06420abc15a8773019e09c41a681bf0c7e2292138c22f055e0ad43b980cf03920744452422f841e0c841a5822f0d360d4a117c321041e0d4c013822f09fa2fec25c87db17e6015411b859e845f0c84107834b06a6070c25c83390746083c5f982c1064217d42d786d3045e223a137c62b073d09b613684fd042501ee03d826d88ca16e2135c4890fe908b611689be84930d7465883bd0bda155a11acb3b07a62ce2116c28502b223b2112c74b19e6084e109807507da0f841f38a0c8407080c4e7421380ea084c1f183db1449084e50983e9176101ee27e84dd00f5083e17d81f5899210f20b4cb350cc2284a036cbf30671009e0368027064237c403c804703ba3852036c02700da0bec0fa84f702d2165a0fac8e700d902b65888ca3139501b6036899280f7140403ac30f00ea0f741ef8a2880eb28841f28bc080db009c03a84fb05f601b430086cc80db01b4013807509f613dc03d82fb06421e34194870f054a08ba03dc5190a360e6203ac06d004e0c8403a87bd00f604942e68225091d01ee01387bd00da172c1cc407580da009c28c851b0f7a0e62036c06d004e13ec17d859709ed01b603a802711ce01b42cb81f480db009c03a88e70f7a01b416e857b059a01c408686ab028214043c4822d05aa0efc1dd830f015a1594225801507ca0cf461f8d9300f501b601388e700da01d40fac7bd1aca140416685ad0edd01d628a8027864201d401382fb03ea13ec3ae41f5804e0bec27d802703ea0b746b5807483eb01d40138235041e1dcc17d832109f6084c0fa8249091e0f0c2964249804e083c11a82fb09f61904280874b06ba1db211ac02705f613ec11a422588d201642eb839c84270c842eb801b005e24ec273848b0829083e01382fb1325080e58a83df160d07d630684690a5a0b8a013c3210b62009a0b4c3210c6a18ec303848905c1056e0ad89e08163168c42740ad880a0b542f9402780ea0c840138db905ca0b0c3b98127052e02b4244835d04da1da2056c02700ea05a4447402781620c8403a85d7015a009c02c8271045d009e03a83750c7602c46eb80ad00ea0c8430b86350c0e180c3548b2305c2049c244848708f21aac1098ad5004e07d404d834b0dea17ca0facdd7077e101407982b50446131c2668bfb02c615dc113884a82c71014425814f02c6083a058c0b100ea080c1128321111e0164203827106e607d2101c63b016301d419080b1040e08341378225064202b43ac83c1040502c6190807509f602b411280b10c6a181c1708127042600bc1df8202844b01d4112863904920c841d8805904d609c6103826f871236f414b426b8c720ffc3b04249869e092211ac88f00e908966eb84fa816301642448d28815b01d405680b102d209b44478501080e1d2a058c075064202b417281271b7202c432085b30b6a09bc306848d08fe01a42c3420990aa195442e4169850613ea058cdb90586181c3068bf30642185c13880b104d615fc3fe84b906a102c61908db905860b940938085052e0a7c1558225076902b60588209040a01d41908169015a022c5f7829706be080e202820282d30ac42d780c7014a070c2d381de815b02c4105807502d202b4473888f06e6101c0fac74b0492174c5e486cb0b7d02b603a84fb013602b4159416980ea082c058826318da36dc0b488e706e6) (q (ReplayFast.packedGroup 6 0xc1c0058b4304ee0494028c5e916ad002e5a780e713c22d4405c800b0072096c6a6403993c200e459e400b96a210d418380d10cca19bc3768711195211742b285df00a1000e0758b4516a210d418380d10006199433786ed0e22002c22b80e506aa102c2a08b58800703ac5a28b51086a0c1c001833880170c1c5a880eb168a03945ac843501a211742ef80e713c21d442b28050800703a459580e700c22d4421a830701a21c3438486f1014e000c293800b04fe2c941d484971afd029e0758b4501ce27845a880bb04fa09dc5ac8b43014e10245ec802f06aa097447f87510aca04ea053c0e713c2029c5a8428d96a22d5421a828d05ce2d3c1b2835914d2039c07589e1168a09f41a78b590e1a150433480a78836029c5a5435996aa2d4421a83750cf21c441a78b4501e203bc595835913c10dd65aa828d05ce2d3c1b280b306ea278407780ed168a2cac13e827716b22d0c2a0840b012a03542898b3d1552243c0f586dc86eb2d4421a8375168a03c4595835986b205645544375860e0d3c1b9c70d06db19a41d9436b82ca2d4a1b3c18716490d66595806b016e0d9a173cb51086a02dc1ac870d0e1619a437d867305ce2d1407580f101de29a459589e1081e0354554836782ca09fc5a984b10bed0b9e1838b51133a09ec13e827716922d645a1836714d2103c04a8b3d03d62af45a5805907662784076836b05ce2caa1b5c0bb01660d741f88031077a2fdc2b8858886cf2d0c5a880e713c22d5c1ea8b3d04b6302a1acc30716a2034422b840f14d203ac19c8b44851b2d445aa8435060e0a3453480e701d603a45a2833913c2016c5958b51086a0344384852702ca09fc5928d8116a50d3e183833916a10a365a88b55086a0c1c06880bb00fa0a34570805d03761ca434287090e4e115c2098b4b0a46125c24e8d3b16a50a365a88b55086a0c1c06880bb017202cc1468b2b01da16744f08b45006a01bc3378711067329845ab433793c200d45a88435060e103c6fc428d80fa2d445aa8435066e125c19c828d00050cf6121824b048e2cf46a68b42851b016c14689e086730c1c5a880d101761c2422b8413081e2d2c5a78d3b17de2d4c1f8816513c10cde5aa81b100fa2d4421a80d10f060c1c02d89e10f160fcc195cb5302ba233c554430796a20c1c5a983e716ad0ca61878b4e860f0f145a880bb133a0ca45ab83eb07ba27845a580ef01ce03b41ae8d3b177a2d145348b2b077a125c25884a516aa14d40d88ae100ba0cdc13d827d04ee2d245ac8b43068e0c1c195433796a210d403e80d10f050cae13d8c4516910ca61e28b5102b62d341e387df16950c3e0c3850516490bfe6a78b4285f317dc57042f584fe056425686bf15510ba62fb8aa885cf035455442e59656278413f815918ae2aa2135c7b10226205a118c0e10409059e348880081330d6420881670132024a10dc4890fcd080e09c8202815b0f141358407077e00b40a080ac84070f1410d826b080e0efc01681410405086e586868b117a232c59c8abf02b2286a03ac513046235ca038c071043601d2171c01b1a2908d611a82e307b20f444ea42e3966e0fac4e942df8f3205ea16ec1dd019d0af615e82bf10210a6e2a2862305ea2e94066829b0776391a16acde9177a0a9a11ac23513b50b3632a88e4858b16ac2b042c381de0d42155c5e30ad22202150c4b1028108f600a823c853f1abc1fc42979c0e17b214ac1ff1a1507ce0f983ba84d30f1c134428d8282050c00c898a850f1e944c68287075605744e04287931a11c44d8428589a613544304271955e27c40a38aec84df20bc09c886684db2a5c4ea814715a109ae1e083bf017623e2124c44f19a108de5a6843f16a908be1d3808f14f908961178224843f087c1a64225844a21d2117c6550cb2222a112c2f91035087e65c834a840b08140af421b800213ac1258aac84271954411420f8aaa0d9a102c65b0ca621da0f2c6530ead009e6bf802682bf057c44441d58192032c2ee41d1870219da0e7cc5f069905fe2128197142d058e3718ca082bf1954439415788920daa0a7c64503c904ce1c7875e824f0a2417f412581c611b2090c2bb057a209208fc1ff1011046e288817f072104361928e1e818f0cac1c140c398a219143218c5d085902fe5af8020816322e40a181c11aa1023610386810c8d01ee10d84090c92032c099850880c7279c3ba40398072018a03ac4eb153d01c6046814712a901b66cb85ec80d305240af4051817202ec2ed40298a12143c320895b0ea9009e39a8508801b053c2bb4007800e07546f8800d00f202dc19080ef01da02e43bf400780da083c00380270bce0142013c0710562031c0528199033a24540ed82950541001e03680070f7a083c0138dd10ee601b410780070c9e00b419080270c320e5c00e806d041e180401384dd09fa00a41128162805300b431386fc800f1dcc036820f0642001c028834b06a6077400a8733005217ca028c06d0642083c02882e1024204940138dd109fa1404137821280a30b14303860d0ee601b41078027064201446e886eb0a0201a4136405180da009c6188992800f01b41078027064201d405f800705c2048410f8dd100f5001e107806d0ee602c403a82db0d5616a402880070196182c303860d021a02fc013813d0fda374427e87ef0dd5001e31780070df1) (ReplayFast.packedGroup 6 0x1ce2005cb51000a2d54001830701a200ec534807d014e2cac07680f113c22d1402d8035010614bc0058b53169a02a40558ae101ca23c4592803901aa02445a480450ce103961b6869681ab03b44f080030612064c0a38aa88157041c2588e24815300140058b4d16aa2d442978b53036e06ec5928d8115c1020e0538b2b01da00ec534800501062d52053c03b14d22d440028b55086a000c18380d1016e074c29a80a715c202a45a58145155209fc0a8810516a502a6209818f0c3d00ee00180b70076029e083813c807703a4073827e800b029c054803b1656000c05b80e714d200140c3818b164a2aa43c2804d80920b22002c04d16962d440738a690152000c002803b1656039430f86710d2602ac21c830915c223c459240ab81de00ec1a840a9809a2d2c01d830716a2060c05380ef01ce2d1453484130c3e19e438883f716b20b7c1a8404d8006001401d8b2b01ca2d4406880a913c203bc073804d168a29a403e80d516a62ef45a68061086603ac08081051552067c01e8039012219c40558729169209f40bd8b58820b0fd46f8410180762cac05489e1009a039c53480d516a603ac1fa8bbd0006182c303830716ae16143eb8e05044d03ae00180b70306061c0c58b25155234c42448e3481cb06bc0d68b4908722b8206ac03b16560014001860b0c0e02dc4ce81510d3e2b82054c06b014f00ec00280030c16181c05b899d0d3e09fa01dc005017638a201cc0030c16181c30680b9133a090c12380a8800b00e40768b2b000a2d3425484bb16a605445704005800a2d2c0738a6900822d442098497079e1bbc37d8673014d00e624b800516962d444f0801f169a00ec1ab8022803f12a425d8154800b2d440028433169a2ef425d801f007203bc07683508153164c5a1401f96a200142198b4d09762ef45a9801f007305544f04005800a2d4c2568ae118a2000c4f080c5028e2aa40808057091207740954005800a132c00f89e102ca05540b08b2b19be2aa200fc4cb0006181c30680b3009a007c262835d058e311200fc0030c0e183408384bb097d001605d80b901662d2400f8a69000a2cac076863f168a09ec01c8043836a06e45928d2f15c100e64f0803500fa0c1c0688252800b074c00282c313c1007e07380e913c22cac002c0e506d5000e00f8b53000a27840018a6901d205945954003800a278400f8b5300062d4405b8039169605540b08a8515522d3425d85f6807302a405980bb000602e40218b2b0c7e00144f0801f16a62d4405b899d02aa058455485f701fa12f425d84b706c60c7c01c8b4c8153000c5a8840b0275010e00289e1003e0daa002c01f16a6000c1838b5101a2039c0768a69165614ec0028b4b0826010c1878b4f0862058c55e404381ce29a45a880051696104c00f8b5301da2cac29d80ef168a0c1c068861f0cf21c44028845e800b00145a680ef168a000c1838b51017626741ae83f103420eec25a8b57068e17a4054400581ce29a400f8b5300062d440218b4b000a102c20788c1169d00165a8843301da2cac0738a69003e2d4c0018307016e1b9c386870b0de21bec33980d51552029c00283a9092e127c17c40a781ce29a407681051655010e0768b2b01ce29a41838b5101a2104c02086e70e1a1c2c37886e90ce622ac1bd804301262b8423a8aa903062ba200fc00316a2034400f8b4d01d629a405380ef01da2d1459581251696104c0208b570bd209a438586fb0ce60412092cc51014f03ac5348b51003e2d342198003017602e405989e1024a2cac31f8b4504b6029a01ccb45167a00e4648809484b7102c00180eb14d22d4409dc40f169e104c4608b4a824b074c062410581a2024c1eb832881d7000c07380e9018903962568764818b2cac17a89e0803f000c25480c500072d4405d80b701722d5421a80030a6a2cac076863701e227845348b45003e029e1838b5101a22d5c1d985e90d69007e001800b169a02dc05c80bb16a22d5429a8b2b0c6e29a4205840f1caa2d3a005c0b7017202ec5a88b550a6a2cac31b8a6900162d3c00f80b7017202ec5a88535165618dc53480f1168a0cf405b80b901762d4429a8b2b0c6e29a407689e1060e1d3c04bc36d0ce9002e5a88535165603c45a280b7017202ec31b8a6901da278421a835b081e002c2bc86710dc61002005c0b90679000e5aa828d169a000c534800b165603b4041c083066e2d3a041c0ed13c200d45a88435060e37e45a880bb003f102c20985531695002e03e806116a20c1c0058125003e278407780511689002e0058b51086a007c4f080ef168a09ec13b8b4916860d3c38586fb0ce6020c5a7835b081e1002041cb5101a202e40418095167a07ac6a688ff04860c2c1b380968107102c209854106be2d2a00fc06b03a602dc172400b96b2002c5a280ef13c203c45958061060e2d4405b808301ca1d6c3868709014e1c7c2e3801f04fe056424b82e881cb002c5a280f1165606c407789e116a210d42e085c3014e1c8429240a7860e02dc37883ad0832125c570815905d1020e5958b5900fa2d4418381250bc22d5a005c07d00c22d4421a830701a202dc13e80e50e121ca429381bb164a2b84082813c80070a345a6806116aa0c1c5a880eb01d22d145958003169e020c0058b5904fa1794092400b96aa2d3c04180e9165603ac5a2806116a2)))) (q (q (ReplayFast.packedGroup 6 0x5e4f080df00fe267400b833b1a3a2d245a2827b0e71005e02980031902108459e8db504ca097c5a288d51685004662e800a801f002c62e800b000a2cac0088aa9032e000c5f4800b000a2cac0088aa9013a31242da89e1001e000c4ce8155002e10745fe40179892013c0cb809d1a7e327c243875318da3412008c005165600444f0400f80160014595899d001e2aa4008c14702c22b845a981c10962050a007c09d1892107c2108bfc801726740088b4b001e2b8400580bd0196007c4f08155028e2aa402b8489002e0d741f78d3b05b22fdc1de84a50a8a043c2c4821a802f29a40028b2b001606fc0e28b55169a007c0ad800f15c2128400b8b4f00222d2c4f08155028e2aa424480570196076c095833302061d5200fc0111696000c0d54017881e133a005c00f15c2005c0088b4b14d20014595801f16a605540a589e1155231c45ab83c507e2002c1a08b4880172d3424f87730016017406c807d037200945aa866b16b2089c3a486f1075900965a680d900fa14bc0128233169e103c1e4402596b2089c2f08126803f005c0028b2b001e2b844ce800300222d2c62889e1028e2aa41a08b490372017453480d903be060c0c98427164a03ec00f8b55086a05bc5a1828b04ae08f200fc0d900fa000c5de8b4d086605bc5a1828b0a6202d45ac8b4f0512198c6c3400f800a2cac3458005165607040088b4b000604f462b80191552003c2588b5302c226e44f0400f94d2001459581c1002e04f4012800b01b22d3403080051656070462b8aa9007a34bc5928189027a03d4016801900560d045a481b502de2d0c1458331001d005e0018011169606ac4f0801707d62d5a00bc01f030629a40018011169606ac4f08035168a005c59e8cdb1922192a00bc01f030629a40018011169606ac4f08035168a036402c8017169e022c1af83b30cce19cc18280911686090c0184017800a2cac01c8ae1038229a40018011169606ac4f0840f002d00e600f818314d2000c0088b4b0356278401a8b4501b2051c554805716ae1dcc1f5864b0cce19cc66d8d87060a024459e8b4f1686090c1af803183d616ec630401f968a01445ab800300222d2c0d589e1168a29a406c80051656007c1f583b30f5e19b433786c50e222f5c5aa843508b2023c154401f878a2d140088b4b14d201f40028b2b0006278401a801f17ae0fbc11b81df0352070c11f827b1691007e4f0800516562d4c0aa83fb02c2017c5548b55003e223200bc0350c96199c33980d919ae024a008c00300220f141ef807913c10046534841306de00145958011002e00e41a080308073278401c8243012e349a01cc00516560d045a4800b13c2016c20980d900fa000c01c81830c3e19c433c871108b2177c15b827500861ca201cc0051656002c4f0841301b2000c1b984590bbe1cda018cb49010e02240458313164a2d0c21283010f0d005e00889e1168a29a41b684130cea1c343a7809507ee090c1238b3d05fe2d62008ca690826010401c80170032012c0248b3d15522d5c2a8803100762d1404a82010cea004444e403b8826010401d803f169a1ba41f9837f08ee2d4a01fc005165619d430f8183031202bc592403b882601040028b2b074a0d5c0b9837d044e1b9433586ed16aa0f3c25084971c4a2b82005c437086a2d643358b54800b000c00289e100162b840a28c73155100e60018be480172d5c005800513c200ec01c8b508077001419589e08073038c6bf8497038e36046288241169a2d2c5aa823707960f3c29a86f10e1a29843ad8457168a17842068b5904662d3a005c00513c2000c0058aa902ba2d4c6868c5116962c945548c9716aa00c41f98b51169a05040c28497079e1bcc35181d88063000c03c400b800a27840018746800b074c035815902ca09fc5548b5301fa0a84005806b03a605945a980c502b22aa413f80fd01b62d340188b250072001401d847509122d2c6ee8357007e04a40278a69030e09642098b50807f0c84270403b825a053c3924005839a060c0648b55036203f406d814100d62d24592823700b6267424b84a7096600146d9831c807301ac0e982e4806301ac0e98d2f04fd003e03e823911fe090c5ac80910512198a005c00b14d201ac0e9816516a603145aa81b102b22aa413f80fd01b60b9461e8d2f117a0a840648b25092e2d3411b8187001e0f146ee80570912001c097400f964a2d240078b4b00ae122409782db05822cf401f843b1685003e5a4803500fa2d5402d8003013234045a786ef0de219cc5378c7901222d0c13d828904862d145ac8131056d002e305860700d6074c0b28b53018a2d540d88159155209fc07e80db00b6267402782e5039a071c59288bd0542002c35e848909de05f46ee8500801708dc5a6849700fe2d24064804f010a060c00281f700620d540ad83a90de231e413d8b4504aa08ea002cb4d168605bc537800f0de2056c1d44003800a000c3068b51001600e459285090c821914289803b14d2061c0c48b2b155203c45a2804500aa015c59e82731696092c20987fe808b000c0058039164a00ec53481891552001445281830c16181c4ce86bc807302dc01c8a6901ce03a417240398006002c0c1810b016e06041868b4301020c245a48281000a2d540de803913c203b4595818b009a2aa201ccb51000a2d5421a8307006a) (q (ReplayFast.packedGroup 6 0x1fec117883280f7125c09c808b11c62972035c02f004218ec04b849705f61eac09c804f022222f4171806b0e9a2b7c2ea8ce102661ee404586c280d7013c02ac02f06461854028c63b05f600842aa802f0a220c5c233888f023601ea027cd6b005f008431d809705f600bc3d587a90f6a1ec429e87ba805f025c31d828505f60084026812d05e200bc027882b105e2e8438e869103ae1c6c41282b915321a8418c833f0a720142027c1350f3a2182017c4971022206c09c81d715161a2c54c4021812e00841428519005e01ac247402f812e008426c86c319c600bc6398c87017202ec019c59f040900be04b802109b21b0c67184d510e218ec04b83250246044401084d90d86135417d82f1009e00cc19f81930ee6206c0e882bb005e13b44208c890d921b54616832f10ed00ce02780330c76025c24b83250a32011434c8123004213643618ce30266135417d82f11a360744017881b00fe118424c8055119234642a1407f90de14fc0888533040a1b242d7857505a501565678165138d013e04b802109aa20ba019c0970042135424b826e8043008401985190e7e0812019c63b05f61b0401986b8806b2c6c45e8ac48067025c31d802105e21a4409080c70029008604e83250c76025c24b82fb05e2008440a80330e0622e46bf88bd00ce0c4418a883b0e3a214a019c2050c760bec04e80350042015404f803305da013a02ac857102a08443ff81ff15bd013e40a812f1136214a019c09d0c7600846708859013e00d417d88150082025c24b801d009e214c08b8a8b011623341d083fd0d8500860108033009f048c6b540338042081404f8097092e027403780350066013c0f483991609013e31d8097092e01bc17d8c270c0601fc02a88cd009e024203fc28718ba1a9a010c205013e18ec04b8497013a01bc670803305f601fc01087e7050e02340d54021806a18ec04b8497013a01bc0198ce10126010417d83251a360bb41088d6b15be044461386070c0600f436181d1002a00840fd403d892e022c01e80a5823e21e203fc205013e025c24b809d00de00cc03f8b931c1901fe670863b05f604bc03f8286813f18ec04b8497013a01bc670803505f60c940198d1b0056006401684df19b22c140f383fd00ff02345f2406f828202c400c8548806b029404b40338c760bec04e8097092e184419f83490d160774019806f027204dc137803500fe0674152820480ff0e54102403590521d9c02e824303061844667809f00fe00d44d68a7901ba09ec626845314fd01fe667807f15622dc40c9891b042a2c9c5a381eb0db62da201ac03504ea09e413d8ba516b500d606b8c05189a00d42298a2080df090c0c18afd15e209ec0378adf199e272c04f897114b9027e133819a80df09ec0c18c5314ba31740cb81950336097c4e58ac902da09c2019c4970d16060c10880a515be2bf4578827b18a6297462e819d032e06546da809f139602645648495160a00cc06e80f908b6079c1e2806f0cca1a4c0b840a5892e04e401fc03f04dd008610c87e1004102762c58204813308445458aa50272012a04bcdc510da19544334095877e101c7054093853202fa048ce5107fa0e843f3855b0ab9023605c80bb056a167a045c139074e13640568b09117a2aea044c5750caa0122043c65512d902160f2854c81070a645af834a8103083c1dd407f95e2051c4f9407d81820694124400b81fe34b40c9800a80d711542bd40578a8a015a026c26b022a045c3d4403d903a207c2c683a70406204201bc03d040900c62d589ab006200da01ec06b0266013403e828305f61dcc02f820b040e083431a86f7005a16ec3018d6308f204441b7865510ba203c432803d0f7501f632a88230caa20e432a85ab0c22043409a87ba80d719542d58839000e208c24b84f7026a1a643dd4067820e0502030c1b311e1017e106808c80b7255c0bb405981660912028c113031900de2d58059135601441c4803680b317141c3829a809b18cc026821c80af188c32f855e808f011c3ef842c80a30a6c3b5404d871a07e401c404b90221fec0ff88308093147443f4045917a1c0c0ba40438082010c17b88748087010c17980408087206c178804110ee375c31a863b000e0c8414187450c3a21c430286070c0613d40fe886705c2218408884631b861c5c38986bb008621bc29f86530bf221cc15f80e11082019c36940438642001c2f3857d100a215410284150b5614542fa824f0f690106417803f8caa20e201ec46303ae1a7201dcbf30fb60c6c60680ff001500e61d18ccd0b5611e43808369053d00de6f4876b054e0164679403187de0a9a013c12105a10096352880c802f005c001402396c62f1c2b68bb8803f2d942b58bba802f19fc3914011920e2e12007c1ff1001002e096812b00aa2fca004c327056d00162d5862d089e375c2b0400396a2002c62e800f169a001459580030022077c0e08ae1038a2d5425081bf164a01fc0e18b4903522fec25c843300c2002c4f0815b01be051c554809d1892098420580a5168a13fc13d8b5918f2176c37880088023003c5a6843300c2002c0028b2b032e06540ce8aa9164a00444f0815b028e058401b8ae116a6009400b8b4b06ae067400f81c1006e009c24b8022804f05e409f401f8382007a012c005165607040db8b55003f325c2568109004d) (ReplayFast.packedGroup 6 0x8140fa8007004213d419080050c6a038430386d3002a07d400386350c0e008427a83211ac61dcc30287450e661cc400680c9055e0b3c281800b0a1100360fa800705061dcc070805f0c6a181c01084f5000a0c843698733075e1d1439886051906143a001c0d90bd6001c0fa8a5b009e1594115800301aa00340fa80d5009e13d42ee81f50c6a181c3998231005d00362b28009001a177c00888c907de0fcc5be8b7900ca2dfa006c5650012176c226801080071aa40fa804f0aca08ac00b863b000600241f9800d00a62e1c2b48b8480a7000c0298569165e2e6c1a085f300aa2db2029cba316620d042f9805302bd00360e9800d0ad20a8a006c1d30019005e02785650456005a02ac5e502bd013e0fa804f053a24fc14787450c52026c06384b90bd607d428a86290e8a18d400b86051192141a027c007001201540638b830192050c57981bb00ba09d406680b906420d3410f80230696060c02d89f505222e1c2218149032e34b45388b2901a6013c030405594b607d2011c06303e900260fa8745065a0c841a6834b01e2015405a81f50bf607d4004851506420cb41a68d6303261cac284400983ea0cb4190834d000e008427a84b90012008c0fa828303ea0cb4190834b04c633bc28980cf03ea0cb4190834b069a001c01087450c5201544648ccd0972002427a86c681b701ec479851f11f901560fa800700420cb4190834d00aa12e400484f501b607c414182311855036e0fa80cf8bf6358a02ac51503ea0cb4190834d00aa1d140638007004213d4067800b1ac6183428340cf83ea01543a280c70a1501560fa832d06420d340ed8773069603c4067805501b6112c31a86071ac634b40cc850a81b707d4004832d06420d341a580f1000e036c15b858b0e86181c141806307f234cc6b140db83ea17ec0fa832d06420d2c1a68db91ac6098c0cc8cee801307d4196832106960d340788007000a002206ccdd703e9035e1bc887e808327e44f289c705d6010206ac63b03e903462338511018a064c0ee88a50a1a02d605a80c7819230d2060c0c517f60202059c0c70181029605980a5015e27ea059c0b31401031e06389f701562e22063c0b1015227e2062cdc703e901f6066806b00f903065c689fb015a2e4205fc3250b41024608b8090817b076c16e40918122373414a40b381562e6a058c3c70d8502be1e886c2815b0f3436140ab87a61b0a054c3df0d85029e1f586c2814b0f64361409f87ba1b0a04ec3cb0d8502661f286c2812f059c40140958596153c01b405f805a017c355404f8d2a013a049c1151bb2134c326409183fe0b5a00fc01f0d05023e00f8292811b007c0f9408b803e2362043c01f11dd01d600f84aa80e3007c0c8406d803e344a035c01f186d00e600f81ee806f007c307400f801e218a018c7150d8500a600f82ac804b0ddc36140238da6181c3a1401f928a18f401189450c22185c17e86130c2e0ac41088611003d008e30886170449007e012899a803b007c0114005803a16ac0028633006218b42f7844f0bb9001600e8021000a13dc2d582d50a520b12002c0050b5617d41a18916800b001400ec5ab003a04cc01b82fb05061d0c3b9820d00be1814303802d1ac6193c2958028806f16ac3098039021a16ac00e81330fba180c31a82f10042158c1b78633099600dc0358071009a11f201cc01d0c6600c401c836f026607f401084cb00d601c401d8706803b1b0c03a85ab003a1ab4003803b004213c4018806d0c3501d600e80210b560e8c35684f1006201b43098d13090a101200ec0e10b56001c0f680210c2613dc00e8545095e0a9a00ec5ab01c2001c00e82970d9a008431884f70d5a18b420281d500ea0d846078416806b00d436140318062338200ec01d18761fa41c3839a80ff218423181171b763222014c0291c9a143a00fc01f0ad2159c5ae407180e2206a032c06513e901ee0438962806f20b401b882e80e300dc40c406b90c200dc42f4035806a08b411a83eb07a220844db403d80e21fe43fd87a7007a200a027c04f0cf9018e19084e505050156190834b17e609445b0405380a62dbc2f48b9c80a717842f18b6a80a3190c210891d034e03fc10d404f8efa19543b84043866a12e4710403b80820bcc1098042806b018c136402f802a00ea010c097005e008426c86c3071600bc0288d6a8043013c02a806b005e008431d8097092e0bec01a807f00a62044089809919c204cc41986c3012a390a029c63b012e125c010802f00d600d403f82fb027201ec545811301160d241a28af1011a29740f1824d00a623ea046c08f0496205456f85210421022e545811315a6075c40d407f8e0605043458651092233d46ef407b8ff200f609a8804806b01ac01780210c76025c24b82fb022222f417185550e9a01ec03f813915be00d43618ce1007900d6171874d092e22f409c8adf0aaa01ec6718035014a207a01ac497117a04e41718ce304522b9c2aa8111006a15ac2b48b090dfe2c7203fc63b012e00bc0358497117a0bec01082e30aaa1d3403d811105e220443fd883100960b5c367872f00fe338c419829506de08141fe808d18e501fe31d82fb1022044401082f1012e00bc0358497117a0b8c2aa874d00f6012c16b86cf0e5e20c4361872d19c220ca03dc111092e3384099849b0d860efc33d807b1052))) (q (ReplayFast.packedGroup 6 0xe0fa80070016002408b840b040a001401082f10996000c0078655009221fc3dd837903c1001e00386b8801b07d4010800d001100060fa8009001620bc3ce88670a2618cc0238000801f07d400482f100160084265886f10aa20bc1bc847c801b33bc0618000801307d40018205000a038401d8009000e0134096821101122a8a004c02f000600ec0fa86350c4a00340428007001a254c005871d064a002c42080090caa2372006c1f5000e1b340fa83250c660034037801103ea03846eb80050016000c003803b001e01ec401885f10d20de4048400f83ea000c01d80e1000a002c003800f00961acc415400f8006084401d800b000e002409c800f15b900460058007002224cc4748009125d004616680110caa24c2008c00b000e0024429400d8b1607d2005c6c1000707d417d8002800307d4003802100da260c71e8cef068a000417d812d05e2132c026800b057a00343d887a906e2009400b87b6801b07d400382fb00420bc4265800d103621840398025002e21ba006c1d7153a26c40538a96801707d417d8007009a04b41788021099621043d6883d1026075c0908a9d1362026408c400183ea001c17886330016000442081d7107a20fc0498824800307d4319800d001607d431982fb000e04b4178802109961b040008a9303ae01fc433400183ea0bec15e80070c6604b41788027012e1b2436c8205000a389c26b8211014213ac0008303049625aa006c1f505f6001c026400b83ea0bec003804d03ea001c17d82f100161f1c00387b103ea0bc46e586d10e320084265847b08c61eca005c7cf0f8a1f343e988a10fa1001e11881f5003600840088631001a1214240800b09ea001c062801d1afe08840338141028622e40158019005a1f2c06480b70196319c1988057002600dc2c1801f0bb2055c2d684a2803b07d400d800d004213d400887df0c62121424484810016001c062801d06922fec25c834501821dcc2c3802900d600dc2c185d9183a03cc051803c803b07d4006802109ea1f7c2448035177a00d40628bef0565006e11881f5018a008427a800d080e00443ef8489003600741a183490d6203cc00288db028200d200ec01b0192032c019401b803607d401084f5001a00440628143080e1f7c244801d0016010c0fa8021018a050c27a800d080e1f7c244800b006a2fec019401b83ea004401080c5028613d400684070fbe18c424284890902002c00387730036028c0118029006a00f425c808680531f2c01c8216804707d40088021001a13d43ef80c5080e050c244801c803707d40088021001a13d43ef80c5080e12240a1801b003b0d2401a401b9c4e0812008c1f50042003427a800700761f7c0fa800d004213d40628dd7014a101c008400d83ea008427a80c5001a37c403b807912ee28b400d80b90176007424985fd006500760fa802109ea00344bb86410bea0812006c1f5004213d4003800d0c6200ec018400d83ea008427a80070c6a00343228319068a0104062804f007d003628881f50016008427a8007018a0104006802917de088c040400d83ea011401086350082031427a800b000e0cfc1a48bfb097203040118e29001a014400e80710be6167c2c385850c1201d2028c46700d500762ec8583003a036c03d8139162a2bbc57282ab162d01160fa8021001601145fd804109ea0314027c02917de088a022c1f50042010406284f5000e00fc71485a51a5a2292020c0c5117a1c0c249403f811a00a60118029009e2ec2014c0530132027450a40238046029c04f80af1411008e0148a130162286a005c1f5004213d428c83250b420314022800b008200fc0b48023009e02c40548a1a809f2ee40568a24804707d401084f5004618c428c83250b4201040628bef008a00fc116811d0246120c02882b2807f07d4020802109ea146419280230b4218c406280450016001c0278053014e02bc01f8a0880a72834581814d1665013e0fa802109ea146419280230b4218c40038099013a027c50a803f807e013a028cd7d00fa072a027c0c517de023c67c82b28083002c06885a4807f1a341024029815202ac5d5402383ea002c28c8325004213d400380c50c6a375c3028023005202fc02081cf02fe232401f404183ea002c28c802109ea02fc6eb8007018a032c1e0803f807602ca011c1f50a32002c31a86050926048c1928e450046076c1a68353039209940d14023864a008c0e7802f84620052011c1f50a32002c31a860501a2124a006c00d1422288c0588a18801b003405480ab175100365d780ad176d002e0fa8519064a33bc10281f5001a002c28c8325004212242b7894d0e7a1a3402c8db5034e17cc2e785d1017900360fa801703ea146419282050e7a008a005c1f5001a00842448519064a13d400383490015008e0fa802109ea24ec46d800d0c621204003868d0116025200bc0050409004600889f8801b07d4062802109ea375c2038519064a0114003803b0b42020c0068011814a2e540538b90801b0294020400b834e0144344400983ea188409c82bb000600ec01084cb022e22dc34786d702d6352c177400383ea000c00483210e8a18a404186a9001a008c2f5800b0022166c0fa874505d600fa008cae302a6278a005c1f5000e008427a8321069a00240118069001618a43a288c901ee18d4302850e801b) (q (ReplayFast.packedGroup 1 0x60038003040a21542d680008007081400280e10005001610280e103ea001c0058009022e102c102800505e2008426580150242003c1b8865501ad) (ReplayFast.packedGroup 0 0xfa8205000600042c582088003000c10280010caa21742d685130019))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok23046 : (runProg 6 (evenMask 217) (s23046,get4 s23046 0) p23046).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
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
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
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
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1270 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1717 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1759 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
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
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2175 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2253 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2464 := (m.upC 47 0 [46, 63, 15] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2474 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2556 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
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
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2846 := (m.lowC 54 0 [55, 52, 50, 62, 38] (by decide))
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
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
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
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4154 := (m.poolC true [19, 42] [2] 1 0 (by decide))
  have Z4162 := (m.poolC true [19, 47] [2] 1 0 (by decide))
  have Z4163 := (m.poolC true [19, 47] [4] 0 0 (by decide))
  have Z4164 := (m.poolC true [19, 47] [4] 0 1 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4177 := (m.poolC true [19, 55] [2] 0 0 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4186 := (m.poolC true [19, 62] [2] 1 0 (by decide))
  have Z4187 := (m.poolC true [19, 62] [4] 0 0 (by decide))
  have Z4188 := (m.poolC true [19, 62] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [19, 26, 35] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [19, 42, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [19, 47, 50] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5186 := (m.poolC true [19, 50, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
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
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 33, 46] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h76 h84 h91 h96 h104 h109 h112 h116 h117 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := negOk (f:=f) (i:=20) (fun eq => h20 ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u32 := (R u96 Z1606 96)
  have u45 := (R u109 Z2295 109)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s23046 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z5063 u20 20) u84 84),(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R Z887 u20 20),(R Z6846 u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R Z1893 u45 45),(R u121 Z2953 121)⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z5184 u20 20) u84 84),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u7 Z1143 7),(R Z7032 u116 116),(R u7 Z1143 7),(R u7 Z1143 7)⟩,Z2164,Z3386⟩,⟨⟨(R u65 Z421 65),(R (R Z5507 u91 91) u127 127),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1461,Z7266,Z1461,Z1461⟩,(R u109 Z2326 109),Z3674⟩,⟨⟨Z646,(R (R Z5847 u112 112) u117 117),Z646,Z646⟩,⟨Z1740,Z7737,Z1740,Z1740⟩,(R Z2661 u116 116),(R (R Z4342 u91 91) u112 112)⟩⟩,⟨⟨⟨(R u65 Z26 65),(R (R Z5086 u20 20) u84 84),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z942 u20 20),(R Z6874 u104 104),(R Z942 u20 20),(R Z942 u20 20)⟩,Z1969,(R u57 Z3034 57)⟩,⟨⟨Z297,(R Z5292 u112 112),Z297,Z297⟩,⟨(R (R Z1203 u20 20) u32 32),Z7084,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,Z2207,Z3458⟩,⟨⟨Z483,Z5699,Z483,Z483⟩,⟨(R u126 (R u96 Z1539 96) 126),(R Z7292 u116 116),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,Z2411,Z3753⟩,⟨⟨Z701,Z6717,Z701,Z701⟩,⟨Z1763,(R Z7766 u116 116),Z1763,Z1763⟩,(R Z2691 u20 20),(R Z4707 u127 127)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R (R (R Z5108 u20 20) u84 84) u112 112),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z1075 u117 117),Z6893,(R Z1075 u117 117),(R Z1075 u117 117)⟩,(R u7 Z1996 7),(R u126 Z3207 126)⟩,⟨⟨(R u71 Z326 71),(R Z5381 u127 127),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1268 121),(R Z7158 u104 104),(R u121 Z1268 121),(R u121 Z1268 121)⟩,Z2237,Z3546⟩,⟨⟨(R (R Z543 u76 76) u91 91),(R Z5742 u127 127),(R (R Z543 u76 76) u91 91),(R (R Z543 u76 76) u91 91)⟩,⟨(R u96 Z1640 96),Z7518,(R u96 Z1640 96),(R u96 Z1640 96)⟩,(R u57 Z2512 57),Z3806⟩,⟨⟨(R u71 Z736 71),Z6749,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨Z1816,(R (R Z7844 u104 104) u116 116),Z1816,Z1816⟩,Z2832,Z4935⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5150 u20 20) u84 84) u112 112),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1114,Z6932,Z1114,Z1114⟩,Z2083,Z3326⟩,⟨⟨(R u7 Z342 7),(R Z5452 u91 91),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1337,Z7217,Z1337,Z1337⟩,(R u12 Z2255 12),Z3613⟩,⟨⟨(R u12 Z561 12),(R Z5796 u112 112),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨(R u65 Z1694 65),(R Z7624 u104 104),(R u65 Z1694 65),(R u65 Z1694 65)⟩,Z2611,Z3881⟩,⟨⟨Z811,Z6808,Z811,Z811⟩,Z1832,Z2884,(R Z5014 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R Z5068 u20 20) u84 84),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z907,Z6856,Z907,Z907⟩,(R Z1920 u117 117),(R u121 Z2961 121)⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R (R Z5191 u20 20) u84 84) u127 127),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u7 Z1149 7),(R Z7048 u104 104),(R u7 Z1149 7),(R u7 Z1149 7)⟩,Z2177,Z3427⟩,⟨⟨(R u65 Z428 65),Z5663,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1485,Z7274,Z1485,Z1485⟩,(R (R u109 Z2344 109) u125 125),Z3689⟩,⟨⟨Z657,(R (R Z5851 u112 112) u127 127),Z657,Z657⟩,⟨Z1746,Z7741,Z1746,Z1746⟩,Z2665,Z4478⟩⟩,⟨⟨⟨(R u65 Z30 65),(R (R (R Z5091 u20 20) u84 84) u91 91),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z967 u84 84) u91 91),(R Z6879 u116 116),(R (R Z967 u84 84) u91 91),(R (R Z967 u84 84) u91 91)⟩,(R Z1974 u104 104),Z3071⟩,⟨⟨(R u7 Z309 7),(R (R Z5297 u112 112) u127 127),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1208 u20 20) u32 32),Z7097,(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,Z2220,Z3498⟩,⟨⟨(R Z487 u76 76),(R Z5706 u127 127),(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u126 Z1545 126),Z7353,(R u126 Z1545 126),(R u126 Z1545 126)⟩,(R u109 Z2438 109),Z3763⟩,⟨⟨Z705,Z6725,Z705,Z705⟩,⟨Z1787,Z7800,Z1787,Z1787⟩,(R (R Z2744 u54 54) u61 61),(R (R Z4905 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5132 u20 20) u84 84),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1082,Z6897,Z1082,Z1082⟩,(R u71 Z2019 71),(R u64 Z3219 64)⟩,⟨⟨(R u71 Z330 71),(R (R Z5399 u112 112) u117 117),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),Z7184,(R u121 Z1280 121),(R u121 Z1280 121)⟩,Z2241,Z3563⟩,⟨⟨(R u12 Z549 12),(R Z5752 u127 127),(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u96 Z1649 96),Z7588,(R u96 Z1649 96),(R u96 Z1649 96)⟩,(R u121 Z2542 121),Z3822⟩,⟨⟨(R u71 Z745 71),(R Z6759 u104 104),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1820,(R Z7851 u116 116),Z1820,Z1820⟩,Z2846,Z4947⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5159 u20 20) u84 84),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z1123,Z6961,Z1123,Z1123⟩,(R u121 Z2117 121),Z3353⟩,⟨⟨(R u71 Z362 71),(R (R Z5463 u91 91) u127 127),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1347,Z7224,Z1347,Z1347⟩,(R u12 Z2260 12),Z3635⟩,⟨⟨(R u12 Z566 12),(R (R Z5801 u112 112) u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R u65 Z1701 65),Z7639,(R u65 Z1701 65),(R u65 Z1701 65)⟩,Z2620,(R (R Z4142 u20 20) u84 84)⟩,⟨⟨(R u65 Z840 65),Z6814,(R u65 Z840 65),(R u65 Z840 65)⟩,Z1836,Z2897,(R Z5037 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z5073 u20 20) u84 84) u91 91),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z912 u84 84),Z6860,(R Z912 u84 84),(R Z912 u84 84)⟩,Z1931,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨Z268,(R (R Z5221 u91 91) u127 127),Z268,Z268⟩,⟨(R u71 Z1165 71),Z7068,(R u71 Z1165 71),(R u71 Z1165 71)⟩,Z2186,Z3439⟩,⟨⟨Z440,(R Z5673 u112 112),Z440,Z440⟩,⟨(R Z1496 u125 125),(R Z7283 u104 104),(R Z1496 u125 125),(R Z1496 u125 125)⟩,(R u126 (R u109 Z2380 109) 126),Z3696⟩,⟨⟨(R (R Z678 u30 30) u46 46),(R Z5862 u127 127),(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨Z1754,(R Z7749 u104 104),Z1754,Z1754⟩,Z2674,(R Z4594 u112 112)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5096 u20 20) u84 84) u91 91),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1044,Z6885,Z1044,Z1044⟩,(R u7 Z1981 7),Z3107⟩,⟨⟨(R u7 Z317 7),(R (R Z5309 u117 117) u127 127),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u96 Z1223 96),Z7124,(R u96 Z1223 96),(R u96 Z1223 96)⟩,Z2224,Z3505⟩,⟨⟨Z491,(R Z5718 u112 112),Z491,Z491⟩,⟨(R Z1574 u32 32),Z7452,(R Z1574 u32 32),(R Z1574 u32 32)⟩,Z2461,Z3782⟩,⟨⟨(R u7 Z714 7),Z6733,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1797,(R (R Z7810 u104 104) u116 116),Z1797,Z1797⟩,(R u126 Z2815 126),(R (R Z4911 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R (R Z5137 u20 20) u84 84) u127 127),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1103,Z6903,Z1103,Z1103⟩,(R Z2024 u104 104),(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨Z334,(R Z5407 u127 127),Z334,Z334⟩,⟨(R (R Z1311 u30 30) u58 58),(R Z7197 u104 104),(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,Z2245,Z3569⟩,⟨⟨(R u12 Z553 12),(R (R Z5770 u112 112) u117 117),(R u12 Z553 12),(R u12 Z553 12)⟩,⟨(R (R u96 Z1657 96) u128 128),(R Z7592 u104 104),(R (R u96 Z1657 96) u128 128),(R (R u96 Z1657 96) u128 128)⟩,Z2576,Z3830⟩,⟨⟨(R u71 Z751 71),Z6783,(R u71 Z751 71),(R u71 Z751 71)⟩,Z1824,Z2858,(R Z4957 u91 91)⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),(R (R (R Z5173 u20 20) u84 84) u112 112),(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨Z1127,Z6992,Z1127,Z1127⟩,(R u121 Z2125 121),Z3372⟩,⟨⟨(R u71 Z368 71),(R (R Z5488 u91 91) u112 112),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1394,Z7244,Z1394,Z1394⟩,Z2271,Z3645⟩,⟨⟨(R Z621 u45 45),(R Z5838 u112 112),(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1717,Z7701,Z1717,Z1717⟩,Z2651,(R (R (R Z4163 u20 20) u84 84) u112 112)⟩,⟨⟨(R u65 Z849 65),Z6825,(R u65 Z849 65),(R u65 Z849 65)⟩,Z1848,(R (R Z2928 u104 104) u128 128),(R Z5046 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5079 u20 20) u84 84),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R Z916 u84 84),Z6866,(R Z916 u84 84),(R Z916 u84 84)⟩,(R (R Z1949 u46 46) u54 54),Z3018⟩,⟨⟨Z288,(R Z5267 u127 127),Z288,Z288⟩,⟨(R u71 Z1172 71),Z7078,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2191,Z3446⟩,⟨⟨Z459,(R Z5691 u112 112),Z459,Z459⟩,⟨(R u126 (R u96 Z1530 96) 126),Z7287,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,(R u126 Z2393 126),Z3713⟩,⟨⟨Z691,Z6030,Z691,Z691⟩,⟨Z1759,(R Z7754 u104 104),Z1759,Z1759⟩,Z2683,(R Z4654 u112 112)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R (R Z5101 u20 20) u84 84) u91 91) u127 127),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1070,Z6889,Z1070,Z1070⟩,(R u7 Z1990 7),(R Z3121 u116 116)⟩,⟨⟨(R u71 Z321 71),(R Z5362 u127 127),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1235,(R Z7153 u104 104),Z1235,Z1235⟩,Z2230,Z3530⟩,⟨⟨(R u12 Z503 12),(R (R Z5734 u112 112) u117 117),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨(R (R Z1605 u91 91) u127 127),(R Z7472 u116 116),(R (R Z1605 u91 91) u127 127),(R (R Z1605 u91 91) u127 127)⟩,(R u64 Z2471 64),Z3799⟩,⟨⟨(R u7 Z722 7),(R Z6743 u104 104),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1808,(R (R Z7825 u104 104) u116 116),Z1808,Z1808⟩,Z2825,(R (R Z4916 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5143 u20 20) u84 84),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1107,Z6911,Z1107,Z1107⟩,Z2053,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u7 Z338 7),(R Z5416 u127 127),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1316,Z7203,Z1316,Z1316⟩,(R u12 Z2251 12),Z3589⟩,⟨⟨(R u12 Z557 12),(R Z5778 u127 127),(R u12 Z557 12),(R u12 Z557 12)⟩,⟨(R u1 Z1666 1),Z7596,(R u1 Z1666 1),(R u1 Z1666 1)⟩,Z2605,Z3861⟩,⟨⟨(R Z782 u32 32),Z6790,(R Z782 u32 32),(R Z782 u32 32)⟩,Z1828,(R (R Z2875 u117 117) u127 127),Z5000⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u84 84),(R (R Z5178 u20 20) u84 84),(R (R Z192 u76 76) u84 84),(R (R Z192 u76 76) u84 84)⟩,⟨(R u7 Z1135 7),Z7005,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2157 u46 46) u58 58),Z3380⟩,⟨⟨(R u1 Z392 1),(R Z5497 u91 91),(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u12 Z1410 12),Z7256,(R u12 Z1410 12),(R u12 Z1410 12)⟩,(R Z2292 u76 76),Z3661⟩,⟨⟨(R u109 Z632 109),(R (R Z5842 u112 112) u127 127),(R u109 Z632 109),(R u109 Z632 109)⟩,⟨Z1729,Z7733,Z1729,Z1729⟩,Z2657,(R (R Z4179 u20 20) u84 84)⟩,⟨⟨(R u65 Z856 65),Z6841,(R u65 Z856 65),(R u65 Z856 65)⟩,(R (R Z1867 u104 104) u116 116),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z5057 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z5064 u20 20) u84 84),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R Z888 u20 20),Z6847,(R Z888 u20 20),(R Z888 u20 20)⟩,Z1894,(R u121 Z2955 121)⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R (R Z5185 u20 20) u84 84),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u7 Z1145 7),Z7038,(R u7 Z1145 7),(R u7 Z1145 7)⟩,Z2166,Z3388⟩,⟨⟨(R u65 Z422 65),(R Z5580 u127 127),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z7267 u104 104),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,(R u109 Z2330 109),Z3675⟩,⟨⟨Z652,(R (R Z5848 u112 112) u117 117),Z652,Z652⟩,⟨Z1741,Z7738,Z1741,Z1741⟩,(R Z2662 u116 116),(R Z4350 u91 91)⟩⟩,⟨⟨⟨(R u65 Z27 65),(R (R (R Z5087 u20 20) u84 84) u127 127),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z943,(R Z6875 u104 104),Z943,Z943⟩,(R Z1971 u104 104),(R u121 Z3046 121)⟩,⟨⟨Z298,(R Z5293 u112 112),Z298,Z298⟩,⟨(R Z1205 u20 20),Z7085,(R Z1205 u20 20),(R Z1205 u20 20)⟩,Z2212,Z3472⟩,⟨⟨Z484,(R Z5701 u127 127),Z484,Z484⟩,⟨(R u126 (R u96 Z1541 96) 126),Z7303,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,(R Z2423 u45 45),Z3754⟩,⟨⟨Z702,Z6719,Z702,Z702⟩,⟨Z1764,(R Z7768 u116 116),Z1764,Z1764⟩,Z2735,(R Z4726 u127 127)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5127 u20 20) u84 84),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1076,Z6894,Z1076,Z1076⟩,(R u7 Z1997 7),(R u126 Z3208 126)⟩,⟨⟨(R u71 Z327 71),(R Z5383 u112 112),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1270 121),(R (R Z7165 u104 104) u116 116),(R u121 Z1270 121),(R u121 Z1270 121)⟩,Z2238,Z3547⟩,⟨⟨(R (R Z544 u76 76) u91 91),Z5745,(R (R Z544 u76 76) u91 91),(R (R Z544 u76 76) u91 91)⟩,⟨(R u96 Z1643 96),Z7568,(R u96 Z1643 96),(R u96 Z1643 96)⟩,(R u57 Z2518 57),Z3808⟩,⟨⟨(R u71 Z739 71),Z6754,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1817,(R Z7845 u104 104),Z1817,Z1817⟩,Z2834,(R Z4936 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5151 u20 20) u84 84),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1115,Z6942,Z1115,Z1115⟩,(R u57 Z2086 57),Z3328⟩,⟨⟨(R u7 Z343 7),(R (R Z5453 u91 91) u127 127),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1339,Z7218,Z1339,Z1339⟩,Z2256,Z3620⟩,⟨⟨(R u12 Z563 12),(R Z5797 u112 112),(R u12 Z563 12),(R u12 Z563 12)⟩,⟨(R u65 Z1695 65),(R (R Z7625 u104 104) u116 116),(R u65 Z1695 65),(R u65 Z1695 65)⟩,(R Z2612 u116 116),(R (R Z4126 u20 20) u84 84)⟩,⟨⟨(R u1 Z814 1),Z6809,(R u1 Z814 1),(R u1 Z814 1)⟩,Z1833,Z2885,(R Z5020 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R (R Z5070 u20 20) u84 84),(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z908,Z6857,Z908,Z908⟩,Z1924,(R u121 Z2962 121)⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R (R Z5192 u20 20) u84 84) u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1158 71),Z7049,(R u71 Z1158 71),(R u71 Z1158 71)⟩,Z2180,Z3428⟩,⟨⟨(R u65 Z430 65),(R Z5665 u112 112),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1487,Z7275,Z1487,Z1487⟩,(R (R u109 Z2345 109) u125 125),Z3690⟩,⟨⟨Z663,(R (R Z5852 u112 112) u127 127),Z663,Z663⟩,⟨Z1749,Z7742,Z1749,Z1749⟩,Z2668,(R Z4485 u112 112)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R (R Z5092 u20 20) u84 84) u91 91),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z968 u84 84) u91 91),Z6880,(R (R Z968 u84 84) u91 91),(R (R Z968 u84 84) u91 91)⟩,Z1975,(R u64 Z3088 64)⟩,⟨⟨(R u7 Z312 7),Z5301,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨(R u96 Z1210 96),Z7104,(R u96 Z1210 96),(R u96 Z1210 96)⟩,Z2221,Z3500⟩,⟨⟨(R Z488 u76 76),(R Z5707 u127 127),(R Z488 u76 76),(R Z488 u76 76)⟩,⟨(R u126 Z1546 126),Z7413,(R u126 Z1546 126),(R u126 Z1546 126)⟩,(R u109 Z2440 109),Z3775⟩,⟨⟨(R u7 Z707 7),(R Z6726 u104 104),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1788,(R Z7801 u116 116),Z1788,Z1788⟩,(R u126 Z2809 126),(R (R (R Z4906 u20 20) u84 84) u91 91)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5133 u20 20) u84 84),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1088,Z6898,Z1088,Z1088⟩,(R u71 Z2021 71),(R u64 Z3220 64)⟩,⟨⟨(R u71 Z331 71),(R Z5400 u112 112),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1282 u91 91),Z7189,(R Z1282 u91 91),(R Z1282 u91 91)⟩,Z2242,Z3564⟩,⟨⟨(R u12 Z550 12),(R Z5754 u112 112),(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R (R u96 Z1654 96) u128 128),Z7589,(R (R u96 Z1654 96) u128 128),(R (R u96 Z1654 96) u128 128)⟩,(R u121 Z2547 121),Z3823⟩,⟨⟨(R u71 Z746 71),Z6760,(R u71 Z746 71),(R u71 Z746 71)⟩,Z1821,Z2848,(R Z4951 u127 127)⟩⟩,⟨⟨⟨Z141,(R (R Z5163 u20 20) u84 84),Z141,Z141⟩,⟨Z1124,Z6978,Z1124,Z1124⟩,(R u121 Z2119 121),Z3355⟩,⟨⟨(R u71 Z363 71),(R (R Z5466 u91 91) u112 112),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1349,Z7227,Z1349,Z1349⟩,(R u12 Z2261 12),Z3641⟩,⟨⟨(R u12 Z569 12),(R Z5806 u127 127),(R u12 Z569 12),(R u12 Z569 12)⟩,⟨(R u65 Z1704 65),(R Z7692 u104 104),(R u65 Z1704 65),(R u65 Z1704 65)⟩,Z2623,(R (R Z4150 u20 20) u84 84)⟩,⟨⟨(R u65 Z843 65),Z6815,(R u65 Z843 65),(R u65 Z843 65)⟩,Z1837,Z2908,(R (R Z5038 u112 112) u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z5074 u20 20) u84 84),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z913 u84 84),(R Z6861 u116 116),(R Z913 u84 84),(R Z913 u84 84)⟩,Z1937,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨Z269,(R Z5251 u112 112),Z269,Z269⟩,⟨(R u71 Z1167 71),Z7071,(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2187,Z3441⟩,⟨⟨(R u12 Z452 12),Z5678,(R u12 Z452 12),(R u12 Z452 12)⟩,⟨(R Z1497 u125 125),(R Z7284 u104 104),(R Z1497 u125 125),(R Z1497 u125 125)⟩,(R u126 (R u109 Z2382 109) 126),Z3707⟩,⟨⟨Z679,(R (R Z5870 u117 117) u127 127),Z679,Z679⟩,⟨Z1755,Z7751,Z1755,Z1755⟩,Z2677,Z4602⟩⟩,⟨⟨⟨Z35,(R (R (R Z5097 u20 20) u84 84) u91 91),Z35,Z35⟩,⟨Z1046,Z6886,Z1046,Z1046⟩,(R u7 Z1984 7),(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u71 Z318 71),(R Z5311 u127 127),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1224,Z7128,Z1224,Z1224⟩,Z2225,Z3506⟩,⟨⟨(R Z492 u76 76),(R Z5724 u127 127),(R Z492 u76 76),(R Z492 u76 76)⟩,⟨(R Z1578 u32 32),(R Z7463 u104 104),(R Z1578 u32 32),(R Z1578 u32 32)⟩,(R u64 Z2462 64),Z3783⟩,⟨⟨(R u7 Z716 7),Z6738,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1799,(R Z7813 u116 116),Z1799,Z1799⟩,(R u126 Z2816 126),(R (R Z4912 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5138 u20 20) u84 84),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1104,Z6905,Z1104,Z1104⟩,Z2032,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u7 Z335 7),(R Z5411 u127 127),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),Z7198,(R Z1312 u58 58),(R Z1312 u58 58)⟩,(R u12 Z2246 12),Z3570⟩,⟨⟨(R u12 Z554 12),(R Z5771 u112 112),(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R (R u96 Z1658 96) u128 128),Z7593,(R (R u96 Z1658 96) u128 128),(R (R u96 Z1658 96) u128 128)⟩,(R (R Z2581 u54 54) u58 58),Z3833⟩,⟨⟨Z758,Z6786,Z758,Z758⟩,Z1825,(R (R Z2872 u117 117) u127 127),(R (R Z4959 u91 91) u112 112)⟩⟩,⟨⟨⟨(R Z189 u76 76),(R (R (R Z5175 u20 20) u84 84) u112 112),(R Z189 u76 76),(R Z189 u76 76)⟩,⟨Z1128,Z6993,Z1128,Z1128⟩,(R u121 (R u109 Z2128 109) 121),Z3373⟩,⟨⟨(R Z386 u104 104),(R (R Z5489 u91 91) u112 112),(R Z386 u104 104),(R Z386 u104 104)⟩,⟨(R u12 Z1397 12),Z7248,(R u12 Z1397 12),(R u12 Z1397 12)⟩,Z2276,Z3647⟩,⟨⟨(R Z625 u45 45),(R (R Z5839 u112 112) u117 117),(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1723,(R Z7723 u104 104),Z1723,Z1723⟩,Z2652,(R (R (R Z4164 u20 20) u84 84) u112 112)⟩,⟨⟨(R u65 Z851 65),Z6835,(R u65 Z851 65),(R u65 Z851 65)⟩,Z1853,(R (R (R Z2929 u104 104) u116 116) u128 128),(R Z5050 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5081 u20 20) u84 84) u112 112),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z938 u20 20),(R Z6867 u116 116),(R Z938 u20 20),(R Z938 u20 20)⟩,Z1957,(R u57 Z3030 57)⟩,⟨⟨Z294,(R Z5270 u112 112),Z294,Z294⟩,⟨(R u71 Z1174 71),Z7079,(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2194,Z3447⟩,⟨⟨Z472,(R (R Z5692 u112 112) u127 127),Z472,Z472⟩,⟨(R u126 Z1533 126),(R Z7288 u116 116),(R u126 Z1533 126),(R u126 Z1533 126)⟩,(R u126 Z2394 126),Z3715⟩,⟨⟨Z692,Z6362,Z692,Z692⟩,⟨Z1760,(R (R Z7761 u104 104) u116 116),Z1760,Z1760⟩,Z2687,(R Z4655 u112 112)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5104 u20 20) u84 84),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z1072 u117 117),Z6890,(R Z1072 u117 117),(R Z1072 u117 117)⟩,(R u7 Z1992 7),(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u71 Z322 71),(R Z5366 u112 112),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u57 Z1239 57),Z7154,(R u57 Z1239 57),(R u57 Z1239 57)⟩,Z2233,Z3531⟩,⟨⟨Z519,(R Z5736 u112 112),Z519,Z519⟩,⟨(R u96 Z1635 96),(R (R Z7481 u104 104) u116 116),(R u96 Z1635 96),(R u96 Z1635 96)⟩,Z2472,Z3800⟩,⟨⟨(R u7 Z723 7),Z6744,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1813,(R Z7826 u104 104),Z1813,Z1813⟩,Z2826,(R (R (R Z4920 u20 20) u84 84) u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R (R Z5144 u20 20) u84 84) u117 117),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1108,(R Z6912 u104 104),Z1108,Z1108⟩,Z2054,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u7 Z339 7),(R Z5417 u127 127),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1322,Z7204,Z1322,Z1322⟩,(R u12 Z2252 12),Z3609⟩,⟨⟨(R u12 Z558 12),(R (R Z5785 u117 117) u127 127),(R u12 Z558 12),(R u12 Z558 12)⟩,⟨(R u1 Z1672 1),Z7601,(R u1 Z1672 1),(R u1 Z1672 1)⟩,(R Z2607 u116 116),Z3866⟩,⟨⟨(R u96 Z787 96),(R Z6791 u116 116),(R u96 Z787 96),(R u96 Z787 96)⟩,Z1829,(R Z2876 u127 127),(R Z5001 u127 127)⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u84 84),(R (R Z5180 u20 20) u84 84),(R (R Z193 u76 76) u84 84),(R (R Z193 u76 76) u84 84)⟩,⟨(R u7 Z1137 7),Z7013,(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R (R Z2159 u46 46) u58 58),Z3382⟩,⟨⟨(R u1 Z398 1),(R (R Z5498 u91 91) u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R u96 Z1433 96),Z7258,(R u96 Z1433 96),(R u96 Z1433 96)⟩,(R (R Z2293 u76 76) u112 112),Z3663⟩,⟨⟨(R u109 Z635 109),(R Z5844 u112 112),(R u109 Z635 109),(R u109 Z635 109)⟩,⟨Z1734,Z7734,Z1734,Z1734⟩,Z2658,(R (R (R Z4186 u20 20) u84 84) u127 127)⟩,⟨⟨Z859,(R Z6843 u104 104),Z859,Z859⟩,(R (R Z1869 u104 104) u116 116),(R u121 Z2949 121),(R (R (R Z5058 u20 20) u84 84) u91 91)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z5066 u20 20) u84 84) u112 112),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z895,Z6852,Z895,Z895⟩,(R Z1897 u45 45),(R u121 Z2956 121)⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R (R Z5186 u20 20) u84 84) u127 127),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u7 Z1146 7),Z7043,(R u7 Z1146 7),(R u7 Z1146 7)⟩,Z2173,Z3390⟩,⟨⟨(R u65 Z424 65),(R Z5656 u112 112),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1475,Z7268,Z1475,Z1475⟩,(R u109 Z2336 109),Z3677⟩,⟨⟨Z653,(R (R (R Z5849 u112 112) u117 117) u127 127),Z653,Z653⟩,⟨Z1743,(R Z7739 u116 116),Z1743,Z1743⟩,(R Z2663 u116 116),(R (R Z4366 u91 91) u127 127)⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R (R Z5088 u20 20) u84 84) u91 91),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z964 u84 84) u91 91),(R (R Z6876 u104 104) u116 116),(R (R Z964 u84 84) u91 91),(R (R Z964 u84 84) u91 91)⟩,(R Z1972 u104 104),(R u121 Z3047 121)⟩,⟨⟨(R u7 Z304 7),(R (R Z5294 u112 112) u117 117),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R Z1206 u32 32),Z7091,(R Z1206 u32 32),(R Z1206 u32 32)⟩,Z2217,Z3489⟩,⟨⟨Z485,(R Z5702 u117 117),Z485,Z485⟩,⟨(R u126 (R u96 Z1542 96) 126),Z7322,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,(R Z2425 u45 45),Z3756⟩,⟨⟨Z703,Z6720,Z703,Z703⟩,⟨Z1765,(R Z7798 u104 104),Z1765,Z1765⟩,(R (R Z2740 u54 54) u61 61),(R Z4730 u127 127)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5128 u20 20) u84 84),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1077,Z6895,Z1077,Z1077⟩,(R u71 Z2016 71),(R u126 Z3209 126)⟩,⟨⟨(R u71 Z328 71),(R Z5397 u112 112),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1271 121),(R Z7168 u116 116),(R u121 Z1271 121),(R u121 Z1271 121)⟩,Z2239,Z3550⟩,⟨⟨(R u12 Z547 12),(R Z5746 u127 127),(R u12 Z547 12),(R u12 Z547 12)⟩,⟨(R u96 Z1644 96),Z7578,(R u96 Z1644 96),(R u96 Z1644 96)⟩,(R u121 Z2535 121),Z3809⟩,⟨⟨(R u71 Z740 71),Z6755,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1818,(R (R Z7846 u104 104) u116 116),Z1818,Z1818⟩,Z2836,(R Z4937 u91 91)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z5156 u20 20) u84 84) u127 127),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z1118,Z6955,Z1118,Z1118⟩,(R u121 Z2112 121),Z3351⟩,⟨⟨(R u7 Z344 7),(R (R Z5457 u91 91) u112 112),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1340,(R Z7222 u104 104),Z1340,Z1340⟩,(R u12 Z2257 12),Z3632⟩,⟨⟨(R u12 Z564 12),(R Z5799 u112 112),(R u12 Z564 12),(R u12 Z564 12)⟩,⟨(R u65 Z1698 65),(R Z7626 u104 104),(R u65 Z1698 65),(R u65 Z1698 65)⟩,Z2613,(R (R (R Z4130 u20 20) u84 84) u91 91)⟩,⟨⟨(R u1 Z817 1),Z6811,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1834,Z2888,(R Z5022 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z5071 u20 20) u84 84),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z910,(R Z6858 u104 104),Z910,Z910⟩,Z1925,(R u121 Z2963 121)⟩,⟨⟨Z247,(R Z5201 u112 112),Z247,Z247⟩,⟨(R u71 Z1161 71),(R Z7051 u116 116),(R u71 Z1161 71),(R u71 Z1161 71)⟩,Z2183,Z3430⟩,⟨⟨(R u65 Z431 65),Z5670,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1490,(R Z7276 u116 116),Z1490,Z1490⟩,(R (R u109 Z2346 109) u125 125),Z3691⟩,⟨⟨(R (R Z675 u30 30) u46 46),(R (R Z5859 u117 117) u127 127),(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1750,(R Z7743 u104 104),Z1750,Z1750⟩,Z2669,(R Z4486 u112 112)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5093 u20 20) u84 84) u91 91),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z969 u91 91),(R Z6881 u116 116),(R Z969 u91 91),(R Z969 u91 91)⟩,(R Z1976 u104 104),(R u64 Z3089 64)⟩,⟨⟨(R u7 Z315 7),(R Z5302 u127 127),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1212,Z7107,Z1212,Z1212⟩,Z2222,Z3501⟩,⟨⟨(R Z489 u76 76),(R Z5710 u112 112),(R Z489 u76 76),(R Z489 u76 76)⟩,⟨Z1553,Z7449,Z1553,Z1553⟩,(R (R Z2452 u112 112) u127 127),Z3778⟩,⟨⟨(R u7 Z710 7),Z6727,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1790,(R Z7808 u104 104),Z1790,Z1790⟩,(R u126 Z2812 126),(R (R Z4907 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5135 u20 20) u84 84),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z6899 u116 116),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R u71 Z2022 71),(R u64 Z3221 64)⟩,⟨⟨(R u71 Z332 71),(R Z5401 u112 112),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,Z7192,Z1288,Z1288⟩,Z2243,Z3566⟩,⟨⟨(R u12 Z551 12),Z5759,(R u12 Z551 12),(R u12 Z551 12)⟩,⟨(R (R u96 Z1655 96) u128 128),Z7590,(R (R u96 Z1655 96) u128 128),(R (R u96 Z1655 96) u128 128)⟩,(R u121 Z2548 121),Z3824⟩,⟨⟨(R u71 Z748 71),Z6761,(R u71 Z748 71),(R u71 Z748 71)⟩,Z1822,Z2850,(R Z4952 u91 91)⟩⟩,⟨⟨⟨(R u12 Z156 12),(R (R (R Z5164 u20 20) u84 84) u127 127),(R u12 Z156 12),(R u12 Z156 12)⟩,⟨Z1125,Z6988,Z1125,Z1125⟩,(R u121 (R u109 Z2121 109) 121),Z3357⟩,⟨⟨(R u71 Z365 71),(R (R Z5472 u91 91) u127 127),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1358,Z7234,Z1358,Z1358⟩,(R u12 Z2262 12),Z3642⟩,⟨⟨Z599,(R Z5810 u127 127),Z599,Z599⟩,⟨Z1706,(R Z7695 u116 116),Z1706,Z1706⟩,Z2632,(R (R Z4154 u20 20) u84 84)⟩,⟨⟨(R u65 Z845 65),Z6817,(R u65 Z845 65),(R u65 Z845 65)⟩,Z1838,(R (R (R Z2925 u104 104) u116 116) u128 128),(R Z5040 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z5077 u20 20) u84 84),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z914 u84 84),(R Z6864 u104 104),(R Z914 u84 84),(R Z914 u84 84)⟩,(R (R Z1945 u46 46) u54 54),(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z270,(R Z5257 u127 127),Z270,Z270⟩,⟨(R u71 Z1169 71),Z7072,(R u71 Z1169 71),(R u71 Z1169 71)⟩,Z2188,Z3443⟩,⟨⟨(R u12 Z453 12),(R Z5679 u127 127),(R u12 Z453 12),(R u12 Z453 12)⟩,⟨(R Z1498 u125 125),(R (R Z7285 u104 104) u116 116),(R Z1498 u125 125),(R Z1498 u125 125)⟩,(R u126 (R u109 Z2384 109) 126),Z3710⟩,⟨⟨Z680,(R (R Z5871 u117 117) u127 127),Z680,Z680⟩,⟨Z1756,(R Z7752 u116 116),Z1756,Z1756⟩,Z2678,(R Z4618 u127 127)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5099 u20 20) u84 84) u91 91),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1051,Z6887,Z1051,Z1051⟩,(R u7 Z1986 7),(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u71 Z319 71),(R Z5312 u127 127),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u96 Z1228 96),Z7142,(R u96 Z1228 96),(R u96 Z1228 96)⟩,Z2226,Z3519⟩,⟨⟨(R u12 Z499 12),(R Z5732 u112 112),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨(R u96 Z1581 96),(R Z7466 u116 116),(R u96 Z1581 96),(R u96 Z1581 96)⟩,Z2463,Z3787⟩,⟨⟨(R u7 Z719 7),Z6739,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1803,(R Z7823 u104 104),Z1803,Z1803⟩,(R u126 Z2818 126),(R (R (R Z4914 u20 20) u84 84) u112 112)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R (R Z5141 u20 20) u84 84) u112 112),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1105,Z6906,Z1105,Z1105⟩,Z2041,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨(R u7 Z336 7),(R (R Z5414 u117 117) u127 127),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z7199,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,(R u12 Z2249 12),Z3572⟩,⟨⟨(R u12 Z555 12),(R Z5772 u112 112),(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1659,Z7594,Z1659,Z1659⟩,(R (R Z2582 u54 54) u58 58),Z3837⟩,⟨⟨(R u12 Z769 12),(R Z6788 u104 104),(R u12 Z769 12),(R u12 Z769 12)⟩,Z1826,(R (R Z2873 u117 117) u127 127),(R Z4995 u112 112)⟩⟩,⟨⟨⟨(R Z190 u84 84),(R (R (R Z5176 u20 20) u84 84) u112 112),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1129,Z6995,Z1129,Z1129⟩,Z2136,Z3375⟩,⟨⟨Z387,(R (R (R Z5490 u91 91) u112 112) u117 117),Z387,Z387⟩,⟨Z1398,Z7253,Z1398,Z1398⟩,Z2282,Z3649⟩,⟨⟨Z626,(R Z5840 u112 112),Z626,Z626⟩,⟨Z1724,(R Z7728 u116 116),Z1724,Z1724⟩,Z2655,(R (R Z4170 u20 20) u84 84)⟩,⟨⟨(R u65 Z853 65),Z6839,(R u65 Z853 65),(R u65 Z853 65)⟩,Z1859,(R (R (R Z2930 u104 104) u116 116) u128 128),(R (R Z5053 u117 117) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5082 u20 20) u84 84),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z940 u20 20),Z6868,(R Z940 u20 20),(R Z940 u20 20)⟩,Z1959,(R u57 Z3031 57)⟩,⟨⟨Z295,(R Z5276 u127 127),Z295,Z295⟩,⟨(R u71 Z1175 71),(R Z7080 u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2196,Z3454⟩,⟨⟨Z473,(R Z5697 u127 127),Z473,Z473⟩,⟨(R u126 Z1535 126),Z7289,(R u126 Z1535 126),(R u126 Z1535 126)⟩,Z2401,Z3716⟩,⟨⟨Z693,Z6410,Z693,Z693⟩,⟨Z1761,(R Z7762 u104 104),Z1761,Z1761⟩,(R Z2689 u20 20),(R Z4666 u112 112)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5105 u20 20) u84 84),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z1073 u117 117),Z6891,(R Z1073 u117 117),(R Z1073 u117 117)⟩,(R u7 Z1993 7),(R u126 Z3204 126)⟩,⟨⟨(R u71 Z324 71),(R Z5372 u127 127),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u57 Z1242 57),Z7155,(R u57 Z1242 57),(R u57 Z1242 57)⟩,Z2234,Z3534⟩,⟨⟨(R (R Z540 u76 76) u91 91),(R (R Z5737 u112 112) u127 127),(R (R Z540 u76 76) u91 91),(R (R Z540 u76 76) u91 91)⟩,⟨(R u96 Z1637 96),Z7491,(R u96 Z1637 96),(R u96 Z1637 96)⟩,(R u64 Z2474 64),Z3801⟩,⟨⟨(R u7 Z725 7),Z6745,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1814,Z7827,Z1814,Z1814⟩,Z2827,(R Z4930 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R (R Z5147 u20 20) u84 84) u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1110,Z6913,Z1110,Z1110⟩,Z2055,Z3318⟩,⟨⟨(R u7 Z340 7),(R (R Z5430 u91 91) u127 127),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1328,Z7205,Z1328,Z1328⟩,Z2253,Z3610⟩,⟨⟨(R u12 Z559 12),(R Z5787 u127 127),(R u12 Z559 12),(R u12 Z559 12)⟩,⟨(R u65 Z1689 65),(R Z7613 u104 104),(R u65 Z1689 65),(R u65 Z1689 65)⟩,(R Z2608 u116 116),Z3868⟩,⟨⟨(R u96 Z798 96),Z6794,(R u96 Z798 96),(R u96 Z798 96)⟩,Z1830,(R (R Z2877 u117 117) u127 127),(R Z5005 u112 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5181 u20 20) u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u7 Z1139 7),Z7018,(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R (R Z2161 u46 46) u58 58),Z3384⟩,⟨⟨(R u65 Z415 65),(R (R Z5502 u91 91) u127 127),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R (R Z1444 u76 76) u84 84) u91 91),Z7261,(R (R (R Z1444 u76 76) u84 84) u91 91),(R (R (R Z1444 u76 76) u84 84) u91 91)⟩,(R (R Z2294 u76 76) u112 112),Z3670⟩,⟨⟨(R u109 Z641 109),(R Z5845 u112 112),(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1735,Z7735,Z1735,Z1735⟩,Z2659,(R (R (R Z4187 u20 20) u84 84) u127 127)⟩,⟨⟨Z864,Z6844,Z864,Z864⟩,(R (R Z1870 u104 104) u116 116),(R u121 Z2951 121),(R (R Z5059 u20 20) u84 84)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R (R Z5067 u20 20) u84 84),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z899,Z6853,Z899,Z899⟩,(R u109 Z1899 109),(R u121 Z2957 121)⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5190 u20 20) u84 84),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u7 Z1148 7),Z7044,(R u7 Z1148 7),(R u7 Z1148 7)⟩,Z2175,Z3425⟩,⟨⟨(R u65 Z427 65),(R Z5662 u127 127),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1484,(R Z7270 u116 116),Z1484,Z1484⟩,(R (R u109 Z2342 109) u125 125),Z3679⟩,⟨⟨Z654,(R Z5850 u112 112),Z654,Z654⟩,⟨Z1744,Z7740,Z1744,Z1744⟩,(R Z2664 u116 116),Z4380⟩⟩,⟨⟨⟨(R u65 Z29 65),(R (R (R Z5090 u20 20) u84 84) u91 91),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z966 u84 84),Z6878,(R Z966 u84 84),(R Z966 u84 84)⟩,(R Z1973 u104 104),(R u121 Z3058 121)⟩,⟨⟨(R u7 Z306 7),(R Z5296 u112 112),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1207 u20 20) u32 32),Z7092,(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,Z2219,Z3491⟩,⟨⟨Z486,(R (R Z5704 u117 117) u127 127),Z486,Z486⟩,⟨(R u126 Z1544 126),Z7349,(R u126 Z1544 126),(R u126 Z1544 126)⟩,Z2426,Z3757⟩,⟨⟨Z704,Z6723,Z704,Z704⟩,⟨Z1773,Z7799,Z1773,Z1773⟩,(R (R Z2741 u54 54) u61 61),(R (R Z4904 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R (R Z5131 u20 20) u84 84) u112 112),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1079,(R Z6896 u104 104),Z1079,Z1079⟩,(R u71 Z2018 71),(R (R u126 (R Z3210 u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z329 71),(R Z5398 u112 112),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z7170 u116 116),(R u121 Z1279 121),(R u121 Z1279 121)⟩,Z2240,Z3551⟩,⟨⟨(R u12 Z548 12),(R (R Z5749 u117 117) u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u96 Z1646 96),Z7584,(R u96 Z1646 96),(R u96 Z1646 96)⟩,(R u121 Z2541 121),Z3818⟩,⟨⟨(R u71 Z742 71),Z6757,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1819,(R (R Z7848 u104 104) u116 116),Z1819,Z1819⟩,Z2843,(R Z4945 u112 112)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z5158 u20 20) u84 84) u112 112),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z1121,Z6956,Z1121,Z1121⟩,(R u121 (R u109 Z2115 109) 121),Z3352⟩,⟨⟨(R u71 Z361 71),(R Z5462 u91 91),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1346,Z7223,Z1346,Z1346⟩,Z2259,Z3633⟩,⟨⟨(R u12 Z565 12),(R Z5800 u112 112),(R u12 Z565 12),(R u12 Z565 12)⟩,⟨(R u65 Z1700 65),(R Z7628 u116 116),(R u65 Z1700 65),(R u65 Z1700 65)⟩,Z2619,(R (R (R Z4131 u20 20) u84 84) u91 91)⟩,⟨⟨(R u1 Z823 1),(R Z6813 u104 104),(R u1 Z823 1),(R u1 Z823 1)⟩,Z1835,(R u64 Z2895 64),(R Z5036 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z5072 u20 20) u84 84) u127 127),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z911 u84 84),Z6859,(R Z911 u84 84),(R Z911 u84 84)⟩,Z1928,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨Z267,(R Z5207 u127 127),Z267,Z267⟩,⟨(R u71 Z1163 71),Z7064,(R u71 Z1163 71),(R u71 Z1163 71)⟩,Z2185,Z3433⟩,⟨⟨Z436,(R Z5671 u127 127),Z436,Z436⟩,⟨(R Z1495 u125 125),(R Z7278 u104 104),(R Z1495 u125 125),(R Z1495 u125 125)⟩,(R (R u109 Z2347 109) u125 125),Z3694⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R Z5861 u127 127),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1752,(R Z7746 u116 116),Z1752,Z1752⟩,Z2671,Z4570⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R (R Z5095 u20 20) u84 84) u91 91) u112 112),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1023,Z6884,Z1023,Z1023⟩,Z1977,Z3091⟩,⟨⟨(R u7 Z316 7),(R Z5306 u127 127),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u96 Z1217 96),Z7114,(R u96 Z1217 96),(R u96 Z1217 96)⟩,Z2223,Z3503⟩,⟨⟨(R Z490 u76 76),(R Z5716 u127 127),(R Z490 u76 76),(R Z490 u76 76)⟩,⟨Z1566,(R Z7451 u116 116),Z1566,Z1566⟩,Z2459,Z3780⟩,⟨⟨(R u7 Z713 7),Z6731,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1791,(R Z7809 u104 104),Z1791,Z1791⟩,(R u126 Z2813 126),(R (R Z4909 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R (R Z5136 u20 20) u84 84),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R (R Z1102 u30 30) u54 54),Z6900,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R u71 Z2023 71),Z3231⟩,⟨⟨(R u71 Z333 71),(R (R Z5402 u112 112) u127 127),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u30 30) u58 58),Z7195,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,Z2244,Z3568⟩,⟨⟨(R u12 Z552 12),(R Z5768 u112 112),(R u12 Z552 12),(R u12 Z552 12)⟩,⟨(R (R u96 Z1656 96) u128 128),Z7591,(R (R u96 Z1656 96) u128 128),(R (R u96 Z1656 96) u128 128)⟩,(R Z2556 u117 117),Z3825⟩,⟨⟨(R u71 Z749 71),(R Z6762 u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z1823,Z2857,(R Z4956 u91 91)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R (R Z5172 u20 20) u84 84) u112 112),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1126,Z6989,Z1126,Z1126⟩,(R u121 Z2123 121),Z3359⟩,⟨⟨(R u71 Z366 71),(R (R Z5474 u91 91) u112 112),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1364,(R Z7243 u104 104),Z1364,Z1364⟩,Z2270,Z3644⟩,⟨⟨Z620,(R Z5815 u127 127),Z620,Z620⟩,⟨Z1712,Z7696,Z1712,Z1712⟩,Z2634,(R (R (R Z4162 u20 20) u84 84) u112 112)⟩,⟨⟨(R u65 Z847 65),Z6818,(R u65 Z847 65),(R u65 Z847 65)⟩,Z1846,(R (R Z2926 u116 116) u128 128),(R (R Z5041 u112 112) u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5078 u20 20) u84 84),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z915,Z6865,Z915,Z915⟩,(R (R Z1948 u46 46) u54 54),(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨Z271,(R Z5261 u112 112),Z271,Z271⟩,⟨(R u71 Z1171 71),(R Z7077 u104 104),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2189,Z3445⟩,⟨⟨(R u12 Z456 12),(R Z5687 u112 112),(R u12 Z456 12),(R u12 Z456 12)⟩,⟨(R Z1499 u125 125),(R Z7286 u104 104),(R Z1499 u125 125),(R Z1499 u125 125)⟩,(R u126 Z2391 126),Z3712⟩,⟨⟨Z689,(R Z5872 u127 127),Z689,Z689⟩,⟨Z1757,Z7753,Z1757,Z1757⟩,Z2680,(R Z4650 u112 112)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5100 u20 20) u84 84) u91 91),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1060,Z6888,Z1060,Z1060⟩,(R u7 Z1987 7),(R Z3120 u128 128)⟩,⟨⟨(R u71 Z320 71),(R Z5356 u112 112),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1231 u84 84),(R Z7143 u116 116),(R Z1231 u84 84),(R Z1231 u84 84)⟩,Z2228,Z3524⟩,⟨⟨(R u12 Z500 12),(R Z5733 u112 112),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨(R u96 Z1582 96),(R Z7469 u104 104),(R u96 Z1582 96),(R u96 Z1582 96)⟩,(R u64 Z2464 64),Z3793⟩,⟨⟨(R u7 Z720 7),Z6741,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1805,(R Z7824 u104 104),Z1805,Z1805⟩,(R Z2821 u117 117),(R (R Z4915 u20 20) u84 84)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5142 u20 20) u84 84),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1106,Z6909,Z1106,Z1106⟩,Z2052,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u7 Z337 7),Z5415,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z7200 u116 116),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,Z2250,Z3574⟩,⟨⟨(R u12 Z556 12),(R (R Z5773 u112 112) u127 127),(R u12 Z556 12),(R u12 Z556 12)⟩,⟨(R u1 Z1663 1),(R Z7595 u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,(R (R Z2585 u54 54) u58 58),Z3854⟩,⟨⟨(R u12 Z771 12),Z6789,(R u12 Z771 12),(R u12 Z771 12)⟩,Z1827,(R Z2874 u117 117),Z4997⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u84 84),(R (R (R (R Z5177 u20 20) u84 84) u112 112) u127 127),(R (R Z191 u76 76) u84 84),(R (R Z191 u76 76) u84 84)⟩,⟨(R u7 Z1132 7),(R Z6996 u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,Z2151,Z3378⟩,⟨⟨(R u1 Z389 1),(R (R (R Z5493 u91 91) u112 112) u127 127),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u12 Z1404 12),(R Z7255 u116 116),(R u12 Z1404 12),(R u12 Z1404 12)⟩,(R (R Z2290 u76 76) u112 112),Z3651⟩,⟨⟨Z628,(R Z5841 u112 112),Z628,Z628⟩,⟨Z1726,Z7729,Z1726,Z1726⟩,Z2656,(R (R Z4177 u20 20) u84 84)⟩,⟨⟨(R u65 Z854 65),Z6840,(R u65 Z854 65),(R u65 Z854 65)⟩,(R (R Z1865 u104 104) u116 116),(R u57 Z2947 57),(R Z5056 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5083 u20 20) u84 84),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z941 u20 20),(R Z6869 u104 104),(R Z941 u20 20),(R Z941 u20 20)⟩,Z1968,(R u57 Z3033 57)⟩,⟨⟨Z296,(R Z5278 u112 112),Z296,Z296⟩,⟨Z1182,Z7083,Z1182,Z1182⟩,Z2198,Z3455⟩,⟨⟨Z476,(R Z5698 u117 117),Z476,Z476⟩,⟨(R u126 Z1536 126),(R Z7290 u116 116),(R u126 Z1536 126),(R u126 Z1536 126)⟩,Z2407,Z3750⟩,⟨⟨Z699,Z6713,Z699,Z699⟩,⟨Z1762,(R Z7764 u116 116),Z1762,Z1762⟩,(R Z2690 u20 20),(R Z4706 u127 127)⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5106 u20 20) u84 84),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z1074 u117 117),Z6892,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u7 Z1995 7),(R u126 Z3205 126)⟩,⟨⟨(R u71 Z325 71),(R Z5375 u112 112),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u57 Z1248 57),(R Z7156 u116 116),(R u57 Z1248 57),(R u57 Z1248 57)⟩,Z2236,Z3545⟩,⟨⟨(R Z541 u76 76),Z5741,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u96 Z1638 96),Z7508,(R u96 Z1638 96),(R u96 Z1638 96)⟩,(R u57 Z2509 57),Z3805⟩,⟨⟨(R u71 Z733 71),(R Z6746 u116 116),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨Z1815,(R Z7828 u116 116),Z1815,Z1815⟩,Z2830,Z4932⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5148 u20 20) u84 84),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1112,Z6928,Z1112,Z1112⟩,Z2056,Z3321⟩,⟨⟨(R u7 Z341 7),(R (R Z5447 u91 91) u112 112),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1336,Z7211,Z1336,Z1336⟩,Z2254,Z3611⟩,⟨⟨(R u12 Z560 12),(R Z5788 u127 127),(R u12 Z560 12),(R u12 Z560 12)⟩,⟨(R u65 Z1692 65),(R Z7616 u116 116),(R u65 Z1692 65),(R u65 Z1692 65)⟩,(R Z2610 u116 116),Z3875⟩,⟨⟨(R (R Z806 u76 76) u112 112),Z6795,(R (R Z806 u76 76) u112 112),(R (R Z806 u76 76) u112 112)⟩,Z1831,Z2878,(R Z5011 u127 127)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R (R (R Z5182 u20 20) u84 84) u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u7 Z1141 7),(R Z7027 u104 104),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2162 u46 46) u58 58),Z3385⟩,⟨⟨(R u65 Z418 65),(R (R (R Z5505 u91 91) u117 117) u127 127),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1447,(R Z7263 u116 116),Z1447,Z1447⟩,(R u109 Z2323 109),Z3671⟩,⟨⟨(R u109 Z644 109),(R (R Z5846 u112 112) u127 127),(R u109 Z644 109),(R u109 Z644 109)⟩,⟨Z1738,(R Z7736 u104 104),Z1738,Z1738⟩,(R Z2660 u116 116),(R (R (R Z4188 u20 20) u84 84) u127 127)⟩,⟨⟨Z882,Z6845,Z882,Z882⟩,Z1871,(R u121 Z2952 121),(R (R Z5062 u20 20) u84 84)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p23046 ok23046)
