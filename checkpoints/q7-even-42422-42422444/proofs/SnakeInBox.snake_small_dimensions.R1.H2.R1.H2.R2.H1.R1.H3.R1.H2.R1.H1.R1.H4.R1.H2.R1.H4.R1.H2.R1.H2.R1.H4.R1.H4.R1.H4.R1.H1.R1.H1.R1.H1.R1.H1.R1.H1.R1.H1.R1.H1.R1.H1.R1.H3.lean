import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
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
private def s16964 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 828755799320117260) (lf 155653) (lf 155653)) (lf 1126004372998078634) (lf 8121032807) (lf 8412724198492798189612)) (node (node (lf 11879456905) (lf 122060287705182) (lf 11879456905) (lf 11879456905)) (lf 15436726471) (lf 2023635) (lf 123158187999296)) (node (lf 15101075601) (lf 114912791199888) (lf 17249018081) (lf 1130534358286712852)) (node (lf 26941055082509) (lf 15101321425) (lf 3482023) (lf 118756652154892))) (node (node (node (lf 9463472261) (lf 891813891221798932) (lf 9463472261) (lf 9463472261)) (lf 9371810785588751483038) (lf 13355938164705535475754) (lf 116561118134336)) (node (lf 5704491029) (lf 128656686538946) (lf 8523800679) (lf 9372062994310682837068)) (node (lf 12013887651) (lf 1098997070630109332) (lf 3326223) (lf 1130534358689366042)) (node (lf 7449485359) (lf 15504007363) (lf 3473789) (lf 118758262767652))) (node (node (node (lf 1155085) (lf 8560081973902582349860) (lf 1155085) (lf 1155085)) (lf 13356277955) (lf 15906726117) (lf 128657088397396)) (node (lf 86871888846994) (lf 130305886822541) (lf 141303956185273) (lf 139653412798566)) (node (lf 1324114368627269666) (lf 190221820592154) (lf 3473717) (lf 1130507971483648042)) (node (lf 1450033) (lf 130307497435301) (lf 136349911810076) (lf 104465953783870))) (node (node (node (lf 1216014783430770704) (lf 999900284157935664) (lf 1216014783430770704) (lf 1216014783430770704)) (lf 125907840311491) (lf 1144045712696983758) (lf 136355146301546)) (node (lf 4228112407) (lf 16040730831) (lf 1720444884563640414) (lf 138002266390602)) (node (lf 129204361732267) (lf 1040479) (lf 3539285) (lf 1130517868430622782)) (node (lf 20669939748) (lf 135805324288199) (lf 128654404042796) (lf 936857583271673926)))) (node (node (node (node (lf 1204357) (lf 855785093665898508) (lf 1204357) (lf 1204357)) (lf 1564735) (lf 860261) (lf 126455380754476)) (node (node (lf 14027202705) (lf 972891881875308612) (lf 14027202705) (lf 14027202705)) (lf 7047094343) (lf 2056371) (lf 8265096220299510841420)) (node (lf 1008911880251736208) (lf 14295916739) (lf 3195139) (lf 1130525562327777302)) (node (lf 95119232770189) (lf 17248821465) (lf 3408249) (lf 118757189025812))) (node (node (node (lf 10000375941) (lf 8560181044298291658772) (lf 10000375941) (lf 10000375941)) (lf 175926223028272) (lf 9224444023324234498250) (lf 1572928)) (node (lf 116558702747794) (lf 42336231399437) (lf 17114783975) (lf 128657088397396)) (node (lf 368677) (lf 6375923735) (lf 3293467) (lf 1130507971080994852)) (node (lf 7449468967) (lf 8634112179769926238370) (lf 3383707) (lf 891803994811842598))) (node (node (node (lf 95118293082253) (lf 1071957877390688292) (lf 95118293082253) (lf 95118293082253)) (lf 13624729795) (lf 15906676909) (lf 126458870415456)) (node (lf 1286173) (lf 1062962225558880396) (lf 9445854497302812229816) (lf 137998105640972)) (node (lf 15436406946) (lf 761933) (lf 3408193) (lf 1130534359763107882)) (node (lf 106114751766673) (lf 9003074083391570215076) (lf 9150503880653881835548) (lf 114361558433872))) (node (node (node (lf 1433759) (lf 999903583229689918) (lf 1433759) (lf 1433759)) (lf 125907840311429) (lf 1144045712428351662) (lf 139654620758136)) (node (lf 1564831) (lf 14966972615) (lf 141304358887615) (lf 138004279656552)) (node (lf 129204361715875) (lf 139653010940110) (lf 3490139) (lf 1130517868967493702)) (node (lf 1573049) (lf 135805726941383) (lf 7527109346167288709164) (lf 1071965572093034566)))) (node (node (node (node (lf 1597587) (lf 999900281742016524) (lf 1597587) (lf 1597587)) (lf 140200686117051) (lf 15638249700) (lf 112162668904506)) (node (lf 12013707411) (lf 7181279307) (lf 9224480056518695862450) (lf 9371900864724097204300)) (node (lf 2886000675) (lf 186923151433748) (lf 3383707) (lf 1130500273828397082)) (node (lf 130303739076749) (lf 6913040483) (lf 3506553) (lf 101165405634586))) (node (node (node (lf 13221666949) (lf 855785094605422618) (lf 13221666949) (lf 13221666949)) (lf 12953575609) (lf 9224444022773874507946) (lf 123158993305676)) (node (lf 1294487) (lf 114912724082885) (lf 206716307161192) (lf 126458870415456)) (node (lf 125905692565667) (lf 15034163412) (lf 3457321) (lf 1130496976098770982)) (node (lf 12819243183) (lf 13134568226422340206628) (lf 94568469331996) (lf 1071947979906990118))) (node (node (node (lf 112710479093893) (lf 891813892429758502) (lf 112710479093893) (lf 112710479093893)) (lf 15235375299) (lf 69826438324327) (lf 139653010145376)) (node (lf 10537361557) (lf 7449747535) (lf 2056379) (lf 137999716253732)) (node (lf 7046750245) (lf 6510321693) (lf 3408201) (lf 1130525564072607792)) (node (lf 105564995960976) (lf 57731273252903) (lf 8634112140179386712092) (lf 130854232850542))) (node (node (node (lf 3288473613) (lf 1044942878038360132) (lf 3288473613) (lf 3288473613)) (lf 1026932878448541828) (lf 811059) (lf 123157785346106)) (node (lf 14966579355) (lf 5436465229) (lf 9445881521099734106334) (lf 1130496974353940492)) (node (lf 1053937981860438178) (lf 1144037465621381278) (lf 3490145) (lf 1130525565817438282)) (node (lf 16644571321) (lf 9076870068535266394278) (lf 9371783753541599313964) (lf 999913475613114448)))) (node (node (node (node (lf 1409392645) (lf 8560027921910960783380) (lf 1409392645) (lf 1409392645)) (lf 140200551866527) (lf 61030211084363) (lf 1523770)) (node (lf 14161240211) (lf 113263389532354) (lf 2023543) (lf 126457528238156)) (node (lf 15235063971) (lf 119311307530437) (lf 3293453) (lf 1130512368456482842)) (node (lf 1062944631225090188) (lf 15772459235) (lf 3375485) (lf 747687707224096804))) (node (node (node (lf 9664798852) (lf 972870989006585892) (lf 9664798852) (lf 9664798852)) (lf 141300197695665) (lf 7315742765) (lf 136353133035596)) (node (lf 10404224882845128286226) (lf 130305886871693) (lf 141303956299961) (lf 128658162139236)) (node (lf 125355399856260) (lf 136354476007636) (lf 3309873) (lf 1130514568285077542)) (node (lf 16040452267) (lf 128108474425541) (lf 102265050841116) (lf 101166882029616))) (node (node (node (lf 918820095555379332) (lf 828759099868315690) (lf 918820095555379332) (lf 918820095555379332)) (lf 6778626117) (lf 140203773485263) (lf 128658296356966)) (node (lf 86321998758028) (lf 7449731143) (lf 2105581) (lf 16845832328)) (node (lf 1400875) (lf 1826911) (lf 3391829) (lf 138004682702958)) (node (lf 12550824099) (lf 128108608643239) (lf 105564659515436) (lf 936856483760046148))) (node (node (node (lf 1187981) (lf 936859785516154954) (lf 1187981) (lf 1187981)) (lf 581699) (lf 2007251) (lf 9371999934020294885434)) (node (lf 15101075615) (lf 123709085573325) (lf 9408965512754617893054) (lf 1130534357749841932)) (node (lf 1417261) (lf 193520556818524) (lf 3506533) (lf 1130534363252768862)) (node (lf 1414162721943142426) (lf 9076870067985174806694) (lf 9150503889449974857772) (lf 1071984263790706792))))) (node (node (node (node (node (lf 286725) (lf 8560054939110678544396) (lf 286725) (lf 286725)) (lf 1126004372998078618) (lf 860263) (lf 125355869110316)) (node (node (lf 14026940553) (lf 127557845844072) (lf 14026940553) (lf 14026940553)) (lf 126457663250626) (lf 2023603) (lf 125357211287616)) (node (lf 105563720745104) (lf 1008921229322190992) (lf 17249018049) (lf 1130488178931875862)) (node (lf 11068532857727317475340) (lf 17248821471) (lf 3359091) (lf 738671711876317204))) (node (node (node (lf 10000343173) (lf 936849887495585812) (lf 10000343173) (lf 10000343173)) (lf 1144019871287591070) (lf 131407546245323) (lf 125357211287616)) (node (lf 117108525670547) (lf 1679437) (lf 1040503) (lf 123159530176596)) (node (lf 15235113123) (lf 9002984002601856041108) (lf 3490073) (lf 1130494776941264932)) (node (lf 3154468903) (lf 15504007331) (lf 3506557) (lf 1044925282631090212))) (node (node (node (lf 42334217805837) (lf 891813892295540772) (lf 42334217805837) (lf 42334217805837)) (lf 13624713411) (lf 15906726093) (lf 1736788)) (node (lf 102265185861787) (lf 1062963875027697860) (lf 136904835801273) (lf 136355146301546)) (node (lf 127005338427555) (lf 190221686226970) (lf 3506485) (lf 1130512369530224682)) (node (lf 4362477613) (lf 9003074085041039229124) (lf 139648446742556) (lf 107764488667204))) (node (node (node (lf 1302673) (lf 1044936280431722544) (lf 1302673) (lf 1302673)) (lf 125908377182403) (lf 1144045712696983726) (lf 139653681234026)) (node (lf 6375858207) (lf 13893198023) (lf 1720444884563640382) (lf 138002669043792)) (node (lf 129204227498147) (lf 8523604047) (lf 3424599) (lf 1130525565012131902)) (node (lf 20669939732) (lf 135805324288167) (lf 1409068) (lf 118760544469062)))) (node (node (node (node (lf 1335429) (lf 882806691430170636) (lf 1335429) (lf 1335429)) (lf 69823350956091) (lf 991337) (lf 128654404042796)) (node (lf 1543675923) (lf 7047094341) (lf 1859795) (lf 8412670172889455689804)) (node (lf 123158188507280) (lf 14295916691) (lf 3318163) (lf 1130493676758532122)) (node (lf 130303739125925) (lf 17248821457) (lf 3424633) (lf 1044916486538067988))) (node (node (node (lf 11074117765) (lf 8560226080294565445652) (lf 11074117765) (lf 11074117765)) (lf 21475369022) (lf 9224444023324234498218) (lf 136352327729216)) (node (lf 116558232961156) (lf 44535388872717) (lf 139654621749478) (lf 139652204838996)) (node (lf 6778363941) (lf 188024407965766) (lf 3375389) (lf 1130514568150859812)) (node (lf 7449600047) (lf 1876069) (lf 3408255) (lf 118758396985382))) (node (node (node (lf 112710479126669) (lf 972881984123027492) (lf 112710479126669) (lf 112710479126669)) (lf 14161600707) (lf 15906480301) (lf 128657893703776)) (node (lf 15944730714125) (lf 1062963875027648652) (lf 9445854496202495295672) (lf 137998642511892)) (node (lf 15436464295) (lf 761885) (lf 3440961) (lf 138001058758704)) (node (lf 864788446912544912) (lf 9003074085041038983332) (lf 8412670146501176623132) (lf 14497022088))) (node (node (node (lf 1695903) (lf 1071961177267748926) (lf 1695903) (lf 1695903)) (lf 125908377182341) (lf 9372022478413690945710) (lf 8633941019886220738618)) (node (lf 1826975) (lf 16040714439) (lf 141304358756543) (lf 138004682309742)) (node (lf 129205167055019) (lf 123160269275294) (lf 3318163) (lf 1130525565549002822)) (node (lf 16644571321) (lf 131407143297191) (lf 8412553061706957799468) (lf 936859782294929482)))) (node (node (node (node (lf 1597603) (lf 7231862348601457147924) (lf 1597603) (lf 1597603)) (lf 140200686117039) (lf 16644907238) (lf 125356808634426)) (node (lf 14161191059) (lf 7181295691) (lf 2040053) (lf 123158993305676)) (node (lf 11208532131) (lf 186922681532436) (lf 3178765) (lf 138001058578458)) (node (lf 792728653582860428) (lf 7181475939) (lf 3539321) (lf 882790198487318554))) (node (node (node (lf 13221798021) (lf 999900282681540634) (lf 13221798021) (lf 13221798021)) (lf 12953575601) (lf 1941613) (lf 125358016593996)) (node (lf 2293780) (lf 130306155323595) (lf 25233924214) (lf 136354475212896)) (node (lf 125905692565637) (lf 136354476007636) (lf 3195179) (lf 1130500274633703462)) (node (lf 16040468655) (lf 13134550210374361710628) (lf 7527046286976412385308) (lf 792727002032767018))) (node (node (node (lf 112711552835717) (lf 999900283486847014) (lf 112711552835717) (lf 112711552835717)) (lf 8338874188302428700867) (lf 140203773485287) (lf 128658162139236)) (node (lf 10537361549) (lf 5302214727) (lf 893021) (lf 137999850471462)) (node (lf 7046832167) (lf 6241820749) (lf 3457353) (lf 1130534360165761072)) (node (lf 105564995944592) (lf 61029808136231) (lf 136349911810076) (lf 1044939576282251326))) (node (node (node (lf 5435957261) (lf 999907981276201030) (lf 5435957261) (lf 5435957261)) (lf 1026937276495052932) (lf 203417570787378) (lf 8634112156672061128762)) (node (lf 14966841503) (lf 6510223437) (lf 9445881521099734106302) (lf 1130507969470382092)) (node (lf 1053944579064430763) (lf 139652943691934) (lf 3514795) (lf 1130534361910591562)) (node (lf 16644571321) (lf 8781695141208057757862) (lf 7527136367765052981292) (lf 1044949471886901328)))) (node (node (node (node (lf 2483134469) (lf 972868788909555732) (lf 2483134469) (lf 2483134469)) (lf 864796144299262110) (lf 61030076801099) (lf 136351925076026)) (node (lf 1220629) (lf 1053955576194228418) (lf 8523817079) (lf 128656551526476)) (node (lf 11476983971) (lf 119311307530389) (lf 3162383) (lf 1130514567479771162)) (node (lf 1062946280693858444) (lf 15369789635) (lf 3391869) (lf 765702105733611556))) (node (node (node (lf 9664798852) (lf 8560054952304818077732) (lf 9664798852) (lf 9664798852)) (lf 17248559289) (lf 7315693645) (lf 139651667968076)) (node (lf 102815008792731) (lf 130306155323589) (lf 136905775456473) (lf 136354743648356)) (node (lf 1026915284114751620) (lf 6241738779) (lf 3375413) (lf 1130525563401519142)) (node (lf 12819226791) (lf 130307766132933) (lf 105563585773596) (lf 118759068074032))) (node (node (node (lf 918828891648401540) (lf 8560081977201117233194) (lf 918828891648401540) (lf 918828891648401540)) (lf 6778691653) (lf 140203773485231) (lf 1884262)) (node (lf 1302559) (lf 14027448523) (lf 140754267570412) (lf 138001461084222)) (node (lf 10994520702001000833058) (lf 794719) (lf 3424597) (lf 1130511271360757822)) (node (lf 12550824083) (lf 135805726957799) (lf 112161729380396) (lf 118760410251332))) (node (node (node (lf 11879456909) (lf 118761215950928) (lf 11879456909) (lf 11879456909)) (lf 843847) (lf 2007219) (lf 136351925076026)) (node (lf 12953297041) (lf 123709085556881) (lf 17249067257) (lf 1130493676355878932)) (node (lf 26941055131685) (lf 1585320401457348688) (lf 3359083) (lf 738667313829806092)) (node (lf 105015911276699) (lf 1908841) (lf 8412670155297269645356) (lf 828752500785184780))))) (node (node (node (node (node (lf 286739) (lf 828759097855049740) (lf 286739) (lf 286739)) (lf 1126004372998013082) (lf 8121032805) (lf 9150611975841031946284)) (node (node (lf 1450129) (lf 1044957171689521246) (lf 1450129) (lf 1450129)) (lf 5436399685) (lf 2056419) (lf 136352327729216)) (node (lf 123155906789520) (lf 123159329751184) (lf 17248821441) (lf 1130496975025029142)) (node (lf 97318390292645) (lf 141302345441489) (lf 3391859) (lf 101165002981396))) (node (node (node (lf 11074084997) (lf 118759605043220) (lf 11074084997) (lf 11074084997)) (lf 1144019321196232862) (lf 131407546245291) (lf 126456722931776)) (node (lf 117108525670533) (lf 44535388921925) (lf 17114800375) (lf 125358553464916)) (node (lf 8338730055520019054755) (lf 1098995421161226388) (lf 3195163) (lf 1130496975964553252)) (node (lf 4228243499) (lf 15772442819) (lf 3539325) (lf 792724803009511462))) (node (node (node (lf 9887652997286160605188) (lf 999900283352629284) (lf 9887652997286160605188) (lf 9887652997286160605188)) (lf 14161584323) (lf 15906726061) (lf 136353669906516)) (node (lf 102265051635858) (lf 936861435992506508) (lf 9445854497302812360920) (lf 139653681234026)) (node (lf 11678310562) (lf 794717) (lf 3522869) (lf 1130514568553513002)) (node (lf 11215908654132681342992) (lf 9003074085041039229092) (lf 7822338307344378200092) (lf 108864000294982))) (node (node (node (lf 1433745) (lf 882809992917844030) (lf 1433745) (lf 1433745)) (lf 125908377247941) (lf 1076488969238724782) (lf 2031736)) (node (lf 1302683) (lf 14966972619) (lf 1720444884563509310) (lf 16846094472)) (node (lf 129205167038635) (lf 140202833862863) (lf 3359067) (lf 1130534361105285182)) (node (lf 169328146415636) (lf 128108608413863) (lf 136350985551916) (lf 999907978054975558)))) (node (node (node (node (lf 1597573) (lf 909828289194442764) (lf 1597573) (lf 1597573)) (lf 106115691405487) (lf 136904835916005) (lf 136350985551916)) (node (lf 1812111379) (lf 1477237857751449668) (lf 1859763) (lf 116561923440716)) (node (lf 123158188490896) (lf 116562394103954) (lf 3350935) (lf 1130494776270176282)) (node (lf 97318390243469) (lf 1153045214564909264) (lf 3449251) (lf 101165137199126))) (node (node (node (lf 13221601413) (lf 999917874464931860) (lf 13221601413) (lf 13221601413)) (lf 21475369008) (lf 9224444023324234301610) (lf 139650862661696)) (node (lf 116558702747780) (lf 59928820162573) (lf 2039929) (lf 8486529217773582450784)) (node (lf 827429) (lf 136904298930389) (lf 3440925) (lf 1130517866685792292)) (node (lf 11879702699) (lf 59930162274341) (lf 3441023) (lf 999890385868931110))) (node (node (node (lf 112711552868493) (lf 828759099599880230) (lf 112711552868493) (lf 112711552868493)) (lf 15235342531) (lf 1067481769849749676) (lf 1835104)) (node (lf 1279072873654468628) (lf 5436465227) (lf 2089211) (lf 137998776729622)) (node (lf 126455515504802) (lf 6510321749) (lf 3522881) (lf 1130507971886301232)) (node (lf 105564995961004) (lf 61029942616135) (lf 116558702215196) (lf 122058139828318))) (node (node (node (lf 1695919) (lf 909834889216999492) (lf 1695919) (lf 1695919)) (lf 1026937276964839618) (lf 974947) (lf 112162668904506)) (node (lf 10671579287) (lf 16040845519) (lf 140204310388959) (lf 1130488178260787212)) (node (lf 129205167022243) (lf 139653010940062) (lf 3408225) (lf 1130534361642156102)) (node (lf 16644571321) (lf 135805189808295) (lf 8633913990591875072044) (lf 1044946173352017994)))) (node (node (node (node (lf 106663500726404) (lf 7674584206371291693076) (lf 106663500726404) (lf 106663500726404)) (lf 140200686117023) (lf 16644907236) (lf 126456320278586)) (node (lf 10403111059) (lf 129206509478091) (lf 2007269) (lf 9150593979034708475980)) (node (lf 11476967587) (lf 1531274456545656852) (lf 3195149) (lf 1130507970409906202)) (node (lf 1062946280693907620) (lf 7181492323) (lf 3187075) (lf 936833394015862810))) (node (node (node (lf 7231862348606289805445) (lf 828753601907441700) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 17248559295) (lf 7315742821) (lf 126457528238156)) (node (lf 1269787) (lf 114912724082829) (lf 25233924200) (lf 139653010145376)) (node (lf 94569074278532) (lf 16644776148) (lf 3309867) (lf 138001058676774)) (node (lf 11745452199) (lf 13134568224772871192612) (lf 7822194192156302082076) (lf 101166479376426))) (node (node (node (lf 112711552966797) (lf 1044936279760633894) (lf 112711552966797) (lf 112711552966797)) (lf 1613893) (lf 131407411994831) (lf 1867876)) (node (lf 86322065875085) (lf 6375989323) (lf 25502253148) (lf 138000118906922)) (node (lf 7046832165) (lf 6241820701) (lf 3457357) (lf 138001461477438)) (node (lf 1466419) (lf 131407277777123) (lf 139648446742556) (lf 891820487486259268))) (node (node (node (lf 5436219409) (lf 1044943977549987910) (lf 5436219409) (lf 5436219409)) (lf 1026937276964839556) (lf 2023669) (lf 126456320278586)) (node (lf 12953313437) (lf 6510223377) (lf 9445881521099733975230) (lf 1130514566540247052)) (node (lf 1053944578930204834) (lf 1843297) (lf 3391845) (lf 1130525566220091472)) (node (lf 34638576115739) (lf 9076843046387410583718) (lf 7822338316140471222316) (lf 127557845450856)))) (node (node (node (node (lf 4630618117) (lf 972874286467776532) (lf 4630618117) (lf 4630618117)) (lf 1144019871287689390) (lf 61030076604459) (lf 139650460008506)) (node (lf 237589) (lf 128656686547147) (lf 8121147495) (lf 136353133035596)) (node (lf 12013854883) (lf 119311307415701) (lf 3211535) (lf 1130517866014703642)) (node (lf 3288719403) (lf 15369789603) (lf 3416479) (lf 792723703497883684))) (node (node (node (lf 1179785) (lf 828759099465662500) (lf 1179785) (lf 1179785)) (lf 17248559281) (lf 7315693613) (lf 123159530176596)) (node (lf 102814874558611) (lf 114912724033677) (lf 136905775325369) (lf 139653278580836)) (node (lf 125355869642884) (lf 6375956507) (lf 3391797) (lf 1130534359494672422)) (node (lf 16040452263) (lf 130307766132901) (lf 112160655638556) (lf 999895883427070000))) (node (node (node (lf 918828892453732493) (lf 999900283755282474) (lf 918828892453732493) (lf 918828892453732493)) (lf 55531042086981) (lf 140203773452495) (lf 139653412798566)) (node (lf 4228112411) (lf 14027448519) (lf 69826975227967) (lf 138001863737412)) (node (lf 10994736881380318601250) (lf 8523620447) (lf 3473749) (lf 1130512370872401982)) (node (lf 102266595197074) (lf 131407277777095) (lf 123156845821996) (lf 999906878543347780))) (node (node (node (lf 14026940557) (lf 999913478834339920) (lf 14026940557) (lf 14026940557)) (lf 13826056386) (lf 2056439) (lf 139650460008506)) (node (lf 15100780689) (lf 123159329751244) (lf 17249067233) (lf 134702523645972)) (node (lf 26941055131661) (lf 193520556802128) (lf 3457387) (lf 765688911594078220)) (node (lf 105015911211163) (lf 66527500755045) (lf 8486457131592242069548) (lf 972867688861040652))))) (node (node (node (node (node (lf 1161964990027153412) (lf 8560081960708442816524) (lf 1161964990027153412) (lf 1161964990027153412)) (lf 1126002723126591642) (lf 8121032805) (lf 9371972904725949218860)) (node (node (lf 1712273) (lf 1071984267011932264) (lf 1712273) (lf 1712273)) (lf 7047012421) (lf 2056403) (lf 139650862661696)) (node (lf 123158188507292) (lf 123159329734800) (lf 1157564758855778496) (lf 1130514567211335702)) (node (lf 97318390292621) (lf 15101272273) (lf 3375481) (lf 891794099207192596))) (node (node (node (lf 13221568645) (lf 7674737328758622568468) (lf 13221568645) (lf 13221568645)) (lf 1581121) (lf 131407411765419) (lf 128655746220096)) (node (lf 85771907383428) (lf 44535388921869) (lf 16712130791) (lf 126458065109076)) (node (lf 1351717) (lf 1098997070629994644) (lf 3277083) (lf 138001058660388)) (node (lf 4228243495) (lf 15772442787) (lf 3359103) (lf 101166210940966))) (node (node (node (lf 9887797121270329483268) (lf 1044936279626416164) (lf 9887797121270329483268) (lf 9887797121270329483268)) (lf 15235326147) (lf 15906676941) (lf 139652204838996)) (node (lf 102265185853586) (lf 1062963875027697804) (lf 9445854497302812360888) (lf 139654620758136)) (node (lf 126455515504802) (lf 761941) (lf 3391803) (lf 1130525563669954602)) (node (lf 106114751783085) (lf 9003056068993060733092) (lf 112160655638556) (lf 111063023550538))) (node (node (node (lf 1695889) (lf 936853188446388286) (lf 1695889) (lf 1695889)) (lf 117111747289221) (lf 1144045712696787118) (lf 2080894)) (node (lf 1302679) (lf 16040714443) (lf 141304358953151) (lf 138003608567902)) (node (lf 102816082649251) (lf 140202833862815) (lf 3391835) (lf 1130514570432561222)) (node (lf 20669825044) (lf 127008828350631) (lf 139649520484396) (lf 1044943974328762438)))) (node (node (node (node (lf 1335443) (lf 936849886958714892) (lf 1335443) (lf 1335443)) (lf 106115691405471) (lf 136355080093924) (lf 139649520484396)) (node (lf 10403094675) (lf 1663051) (lf 1728691) (lf 9150539935839179931724)) (node (lf 2617548835) (lf 186923151433796) (lf 3514795) (lf 1130496975293464602)) (node (lf 130304007577741) (lf 1859683) (lf 3473785) (lf 1044917586049695766))) (node (node (node (lf 11074183301) (lf 972867689800564762) (lf 11074183301) (lf 11074183301)) (lf 106115691389105) (lf 9224435015574619766954) (lf 116561923440716)) (node (lf 10604437650) (lf 100344827939109294114947140) (lf 206716307161192) (lf 125359358771296)) (node (lf 6778363941) (lf 136354476007636) (lf 3309863) (lf 1130534359360454692)) (node (lf 11879702695) (lf 13134568226422340206660) (lf 3506559) (lf 1044926382142717990))) (node (node (node (lf 95118293049477) (lf 855785095410728998) (lf 95118293049477) (lf 95118293049477)) (lf 14161633475) (lf 1957999) (lf 136354475212896)) (node (lf 1279072873654468620) (lf 5436465223) (lf 2056427) (lf 137999045165082)) (node (lf 3288653861) (lf 6510321741) (lf 3547567) (lf 1130514568956166192)) (node (lf 97318457409680) (lf 61029942616103) (lf 123155772080156) (lf 127555697967208))) (node (node (node (lf 113261375897744) (lf 936856486981271620) (lf 113261375897744) (lf 113261375897744)) (lf 954875284410613892) (lf 974899) (lf 116560715481146)) (node (lf 12819095707) (lf 1712209) (lf 140204310388927) (lf 1130493675819008012)) (node (lf 837765199746654370) (lf 1144037465621381278) (lf 3440993) (lf 1130517869235929162)) (node (lf 2031801) (lf 9076870068535266394310) (lf 102266124582956) (lf 118761215557712)))) (node (node (node (node (lf 1089541) (lf 972867689397911572) (lf 1089541) (lf 1089541)) (lf 140200551866543) (lf 1925227) (lf 128655343566906)) (node (lf 12013756563) (lf 129206375243971) (lf 2007253) (lf 9371954907919625748556)) (node (lf 12013838499) (lf 1531274456545656852) (lf 3260685) (lf 1130511268944838682)) (node (lf 1062946280693907596) (lf 15504023779) (lf 3219847) (lf 1044919785072951322))) (node (node (node (lf 9664798852) (lf 828755800930730020) (lf 9664798852) (lf 9664798852)) (lf 12953526449) (lf 7315742797) (lf 1671244)) (node (lf 3959660571) (lf 112713566560397) (lf 141303956299993) (lf 126459138850916)) (node (lf 125355869642914) (lf 16644833497) (lf 3457325) (lf 1130507971215212582)) (node (lf 12819226795) (lf 13134568226422339960868) (lf 94568469331996) (lf 1044928581165973546))) (node (node (node (lf 774704907479523460) (lf 1071957877524906022) (lf 774704907479523460) (lf 774704907479523460)) (lf 5704884293) (lf 131407411994799) (lf 139653278580836)) (node (lf 10537312397) (lf 7449731147) (lf 2056429) (lf 138000521560112)) (node (lf 162734700544036) (lf 6241755165) (lf 3342673) (lf 134705745166440)) (node (lf 483379) (lf 128108608643271) (lf 102266124582956) (lf 909834885995774020))) (node (node (node (lf 9731940489) (lf 1071965575314260038) (lf 9731940489) (lf 9731940489)) (lf 1630279) (lf 2056437) (lf 128655343566906)) (node (lf 15100797085) (lf 12396644407632502292496) (lf 9445881521099197104318) (lf 1130525561656688652)) (node (lf 1053944579064422562) (lf 1585320401457348688) (lf 3457381) (lf 1130534362313244752)) (node (lf 34638576050203) (lf 9076870068535266164902) (lf 112161729380396) (lf 1044957168468295774)))) (node (node (node (node (lf 2483200005) (lf 882806691967041556) (lf 2483200005) (lf 2483200005)) (lf 1144019871287689374) (lf 13355938164705535475786) (lf 112163071557696)) (node (lf 696341) (lf 128656552321218) (lf 991351) (lf 139651667968076)) (node (lf 15235080355) (lf 1098997070630109380) (lf 3293455) (lf 1130525562596212762)) (node (lf 4228259887) (lf 15772475619) (lf 3441021) (lf 101166076723236))) (node (node (node (lf 9664798852) (lf 972874287541518372) (lf 9664798852) (lf 9664798852)) (lf 1153027620231119024) (lf 7315497005) (lf 125358553464916)) (node (lf 837756402579759250) (lf 130306155323533) (lf 141303956185305) (lf 136354877866086)) (node (lf 1368103) (lf 190221820592202) (lf 3424565) (lf 1130500274902138922)) (node (lf 16040583343) (lf 128108474179749) (lf 1277980) (lf 1044931879700856880))) (node (node (node (lf 918828892453707908) (lf 118759605272624) (lf 918828892453707908) (lf 918828892453707908)) (lf 117111747289283) (lf 140203773452463) (lf 1917034)) (node (lf 6375596059) (lf 14966989007) (lf 69826438225983) (lf 138001997955142)) (node (lf 102816082665643) (lf 8523620447) (lf 3490133) (lf 1130514569895690302)) (node (lf 3422855189) (lf 131407277777063) (lf 125355869110316) (lf 1044942874817134660))) (node (node (node (lf 1187977) (lf 1044949475108126800) (lf 1187977) (lf 1187977)) (lf 15436669122) (lf 2023651) (lf 116561118134336)) (node (lf 15101075613) (lf 1008921229322190992) (lf 17249067201) (lf 1130507970007253012)) (node (lf 24741897609229) (lf 15101321433) (lf 3285391) (lf 792710509358350348)) (node (lf 102816351084699) (lf 7047274597) (lf 116559775957036) (lf 8560027917512914272268))))))
set_option maxRecDepth 524288 in
private def p16964 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x7dc4c2c41d0ced0fae0de83ea92d3133426789688edb1db41b94979899a133c4bc476d85d20bb43b6498380ce01b40e74979837a119a3b4c9830ece1d0c16689790ed1260e16982cf0e8a25e43b74733833e069c3994981899a25ae17683728ed71cec3bc848508fa133c268876b07f20f4c3394765835a25aa09ec13d0ec925fe03381d092fb0b9c233497b837e119a4bcc2e1099a133c0dc84668e0f1c2419e870692131de419e84cf121124f649e8977867a1d1a4bac06300d2073a4a5c22512961c821f5c4cd099e0faa290c5210eda0b4c3b9497388d6067c3a041ab92e606a40d5873692e71cf40d3876492e30cf43a24941899a119a2c2c06908cd11ce2ce858508e524661c383048ad700bc053450980d601a44a0446b834a06743a643eb87d611aa003c00700c22464284451f8a3e056c29ac56b0a6925be4b7872092c304544b0496f83ee1d224b6c115032d02be07380ae92d7133c268818702e525a60d984668a27144c0304967805606244b2c1150269258e39f81f70e99258626784d1030a05d24afc4ad03dd256e0fb815a92370d141ad83408e6b01a439a422d838608b2488c4d7099e13440cd8199120306b40bb474b899e134432545478b3a151a39ac06303a11bee04281d08cd70b742abc24104f9146629a856b0a31152e2c5854a8a1b14342ab464b823606d40bb4641835e0512313c4b10a6313542c4859d0b3511de2c08530844b11dc11284cd099e198c313866b09a21b3c07280c301fe192c1ae83690dcd11de39a807f08ee133c2438037004a009c48083250ca61904096809f0df51cd62688735011e03440624735914a1b3a393c34711f1143e287855e8e270c1c1bc4225844a1c543aa895b03d1089626884cd043a1c4c0778225037606c4488891b0e6a1d2c0a787268e2708c4389495d893612c248dc71301d2088448a8921001e002448d813492b7134407280c70186002407d8959806e1b6a4abc5ab0acf16742b3458b8b1a162a4aac51f00c115662ce855892a7075c0f14627844e133c26886270c2d19ae26784d10cd6189e26684cf0cc6082c313495189460d7c272494f83ae07823acc4cf09a205d40b9800f00d223ea076c0ed0eb1242e03c890a929b0b84233494b8e1e107438d4925924a244439a814f0e4e252649f86d8928f22e4367494585c201ba4a1c7250449250626684cf08cd1c9603584668de3018448c85328ddf1c9437786f0927f0094086493d899e1d1446e8742927701c43644939829e1b42392c18102fa1c9249bc4cf0dc2237436f493580ea0182493c071124e244c364493380d60892498c56509611bbe0bd86ee914b008c08645958e720f4c3b3458388e6135445285828a370ba449545138a361654289492f8042015a01cc039125b008401180d892270b6c489452185ae0b643b3450d80c214342904913899e244a495c4cd06e524a6012803a838b01d416881c48a17142c16886e28a730b6c037450b8342249c0e2c0610a3e07142858538924f01d4371490b81ae242a2bfc1bb0289149e2bf8526924b06ec26884cd01d20892491c4d1099a08bc10e492181a6245a48fc2211237135c26884cf032e066c0db891a923b066c48dc11502ed24662cb851c844303a426884cd036208cc110491789a2030a03bc077006d245607788fa92270ad414e452f8a1614ba486c021006d1d66268890c827b24443ac4137826e002c09e491189a21334487c2310439243604a80c6921700a402b49098eda23743b9490789a21334482c06300ca0892481c1130289240626b848508ee009401383c891ff090413f48fd801a004c09a45a7804e22ca288c4a109c6169c28885998b32135247dc4d1018d087e1748372843b087c034821c823f047408f849091f30c442af84b30a1f143c2c848d1892e136a025c04b0595033605b80cc8acb162429ec59d0a7908a60e0822886f713541bd85650b3515b608c80148acb16742b6453f83c61354468853e8ab716342ad452b8aca16a429548f7899a129427945238a1e148a47ac5a90ac923ce2688203040a07640b8452d8a5a23c62c6853e91df06dc0b748ed836a05c2475c44704ca0b0a2b7c377060f162c2c6856e85fb0bf4033830691d313ec26348e7801200441374117822e045410348e58406081c08a88e3836e05c2470c2110405237e04880a69177092445d48dd85c6092415048db8fde0a243f144cb8a02132a46cc0a7001e04e2103c4d1040d235e031806706d5235626684ff09b5234e033806b02090f5e1eb83e1092123462c6859e8233045c08c8490919f0b8c13e48cd899e1b9c17282a0919712941b448c98896180a463c2df118b03ac1b5410d80fe00ea083c10d00c6041a461c493094a1322460c2df060922fe042823703a122f60d9846891770b8c14c438b8716136a45cc6e1067a1b9a458c50509b50db612188b086d30db40358368916f03ac1c088b585be0dba459c083007122c615888af85b60a62456c2dd04f922ae243847909b522a61a48291086e0cfc453c4d50aca22962d485989147046c0b748a189620ec42c485758b3a15d244fc44b09b522761a482910685226e1a28340913316a42d348978132030244ac48b09020fd41f78893837a0512448c40b0969223e184830b0029053608d81b5029922361a2835b067d222e179827b0519) (ReplayFast.packedGroup 6 0x1fc3a5870f034a24fc01b870b0012005c010802702f602bc37687170e0601c415480e1008d01de0ae803900ee1d3436d807f0e961d043af84d7127e00dc394819500460084496802702f61bfc37980cb0eb501de36d807f0e96135c03b415d82ba05ce03f803c82bb00e43a5817302b90716089889282e725cc4a3415d8dc2144c37540cb8592032c15485b2827b00e43a584d7010a04f403bc93f00ee02140d781ce827b02140d781d1046e1b6206dc6f102b9023617583ea80ef24340cc40398072036c38687110d9e24fc0a7870a8073036c01c87370e9a1b6c49f814f0e5100e606d82f101ba036c03b84cd027a22dc0e280eb011a087c0b982cd0072133445b822700f203ac085837f0dc9089e37184cd09ae134436482c7054e089c33642cd86c613720fac4cd03ea089e105863a843f036c03b813d038a133445b80eb011a144c01cc07f0071023639980dd0ea61cf43bb82cd00ea018428e85970a4a14cc04683630dd50236375807f01ba1d244b7811102b605e40be86f9125e242c064808d0e01071626688b701ba089c16b81c502e613744ca893f00fe135c26784d1043d137626784d10da6142c0bc8175022a24e219dc33b0b05071639982d709ae134426e8513127e06540e287310e4607dc0bd85ee838b133445b8513127e089c06e89950dde07140a7872c8a27133c26889870da9137626784d10e7e258c33b441985d20fe216bc6eb05ae1d4a1b1c07f099e134449f8363006d04f606d813d05e31b8439c874f127e053c395413d81b604f417884d7099e13440718065128e24fc10fc19b043e05d216bc93f05ad05ce26784d10dae01fc49f817306c7002c010891102e904f609e82f1932a251a16bc73d029e1cba0b9c03b0dad038e26b84cf09a224740b9407780ee133c07181b9099a1c9203bc4d701b6133c07181b909a205cc0bb8115033601e4005806f05da01dc4a340e3899e1334071829380d6161209ec0db12ee0a4c09e82d681c7036c39980dd01c61b8439c8745022207dc4ca87450e9e133426b84d1032e1bd40be807102b617c429985970a3a01841b18771116e1dbc16382f10bd1038e06d84cd01c622dc26e813d0526265426688b7128d0a4e0fb80db0e66037426b84cf09a2065c20c817d00e217b419e82930e760184088851e827b133445b813c89bb133445b897681c7036c071898109b91426166893489bb265416b408d811a02e216bc4d7032e0b1c4bb81f708320b5c19e877488330cf437b42d789a20a9c2f4817d027b0cf43a840e38e66037436986e30daa1b5c03a82cd03ee0444030851d0b2e1494299815b02f205f40bd86c90da200ac48580790d96015c04680c90171036e26784d101c601a406d813d0e2a1c6c367870d034e14244a5872112c21d940b9817705ae1c2c37681790016006c26e804700e6106226ec6cf054e1066459871c827b04f43aa823703d104f60718069099e134409e86e1083213440fb86188833146c3a2413d81c603ac26e813d04ee038c03484cf09a2144c0bb8419128d144e49e81f7099e134430b841d1211137628480e283eb133c26886170522184209ec0e3027a1d7c19e80eb0ec504f623e80e300d625a424283f9027a1dcc2ca865a827b038c07580e300d625a40318069099e134433c894709ba25c43a340e381c6148436740e381c6148436d40e381c6134409e84cf035a05cc0bc876512c2037428985d10a4207d437045d181120b740374521827a134426781ad0a3710640bb41f58dd60b5c0fa451389a204f426781ad02ee25843b2817302f2038c06e84190a421b840fa89470112137e16f806e8833020410f40e3827a1064175806709a2133c0d6817701c6087c36d4419899e06b44a040e381c61c24267813d035a13440b981790eca25840ac8769083225a403384d1099e06b426ec21f02ed10660fa86e0843f002c01b41f58da61b8c36886c9034e006c1538073008f144c02340e383ea1c544bc80e283eb25e44c7413d8a36252c0fa813d043e1b6c3aa8081046e00e601c8102843f133426881f708321dcc30e84df043e1dc220cc27703ee133426784d10c2e0cf420e876d0ef104f60fa851b129611f424284cf09a20fe420c86db0ebe1cdc3ae813d01020f4c20e85d0883311f428d848507f207d44a584d103ee10643b985950c2910660fa851b129619e449582df03ee106403384d7099e134430b82910c2224341634419899e13444c286ea83eb146c4a584cd0e821d140fa8277043e24f20fac749090a11f426684cf09a21d0c1fc89910c2a197432c81f50676137420d84190b05146e05881b30a361b3c04087050e0625e438c83290e3d146e05886730e0e0bac28d81b3128e02040374707836625e44a38707117e1d52383c9790e1207dc383876b0ece0ca43b8476b89ae133c2688617052218444ca82c68ce706cc36a80810ce61c16175806e8ce71c144bc874306521d1a2e8c673016e00e42e8467983ee133426784d1132e107433c84df0ed5265e19e8778807f009c01f4995804201da4c9c1b303a125e6176896892e70bb44bc473f8e9e1cfc20e875288d711ac4b9873e93231d241e987308e130b844b440e381c2038c38480ed0e3d1d8606e8761131f037406f8762931b02140824761899a22dc3b0498b899e0a8233ac4d10ce926260d7806e930f)) (q (ReplayFast.packedGroup 6 0x2140844909888a242239fc1b10e7d047608e814892b303c4060472f886a1cba4abc34d0621252e26880c50022133c061806b054203bc00c470d88821c324a0c0f1112d23de27d88f6914706d4451493d85da06e4037493b8906080249cc40d07e20fbc0dd82e90aae240c1e34935813e0c42497c4a309c106be0d7814a925b003c0048138821308dc084492b82260522490c39908820f1248ec2e70372109c23241418222050248bc4fd085101ce03982d1008d03361a580cc921b124412288ed87460052231c11b11d91186230806d08c524260b28194920300f40868067001a09f2474c347061d1ca6394837c91cb04d41c048e1861a124246fc3c311b3122c19247d985121f62467c397078514362c784b4847308e426d42f78a1a0bda464c50f0969231e1c284da8acb12c42b281e2876f1d341db48c3803a05f402346e1859a1b8245fc46f03c51f6614387d891670e4c21a83b090030e5c1e2476b8ed61eba1d7c41508260e5c1c0439187220eba1fbc53d03cd0fce1fb847f07e51de60fd81dc8eef126c27047758896015416547738a7a078226ec4a509b91dc622484da8edf053c3dd476d8e9a0782233c3f508ce0fda3b5c14f0f7d1da61cb83f48a6b002c0a245298916123c0924527863e02aa28bc00d0026223c191419d85d60a0a0adc06b0173019c0854045856e001612182988007047c0a2400183ee05f400180b9000200140ad40038a52149c29a851712b6000c022415b833a056a128c2310401068e12884908283068c0a045cb84d600bc1c0452b813a027c2e540cf868214ac067476789a2136a3b2c4a908591d8e1c983ae8e8b11bc3a2475f81d21c923aec4d9052a0b1a3adc34506ba0cfa3acc44b00aa065a3aac4a70ea7140c16a4751830220021bcc72906f11d3e1b584308e9b14242a047498b1214f44a74747813603623a2c31103c61586290856087ab0f54248474389e614241d7474186ba0d0238bc717061d144621c84510a21048609081230921138e25084e28e7f021439ec0e900dd1cee042873981d601ba39bc2eb05011cce08a816e8e6303a40d8823304351cbe1c983b48e5b255c1a0472b83d20b4a0adc17d02b5146601780aa82b7011428c815a8e53147c27b4725836e01ba391c44308551c860e4844b009a065a02fc381088e112402f424985c60922210c42104120564100418f831e074e03d805a839b074c03281cc8e3f0e441d840ad8a06136a054c0ad001202a238ec48b07851c6e0db822284eb01f4181424984920a0a136c26d001a09d238cc02d056e090c13747178a3613da38ac50507191c4613283808e1f0594103470d87320b5a385c39d00291c1e24a81f48e0b02941924703873a1c061cd80148dff0bbc1bb46f981fa03dc03746f7841208aa37ac16508551bce0b2820083f3075c0fc46f18a6212ca377c07900dd1bb600481348dcf00b402c46cd853a0a8412182ca89bf03ac04384de8cf30e7c16b4095812a02ba2cdc44b0591119e1cf8466807f020401f43a98882166a0aec3a702b909361d48490834b0934125849081b706940fb80da8ce708f426d466d85ba0a0a0e5c1b1010a08cc0e5461d810200f230bc08903a117c62a285ed801e029a2f4c4430795174622c842c8b670e641e145a9868a13c22d2c23303621bea2d1c0f30435083e107806e8b4311a4233839f0795167e17482828b3b0ba4140459b87320f2a2cbc2410b2b0ba413e458d877e16161388583802604e22c0c079020515f60c884da8af7004c1384577837e11a22b9c117026915c610d81bf085915a622184da8ac711140cb4247810e0412122c247048a1242274c1bf09d2088a2afc4fb11851556011803a85ff021c17f45538986104a2a7c02f11b1153626888e48a8b00bc09a453789a22382299c58d0ac513d62ce84f48a4b153c2a645218a9e151228fc5730ae114762b985688a3715cc2af45158b0215f2289c5810aa9142e2c085528a1316042bb44f98b5215ea26ac5a509a913de2d184d489eb166c26a44f38b421352278c59f09a9137624988e88997124c26544c9888e2322263c02f11bd0f1624a83c48857133c21544c5899a13e2218c4cd09ed10be26684f284071344101442d899a13c2214c4cd09e90fae24984c48643125c19043cb899e10ba1e1c49507850f2624a83ca878f12541e34381892a0f22193c497064d0c8e24b8322863f125c18f4325892e0c921b1c4cf08590bc6267843085af133c21442d58926131a169c4930991081626882048403134410042cd851e0082113c249119d08860418928804f009c086421f89fa136a0fac44709b505761d28014827b141c26d40e78b0214da058c0e7016103b622581948197112c161408d8702231a03bc0eb06fe0412030c0eb06e500e60438304806f0dfc07583708043088400cc0370042134407280c70012043437086db01ca245c06880c9124203b426686d70d9a24ec36486cb033e038400c8039008a14542cb851d0a12018437182d5116e1b9a01cc17902fa1d6436a40378042134407280c7001e00dc26784d1120100de268802101ca031c004808512b2134407280c70012021449080b5044a00e401b86d88073021411b803709ae1b8436a8291083a00e43758709058d00e60fa861e804300e43a580770e36252c046871905a604f438887150d9e) (ReplayFast.packedGroup 6 0x3ca210c51108a20e542104513868e1a22197c32f13a90abe12b82f3061e0abc289855c93ab277c1a3863706f627524efc0b90c85275612b87169357036403c805a92f3002c009826e8d130d141a4868888df135429081e108de1bc2478c39d073613aa08bc71d088e0f0c1e28261022e13aa354c6a9087217fa472c447001a014413489a8917f259409a81d904011c76246839d11c518c610181d909d515360558630865f0cbc4e6854d09fe07aa2a6c54d139a08ec19744e783b60802197c4e704d202e4197810d0f951c0613e83f28a9b141c4e64533810e012a273c447017222fc38089cd088e26a429980510906139c38e82008a67111c4d4854d00a214ca45fc4470e02273422389a900a21c74275850703b208d4100471d92f2059c275454d8916123c1868381017a1532380c013001a0e6c4724699894a08443a688f705da27541b54661853a0b94173849c8c6322a407482028657076c10140b9817209ac131832b092a134431884fb094a136c1dd89dd0a6714cc275463181720994318837b068a268c3304631817209941bd86b3093e18c2275c1db002a02f447141db83b2076c00a40b98d3213ac46580b90a66231419280a501460b9417480151356094a275c0b909d622fa079c2030906278205cc6990656277c079821101720daa275c6990656273427d84eb13be1b1234cc32b0c9a134424a8699064a026c05180a50e3a23c425285330e0212440ea837b0b5123c638e8699117f19341bd88be8b53078c47885a8917f0d1445f86608e3b1a6418f832b139a13ec19b469986561934240874d0d321c7410c89e513c60c6c45480b506f6279e1a2859911ea246a4f2c6990c9a198434c837786ee1932454c0d900f2042a38ec48f09021c72330c6390cc20d6c454437786f60dda34cc32b0612123c2458447139a1c4427d854d0d3226a64d482c893ab03c44ea471d8e3a13124f1c4fb0e55278627f821111e608140dc842e93bf123c2408201040603c41b5806d05da25e4453c4d9085d1c7610081b90e391d3627f821108511ca62cc88f511391c7624784810852080426c89788c6318c437846ff8692268a362c337063d1a6606a8697866e0c9a14dc243053514ce24a84d103b20e74248432b865614cc31dc6c50872183a299c32b0a6619321a0c2f3068114ce29986970d8a182e2cc88f5111a0a4431d4533914e0d1447582ef0e510dde1a289a286830d6c1bb432b86820994195837b8c1610dc21c85f686570d0432686ff06f60d1427885990e8e14cc44c829106ba271c132869d0d32128c270832b089e09dc4c7437b868219341a2835d0e3a0bcc1bd471d84ca1a6a37fc64d09360d1437843418c9a1d3437f89df0866125426884db0e3a0294269835d13560e0409a81d9022e045405a82010682082428e85af12a1277e36184390c191bfe3a6864d114e0d741a284d50b3213dc290889911ea147c37f865f0e8e271c148869d0d320e5c20683c71236049c05a89de8dff1bfc475489b8872178a3a6c64d068a0d7424d84b30b12161c2b3889909ca082444d80b50406123c246874c93bf15340ea81e093bb120418c83ea9357122c1ce839b13560c924edc12903c124be1b0892e93830f0c4e083c88e3b0c9c19284bf0e3927661fa83f113af0bac13e49d580d203cc47949cd892a111c3b348a78bc6197c326843913991d1e1a288a68c630d243184183823204d2073c4f109e623c407381e5030601043a3460b8d3610fc30549cd851e0d144e649c384860a7a24ec4fb0939247648e84ff13851ae635c843d0c151d36192809b13aa10cc3a649d587020f0c09383fb130922864ae87739142162423887728edb11bc3b64985930a12d234ac349068a1a524e9c05104ce0b2a471c20711c6080a34bc34506921a5a4e8c0b50412081245fc4f111e20c9404d88bf0de125a624682008e9b1bc4278846f12d11cbe3a6872e939f00cc017832492f325e40b8456f8ade25724e6c4f70a3a22324e5c43d09e925e61ce8978939316bc4e3c451094213824e2c09f0e89270e108893a8e170f241e282690e1508a610482288e9b1d340f349c1891a1532116c525045917f628d8934893b129421643fd893a0ff228ac5f50bfa10dc28a41a3849e068a28ac4f30a2a0e54228841e937f0b9c03749bd8056016247cc51b06291d163a288f88e3f04b438f43fd87fa12c24ddc35f06f1138e22884e2927724ec21449b9840e080407780c0936f014c0cb49b585620b6c18f8309054126ce16d83049363129c1fc49af897e0cda4d6c985096526ae051801493530a8416d82ca934f01ac111470584ce1c124d2c4fb0a610ebe1d783c89347127c37849a1801e00440bb806d0541267e008800d01552676249850109b51c9e04f872693370bbc3ba499989fe10b24cbc51b0af125be17381b912dd26460918115078925be0bb8013054116b64b785ac923b084448e498f881a0e5c4c348cf881a233a453c8a70eb5261e25383ee930b0fdc2c448db91b61fd24c0c00d027111d623a84da923b13fc48e40ad892602b24bcc115070125de01982ca92e709a44b8c133070125be2c5895c92d323c40f1496389ea16244ae4961835a074218bc0a1062e256e2b081e6923b10c421484a9123914c62528428833f14c425a40cf8696033a000c19f0001036e06e80da8213))) (q (q (ReplayFast.packedGroup 6 0x111425181d10431118e1f884b10b1214f44a7867d06c2118a0e8c759036603f40e844a3833206540248992843303542678445133a0e641e582e70262086400283c28687054c3d3421985ce0e6424a84cf0532004412781dd09220f6c255420d8a76148444c859309c212c436340d5873211140b2842b07960b9c06a820d009202140cb420f84ae222206ac20f01aa12541cc844502ca10ac1e582e709ee0a6412184cf09b6141c46788bd0aee08640cb420f89ee083c222839902ca0f2c21582e70532090c24a824f099e267426d84fd0712113c18f83430aba081405a84a30d8d13de06a8399088a059421584398eb206cc37d420f873211140b2842b07960b9c107843903661be2231c5ad0eed10e60b28399088a10ac1e582e7041e065c10c8343837e1be210cc0d30409083e222839902ca0f2c21582e70532090c06a84ad0786083c2298412841f12b424a85070ecd083622d806f043213da06ac20f092a13ac0b28399088a0f2c21582e708720a3c22784cf01aa14341068205016a02b434a83430a3a16bc49786c6841f05941cc8445079610ac173843908c625cc14b81da81ab05941cc8445079610ac173843908c6123c14784950532090c1e1820d040a02ec03781c7032e03541928165088a10e41068205093e0fec25785890ace02d4275851306850836106820e8a1b116c108806f09ef02ec10244eb888a133c4584463840e080405d820d00dd10e602481c9032d0ede1db81e0824715cc09143f18936199a1c1c41511050de609788a08247197c09184050726048c21c8167825a13da091c3f102ce16ac21c812306f21b0c1c1848f03aa0c8418f809b04aa1cbc29f83490bf10e0e26880b907e2125c0b385ab0872048c1bc844d09b61b0c07b838303da144444080b506c214321bcc37903da118a1bcc48f06f20c7a231c0b901ee03f428880d1064e099c0b8c03b0f95048e2d580b90a02182405c83f10a0213444ce85ab089a059c275859901760dcc03682ed05d2088c10080d108c605c41908327024627744d884108a1b143435044eb817203dc28841678b56134405c83f1092e13f426d844d0a9a059c2478321063e1c1412f80d10c61059e05c84fd0ab608042a48167037210bc240831f0e0a097c275459981a216622a6c4d101720fc424b84fd09b611342d5854c8c13120c395454d8432085c05c854989fa15242a6838c84a7094c0ed45f9825617e22d5c0b907e20cb433245a9825a1e7a2ccc32705760e322b9c0ff01710fc621c83f1093e190c1a386f087e3199432180b909a22674219834707e1128e25183610e5a13822aec34706921a3a2adc2190176080a2a6c3650df1152617d82f900dd14361a4872889f31db41d840b9817219321d0c3a111d9039e12f83248173039c05c834509f113de27b83b081cf039c33244f98872268a27bc5090a19106e07d806e86b30b7c1b540e781ce193219dc4fb0a6210841b540e78172039c32980b909ee039c1ac86570a06124c2a6834509460d743a384f50b56138420d833a81cf13dc2a483450a06124c3b384330ab6166447a84f50b56246c44684f9016a0cec0ac847101ce17822adc4930a061d9c219839306761d1a2a6c4330ecd15261ac86668a2b096c348433b868a166447a84f50b56128c4a8891b0676082405a81d5040513e648d89d112a113de05c84f708731ae421c84350c0513de27b80b513cd039e09780e689ef02e427b84f90a2913de05c84f70a2b14542a4809b03aa16a22a4c8a900d203a4479451586b2145227cc6b90872180a27bc4350d710d6634c835886f31c1412f81da86b313ec2498767086618a427d834509ea0de42a48358884313ec47b82ed0a61107e172836a86b30d6437b853087e3096c38b4395837a000a19fc39712710cbe03681b904d10abe176836a84d313fc3a74117895210ba05cc32f022e1a6405c832f022e140c4e685130c9a09a41bd89bb0cc509a613480b9065e045c28189cd0a26193421b859911ea1532134c0b9065e045c28189cd0a26140c4e6837b09e2156c49a862e822f0cbc08b84fb139a193405c826903d21372148c9ab005a0362134c513081a0dec32f8637052209a415786a684d30a442cc84f909ee14741ca841f089e12741ac833e822f09a432680b90cbe045c1f8851308420dec305454d85222232210c37b1375045e32f864d022e199c1bd80b90a2613d42d5874706ba0a444e38634822f197c134864d0172045c05a854d084209541a284f70a3a157438b86aa8abb0d143a0442191ca111c47883c287e30cbc2538397088e27344728117078a0f0c05d826109d622fc08984e907e109a619782690cbe103432680b90a2610840ea837b09aa14844ed85e28843108405a8515840603a4288442186f613dc28e8421113a1a7a210c4f70a3a15742108515052217d2288c2070e36080a134c32f139a130425f84470cbe103432680b911ca144405a8269091a076409a838104c2076a288c8e5088e02e438e8573070209840ed851111c509a6134854d89a618ec21c874106ba182428e89c884d315341a684f70a3a09a4307855d869a1d02134c1cd0aba09a4343455d869a13dc28e87408a9b0d142ff84218d56166427c84210d4d1446007854c861b003c009830c84d3070c42f4117888e2704134811686e3019c1b840f38422) (ReplayFast.packedGroup 6 0x129c4c78769038a200247ac44b11a123ce1cb860a8ecf112c3b34771892a1dc239ec2e10e791b0e019813a88a31afc22886c291e3114c33c82f1088a228a476c3cb05ae06e42344031863a00c217fc38705fd1e9643e81a4824b05b4092452187761042265c32d099505f60be84288a13110c3b344f3842205f43a644d588821e921d8c4f309aa142429083b08e5f10f409785750a7a0ec639783b088c7164c2928462876f075c1db48e587be1bda471c4a906ca1174216417d89fe08fc2eb842e806300c44cf8272808301040be853e91b3069413e45a38376168a45fc00f002625e43368272862f0d5418b48a98a0a1d9a2b8c57108512186017802b01b1023e0b2886101aa26e203cc4450159016604780c0805301e40148058808b0f2c0cc82e70089228638183c6913b11140b28198911b112c0cd4807802200340534803813e02742e647ff837a26fa39cc2e50e7106060c088070ffe05ec40145d3813a174a360c4d9047d1ac6358835d0d81107e078841e8c2b18543f1488988960c0242dc449070121062228165079520ee221844b0171086622582188e7b06fc39e47e9856e270a0c0c18110b605fc4204181830205f441d47df852a1ece22186788f4b0e641c0479d810e0b8448c4669811219a21f3c09701320f9a1f6c06d028d0f9e1f383ed092119a60d989448c4b04840bb424b84960c92311c1a511590a6e158829a87ab0f6c1ea46158fb60a143f746138c46082c30945d98c4a082c30a453b8bb214ec2f3420d841a19a23ccc00b00b2064a2dac09d013e16d20a8c7cf0f4e05443cf476b827a1f3a0aac76b02aa1e640aa879c8f37020c2aa41558ed605540a887a48f33054c3cc477f850a1f7a09dc273002604ea3bec483091a0fba3bdc3d10fd11c2e385877d0ef605ec3bf477d82fa05fc3ce470b8efa1e6c0c087b28cdb111c3854249849219b4163487d802600440ee4873888e0f0a432c26511b2182a103c1870362081c077806e90c7134c3dec4070f79087e266821e90c30e6400881650c760ea442fc2e705312176224826b12e121660b2890910a7066403d8058909b0e74098860a870b1254224876704ca01543ba8635136a0e144d489af0b55160e019858304e5180609681290c011cbe23881e0856b0ad403e872e906b10f441a4837888a0e7c2154835825e13e22bdc00b0af520ce0dd80028f7b04b427c47ad80fe041219fc8f7067e12723bbc265063d175e17685d68ed71dac3d14379893610f41bc477386ba1dda2f5c12d0bd51db6260824300311d8e018831e8ea305941028201012e25621e4c44707911d3e0dc81768e8f1d1c4238863029e21523a3c74702aa05444264747907a054c41a474589fe08542144741810e0e3235dc501065a0faa1ffc40107fd177e09681290bbd100620084070d6d0ffe35d83ff0d7d1cee20486ba818703bc0fe80c28e5f0b6c180472d84e20044053472b92961b3a394c06300d60c0214dc2db05351c5e00487168e3b254c2f7471b80660054131813a8e2f0044138420f802600441074253810600f20dac2530401046e08d81b502891c4603f810a8d0f110434346f7837a052a27cc6f708da13e237bc77309611bd605083550e89143e2878890827700cc09d46ed81360c8235cc2e505311ad6267844301591a9e447831e8d4300cc2864275856a09d234cc3d3079e21d20b5c16b02be02e234ac44b03991a4608f81488d1f06d40374689846a136a343c399085515462ac85508d03254c2b0c56112ad19f61cf863a8cf702dc48d4663889223641c046538c7605944b4463b888a1bd231ac0550b3518c622589728c57109c4b7460f886a1d8a305c4470e2114c627d85308ae711242b944e189a2138219fc4a7067d18260e481c700dd13c61a484f08a63129421681bf0a6117e6254845f085d09be018826e8a5b021c4a240cd819a14b44a945d783661cea10ac215042601ba2d7c19b0332071c0bb45138a26073a2d6c2490cda0b0a2d5c39b04c60f0a000c0710001166618580c68aef0a7c00c4573873a04c41e2455d932205da2adc0e5018d0cae00a80bd0655153649286d68a93098c18483248a7f21643a888368a77082c2eb451d8dae249400c4513835a06cc215441787320f1420b80330785144600786ec8a1b090c00a4507853e0e6c121838089ef06dc0bb44e18026003c063891500d613064c580188947093c14c40db8732036a129c48f091a094a250c1bb028d118e105822a841b0834315434386861e7a21cc2890f89105e1cc83cb12ca0f121a1c3430f71036e06d842a86df1eb40a987bc86830d3c1a04343829e1e9a181c88f002a028c190421980aa0b1a107c1dd048902ae01880aa841b082c30d40918122024c24841d183d20b5209ec3430f7104463a4895c81b711141cc80db07860f2c12182e708720a6206dc445094607442228495099e0efc06d88cf0279036e1cc844507960b9c23481d1073211141e582e7089e019403481b3037a06fc222875906060e641e580d505320dbc008824f018e0e6422283cb0eb222ec1df83fb01aa12542678417041a136c25f84c1063e083c10c835f10d221cc43e88531066217443082cf00ea044406d42198d021a4c351867104ae082c432420f8d6a1aac34f82f3041d083609384630d8e1acc33d86bf06ba253c250820c83a3)) (q (ReplayFast.packedGroup 6 0xa5c2f448578326066c222862490a3105439d88508edb135c26780190eda225a428c33911051fb616f83008fb70cf43f64273802209ca3d8c7db0fde0a2c3fa47a985d626623c0c44305910f4611387370e190f3e08d88e50d0d09c6019827085571f6c3c082ab0fdd0f361e683cf07a221da1e6c851079a215a3bdc77b0f520f343d84933844e1bfa475c22707ba1c32289c0850a2506e60dc816e917f0574215476f8f561dbc3d042478716091a3bdc3cf0ef504ee1df813a912f0b2c14e489180ca01a408247d5834a00520dfc1bf12851df63ea877c90ff1b8c36e82850dbd21ce3e487cf05161f0a21cc4390f9d1bfe3e286ff0f91213613282fc901f111c46847b585fa1852393c59d0e6e127234ec2f30d391bfe14287c28b8b01b449945bd83661192146c8d3007101f612b827b0519015e4328265088e15244d4802b0d7a213402b806700fa0a84475434190861d643ba8219022a00cc12186a106562682183c341060e2242291c34b069216f221bc1bd085d10761f884b0870b2194132884d02661af21bec4d30b8908b6256841284171f1c3e8841d0f69074e4ca803f0335059e1a485f48167197c05986290816178c25a822d0b2502ce2058167096a164429185bf013a02ca0b3c16708921254205820b03a6087c39341d386fa134c0e9880f0c850df625a8589069a13d2105c167089212542058629096a161c44c85890a7a0df410f8385086e082a1c2c167092a112410f840b0c5212d42c388990b1214f437f820b8c6e0e1430c820b129e049c479451f896a162c278437d881612d42c8851f10e6134c21b864d0c6e09941be4873881612d42c484f5068a19320b3c40b0caa0e4c21a816690e30efc3ba486d908625642e848598292002c0864703814a028c38144e38eea143410c420b8c32196c333820b09c51c9e1f887270c851a363cd87ce8cdf10dc31b466d8cda07461cd887281cf0c240734045808a10aa0e2c50103a1070620681c480830704020465d801622fa323c44510b1105e220841681b7111406d463d90e221d4142887e8c43120449c45b18e9e0fca1a6c64d069a190a1a8c5b106a217722a5c54b122d074e4e2863c831b06340e945d990da18da2e2c34b069217122e6c4070ca913a63378647041618821abc3470d1a0d5c2e640ef81de13a223dc5d90cb90e5623d839490df0d1c1a4868a8c7f101c31f456d84ca15b23f0c86f03291f660f789488fab1f643ea828b0fc110e621c87c88b3f098c181419d833a167c216487384c221ca443c6870752116414c4879872e1da412089d88b570994439456d87f6111c44383c901460fec2d584950786122c242847f0ad915362a6801890df26f40cb437180c60dc22a6c6e10a991a4e0ca8693032d1d8e3b1832090db0d4c4e2456d8ada0c92389c3450e25175e27e85d688bf117c22e806e901f0d344e2445783de220a22ac45508ae01ba406c9910cf1202e09081748caf225c06080590cad1abe44783208baf1abc216410380ce01ac08140bb81761822210c4ff01f603d411884210bf201ba19dc3210616156a119c4ff0466175a154c23106750a9e154880d054e0a94405480d90da0aac40642a9901e21e4154886e936b083c0ee824c935f0b0434b455b8ab603624d1c3251337083c138499390fa236249cc48b091e24e2157c21109fe1d34157842e8e270d6c38945098ece14240914991844e0fe24c5c44b11a9262622580ac86fb266c1be497b89f6124c266889e8ba3112c02a819889471204251873d0ba125ce20884dc92e3116424e496982ca25a442045cb84d6172c192467d88a619f24b7c44109b51d96229876492cb111426d4961873e114c21584d90ec92566042896092af02244c44953873e111417888a31361254624a84491161251624b821e91db1aec19684810641237e22488d090931254224838a90870154446450f8892267208bc4fd022d0d562878355061d1dfe42183d31091085610a817c8efb1dfc3f94395891a120c244848f07ea0e543be477f8efe1f9a443c44704ca237a1cec39d02260f123fdc7570e77102c39d417b82f61fea39ec2e5094518360e1860c8d7b223c19245c986d60dcc27e842e8b8b17142e483471345154630b806d0aa10e36075838c8b730e642dc88ec8d5f13f448b873d071918ee42082e70c751a4e01581388b8f1abc1af86bc8ac705942b145c38b86171c1a8869290ab09ec324474980c601ac18246c78e9212ba34cc8870d3221522ebc42f0bae10a22a8c0890609114622886c6851b0c3c2a8828c927323641fc49358eee122c30545cf88a619e2115c20b045516ee1d4885f0d0d152e0748570845708ac2a5895c8b73115c33c43b7825a0eda038c5b900e216ea2e1c34f06ae173a038c20b0b85011e0388046925f2654013892584a60b2a32bc7170649184e309865691e30e7c478473d810e1cf248ac50912291dfe144877e82470eac091432f80d20cba000c0dd000101e62678078806f0ba401b427585b609d2471c4fd11c500a606b80288b6711042d9491b899e133423e848508c20fd417588dd12f60062197c213065d092e120824a85ff0b7417f4919844e19ac163456d805e15b215bc02d04860adc13843a1814a028c1d041bb8376052a48ac767017105f627f817c9003112c0ff89b703b51c4e3898890838b) (ReplayFast.packedGroup 6 0x3fc0b5416980f603fc0db84970a160eac0b4825502e215a411d84ad066e0e0a0b8c4b50b1215d4307817c82d3142c03d80ff02e212d42c480fb01ea06dc1d58209064a122c185855b00a21af40ef844303720b0c14a806f02d222fc3ff81370a51077e1f8857505be05f41c988b303be11ca104c50b00f603fc0b884b50b12035c1ae8781051e082417b435d813612d416f8588865f0b6c01c42df8a7a15d40be88b3025e1c72104c5670e5e08220bec72f0bc105c603d80ff02e205f425481b70a1601ec27f817102fa12042cf84b50b1215d407d80f5024a10cc256837905be0df4134c5bd04d10b7e16f835d065d0de612a83910c1e1962197c2c501ae0c920bec4ff085210bc0be82ed065d05c603d80fb036e125c28584ff0a1208c409284ad06f20c0c19b817086f301ec25680d7135d0d760368739137e10c21a8c2e905d610c213ac4ad04e90d2e2078756817702ec2b14293852619a44be8218845311f423a416b895a07bc07d80f5026e110c289816b04521bdc2078746836f12b40db8275875607bc428422988aa05ae221872305ae05ac47741b9888609d42f481b905ae05a4170845508d1078e0098980836f03fc03d416d90be0f2a050c16d065501ee20281e300f616fc050834b033d02860db88350b7e0f6c059844309a6178c33e865b07fa162429e85590142190c4a281a98e26193203dc49f0b7e06a404e856480a70594484889d0b1e014c0ed84e710a601ea0f1c667036e0d4441a85bf0c5202cc4ae85890b2614f429285e3013a078c0f381d5024e08a21a8c41d06a21864231866686a306dc31442098eb617720b6c16d09cd06de20281b7086a1ef20dbc20906a206dc24b83db0896235433341b786a2197c1bc84ff06ba127c0db437984121aac37a85d486bb08442834351906a178a17bc8350bcd082610484350be6258a104c65f05ee0d444ae8587113216242b3849b0b7e19343b9835d089e139410486530cf618621a8c5bb06f20d422ddc95d0b12272c2f142f787b616ec267844311620bdc25681ef0152200c37e45bb92ba16ec2c444a184b623a21d6c41509410c5612e831484531bcc1148908814302840f383ad0629045e33e811688db189c23687428b771cbc2f145b986421d8c396831e8b63099435342078882081a092c4cd0249167e24b85688b1f0e9443b456f92a619e2103c06d0b7101ee03d8206895f102c257850b825a218c45383b08a0f05943a8893a89d71ef421d869e895f005c32a43db914e1ef21e2c8410c760a6217bc49709d502ee0b28969040a194c17380ba8343068417b437d83de08fa0d1c87d03450d5e094883c869f1ca41c6431189161c0c1924303801202942ad40d5892a0f1424284da80e307bc36c4017802e102c1ab851f0c6d005e00b83110816125422084d504aa01c406a830311aa173c25a858f0a1618dc326888b0cb50c0e20580710c6e1934333834f05e60d7c2b7412589fe234206ac4d501aa04941814071802e12b403843578cde197a188c5d90c85031625680c4860709ac1318303002a0c7405e8290860f21742cf412587320492156c85b0e06198a038c441099e1254458807083af03fc059407183d624841e784d50882125403881d3043e0d0c4ac80da80e324841e7896109a9005e00b840b06ae190c2df80a1093e12bc2c4855900e106de40181d6810302040cd4017802e18da0cac449092a235200bc017060e193200bc0170a0a0ab42248771090e133c24285070b96216c00c819503a6241c0db86e70dc2038a156c40b093e24c42f1812903ce02742df424582e61f2a0ebc5650353075c30c40718622190a00bc4ad016613544908991002e03140f5826504aa11041cc8045043a01c40e987c0818b0f3c41b8412808b0594022402d84f611ea00bc5b1016613544c8802d095a08740bc825512420e64267840b092a0fc42dd897911ce0774062880d048a0f8c1ed81eb0e1a01c41be824306da1ae438c850d10d220244278867106221ac313801701be0ab4039c1a900e516ee05984d504c616ec25680b309aa07b449083cf004e25641a145b1816613544c885b1005b191c016889c8b6302cc4a485b1106d173e22083990b9d2646059892109aa0f3c256896183d607340138342824b076409249498166228e1168920824b24841e78124848b12ac122489b9136197a406c4cf08820e644514175861a047a0b7c16f02e90b7e17082df0861107e20f891c8d0b0e7c406460d8c1a1a12477c29500dd20de1cc84410952114c406424d823209322fcc8611355063622d845900dd00ae015818c8b9f12a422985b10b9e22ec1fc421389fe084c2fc45b188a6046c41b85b0887f178c21f863691c323ac20a48a7887618da346c1f10d190cbe27f8231118a10a210dc32f0e65045e27e8453106e1d9408b81610435228e12283808d1b0cdc44144a18d1a18f221bc3cb05ae116c3994147828e128421b421b86ce086a262c0e9085105be0b788ef00d201b422d85c90989091612288e08be70d2c2df45b1873e114c25488a312c210ac2d188a686ab10ec21e85f2841b192c2d8407180e213a41aa820c92870fa416b49398a1a0b1a44bc9b30591214e03689a68d17019403384688beb1a2c21d843d0be9065642981948d1717ec21f868a8373110c2f481b905ad15a6267856890ef)))) (q (q (q (ReplayFast.packedGroup 6 0x1c9449e85c8801f121431880091296133c224800f078600743f482bd132a1b8c37482890dbe165c4a3401d803a00ec01f806501c6065a00ec6e90a9a0a3c158893700370a24371400f899e134400482a3089205e4007864b003604c40c283bf031213dc3a7859b059606ac14782ef044224dc36e872b0dae1b2437582d9003a1d84023401b89a2133c007864b00121224242847d090e0a8c2248179082a09840e9872b0da21b4c010819b0d921b8400d82b10c56233437186eb01be01ca010c4d1099e192c3698187029e1b5a007c4850c62133c0048449001e066402f80ed0fd20082007c48508fa133c0048449077e003c02681970b360b2c38488dd05b6022411086eb0dbe01bc4ab872b0daa06c436983f90db60f4c0fb8674809b1334004804d1226088445b88b90e55013626783bf08920b0c46e804d090a18c401d887e801f01ac007801101d21302007c08308d1002604c8009001e0eac3ba400f892a003c05584cf073203dc04880090132056c0ac8219127e028c06a856905620efc13e8161096e236a0b0c33911b503de06a83990c6211a40b4801481ab0984104400f8132035402a838501320024007838f066607b43e54099815612542b484cf00120154224821f0716036c3ae81610df1003e02a80d90156133c24a856907320024007886d0132025c49f8491097212dc3e540ab80aa112424a80ab01ee004c008800d04c2138c31a838b070e093c26885270ab503de05580550892125407b82f90716247c26040f780aa112416380ab038e01b407b8495043e00241e5822306810866004886c838f112436640d580aa11240098011001a09842718533047502ae004815b02b202ac0e880d482b30864043838281ab00240ad82a08157002401c887110d9003e004846910d90026004800f077e18d43ba82db01fe00e2007c05510860ab422484950ce6121c23e8485091224442708415001e02ac06c400982b20154224857303a20c0c0e380090b5e035411a832a838f056424a898b089203d449f82950eb2071c339823d046e1824149847d090a1ba4375802105aa0b8c1f7829c852b03ec02a81d101fe04cc2b981590892061414a806d05420e0e1828218852b1254071855d0d120caa0acc4951316015422484cf0ad211d40ac867301f603d43ac816100de0a543ae83830e1911d62678449092a19cc07d80f510861d641df81610c6a14e43ba4159899e112424a81d10ce603ec07a875908aa0564347870088d71bcc0b2865312d21d442c78483040a1c841738745117a2002228c44502ca194c4b48751123a0b9c34588bd0fc107960f288f90a850a5e24a8296882b12541c084d709210b3620a87fa856b002c2f6429d881611420dfc66502a7028432a40dd825a04a43024083801a020c36c800d0106133426784d10022004c06e815308c2246c0df83dd0032143443f879d0dc9054e06e800d0106121423e84cf0022004c0a986e1059a2374286893707f21b74143829c82a7003404180dd099a134436b8153121e00620a9c6d3090a11f426788dd07f2054c14ec6e90aa61b9206ec00d0106133c00880130e9619042bf81450daa1b5c23586db003201a403681bd124e0a3c46e850d11f60a74375893710fe1b7436782a305b20ad406e88c30d91020e26684d1132a00ec0338083120a1db20fac495099a13fc0fa41118c1616ac09383fb02210d76253835c808b11241cc804509a907060e0844911fa0e5c20684a713b2240c03681bd04fa263a0e0c4a7081a0e5c46781c104822764481847380da155a197c32f0d0511a6099813100290f6e47283da88c70e84192444f8f8e1f3419e8790817713fc10880bb0a0d0ea6387848d108101460288138840f0ea41038732886b1414383442d932609f220ec3dd0e6d0696186811881d703a407589a4833b06940ce4419934a23dc1b3818c880f0c2c3ea43fd88a61a121fbc03d021a019429a43db91ee168c24e43b3839a185c04483b2879701b44bf43b98fea1eac0a987ba876701b44444273801209ca1d7c40308121ada1d5c15b00710e960d888f6872706ec37b88f68723167439b842c871f0364072871087070b84234437d84ca0f221bcc865002d0bb6176841886bb103416a432f8386180a181c573002a04cc33642f7889204cc13583ae85bf122c42e888e8593201c28b42ad84ca0ab214bc4cf088222c2133c3b90621097e4c6823e8477225c17e4225900e092a104c2970c6907e611389190591077e12c851483731a7435941b7932a24a404182ca82fb133c4b24171809e0c0a028c05112ed05ae05e80a100f612b41d581f102d605c425681f1016610541c3844313a6043421c8873044e097c47f89d70f6505ae25680a103e205ac0b8c4ad07561054202888282d712b419a416982c617420acc4550fbd048e49982c2817b101c05084ad0756105434640a1880a01ec07f807b0a1606dc24b80a10896015425a85890aea03d407d816904aa097c13380bd099e15a4339875910860584093806f07661d7414a838f05c20b5a05ec5750c1e151c03d850b036e125c050844b00aa048c06c80b5044a19cc3ac884302b204540fc8015017a19da091c09b024505a603d850b014218d41978774824704b41fb40a180f603fc0db84970a160eac0b484d1024620ec344816b09160e9438280a082d7) (ReplayFast.packedGroup 6 0x20401d4023938a1aa2010c52b025616d2000c00107ee04ea000c0610002140c0118021094e124c03e893f026e1b9402681910056259c0d28692809b140c030802100fa24fc026800100b20bf4011826d05561e2404f862e80fb05cc074404d809a008c281806100420164452800105fa09b4048404d853a008c281806100420b644528237009901860b9802300b20004281813f00fa1a8c04f8789133e09bc030407d81920fec32d800100b2008c1a686430c6e037c03e413f8002016401180c907f6196c32a814f114e04fa0a7c0230c8504fe1a6871f0bfa15e2064c00100b2053a011c0c900460c9c052810d0275024604886148193140c0ab802701920eec37288d08193055c0ac88e50a060004064811b027e008c2bd8149028a15fc1ec806d0332234400282f1089a064c02780d70d5d056614e8027027e06ea0abc0270002016428183eb094e053e17e82d2827f24fc09dc00100b20bf43f780f981be1932011c023127e008c00080f90066163401180f90a060fac4ee847d0642153c1e080ac81f30b2401180590002140c030854f064d0186010813a804701841938061004603e209dc27f0f6903e615a8059062503a60dd829c80c3140c14e800100c2032401381ba819306bc32080210af5018602c80010a06018406480210af622440a240c980b20bba048c2b1094e0f941f54061804e1dba011c0230121016607480ff00c2032409d894100b20c82064c0ff053a03a4030894b0002140c24987150e8222c411b80f90192195a030c0ff053a03a417480010a06124c03087150dca1d044588231046e03242dc84810916123c18483eb0c46080c4578411060201b4170822281930ba40108849060201b40a5813e80c303fc14e80e905d200042818231046e066405680c900421dc4030813f8ede14442b582f311d901861c9814b00da0182064c0e900020a741188199015a08dc09d80ff05d2140c2dc848109160c2439e83eb0b2a04fc064813712d61dbc08d82f1089904fe08082370822038c4b5837307f201b408d822082770004281834e81d303fc40180a902e61e22064c29d046204040008493043e1064226400189260004064898b131203a412986e481d30a742818715071a0dcc11882e5003103261638001027603a4033803d019103a60a782c7000204ec281829d0926074c12986e5048e22c411b815905761dbc09f80e9064e0c7c04d85df0902079c1f5854107f611dc0ab40e981520bec401881706c203a217dc0a90629091e04681d3800204ec281829d0e2a0e341188237020205cc3b7806f037a23dc030414f81fe000209dc137127e1b9421a400183a60c0c00082fb0a0604ec1238333065604a42da881d029e1e2442c881a866700842ef832b9006205a123c237053904ee14e8493026e24fc22386e5047223f42818137004209fc495893f0dca124c1dc813b0c2a1d241234315900620b20e9c44b0606000417d8503092605f44c4800f062a074c36586d1025a14aa0e9c44b132a074c492431583c61b944ca802713510c0e000829d0a06124c48a82c70606015411b855b125a210a181c2fb058e140c0008493122a0a8c181419d89261334252819c860704dc40b8129025a18042f586810bf5000617d80a9058e124c2818303114a1b944c485df00010c0e28c8511125a003c44f42fb85f60c0c15a83150b6200bc49a431585f60c0c15a82e90a9e0c4e14e8237112205143b7430386420c9c1328487131204dc17480c885f7140c249891505f60c84193833b058222aa17dc50305f60ba418181370193177c3d04001853a0324118823701ae0344425876f107e1ff4417811b000220e2181c8f5114a1b92163c503058e1c1a17dc707090e1dda128c11b04a10be64018782837708dc3b7411d829a04740dd820085e70ef420842ef9122052a174c027114a0c9a0f2c353025a09740f242db873e0f7445d82d685a7236c47f87b0858f05cc372429d858e0a7428182d30902157c3338825063e02a407f864d06be232c44042d9925a1462163c0270f950af615d82fc856309fc140801307d90ab60dd81af047d0a7614e82a3813e190a14ec50305a612043764225844a09f214ac08309810a4e27e83670989093e1ee8595093908f60d983a483a307440f1423584ca015c49a802f012106261cb840d042607041e381890cba0512048c091064d088e2b783f9089a192c110c14512061e620d5c479035501ce47280728433025c3bc420986a60c520fbc497116107b604387ec838f134405641b191c2104a0d5c4870c4104ee019813a8333133c0418576832f11ac2284189894e103443c83c6830f1ce447882ec82f31ee426187be813305f404c416992b60c4a0b0c60b002d056e17487a882b3157c11889a480431034010410b805e17c207bc39b070103b61e6869881d304b4094860681bb037442340e3820203e410988e300dd037e179863681ab16ac13283108197110424a821e80970bec02540ab81d21eb204cc1370132180c0f980aa8133178c04c88350b9a0262055c1cd065e0d5a04cc1cd0c1a04dc06e81f3107901360aa804d0685024e0a584a90005022604487a6812302a40538093063d00a648580cb0051022601e807f0f4d01ce1ce889280bf124c27d8914809b130c3b7404781d6042a01fc4a70669008625383ea803b)) (q (ReplayFast.packedGroup 6 0x12c49480708047099418880090ada02e403f80230ce20444328402391360d140cf40178056005c03d802302c2099c1be402380fa00ac00b807b0012102c0eb834d0046067a03ec02b09aa09541cc81610816190c46488e880f700ac00b807b11e608b41be407b8c861bd42df405983de014e19b87ca805719540b588a70caa101403d805912ba16240b5807d00561cbc2ed402b80fa1954202807b00b205ac0a9802b09f208ac09380530c2101f632a840504b20d24236407b825612b40a980b30caa02f427e809880b319540b584ea8057195420281530056031433f84a10a3616444ae862c80571954202815302d6053c095865500f6055c0b584ad02a607c405180bd080a02cc0be8059005601f40408227075900ae0958445099e05f427e8015014a028c0ae805903ba12442558163063e231c015863d044e250a015c44505b61bfc49f802a82c704ac26780310a1a220c1ea82d682b3231c09d41578256054c32a80bd00f602cc0b5815702fa00541c4832082af10140b5814f86aa147c30f414782561d9a0a2c4490fb207da029c0b300a612ba095c12b092a124c166413f83c609f2095c49303dd011e266850f008d045e268899c81d707a426540cb89861e12062c07f01d6032c1cc8441069a03141e18255093e12cc2c48559061e190a075c0cb04ea1952065c0cb01d613f403f817d0086045c2668771095a07c41a540eb89fa01fc0218117099a1dc420040cb80fe032c075834700fe032c4e280eb893e1a940b5863f096216242fa84f510de1cbc0b340dd88161b1c30c409f887e11ba03fc043016501862668175028d0176252805d0e9a00041bf80eb055d01760b9809f09ba01fc0f680610b3a017406e83bf0dfd0376252839304660d0a04fc00100fe0dfc07582a880bb01fc030800100ba16740f68173013e0336066877c813f12940008493099a15ec1368717063226d2043c3bf068501fe4d2823109ba018420884cd00fe0eec056407f893a12944d28231000205cc03f874505d61e7437f407f893a14c4030805d00ce1192030c0eb094a124c27f84cd0426018424e89a508ba1cc4118806f09ba0d7403f808707be0f7437f820f04e20d0a030c213094a13fc04f814509be0184217833f046213741f281730af61bfa04fc09f11ee0186075806108bd027e000837f042603ac252823100c201bc17684ff06ba03ac2528001092601742668331013e1134468409f891613340828331074205c44d1406180020dfc46b405d89fe133402e84a904260e7c3b28453085e084404f806700c2124c06e842d1361037626688f10e7a024a04fc4a909fe114c217823104221d941cf8213030e0852030c05d095213fc229842f0462038c021833705fa06e443d40418a7e01040bd880480bb0174030809f02560ffc02184ff0eae05f409b80dc8257018402e840e813f07bc030c05d09fe000425280eb00c208442798393085e08cc0c684c3013e01fc080c13702a90186080845b01d61294000805d09fe1bdc119818d0a5a01fc09584c302aa116c07584590dde04dc0f1892d088a018413881dd033a1df2095c05d12e5040647b805d013708c44b9405d892a13fc02e404382a6065404d804302a6125427f84cd002e04040958441073210dc25181a3023205bc443412b825603fc097c37b0816148c0cf412b82a6005c080821b11fa221c1bb41018086257c27940438086054c04d8017020212a449484ad03de102c20987ce813707d40a940438256054c04d84a91146086c34384ef095a010a095c1530136110424184ad0a6e107c09784168137126404d813f0de1026e205847f02a60d3409581610136049c4c2413f82a607d41bd412b8902054c27f84cd069a0de40958324827705cc21c41398c1207241b38744825f0f3c20984a907f904b6256845682570f0446840898ef60222067c34d025e033a079c40d094e0712078c4cd030503be37f88c70f95003e0078950803b0d9400e40ed84ba04b421d81e508e20ed44cb820881d31c1c20840cf887a0ec2066c4c30dfd02ee312830d02ed02de3f184c30fcd02d619680008143157c00081e8813f084405d867d032d02760bc87ba808314fc020817f107902263d787e707a61fe202ec4cd12dd010e0f784a5037e13fc11f804301fe02142528483099a01742e08951013a073c06681ad0402186a02ec4ff00861334383823f095e24fc4a88085039e06cc218837f0f95010e3268043094a1c4c1ad864e808712a425284ff055a02240d4864f014203a42f2812900ba010c09b8845118a13b41a8877e80bb191404f856103cd010e25281a909fe08fc25482ad014217942668085101e18e407685c100ba010c40880cf118a13b417280b5016e1c34079861a81db13fc26688d101ea11044c1826881d3129425486bf0e261922050c0ed014213fc2548713032a03a435640ed89fe129425486bf032a03a625284a907fe103c074888506a22312074c4a509520ffc207888509da03b205dc21109fe02ec0b2893b0ca6012410280f10319023e1188106808b011409381e703c2026c0ea8385011d032622488ce81230c94184829e810301f415b86a1113901f60b2844512d20ea40778362802b122c185830900b20f140b8801480c325b40cd4059802611141d38163007501364e78138807705b4215402b932a) (ReplayFast.packedGroup 6 0x15c37f822700fa076410c844e80af008400084c3016a129c20680f702e60c64038805703f6005c1d1804d010a0d0a010c0f7016a0004261840d02e6044418c8063017e24b407d8057012e26340108342817f019c088806300ca015c06680be80af019c031836b089e090c15082990886015a088c0670dfe092c13e4103898603f207bc0f701fb05cc36c40f7890e130c19088a509861b92075c7cf05121f22071c7c3050a1f1206ec7eb067a1fc206dc3c710c204d2050c8fd0141033607a841a818703fc40180ff0185032e3fb87db0f2d030e05a80c28037006c36f4073894e1da44c78397072a01cc26b84d913ba005a007c0cb019a0fec00784a70cd6036c03682e1130e0fcc242800281b7032c1fd800f094e1aec01c40cd801e032c25383fb0916277426c84fb0cd60db41f783f502360b840de85a0819703340f780ca819b213439d40cb870e032a007c00f109a0eba007c3fb001e02d4075400f8806003a065c5a70f9500fe19a803f05a901d603a80ca81271334049405f803a017a065c2d1034103160f1892d018a00940ee40c9804a0132007c00f0d7d030e00785d28177003c33240a1888e098407b409b838618a2043c463002d00de01b81ed0dfd01be4c185c50d8101864eb849d0b8d00c6019858480430f641f18016803b02841bf80a1094a245c196801d0a0201bc01380610d8600c413681cb010e07140f4854b01961e7c01087b901320cba043c061094a245c071809a80c31334030843500b9018628080a1065a129405d806100de009c00e81c503d2073404340bb81420cb40c480f280df028424e806f0176130c20e81730dfd02ee252891709ba08c40e2406f870e0282024c603076e17ba023c793067a1f5a00ec0a1003a24fc1c380470e4e238c2ab80c9003a011c39388e3027d011e266801d0a0200bc252832d01ba1dc4066826d006609cc2258938803b0074042801d00920d940234049847a129403781390e69011e25285a5122d007625284cd0092064c061801d0bae245c24e8531065a036c4b882e105d602ec446874d03fa040c02380d904da155406640db809212940c980c3003a1d7c48b401d86ce0072061c0a1009222340b98049032612941bf80fd122e12740618111089e130c06d4111884e198206dc11b02a90206225892e809302844ca84a50a0201240a38081038a130c1ed83428093028402484a5052601742c04049932a0cb426685010ee201244bd826d070e1294266850105260444471845f00de23dc109821703d2036c37f411188220e443be40f1825603c2030c12b00c102ee09580ba821704ac4cd40ef82561e92049c12b0125037609581a481b704ac21640c58256093205ec12b10ad02ce09583d6814f04ac2b4409f8256202a04cc12b0a110206095898a80ff04ac48a407d8256236203dc12b07cd01c6095883280b304ac44f405782561a22029c12b0d21012e095890c808b04ac11c40438256047a001c12b000500ee0958120805f04ac2be402b825619ca012c12b0231008e09584da802f04ac248400f801e005c093849f054626b2007c017127e04ac015801700a601140078043088222a409383f101b9003e0158023008a00ec00b800f04d600bc1938387004900ee4038548801f015c25681f1008a00ac02984410732003c00b807100f60efc01d8945040e089c02c403b8056005c0078053073211040228071095a07c401d812b03b60e64220807b077e133c08a888f0d5e12444a288c70956012c21c407b80f61af2038c023002e015c085405986da10e202bc12b095a07c4022802b00a611042678023002e04cc09882df0816015c0088059098e01c41df841307ae03ba038c5b3063a04b202cc3250d5e0efc02c8227070e04ea02cc12b0882133c38689d702b1015e0998469014e1522022c02b002e015c2058053024e12d42c4853d129e011430c4057801e008c2e18017024e027a029c00f004604bc25681ef0db202cc0078023002e00ac17b8131028a0bf402983bf08261bfc02b8059091e0cdc191405982560f8420383d680af04ac09884c705be0f5a029c40b0f9d003e0118017005612b402980b300ae08d415a8545001e0cda029c2650b66104c13285b303de23ac02c87cb070e1bfa025c27d07d20b8c3864025805612b405981eb00e216ca011c02b0096008c00b84ad00a6009414b82fd00fa0efc49f81ef082e089c21c407d804600ac0258025052e0bf425685b30d2e07bc03f402580a600ac0258023002e12b40f8802505fa01f42d9869700ff2294038c0710dfd01f617e81f104c60efc03e8115127e105c343843905ce09f203ec26b02690096029802b0096008c00b802504c609ac09a802b002e11041cc807a804b00ac02584410732008c00b8025002601ee08a803a804b04ac015804b0b6601c425681f10882133c00b807b111e0094077407b80a6005c4e7813480a704ac015804b08820e642678023002e12b4098801502e607bc0298297128a036c0c2811b00f616cc0d880ee80f70efc3b54053866e0c1c362404b802e00ac25680b3009605140b980588097008c1bd840b00fe0fc4258858b09e218da011c02b04ca111c00b84ad036e07bc256802b002e008c0298265088e0a5c02581f31252048c1c387ca80e323ac1e84023825600ac1328447002e12b405980231162))) (q (q (ReplayFast.packedGroup 6 0x6c47a80530ee200c40aa80bb0002001401285030986004401388ff003623d43b88717015e12f418c831d016a08bc0034025805625d405d800100220c6400284bd0056130c01388ff00d2052c017801b004900be05d80b50e9100ae05d80050002004447f8027098612f418c802b005e006c0298035004b055428880250e3500d605d8005001602d4084402b817600140008011004e130c25e831904ca04dc015800f05761ba40228036805702ec00280110016099409b80b5021202ec0028001097a004418c84c3004e23fc00d8036800b02ec01a80bb00020044013803b000a12ec36c83190a42014c20883bf00560d0a01dc0bb00221d5400fc0eb11fe1f12008c0bb0002007c008861d0986002c05a8503015608fa008c0bb003e001400084c3001602d401d836900861bfc113828104fe01ac00880c1089d010e05d8001003e130c36c8005016a140c208880f05f900ee05d8001003e0014261800b016a1c9c14686fe803f05cc00580390efa007c1124039817600d600580b5051900be05d80b505f9007e05d80b511a6002e07a800a802f1ba436e828b0dc5002e05d8001005e05cc25e803b002e02d4281823101f6002c21084290e4e23043be400b817600bc01d823101f600040b984bd002e02d41b4800b006a0e5401c801b010e122c1fa898702361ffc1008599003d006e00d86e880730e5401c8325010e035c26b823a807302ec245889507ea261c0a18455129900d605d800b016a0da40178231000205cc25e803b002e140c1138019006a007c45682ff00fe03ba01ac0bb000200bc25e803b002e0344192824b0916123c2cc825113b1007e065801f006a03743ca40358516011a00fc7f105161f72005c0bb016a0da4017823702e600ec005822704fe0ac412580d10196100c358836e801702ec05a80170a06002c00f8325090e234417e807f057e166406c401f8176035c07d802f046e05cc01d8017016a0bf401c823b01aa01b4225813702960552005c0bb005e08c40b9803b002e02d42818369003e1ac4021819911a2002c08e808908c2108c2d98445084a04dc10281b501a2034c01a400b8176140c0178231007600040218199016a005c0b98369003e1ac411b84bd0016028c052831b01a2014c024807911be03140aa404982020c44450802501b5002e00b83250b3202ec00b802f007603ec11b81730806002c03c80910195002e06c85f900b6002c0a48154808702ec05a8001002e00bc0b98369003e1ac411b8231097a00ec28180a701aa01fc1a0813700860c94455859901b2100c15c80ca80870c6c06b82cb09ae00de0298154805f02ec01780170076140c16a8481064a137405a88a506d200da017c0bb0076005c28182d509020c943cd822909ba02d417e8749056622d4017403b8176000405a85030986001407e803b01d20bf201dc0bb000205cc2618005002e1bfc2ce827f049600de37f8227005d007e3ee87f1050a1f9200bc0bb0002005c05681030176005c09280ad038e05cc374800f0036089c2ab85c50031005e05d8001063a0c6405a850309ae00dc02b84bd003e00ec22483970e0e110443c8073052202e400b804300f6077201dc0bb009a000402b8173097a00dc26b84330632095405a8503019200ec053807f00b20b0404f80490e16102426440498302012201dc0bb003e000402b84bd006e135c18e83190e2e15ec01d8445073e0a4400b839503ba089c12089d703fe0bc201dc0bb00021c5c18c84d700ae12f4064801f009a05cc01b844d0076012c036800302a9012e05d80010632135c02b84bd0192007c02680370aae0e54025804f0326057c066403b8af6042c0278193017a11cc106401f817602d415e803b003d013611b8056807708c402b401f8176000402b84bd0632135c01b805311fe05cc058831d016a140c003870700ba01ba003c05300c2018c1d7803b0f5e1e2c3c787f30fa601340458855059e03840d387a305ea007c0878279000d01be47f817308821184044865a80c701841d787af0f1e1fcc3e987b710aa0b3c07081a705ea2554297827b0281018605d83af016d015e05d80370eaa23fc0b987cf0f8a003c075403781760014290402181d621d200ac7c50ed615440754005816a001407b800105fa262428184c3094e0bf4146808d0f3a00e4468807f133201ba002c1730002001401084c300ba00dc37f8227016a0054014802f81a2113a014c8d30449005605a8021081a03dc0b98001000a130c02e80370dfe0f94113841d0a060c9412581ab00c2234c09b802f11a20054153818b04161a6a010c001098603dc0b980050dfe089c1f2841d016a140c4c482c3058a00a419280e70356093c469807f00dd001601081730002130c05a8057020a234c03b80e5089e090c15086b50009015e0008319063a103407b8173098602d428188d101ea015c06c80630b2e09040598097018e076402680618f9a16a403040638002103405a84c301ee05cc28188d1086609541fd8063131201fc09b879f02520122031c001063a103405a84c301ee05cc28188d100ae036402e80950f1a1f1419483690f99015e16082b701a601741b4844e804305cc00084c300ca019c010831d0dfe033411240218002130c05a85030042019c0318065019a097a010c06701ee05cc00084c3016a129c01084f306e2) (ReplayFast.packedGroup 5 0x3c018827d0502019c01f81e307ca1f0439f8342805b0e1c122400b848a0e1c122800f005e007c005802d00ce09b402685df0f3d00b600e802911fe1f1401687c0803f09140078031007e007a017c007048a003c01880e3005e00fc14082b100da00dc3b5402f848a001c071801d00521b64007802f01de09fc03387c100761f0a022c447082100ee01d825b00890006000809a802b000400a401d803a02ea016c001005901a608b80ba80cf02ec00080f280c7027405d405f80be02ea030c001065d017600083aa80b700041d9405780020f2a029c97b0175013e1c980ba809b0004436404b86ba02ea024c00110a5011e0008570808b00043094043800211ea01ec0010a7500ee00084e88073000434a403780021bea01ac4dd017500ce27d80ba8063140405d402f897602ea015c4a5017500a6000821c804b103405d401b8002073200bc4bf0175003e19680ba80170efc2c1400782e61f22002c00103d1000e0838001803602ec0058001002e130c00285030ee2009400180071006003a012c0bb002e002c00084c3000a2622005c0070006200c005801b004a16dc0948168804b0c5c09485e28037000c321400b817600040018007002e009440180290152130c005801b0f1623f40e0828704fe1e1a014c0bb04aa009400080170986000c0938129079217fc12b85f6804b177c01281370006001c054802910060a2c3c18253102900a605d8017026e000c00380a90002130c40c80c30a56033c2da4025826e177c01280270035009600180070152200c409401b8006001c05482f880331e140138253007a043440f882300ce003414282831041005e0018007100602a40b98784802325cc05d400f8c6e03b432a400b8176130c4808253001620a4145882680170a1c142882a800f02ec001800101fe0cc2002c4cf02e61ba4002801b0dbe0a1c36e829b0a99001605d847d0ea6001413b808302e6005c49b82dd051e1304491851c800b09dc0138937051e08c400c40038176000405a800b0022001426180270072000c266872b00360da411388b8800702ec0008005001e004428188f5097a0c6401280030176000400284c3000e12f400580b511a600a402e8466804b02ec00580b51121003e05d800f000e00440008005098612f418c800b016a023c469889100520a540018466801f02ec00380110002001426184bd063202d428182130126003c01283f308ba00ac117897506d610a2015c02702a9009605d8001000a12f4008815b0aad003e01980f0800f02ec0088001000a009c26180b5000e003c37482bd0159001e05d80250002004447f8005004e130c25e83190a06)) (q (ReplayFast.packedGroup 4 0x2c326800b00020bf406f80068003000c122800b00020cc4006800f0102112c02a80fd11a200240fc801700290026000800b00060914198800d001e112c08d80090ba2044c028400f826e177c0b9879e8013002c02e40018016000417e80f9000d000600781730006002c122800100fe047400b8151002a1dac0e8805705050006001800b02e61b641228029000205340d7814b125605243ac806500da1f0400983050506010c01e86ff080601041608021002e008a000c6d9048a000402c80550012112c00b8151002a078c12440018052006c3e0813d007a0004031400f8006002c0b980350022013c0298045003602841a183bf001e16b437f400f80be00cc015874906b2011a006c397004a16aa001c00300170914007800b0152003400c80310096190c00e881f04b6195200ec0270f090066122800f0016200a006c245001e002c05488030031002e0b98245001e00c40058069001a007401f801f023a016c3b5401d80d209140078031077609b40a38099007201843dc400d801601a4122800f006200b437f822706fe00bc01b827d05020034033803f07ca078c1a18039031e0a9c3198245001e00743e187cd06c2077a01bc6ff044e001c1ba806d05d600dc3e1878d0f721f1c3e880e1054a01d2017c01d005e01243e0402f848a) (ReplayFast.packedGroup 0 0x50162)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16964 : (runProg 6 (evenMask 217) (s16964,get4 s16964 0) p16964).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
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
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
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
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z739 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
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
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1459 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1651 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1764 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1821 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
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
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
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
  have Z2031 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2082 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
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
  have Z2579 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2670 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2715 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2717 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2777 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2790 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2949 := (m.upC 56 1 [57, 58] (by decide))
  have Z2950 := (m.upC 56 1 [57, 60] (by decide))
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
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3103 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3114 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3115 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3130 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z4357 := (m.poolC true [26, 55] [2] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [28, 31, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5964 := (m.poolC false [3, 10] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5996 := (m.poolC false [3, 30] [60] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6024 := (m.poolC false [3, 51] [60] 0 1 (by decide))
  have Z6028 := (m.poolC false [3, 54] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6116 := (m.poolC false [9, 17] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6264 := (m.poolC false [12, 33] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6364 := (m.poolC false [17, 27] [60] 0 1 (by decide))
  have Z6368 := (m.poolC false [17, 30] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6532 := (m.poolC false [23, 54] [60] 0 1 (by decide))
  have Z6536 := (m.poolC false [27, 30] [60] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 54] [60] 0 1 (by decide))
  have Z6572 := (m.poolC false [30, 33] [60] 0 1 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6672 := (m.poolC false [36, 54] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6836 := (m.poolC false [3, 23, 46] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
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
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  intro h27 h28 h30 h56 h64 h76 h80 h84 h90 h91 h94 h100 h107 h109 h110 h120
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u3 := (R (R (R (R Z4357 u27 27) u56 56) u91 91) u120 120)
  have u67 := (R (R (R (R Z4358 u27 27) u56 56) u91 91) u120 120)
  have u5 := (R (R (R (R Z4359 u27 27) u56 56) u91 91) u120 120)
  have u69 := (R (R (R (R Z4360 u27 27) u56 56) u91 91) u120 120)
  have u12 := (R (R (R (R (R Z4810 u27 27) u56 56) u76 76) u91 91) u120 120)
  have u20 := (R (R (R (R (R Z5099 u27 27) u56 56) u84 84) u91 91) u120 120)
  have u26 := (R (R (R (R (R Z5324 u27 27) u56 56) u90 90) u91 91) u120 120)
  have u36 := (R (R (R (R (R Z5451 u27 27) u56 56) u91 91) u100 100) u120 120)
  have u43 := (R (R (R (R (R Z5478 u27 27) u56 56) u91 91) u107 107) u120 120)
  have u45 := (R (R (R (R (R Z5485 u27 27) u56 56) u91 91) u109 109) u120 120)
  have u4 := (R u36 (R u20 (R u12 Z161 12) 20) 36)
  have u41 := (R u57 (R u45 (R u43 Z2095 43) 45) 57)
  have u44 := (R u43 (R u36 (R u12 Z2251 12) 36) 43)
  have u58 := (R u62 (R u57 (R u26 Z2972 26) 57) 62)
  have u61 := (R u62 (R u57 (R u45 Z3130 45) 57) 62)
  have good : Claims4 f s16964 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R Z6972 u28 28),(R u1 Z5 1),(R u1 Z5 1)⟩,(R Z1495 u94 94),(R u20 Z2675 20),Z5292⟩,⟨⟨(R u71 Z366 71),(R (R Z7763 u28 28) u44 44),(R u71 Z366 71),(R u71 Z366 71)⟩,(R (R (R Z1816 u67 67) u100 100) u107 107),(R u121 Z2956 121),(R (R Z5635 u56 56) u120 120)⟩,⟨(R u80 Z804 80),(R (R Z2079 u100 100) u120 120),(R u126 Z3302 126),Z6168⟩,⟨Z1088,(R u80 Z2489 80),Z3830,(R (R Z6727 u4 4) u44 44)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z7130 u28 28),(R u65 Z62 65),(R u65 Z62 65)⟩,Z1603,(R Z2741 u61 61),(R (R Z5433 u27 27) u91 91)⟩,⟨(R u26 Z459 26),(R (R Z1923 u69 69) u109 109),(R u57 Z3029 57),Z5752⟩,⟨(R u65 Z854 65),(R Z2185 u110 110),Z3390,Z6292⟩,⟨(R u7 Z1139 7),(R u121 Z2547 121),Z3877,(R (R Z6802 u4 4) u44 44)⟩⟩,⟨⟨⟨Z247,Z7520,Z247,Z247⟩,(R u65 Z1689 65),(R u126 Z2803 126),(R (R Z5469 u27 27) u91 91)⟩,⟨(R (R Z647 u69 69) u109 109),Z1969,Z3115,(R (R Z5867 u56 56) u120 120)⟩,⟨(R (R Z943 u3 3) u27 27),(R (R u45 (R Z2318 u41 41) 45) u61 61),Z3568,Z6460⟩,⟨Z1182,Z2605,(R (R Z4964 u27 27) u91 91),(R (R Z6839 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u7 (R (R Z317 u3 3) u5 5) 7),(R Z7694 u28 28),(R u7 (R (R Z317 u3 3) u5 5) 7),(R u7 (R (R Z317 u3 3) u5 5) 7)⟩,Z1744,(R Z2872 u120 120),(R (R Z5504 u27 27) u91 91)⟩,⟨(R u7 Z722 7),(R u71 Z2013 71),(R (R Z3232 u61 61) u64 64),(R Z6008 u4 4)⟩,⟨Z1053,(R u45 (R u43 Z2413 43) 45),Z3715,Z6584⟩,⟨(R (R (R (R u26 Z1310 26) u28 28) u30 30) u58 58),Z2647,(R (R Z5218 u27 27) u91 91),(R Z6864 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z6992 u28 28),(R u65 Z21 65),(R u65 Z21 65)⟩,Z1553,(R u36 (R u20 Z2682 20) 36),(R (R Z5304 u56 56) u120 120)⟩,⟨⟨(R u71 Z370 71),(R Z7808 u44 44),(R u71 Z370 71),(R u71 Z370 71)⟩,(R u36 Z1824 36),(R u121 Z2960 121),Z5710⟩,⟨(R u80 Z808 80),(R u121 Z2117 121),Z3319,Z6224⟩,⟨Z1108,(R u80 Z2499 80),Z3859,(R (R Z6744 u4 4) u44 44)⟩⟩,⟨⟨⟨(R u65 Z66 65),Z7156,(R u65 Z66 65),(R u65 Z66 65)⟩,(R (R (R Z1628 u28 28) u30 30) u64 64),Z2766,(R (R (R (R Z5440 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R (R Z489 u76 76) u90 90),Z1931,(R u121 Z3055 121),(R (R Z5783 u56 56) u120 120)⟩,⟨(R u26 (R u20 Z875 20) 26),(R u43 Z2207 43),Z3447,Z6368⟩,⟨(R u7 Z1148 7),Z2556,Z3881,(R Z6811 u4 4)⟩⟩,⟨⟨⟨Z287,(R Z7530 u28 28),Z287,Z287⟩,(R u65 Z1698 65),(R u126 Z2816 126),(R (R Z5489 u27 27) u91 91)⟩,⟨Z652,(R Z1975 u110 110),Z3120,(R Z5956 u4 4)⟩,⟨(R (R (R Z967 u67 67) u84 84) u91 91),(R u62 (R u45 Z2356 45) 62),Z3615,Z6492⟩,⟨Z1222,Z2611,Z5010,(R (R Z6843 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 Z330 71),(R Z7738 u28 28),(R u71 Z330 71),(R u71 Z330 71)⟩,Z1757,(R Z2876 u120 120),(R (R Z5508 u27 27) u91 91)⟩,⟨(R u80 (R u71 Z739 71) 80),(R u71 Z2021 71),Z3246,(R Z6024 u4 4)⟩,⟨Z1062,(R (R Z2448 u107 107) u109 109),Z3739,Z6636⟩,⟨(R (R (R (R Z1441 u76 76) u84 84) u90 90) u91 91),Z2656,Z5224,(R Z6868 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z6998 u28 28),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1583,(R (R (R Z2715 u84 84) u100 100) u120 120),(R (R Z5420 u27 27) u91 91)⟩,⟨(R u65 Z421 65),(R u45 Z1879 45),(R u121 Z2964 121),Z5716⟩,⟨(R u1 Z823 1),(R (R (R Z2159 u41 41) u44 44) u58 58),Z3341,Z6252⟩,⟨Z1121,(R u57 Z2509 57),Z3863,(R (R Z6769 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z7353 u28 28),(R u65 Z70 65),(R u65 Z70 65)⟩,(R u80 Z1638 80),Z2771,(R (R Z5457 u27 27) u91 91)⟩,⟨(R (R (R (R Z544 u67 67) u76 76) u91 91) u107 107),Z1951,(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R Z5844 u56 56) u120 120)⟩,⟨Z897,(R (R (R Z2290 u76 76) u100 100) u107 107),Z3512,Z6404⟩,⟨(R u71 Z1163 71),(R Z2582 u58 58),(R (R Z4922 u27 27) u91 91),(R Z6817 u4 4)⟩⟩,⟨⟨⟨Z291,(R Z7590 u28 28),Z291,Z291⟩,(R u65 Z1704 65),Z2836,(R (R Z5493 u27 27) u91 91)⟩,⟨(R u80 Z679 80),(R u7 Z1987 7),(R u126 (R u121 Z3157 121) 126),(R Z5976 u4 4)⟩,⟨(R u20 Z974 20),(R u62 Z2364 62),Z3653,Z6524⟩,⟨(R (R Z1233 u84 84) u120 120),Z2623,Z5047,(R (R Z6847 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u7 Z337 7),(R Z7746 u28 28),(R u7 Z337 7),(R u7 Z337 7)⟩,(R Z1761 u100 100),(R u57 Z2946 57),(R (R Z5569 u56 56) u120 120)⟩,⟨(R u71 Z746 71),(R u36 Z2031 36),Z3258,Z6056⟩,⟨(R Z1072 u69 69),(R Z2452 u107 107),Z3762,Z6664⟩,⟨(R (R (R Z1445 u76 76) u84 84) u91 91),Z2661,Z5234,(R Z6875 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z7093,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1595,Z2722,(R (R (R (R Z5428 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u65 Z431 65),(R (R Z1919 u69 69) u109 109),Z3018,(R (R Z5744 u56 56) u120 120)⟩,⟨(R u65 Z847 65),Z2164,Z3378,Z6268⟩,⟨(R Z1127 u94 94),(R u121 Z2538 121),Z3873,(R Z6793 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z189 u67 67) u76 76) u100 100),(R Z7508 u44 44),(R (R (R Z189 u67 67) u76 76) u100 100),(R (R (R Z189 u67 67) u76 76) u100 100)⟩,Z1650,(R u62 Z2781 62),(R (R Z5462 u27 27) u91 91)⟩,⟨(R Z620 u5 5),Z1960,Z3104,(R (R Z5857 u56 56) u120 120)⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z2294 u76 76) u100 100),Z3550,Z6428⟩,⟨(R u71 Z1171 71),Z2589,(R (R Z4952 u27 27) u91 91),(R (R Z6829 u4 4) u28 28)⟩⟩,⟨⟨⟨(R Z295 u69 69),(R Z7633 u28 28),(R Z295 u69 69),(R Z295 u69 69)⟩,(R u36 Z1724 36),Z2865,(R (R Z5499 u27 27) u91 91)⟩,⟨(R (R Z703 u94 94) u110 110),(R u7 Z1996 7),(R u126 Z3201 126),(R (R Z5992 u4 4) u28 28)⟩,⟨Z1023,Z2401,Z3708,(R Z6568 u28 28)⟩,⟨(R u121 Z1279 121),Z2643,(R (R Z5209 u27 27) u91 91),(R Z6858 u4 4)⟩⟩,⟨⟨⟨(R u80 (R u71 Z362 71) 80),(R Z7754 u28 28),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,(R u43 (R u36 Z1767 36) 43),(R u121 Z2952 121),Z5583⟩,⟨(R u80 Z794 80),Z2058,Z3263,Z6100⟩,⟨Z1076,(R (R (R Z2477 u16 16) u44 44) u64 64),Z3782,Z6708⟩,⟨(R (R Z1472 u30 30) u61 61),Z2665,Z5266,(R Z6883 u4 4)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z6980,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1496 u94 94),(R u36 (R u20 Z2676 20) 36),(R (R Z5300 u56 56) u120 120)⟩,⟨⟨(R u71 Z367 71),(R (R Z7764 u28 28) u44 44),(R u71 Z367 71),(R u71 Z367 71)⟩,(R (R Z1817 u67 67) u107 107),(R u121 Z2957 121),(R (R Z5640 u56 56) u120 120)⟩,⟨(R u80 (R Z805 u76 76) 80),(R Z2080 u120 120),(R u126 Z3303 126),Z6172⟩,⟨(R Z1101 u30 30),(R u80 Z2490 80),Z3833,(R Z6734 u4 4)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z7132 u28 28),(R u65 Z63 65),(R u65 Z63 65)⟩,(R Z1604 u91 91),Z2748,(R (R Z5437 u27 27) u91 91)⟩,⟨Z473,Z1924,(R u57 (R u43 Z3030 43) 57),(R (R Z5771 u56 56) u120 120)⟩,⟨(R u65 Z856 65),Z2186,Z3437,Z6352⟩,⟨(R u7 Z1141 7),(R u121 Z2548 121),Z3878,(R Z6804 u4 4)⟩⟩,⟨⟨⟨Z267,(R Z7524 u28 28),Z267,Z267⟩,(R u65 Z1692 65),(R u126 Z2806 126),(R (R (R (R Z5470 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R (R Z649 u69 69) u109 109),(R Z1971 u110 110),Z3117,(R (R Z5869 u56 56) u120 120)⟩,⟨Z956,(R (R u45 (R Z2320 u41 41) 45) u61 61),Z3569,Z6468⟩,⟨(R u20 Z1193 20),Z2607,(R (R Z4965 u27 27) u91 91),(R (R Z6840 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 Z320 71),(R Z7695 u28 28),(R u71 Z320 71),(R u71 Z320 71)⟩,Z1746,(R Z2873 u120 120),(R (R Z5505 u27 27) u91 91)⟩,⟨(R u7 Z725 7),(R u71 Z2016 71),(R (R Z3233 u61 61) u64 64),(R Z6012 u4 4)⟩,⟨Z1056,(R u45 Z2415 45),Z3719,Z6592⟩,⟨(R (R (R (R u26 Z1311 26) u28 28) u30 30) u58 58),Z2648,(R (R (R (R Z5219 u27 27) u56 56) u91 91) u120 120),(R (R Z6865 u4 4) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z6993 u28 28),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1557,(R u36 (R u20 Z2686 20) 36),(R (R Z5307 u56 56) u120 120)⟩,⟨(R u1 Z389 1),(R u36 Z1830 36),(R u121 Z2961 121),Z5711⟩,⟨(R u80 (R Z809 u76 76) 80),(R u121 Z2119 121),Z3326,Z6240⟩,⟨Z1109,(R u80 Z2500 80),Z3860,(R Z6746 u4 4)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z7165,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R (R (R Z1629 u16 16) u28 28) u30 30) u64 64),Z2767,(R (R Z5441 u27 27) u91 91)⟩,⟨(R (R Z490 u76 76) u90 90),Z1937,(R (R Z3069 u91 91) u107 107),(R (R Z5787 u56 56) u120 120)⟩,⟨(R u20 Z877 20),(R (R u43 (R Z2210 u41 41) 43) u44 44),Z3451,Z6380⟩,⟨(R u7 Z1149 7),Z2560,Z3882,(R (R Z6814 u4 4) u44 44)⟩⟩,⟨⟨⟨Z288,(R Z7535 u44 44),Z288,Z288⟩,(R u65 Z1700 65),(R u126 Z2818 126),(R (R Z5490 u27 27) u91 91)⟩,⟨Z657,(R Z1976 u110 110),Z3123,(R Z5960 u4 4)⟩,⟨(R (R (R Z968 u67 67) u84 84) u91 91),(R u62 (R u45 Z2358 45) 62),Z3616,(R Z6496 u28 28)⟩,⟨(R Z1229 u84 84),Z2612,Z5015,(R (R (R Z6844 u4 4) u28 28) u44 44)⟩⟩,⟨⟨⟨(R u71 Z331 71),(R Z7740 u28 28),(R u71 Z331 71),(R u71 Z331 71)⟩,Z1758,Z2877,Z5517⟩,⟨(R u80 (R u71 Z740 71) 80),(R u71 Z2022 71),Z3247,(R Z6028 u4 4)⟩,⟨Z1064,(R (R Z2449 u107 107) u109 109),Z3756,Z6644⟩,⟨(R (R (R Z1442 u84 84) u90 90) u91 91),Z2658,Z5229,(R Z6869 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z7087,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1588,(R (R (R Z2717 u84 84) u100 100) u120 120),(R (R Z5425 u27 27) u91 91)⟩,⟨(R u65 Z422 65),(R u45 Z1885 45),(R u126 (R u121 Z2992 121) 126),(R (R Z5735 u56 56) u120 120)⟩,⟨(R u65 Z840 65),(R (R (R Z2160 u41 41) u44 44) u58 58),Z3372,(R Z6256 u28 28)⟩,⟨(R Z1123 u94 94),(R u57 Z2512 57),Z3864,(R Z6771 u4 4)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z7359 u28 28),(R u65 Z71 65),(R u65 Z71 65)⟩,(R u80 Z1640 80),Z2772,(R (R Z5458 u27 27) u91 91)⟩,⟨(R (R (R (R u12 (R Z572 u4 4) 12) u16 16) u28 28) u44 44),Z1953,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R Z5850 u56 56) u120 120)⟩,⟨Z909,(R (R Z2291 u76 76) u107 107),Z3519,Z6408⟩,⟨(R u71 Z1165 71),(R Z2584 u58 58),Z4926,(R Z6818 u4 4)⟩⟩,⟨⟨⟨Z292,(R Z7594 u28 28),Z292,Z292⟩,Z1706,Z2862,(R (R Z5495 u27 27) u91 91)⟩,⟨(R u80 Z680 80),(R u7 Z1990 7),(R u62 Z3191 62),(R Z5980 u4 4)⟩,⟨(R u20 Z977 20),(R u62 Z2365 62),Z3656,Z6532⟩,⟨(R (R Z1234 u84 84) u120 120),Z2632,(R (R Z5054 u56 56) u120 120),(R Z6854 u4 4)⟩⟩,⟨⟨⟨(R u7 Z338 7),(R Z7751 u28 28),(R u7 Z338 7),(R u7 Z338 7)⟩,(R Z1762 u100 100),(R (R (R u57 (R Z2948 u41 41) 57) u58 58) u61 61),Z5577⟩,⟨(R u71 Z751 71),(R u36 Z2041 36),Z3259,Z6068⟩,⟨(R Z1073 u69 69),(R (R Z2453 u107 107) u109 109),Z3763,Z6672⟩,⟨(R (R (R Z1446 u76 76) u84 84) u90 90),Z2662,Z5236,(R Z6876 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z41 1),(R Z7103 u44 44),(R u1 Z41 1),(R u1 Z41 1)⟩,(R Z1600 u91 91),Z2731,(R (R Z5429 u27 27) u91 91)⟩,⟨Z440,(R Z1920 u69 69),(R u57 Z3019 57),(R (R Z5747 u56 56) u120 120)⟩,⟨(R u65 Z849 65),Z2166,Z3382,Z6272⟩,⟨(R Z1128 u94 94),(R u121 Z2541 121),Z3874,(R Z6794 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z190 u67 67) u84 84) u100 100),Z7510,(R (R (R Z190 u67 67) u84 84) u100 100),(R (R (R Z190 u67 67) u84 84) u100 100)⟩,(R u80 Z1651 80),(R u62 Z2789 62),(R (R Z5463 u27 27) u91 91)⟩,⟨Z628,Z1962,Z3105,(R (R Z5860 u56 56) u120 120)⟩,⟨(R Z915 u90 90),(R u45 Z2304 45),Z3563,Z6440⟩,⟨(R u71 Z1172 71),Z2598,(R (R Z4953 u27 27) u91 91),(R (R Z6835 u4 4) u44 44)⟩⟩,⟨⟨⟨(R Z296 u69 69),Z7641,(R Z296 u69 69),(R Z296 u69 69)⟩,(R u36 Z1726 36),Z2866,(R (R (R (R Z5500 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z705,(R u71 Z2007 71),(R u126 (R (R Z3210 u94 94) u110 110) 126),(R Z5996 u4 4)⟩,⟨(R Z1044 u5 5),(R u45 (R u43 Z2402 43) 45),Z3710,Z6572⟩,⟨(R u121 Z1280 121),Z2644,(R (R Z5211 u27 27) u91 91),(R (R Z6859 u4 4) u44 44)⟩⟩,⟨⟨⟨(R u71 Z363 71),(R (R Z7759 u28 28) u44 44),(R u71 Z363 71),(R u71 Z363 71)⟩,(R u43 (R u36 Z1773 36) 43),(R u121 Z2953 121),(R (R Z5584 u56 56) u120 120)⟩,⟨(R u80 Z798 80),Z2071,(R u126 Z3291 126),Z6116⟩,⟨Z1077,(R (R Z2478 u16 16) u64 64),Z3801,(R Z6717 u4 4)⟩,⟨Z1485,Z2666,Z5271,(R Z6949 u28 28)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z6982 u28 28),(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1497 u94 94),(R u36 Z2680 36),Z5301⟩,⟨⟨(R u80 (R u71 Z368 71) 80),(R Z7766 u28 28),(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,(R u36 Z1819 36),(R u121 Z2958 121),(R (R Z5650 u56 56) u120 120)⟩,⟨(R u80 (R Z806 u76 76) 80),(R (R Z2081 u100 100) u120 120),(R u126 Z3306 126),Z6188⟩,⟨Z1103,Z2497,Z3835,(R (R Z6738 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z7133 u28 28) u44 44),(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1605 u91 91),Z2749,(R (R Z5438 u27 27) u91 91)⟩,⟨Z484,Z1925,(R u121 Z3045 121),(R (R Z5776 u56 56) u120 120)⟩,⟨Z859,(R Z2187 u110 110),Z3443,Z6356⟩,⟨(R u7 Z1143 7),(R u121 Z2550 121),Z3879,(R Z6807 u4 4)⟩⟩,⟨⟨⟨(R Z268 u5 5),(R Z7528 u28 28),(R Z268 u5 5),(R Z268 u5 5)⟩,(R u65 Z1694 65),(R u126 Z2807 126),(R (R Z5471 u27 27) u91 91)⟩,⟨(R (R Z650 u69 69) u109 109),(R Z1972 u110 110),Z3118,(R (R Z5870 u56 56) u120 120)⟩,⟨(R (R (R Z964 u67 67) u84 84) u91 91),(R u62 (R u45 Z2351 45) 62),Z3570,Z6472⟩,⟨(R Z1206 u56 56),Z2608,Z5002,(R (R Z6841 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 Z321 71),(R Z7733 u28 28),(R u71 Z321 71),(R u71 Z321 71)⟩,Z1755,(R Z2874 u120 120),(R (R (R (R Z5506 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u80 (R u71 Z733 71) 80),(R u71 Z2018 71),(R (R Z3234 u61 61) u64 64),(R (R Z6016 u4 4) u44 44)⟩,⟨Z1058,Z2435,Z3733,Z6600⟩,⟨(R (R (R u26 Z1312 26) u28 28) u58 58),Z2649,(R (R Z5220 u27 27) u91 91),(R Z6866 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z6995 u28 28),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1581,Z2694,(R (R Z5310 u56 56) u120 120)⟩,⟨(R u1 Z392 1),(R (R u36 Z1839 36) u44 44),(R u121 Z2962 121),(R (R Z5714 u56 56) u120 120)⟩,⟨(R u80 (R Z810 u76 76) 80),(R (R Z2131 u107 107) u109 109),Z3328,Z6244⟩,⟨Z1114,(R Z2501 u110 110),Z3861,(R (R Z6754 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z7167 u44 44),(R u65 Z68 65),(R u65 Z68 65)⟩,(R (R (R (R Z1632 u16 16) u28 28) u30 30) u64 64),Z2769,(R (R Z5442 u27 27) u91 91)⟩,⟨(R (R Z492 u76 76) u90 90),Z1940,Z3071,Z5838⟩,⟨(R u26 (R u20 Z879 20) 26),Z2280,Z3454,Z6384⟩,⟨(R u71 Z1158 71),Z2579,Z3883,(R Z6815 u4 4)⟩⟩,⟨⟨⟨Z289,(R Z7578 u28 28),Z289,Z289⟩,(R u65 Z1701 65),(R Z2821 u120 120),(R (R (R (R Z5491 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R (R Z675 u16 16) u30 30),(R u7 Z1981 7),(R u126 (R u121 Z3151 121) 126),(R Z5964 u4 4)⟩,⟨(R (R Z969 u67 67) u91 91),(R u62 Z2360 62),Z3619,Z6500⟩,⟨(R (R Z1230 u84 84) u120 120),Z2619,(R (R Z5018 u56 56) u120 120),(R (R Z6845 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 Z332 71),(R Z7742 u28 28),(R u71 Z332 71),(R u71 Z332 71)⟩,(R Z1759 u100 100),(R u57 Z2939 57),(R (R Z5539 u56 56) u120 120)⟩,⟨(R u71 Z742 71),(R u71 Z2023 71),Z3254,Z6040⟩,⟨Z1067,(R (R Z2450 u107 107) u109 109),Z3759,Z6652⟩,⟨(R (R (R Z1443 u76 76) u90 90) u91 91),Z2659,Z5231,(R Z6872 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z7090,(R (R (R u65 Z34 65) u67 67) u69 69),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,Z1589,(R (R (R Z2718 u84 84) u100 100) u120 120),(R (R Z5426 u27 27) u91 91)⟩,⟨(R u65 Z424 65),Z1900,(R u126 (R u121 Z2996 121) 126),Z5736⟩,⟨(R u65 Z843 65),(R (R Z2161 u41 41) u58 58),Z3373,Z6260⟩,⟨(R Z1124 u94 94),(R u57 Z2518 57),Z3866,(R Z6774 u4 4)⟩⟩,⟨⟨⟨Z87,(R Z7491 u28 28),Z87,Z87⟩,(R u80 Z1642 80),(R u62 Z2777 62),(R (R Z5459 u27 27) u91 91)⟩,⟨Z599,Z1954,(R (R (R (R Z3097 u28 28) u44 44) u58 58) u64 64),(R (R Z5851 u56 56) u120 120)⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z2292 u76 76) u100 100) u107 107),Z3524,(R Z6412 u28 28)⟩,⟨(R u71 Z1167 71),(R Z2585 u58 58),Z4927,(R (R Z6819 u4 4) u28 28)⟩⟩,⟨⟨⟨Z293,(R Z7595 u28 28),Z293,Z293⟩,Z1712,Z2863,(R (R (R (R Z5496 u27 27) u56 56) u91 91) u120 120)⟩,⟨Z683,(R u7 Z1992 7),(R (R u62 (R (R (R Z3194 u30 30) u58 58) u61 61) 62) u64 64),(R Z5984 u4 4)⟩,⟨(R u20 Z983 20),(R u62 Z2367 62),Z3675,(R Z6536 u28 28)⟩,⟨Z1235,Z2640,(R (R Z5055 u56 56) u120 120),(R Z6856 u4 4)⟩⟩,⟨⟨⟨(R u7 Z344 7),(R Z7752 u28 28),(R u7 Z344 7),(R u7 Z344 7)⟩,(R Z1764 u100 100),(R u121 Z2949 121),(R (R Z5578 u56 56) u120 120)⟩,⟨(R u80 Z787 80),(R u36 Z2048 36),Z3260,Z6080⟩,⟨(R Z1074 u69 69),Z2454,Z3776,Z6680⟩,⟨Z1459,Z2663,Z5258,(R (R Z6879 u4 4) u44 44)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),(R Z7124 u44 44),(R u1 Z42 1),(R u1 Z42 1)⟩,(R Z1601 u91 91),Z2735,(R (R Z5430 u27 27) u91 91)⟩,⟨(R u26 (R u12 Z452 12) 26),(R (R Z1921 u69 69) u109 109),(R u57 Z3020 57),(R (R Z5750 u56 56) u120 120)⟩,⟨(R u65 Z851 65),Z2177,Z3384,Z6276⟩,⟨(R u7 Z1132 7),(R u121 Z2542 121),Z3875,(R Z6795 u4 4)⟩⟩,⟨⟨⟨(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R Z7512 u28 28),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100),(R (R (R (R Z192 u67 67) u76 76) u84 84) u100 100)⟩,(R u80 Z1652 80),(R u62 Z2790 62),(R (R Z5466 u27 27) u91 91)⟩,⟨Z631,Z1963,Z3107,(R (R Z5861 u56 56) u120 120)⟩,⟨(R (R Z916 u84 84) u90 90),(R u45 Z2310 45),Z3564,Z6448⟩,⟨(R u71 Z1174 71),Z2599,(R (R Z4955 u27 27) u91 91),(R Z6836 u4 4)⟩⟩,⟨⟨⟨(R Z297 u69 69),(R Z7649 u28 28),(R Z297 u69 69),(R Z297 u69 69)⟩,Z1729,Z2868,(R (R Z5502 u27 27) u91 91)⟩,⟨(R u7 Z719 7),(R u71 Z2010 71),Z3229,(R Z6000 u4 4)⟩,⟨(R Z1049 u5 5),(R u45 Z2404 45),Z3712,Z6576⟩,⟨(R (R Z1282 u90 90) u91 91),Z2645,(R (R Z5215 u27 27) u91 91),(R Z6860 u4 4)⟩⟩,⟨⟨⟨(R u71 Z364 71),(R Z7760 u28 28),(R u71 Z364 71),(R u71 Z364 71)⟩,(R (R (R Z1813 u67 67) u100 100) u107 107),(R u121 Z2954 121),(R (R Z5585 u56 56) u120 120)⟩,⟨(R u80 Z799 80),(R (R Z2077 u100 100) u120 120),(R u126 Z3293 126),(R Z6130 u28 28)⟩,⟨Z1079,(R (R (R Z2480 u16 16) u44 44) u64 64),Z3806,(R Z6719 u4 4)⟩,⟨Z1487,Z2668,Z5272,(R Z6955 u44 44)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u3 3) u5 5),Z6990,(R (R (R u1 Z18 1) u3 3) u5 5),(R (R (R u1 Z18 1) u3 3) u5 5)⟩,(R Z1498 u94 94),(R u20 Z2681 20),Z5302⟩,⟨⟨(R u80 (R u71 Z369 71) 80),(R Z7768 u28 28),(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,(R u36 Z1821 36),(R u121 Z2959 121),(R (R Z5651 u56 56) u120 120)⟩,⟨(R u80 (R Z807 u76 76) 80),(R (R Z2082 u100 100) u120 120),(R Z3315 u120 120),Z6212⟩,⟨Z1105,(R u80 Z2498 80),Z3858,(R Z6741 u4 4)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z7153,(R u65 Z65 65),(R u65 Z65 65)⟩,Z1606,Z2761,(R (R Z5439 u27 27) u91 91)⟩,⟨(R (R Z487 u76 76) u90 90),Z1928,(R u121 Z3046 121),(R (R Z5780 u56 56) u120 120)⟩,⟨Z864,(R Z2188 u110 110),Z3446,(R Z6364 u28 28)⟩,⟨(R u7 Z1146 7),(R u121 Z2551 121),Z3880,(R (R Z6808 u4 4) u28 28)⟩⟩,⟨⟨⟨(R Z270 u5 5),(R Z7529 u28 28),(R Z270 u5 5),(R Z270 u5 5)⟩,(R u65 Z1695 65),(R u126 Z2815 126),(R (R Z5472 u27 27) u91 91)⟩,⟨(R (R Z651 u69 69) u109 109),(R Z1974 u110 110),Z3119,(R (R Z5872 u56 56) u120 120)⟩,⟨(R (R Z966 u67 67) u84 84),(R u62 (R u45 Z2354 45) 62),Z3591,Z6484⟩,⟨Z1210,Z2610,(R (R Z5009 u56 56) u120 120),(R (R Z6842 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 Z322 71),(R Z7736 u28 28),(R u71 Z322 71),(R u71 Z322 71)⟩,Z1756,(R Z2875 u120 120),(R (R (R (R Z5507 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u80 (R u71 Z736 71) 80),(R u71 Z2019 71),Z3244,(R Z6020 u4 4)⟩,⟨Z1060,Z2437,Z3735,Z6632⟩,⟨(R (R (R (R u26 Z1314 26) u28 28) u30 30) u58 58),Z2655,(R (R Z5221 u27 27) u91 91),(R Z6867 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z6996 u28 28),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1582,(R (R Z2714 u84 84) u120 120),(R (R Z5311 u56 56) u120 120)⟩,⟨(R u65 Z418 65),Z1871,(R u121 Z2963 121),Z5715⟩,⟨(R u1 Z814 1),(R (R (R Z2157 u41 41) u44 44) u58 58),Z3337,Z6248⟩,⟨Z1118,Z2507,Z3862,(R Z6762 u4 4)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z7316 u44 44),(R u65 Z69 65),(R u65 Z69 65)⟩,Z1637,Z2770,(R (R Z5454 u27 27) u91 91)⟩,⟨(R (R (R Z541 u67 67) u76 76) u107 107),Z1945,(R (R (R Z3092 u44 44) u58 58) u64 64),(R (R Z5840 u56 56) u120 120)⟩,⟨(R u26 Z882 26),(R (R Z2289 u100 100) u107 107),Z3505,Z6400⟩,⟨(R u71 Z1161 71),(R Z2581 u58 58),Z3885,(R Z6816 u4 4)⟩⟩,⟨⟨⟨Z290,(R Z7588 u28 28),Z290,Z290⟩,(R u65 Z1703 65),Z2825,(R (R Z5492 u27 27) u91 91)⟩,⟨(R (R Z676 u16 16) u30 30),(R u7 Z1984 7),(R u126 (R u121 Z3155 121) 126),(R Z5968 u4 4)⟩,⟨(R u20 Z971 20),(R u62 Z2362 62),Z3620,Z6512⟩,⟨(R (R Z1231 u84 84) u120 120),Z2620,(R (R Z5039 u56 56) u120 120),(R (R Z6846 u4 4) u28 28)⟩⟩,⟨⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),(R Z7743 u28 28),(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,(R Z1760 u100 100),(R u57 Z2941 57),(R (R Z5548 u56 56) u120 120)⟩,⟨(R u71 Z745 71),Z2030,Z3255,Z6048⟩,⟨(R Z1070 u69 69),(R Z2451 u109 109),Z3760,Z6656⟩,⟨(R (R (R (R Z1444 u76 76) u84 84) u90 90) u91 91),Z2660,(R (R Z5232 u56 56) u120 120),(R (R Z6874 u4 4) u44 44)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z7091 u44 44),Z35,Z35⟩,Z1594,Z2719,(R (R Z5427 u27 27) u91 91)⟩,⟨(R u65 Z430 65),Z1903,(R u126 (R u121 Z2997 121) 126),Z5737⟩,⟨(R u65 Z845 65),(R (R Z2162 u44 44) u58 58),Z3376,Z6264⟩,⟨(R Z1126 u94 94),(R u121 Z2535 121),Z3868,(R Z6777 u4 4)⟩⟩,⟨⟨⟨(R (R (R Z188 u67 67) u76 76) u84 84),(R Z7502 u28 28),(R (R (R Z188 u67 67) u76 76) u84 84),(R (R (R Z188 u67 67) u76 76) u84 84)⟩,(R u80 Z1649 80),(R u62 Z2780 62),(R (R (R (R Z5461 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u45 Z609 45),Z1957,Z3103,(R (R Z5854 u56 56) u120 120)⟩,⟨(R (R Z912 u84 84) u90 90),(R (R (R Z2293 u76 76) u100 100) u107 107),Z3531,Z6416⟩,⟨(R u71 Z1169 71),(R Z2586 u58 58),(R (R Z4934 u56 56) u120 120),(R Z6827 u4 4)⟩⟩,⟨⟨⟨(R Z294 u69 69),(R Z7596 u28 28),(R Z294 u69 69),(R Z294 u69 69)⟩,(R u36 Z1723 36),Z2864,(R (R Z5498 u27 27) u91 91)⟩,⟨(R u80 Z689 80),(R u7 Z1993 7),(R u126 Z3197 126),(R Z5988 u4 4)⟩,⟨(R (R u20 (R Z994 u4 4) 20) u28 28),(R u62 Z2368 62),Z3696,(R Z6562 u28 28)⟩,⟨(R u57 (R u26 Z1242 26) 57),Z2642,(R (R Z5208 u27 27) u91 91),(R Z6857 u4 4)⟩⟩,⟨⟨⟨(R u71 Z361 71),(R Z7753 u28 28),(R u71 Z361 71),(R u71 Z361 71)⟩,Z1765,(R u121 Z2950 121),(R (R Z5581 u56 56) u120 120)⟩,⟨(R u80 Z788 80),(R Z2054 u56 56),Z3261,Z6092⟩,⟨(R Z1075 u69 69),(R (R Z2475 u44 44) u64 64),Z3780,Z6688⟩,⟨Z1461,Z2664,(R (R Z5265 u56 56) u120 120),(R Z6881 u4 4)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),(R Z7129 u28 28),(R u1 Z43 1),(R u1 Z43 1)⟩,(R Z1602 u91 91),(R Z2740 u61 61),(R (R Z5432 u27 27) u91 91)⟩,⟨(R u26 (R u12 Z456 12) 26),(R (R Z1922 u69 69) u109 109),(R u57 (R u43 Z3021 43) 57),(R (R Z5751 u56 56) u120 120)⟩,⟨(R u65 Z853 65),(R Z2183 u110 110),Z3388,Z6284⟩,⟨(R u7 Z1137 7),(R u121 Z2544 121),Z3876,(R (R Z6796 u4 4) u28 28)⟩⟩,⟨⟨⟨(R (R (R Z193 u76 76) u84 84) u100 100),(R Z7518 u44 44),(R (R (R Z193 u76 76) u84 84) u100 100),(R (R (R Z193 u76 76) u84 84) u100 100)⟩,(R Z1654 u94 94),(R u62 Z2792 62),(R (R Z5467 u27 27) u91 91)⟩,⟨(R Z646 u69 69),Z1966,Z3114,(R (R Z5866 u56 56) u120 120)⟩,⟨Z917,(R (R u45 (R Z2316 u41 41) 45) u61 61),Z3566,Z6452⟩,⟨(R u71 Z1175 71),Z2602,(R (R (R (R Z4963 u27 27) u56 56) u91 91) u120 120),(R Z6837 u4 4)⟩⟩,⟨⟨⟨(R Z298 u69 69),(R (R Z7693 u28 28) u44 44),(R Z298 u69 69),(R Z298 u69 69)⟩,Z1743,Z2869,(R (R (R (R Z5503 u27 27) u56 56) u91 91) u120 120)⟩,⟨(R u7 Z720 7),(R u71 Z2012 71),Z3231,(R Z6004 u4 4)⟩,⟨Z1051,(R u43 Z2407 43),Z3713,Z6580⟩,⟨(R u26 Z1296 26),Z2646,(R (R Z5216 u27 27) u91 91),(R Z6861 u4 4)⟩⟩,⟨⟨⟨(R u80 (R u71 Z365 71) 80),(R Z7761 u28 28),(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,(R (R (R Z1815 u67 67) u100 100) u107 107),(R u121 Z2955 121),(R (R Z5614 u56 56) u120 120)⟩,⟨(R u80 Z800 80),(R Z2078 u100 100),(R u126 Z3294 126),Z6136⟩,⟨Z1082,(R u80 Z2487 80),Z3823,(R Z6720 u4 4)⟩,⟨Z1490,(R u20 Z2670 20),(R (R Z5274 u56 56) u120 120),Z6957⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16964 ok16964)
