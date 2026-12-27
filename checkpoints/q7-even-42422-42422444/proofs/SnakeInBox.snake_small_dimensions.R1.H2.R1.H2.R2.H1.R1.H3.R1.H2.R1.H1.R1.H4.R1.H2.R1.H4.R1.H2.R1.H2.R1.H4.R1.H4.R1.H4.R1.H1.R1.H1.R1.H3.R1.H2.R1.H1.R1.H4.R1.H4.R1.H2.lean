import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1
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
private def s44213 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 2105533) (lf 7453376403172240179226) (lf 57349)) (node (lf 2214846491) (lf 864790093830291508) (lf 2214846491) (lf 2214846491)) (node (lf 12953526455) (lf 8486313007608072929308) (lf 12953526455) (lf 12953526455)) (node (lf 186922681647124) (lf 8634031091878768312378) (lf 186922681647124) (lf 186922681647124))) (node (node (lf 1269899) (lf 3490077) (lf 1269899) (lf 1269899)) (node (lf 15235113123) (lf 963875879145439243) (lf 15235113123) (lf 15235113123)) (node (lf 12819325087) (lf 7379508371979579588652) (lf 12819325087) (lf 12819325087)) (node (lf 15101304989) (lf 8043744296414825070664) (lf 15101304989) (lf 15101304989))) (node (node (lf 11879587985) (lf 3293521) (lf 11879587985) (lf 11879587985)) (node (lf 90068884532267569981440010) (lf 1117012563684425818) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127008023060679) (lf 9150620983040286703660) (lf 127008023060679) (lf 127008023060679)) (node (lf 61029942616135) (lf 8486511197877514797142) (lf 61029942616135) (lf 61029942616135))) (node (node (lf 1677893641) (lf 954846693215076376) (lf 1677893641) (lf 1677893641)) (node (lf 62126769446959) (lf 837753101091291160) (lf 62126769446959) (lf 62126769446959)) (node (lf 14832771277) (lf 7379535399074901999670) (lf 14832771277) (lf 14832771277)) (node (lf 925741) (lf 828747003226963980) (lf 925741) (lf 925741)))) (node (node (node (lf 1597573) (lf 140753462083774) (lf 855785095410728998) (lf 1597573)) (node (lf 1318945) (lf 1116991672963498036) (lf 1318945) (lf 1318945)) (node (lf 1531963) (lf 8633913981795782049820) (lf 1531963) (lf 1531963)) (node (lf 16577650887) (lf 1116994970223247418) (lf 16577650887) (lf 16577650887))) (node (node (lf 112711552835717) (lf 3326247) (lf 112711552835717) (lf 112711552835717)) (node (lf 12148121765) (lf 1008916274136809479) (lf 12148121765) (lf 12148121765)) (node (lf 141300197744801) (lf 7527109346167288709164) (lf 141300197744801) (lf 141300197744801)) (node (lf 123710025195679) (lf 9150639012831959007304) (lf 123710025195679) (lf 123710025195679))) (node (node (lf 29139004465171) (lf 3162463) (lf 29139004465171) (lf 29139004465171)) (node (lf 26941055131685) (lf 1117021358502264843) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729259986953) (lf 7379562419573154644020) (lf 57729259986953) (lf 57729259986953)) (node (lf 131407143526599) (lf 9150621008329054142554) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 85231410240267290920763402) (lf 837755296490422283) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 3959857203) (lf 8486403077401597247512) (lf 3959857203) (lf 3959857203)) (node (lf 14027448519) (lf 918834387058524214) (lf 14027448519) (lf 14027448519)) (node (lf 16040943791) (lf 909828289194442764) (lf 16040943791) (lf 16040943791)))) (node (node (node (lf 10000343173) (lf 3449251) (lf 1044949475108126800) (lf 10000343173)) (node (lf 123705863954589) (lf 1008906381418037302) (lf 123705863954589) (lf 123705863954589)) (node (lf 846779546229620890) (lf 7822338307344378200092) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 5704851481) (lf 8486457142587358347328) (lf 5704851481) (lf 5704851481))) (node (node (lf 647199) (lf 3522869) (lf 647199) (lf 647199)) (node (lf 11879637157) (lf 1117004865827602443) (lf 11879637157) (lf 11879637157)) (node (lf 1663171) (lf 8633977040986658373676) (lf 1663171) (lf 1663171)) (node (lf 1585320401457250336) (lf 9150566957436944203852) (lf 1585320401457250336) (lf 1585320401457250336))) (node (node (lf 117108525703317) (lf 3244399) (lf 117108525703317) (lf 117108525703317)) (node (lf 97318390243469) (lf 6862963498122637312024) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 9150485879449511854132) (lf 1663051) (lf 1663051)) (node (lf 66527500755017) (lf 5903651732698609958920) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 8043618171440365453450) (lf 1116978478823964700) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 169328347856916) (lf 954846691403137048) (lf 169328347856916) (lf 169328347856916)) (node (lf 101553901283135817486237712) (lf 8634058111277509328950) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023651) (lf 855785094202769428) (lf 2023651) (lf 2023651)))) (node (node (node (lf 9740205143286557491204) (lf 3211535) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 8265006124671624773784) (lf 981886979388424203) (lf 8265006124671624773784) (lf 8265006124671624773784)) (node (lf 35738356244511) (lf 8486466129995403804700) (lf 35738356244511) (lf 35738356244511)) (node (lf 121510733373595) (lf 1053947873438023744) (lf 121510733373595) (lf 121510733373595))) (node (node (lf 2214731789) (lf 3506497) (lf 2214731789) (lf 2214731789)) (node (lf 12416589961) (lf 1035945568885194763) (lf 12416589961) (lf 12416589961)) (node (lf 1745097) (lf 9150539918246993887276) (lf 1745097) (lf 1745097)) (node (lf 6913024067) (lf 8265123246295321624660) (lf 6913024067) (lf 6913024067))) (node (node (lf 14429659283) (lf 3187075) (lf 14429659283) (lf 14429659283)) (node (lf 4228243495) (lf 8264952076524132401176) (lf 4228243495) (lf 4228243495)) (node (lf 129207314768067) (lf 8634040095779488186420) (lf 129207314768067) (lf 129207314768067)) (node (lf 61030076604459) (lf 5903624713299868942348) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 103914386186389) (lf 981879286095626284) (lf 103914386186389) (lf 103914386186389)) (node (lf 1396180759832092722) (lf 9150593950447406153752) (lf 1396180759832092722) (lf 1396180759832092722)) (node (lf 1728595) (lf 7822320309438543102010) (lf 1728595) (lf 1728595)) (node (lf 16712130775) (lf 6494019610548032061466) (lf 16712130775) (lf 16712130775))))) (node (node (node (node (lf 548869) (lf 17249001695) (lf 855785095008075808) (lf 548869)) (node (lf 6375596059) (lf 954862082686615563) (lf 6375596059) (lf 6375596059)) (node (lf 16711622839) (lf 6863008536317934354460) (lf 16711622839) (lf 16711622839)) (node (lf 1761367) (lf 8634040099078023069754) (lf 1761367) (lf 1761367))) (node (node (lf 42334217805837) (lf 3244321) (lf 42334217805837) (lf 42334217805837)) (node (lf 1315075282931302404) (lf 1008911876090232843) (lf 1315075282931302404) (lf 1315075282931302404)) (node (lf 1581121) (lf 8486313016404165951532) (lf 1581121) (lf 1581121)) (node (lf 8265136760400524181660) (lf 963880278936961096) (lf 8265136760400524181660) (lf 8265136760400524181660))) (node (node (lf 1204243) (lf 3424597) (lf 1204243) (lf 1204243)) (node (lf 102815948431523) (lf 123152819290123) (lf 102815948431523) (lf 102815948431523)) (node (lf 127008023109831) (lf 6863008549512073887796) (lf 127008023109831) (lf 127008023109831)) (node (lf 61029808136231) (lf 8634112172065223917654) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 12416393365) (lf 1008889888743620632) (lf 12416393365) (lf 12416393365)) (node (lf 11216124835161333678096) (lf 7822284261949826400280) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1695823) (lf 7822284278442500816950) (lf 1695823) (lf 1695823)) (node (lf 62129856929871) (lf 8559982881516640485388) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 1335443) (lf 2105537) (lf 999900283486847014) (lf 1335443)) (node (lf 53328528777241) (lf 864791193341919286) (lf 53328528777241) (lf 53328528777241)) (node (lf 1414164371814629402) (lf 7822284264148849655836) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 8120885333) (lf 8043681241621995257920) (lf 8120885333) (lf 8120885333))) (node (node (lf 7527046280383705464964) (lf 3260715) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 10846928735012479320070) (lf 109960491827272) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 141300197695665) (lf 837764096207568940) (lf 141300197695665) (lf 141300197695665)) (node (lf 15101321375) (lf 8634031101774372962380) (lf 15101321375) (lf 15101321375))) (node (node (lf 29139004465157) (lf 3318163) (lf 29139004465157) (lf 29139004465157)) (node (lf 3020251173) (lf 6346382606463792283672) (lf 3020251173) (lf 3020251173)) (node (lf 7047028745) (lf 8265006135112823734324) (lf 7047028745) (lf 7047028745)) (node (lf 135805726941351) (lf 9150621011627589025888) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 102815008792731) (lf 900805696709787676) (lf 102815008792731) (lf 102815008792731)) (node (lf 12282405043) (lf 7822338305145354944536) (lf 12282405043) (lf 12282405043)) (node (lf 14966972619) (lf 8265096208204882935862) (lf 14966972619) (lf 14966972619)) (node (lf 62129856913489) (lf 5903651739295679725588) (lf 62129856913489) (lf 62129856913489)))) (node (node (node (lf 11074117765) (lf 3211529) (lf 11074117765) (lf 11074117765)) (node (lf 88521223381137) (lf 100064887177270) (lf 88521223381137) (lf 88521223381137)) (node (lf 12685107373) (lf 8633995046589074866204) (lf 12685107373) (lf 12685107373)) (node (lf 8120967193) (lf 8043744292016778559552) (lf 8120967193) (lf 8120967193))) (node (node (lf 1302673) (lf 3522871) (lf 1302673) (lf 1302673)) (node (lf 12416589991) (lf 981901273039798283) (lf 12416589991) (lf 12416589991)) (node (lf 14161600707) (lf 7896125292435443646508) (lf 14161600707) (lf 14161600707)) (node (lf 123710025113761) (lf 8634112166567665778764) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 99516339626117) (lf 3342703) (lf 99516339626117) (lf 99516339626117)) (node (lf 792728653582860428) (lf 7895981166252251250712) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 99740291179273090748661770) (lf 8265060178308352278580) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 15638257865) (lf 7010456377123196321800) (lf 15638257865) (lf 15638257865))) (node (node (lf 18143888236557) (lf 819749699509993516) (lf 18143888236557) (lf 18143888236557)) (node (lf 101716973740181) (lf 8486466127796380549144) (lf 101716973740181) (lf 101716973740181)) (node (lf 123709085573325) (lf 8634085132875273601078) (lf 123709085573325) (lf 123709085573325)) (node (lf 1859763) (lf 999900282278887444) (lf 1859763) (lf 1859763)))) (node (node (node (lf 13490004101) (lf 3326223) (lf 13490004101) (lf 13490004101)) (node (lf 1335331) (lf 1053944574500093963) (lf 1335331) (lf 1335331)) (node (lf 34638576148511) (lf 8265123215508996046876) (lf 34638576148511) (lf 34638576148511)) (node (lf 120410684874907) (lf 7896125307828606435400) (lf 120410684874907) (lf 120410684874907))) (node (node (lf 3288473609) (lf 3211591) (lf 3288473609) (lf 3288473609)) (node (lf 828759099600830600) (lf 117657073221718) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 1679493) (lf 963864885774172204) (lf 1679493) (lf 1679493)) (node (lf 1859779) (lf 8634085149367948017748) (lf 1859779) (lf 1859779))) (node (node (lf 12282224787) (lf 102263909990407) (lf 12282224787) (lf 12282224787)) (node (lf 11879702695) (lf 9150395792063801491480) (lf 11879702695) (lf 11879702695)) (node (lf 8634058123378647646346) (lf 8634058110177997701172) (lf 8634058123378647646346) (lf 8634058123378647646346)) (node (lf 131407411962027) (lf 6493920523659648335884) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 103914654638229) (lf 1035922481624170540) (lf 103914654638229) (lf 103914654638229)) (node (lf 12416639155) (lf 1116976278525575192) (lf 12416639155) (lf 12416639155)) (node (lf 14430150867) (lf 8633977048683239768122) (lf 14430150867) (lf 14430150867)) (node (lf 2023607) (lf 7453250302382673575962) (lf 2023607) (lf 2023607))))) (node (node (node (node (lf 548875) (lf 17248805055) (lf 999900283084193824) (lf 548875)) (node (lf 12819112095) (lf 981883684142137396) (lf 12819112095) (lf 12819112095)) (node (lf 136902151184565) (lf 8264961085922410414108) (lf 136902151184565) (lf 136902151184565)) (node (lf 52232641470535) (lf 9150566947541339553850) (lf 52232641470535) (lf 52232641470535))) (node (node (lf 81000834017453136398098442) (lf 3195173) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 11611185315) (lf 1053947873035026443) (lf 11611185315) (lf 11611185315)) (node (lf 175926222913568) (lf 6863008545114027376684) (lf 175926222913568) (lf 175926222913568)) (node (lf 105784551419033653416149022) (lf 9150566955237920948296) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 12013707411) (lf 3227993) (lf 12013707411) (lf 12013707411)) (node (lf 129205167055019) (lf 1053968763756265483) (lf 129205167055019) (lf 129205167055019)) (node (lf 1035945575865450695) (lf 8633895980591412068404) (lf 1035945575865450695) (lf 1035945575865450695)) (node (lf 128108608643271) (lf 9150639020528540401750) (lf 128108608643271) (lf 128108608643271))) (node (node (lf 88520954912905) (lf 83570400100363) (lf 88520954912905) (lf 88520954912905)) (node (lf 12953460911) (lf 8633941001194523066392) (lf 12953460911) (lf 12953460911)) (node (lf 7449747535) (lf 7896107283534492270646) (lf 7449747535) (lf 7449747535)) (node (lf 110620845065368920025317422) (lf 7453205258689818394636) (lf 110620845065368920025317422) (lf 110620845065368920025317422)))) (node (node (node (lf 1089541) (lf 3162371) (lf 855785095679164458) (lf 1089541)) (node (lf 53330676293657) (lf 918834388870463542) (lf 53330676293657) (lf 53330676293657)) (node (lf 105016045559963) (lf 864776897878818844) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510272537) (lf 9150485886046581620800) (lf 6510272537) (lf 6510272537))) (node (node (lf 253969) (lf 3244337) (lf 253969) (lf 253969)) (node (lf 12282290339) (lf 981896874993221643) (lf 12282290339) (lf 12282290339)) (node (lf 9445602264933595545760) (lf 864785693971841068) (lf 9445602264933595545760) (lf 9445602264933595545760)) (node (lf 14967038159) (lf 8486466156383682871372) (lf 14967038159) (lf 14967038159))) (node (node (lf 83418980840614172431630340) (lf 3514795) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288702989) (lf 7895909108658213191704) (lf 3288702989) (lf 3288702989)) (node (lf 128107132035271) (lf 7527172400960118521908) (lf 128107132035271) (lf 128107132035271)) (node (lf 9076870068535266394278) (lf 1053968764158951526) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 120409073885339) (lf 1008892087766876188) (lf 120409073885339) (lf 120409073885339)) (node (lf 12550856883) (lf 8633995044390051610648) (lf 12550856883) (lf 12550856883)) (node (lf 16040845519) (lf 9150539923744552026166) (lf 16040845519) (lf 16040845519)) (node (lf 7584161841) (lf 6051252713483388846100) (lf 7584161841) (lf 7584161841)))) (node (node (node (lf 1351813) (lf 3326217) (lf 1351813) (lf 1351813)) (node (lf 123705863938193) (lf 864793392365174842) (lf 123705863938193) (lf 123705863938193)) (node (lf 12953559197) (lf 8043735265026314502172) (lf 12953559197) (lf 12953559197)) (node (lf 1794139) (lf 8265123235300205346880) (lf 1794139) (lf 1794139))) (node (node (lf 1433739) (lf 3506491) (lf 1433739) (lf 1433739)) (node (lf 15637880999) (lf 1053958868151468043) (lf 15637880999) (lf 15637880999)) (node (lf 13758963907) (lf 918828889500385324) (lf 13758963907) (lf 13758963907)) (node (lf 1153045214564942032) (lf 9150639015030982262860) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 6641530511650192507012) (lf 3473779) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1433647) (lf 9150359763266782461976) (lf 1433647) (lf 1433647)) (node (lf 120410416455883) (lf 7896161325630509187124) (lf 120410416455883) (lf 120410416455883)) (node (lf 15638257865) (lf 828755799051681800) (lf 15638257865) (lf 15638257865))) (node (node (lf 1279039888305635340) (lf 864785695783780396) (lf 1279039888305635340) (lf 1279039888305635340)) (node (lf 101716973625493) (lf 8265123213309972791320) (lf 101716973625493) (lf 101716973625493)) (node (lf 123709085556881) (lf 1053942375879884854) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147495) (lf 7010483408616565243930) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 13490135177) (lf 3195163) (lf 13490135177) (lf 13490135177)) (node (lf 11208532131) (lf 1116994970222805003) (lf 11208532131) (lf 11208532131)) (node (lf 106115691372703) (lf 8634085118581622439964) (lf 106115691372703) (lf 106115691372703)) (node (lf 990912328639266970) (lf 9150503904843137646664) (lf 990912328639266970) (lf 990912328639266970))) (node (node (lf 5436219409) (lf 3342663) (lf 5436219409) (lf 5436219409)) (node (lf 1044936280432230536) (lf 1008926172627337306) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 56630687899719) (lf 8634058105779951190060) (lf 56630687899719) (lf 56630687899719)) (node (lf 15504007331) (lf 9150621005030519259220) (lf 15504007331) (lf 15504007331))) (node (node (lf 100066162573458) (lf 810731499300257799) (lf 100066162573458) (lf 100066162573458)) (node (lf 12819226795) (lf 819738702581776408) (lf 12819226795) (lf 12819226795)) (node (lf 44535388921869) (lf 8634085131775761973300) (lf 44535388921869) (lf 44535388921869)) (node (lf 130857656139946) (lf 7453151215494289850380) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 121506572181645) (lf 94567329038380) (lf 121506572181645) (lf 121506572181645)) (node (lf 16577405111) (lf 7822194192156302082076) (lf 16577405111) (lf 16577405111)) (node (lf 14698602707) (lf 7896125300132025040954) (lf 14698602707) (lf 14698602707)) (node (lf 2039929) (lf 8781415875692177211418) (lf 2039929) (lf 2039929))))) (node (node (node (node (lf 77978150488493595035746308) (lf 16040845503) (lf 1044936279626416164) (lf 77978150488493595035746308)) (node (lf 14966579355) (lf 98963563118599) (lf 14966579355) (lf 14966579355)) (node (lf 16711688377) (lf 7379535384781250838556) (lf 16711688377) (lf 16711688377)) (node (lf 14430134471) (lf 1035930176393625658) (lf 14430134471) (lf 14430134471))) (node (node (lf 112710479126669) (lf 3211559) (lf 112710479126669) (lf 112710479126669)) (node (lf 1417381) (lf 1116998268757737483) (lf 1417381) (lf 1417381)) (node (lf 106115691389089) (lf 7896026213243641315372) (lf 106115691389089) (lf 106115691389089)) (node (lf 12913148743045081579550) (lf 9150593976835685220424) (lf 12913148743045081579550) (lf 12913148743045081579550))) (node (node (lf 1728659) (lf 3391835) (lf 1728659) (lf 1728659)) (node (lf 8633913991695816810634) (lf 1117019159478976523) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 57729796874311) (lf 8264979113515059462196) (lf 57729796874311) (lf 57729796874311)) (node (lf 131407277777063) (lf 1008926170815397978) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 1269787) (lf 774704907143184412) (lf 1269787) (lf 1269787)) (node (lf 12953460881) (lf 7822320290746845429784) (lf 12953460881) (lf 12953460881)) (node (lf 6375989319) (lf 8633977046484216512566) (lf 6375989319) (lf 6375989319)) (node (lf 16040943847) (lf 7453250294686092181516) (lf 16040943847) (lf 16040943847)))) (node (node (node (lf 1409392645) (lf 3252619) (lf 1044936280431722544) (lf 1409392645)) (node (lf 87046201075363972919787536) (lf 963870381587218443) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 102816351084699) (lf 8265042150715703230492) (lf 102816351084699) (lf 102816351084699)) (node (lf 6510256201) (lf 9150503900445091135552) (lf 6510256201) (lf 6510256201))) (node (node (lf 385035) (lf 3375413) (lf 385035) (lf 385035)) (node (lf 15503646887) (lf 1053954470104891403) (lf 15503646887) (lf 15503646887)) (node (lf 1597507) (lf 7896107278036934131756) (lf 1597507) (lf 1597507)) (node (lf 6510338129) (lf 8265123241897275113548) (lf 6510338129) (lf 6510338129))) (node (node (lf 99516339626131) (lf 3228009) (lf 99516339626131) (lf 99516339626131)) (node (lf 97318390292621) (lf 8633778871607937433624) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027399305) (lf 8265042163909842763828) (lf 14027399305) (lf 14027399305)) (node (lf 9076870067985174806694) (lf 5460866824533992112136) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 120409073868947) (lf 1053928084040663068) (lf 120409073868947) (lf 120409073868947)) (node (lf 12550824083) (lf 8043735262827291246616) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 8634040096878999814198) (lf 62127843418185) (lf 62127843418185)) (node (lf 974899) (lf 7453205263087864905748) (lf 974899) (lf 974899)))) (node (node (node (lf 1122313) (lf 3260685) (lf 1122313) (lf 1122313)) (node (lf 123708011454617) (lf 918836587893719098) (lf 123708011454617) (lf 123708011454617)) (node (lf 7084401006900703232156) (lf 954848890426392604) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1558297154224209946) (lf 8634085138372831739968) (lf 1558297154224209946) (lf 1558297154224209946))) (node (node (lf 1695919) (lf 3350935) (lf 1695919) (lf 1695919)) (node (lf 15637815461) (lf 1117009263874179083) (lf 15637815461) (lf 15637815461)) (node (lf 1679555) (lf 8265096202707324796972) (lf 1679555) (lf 1679555)) (node (lf 1153045214564843680) (lf 8486466160781729382484) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 7822230220957683957892) (lf 3424633) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449485359) (lf 7527082313574408159256) (lf 7449485359) (lf 7449485359)) (node (lf 129207314784459) (lf 8634031088580233429044) (lf 129207314784459) (lf 129207314784459)) (node (lf 16712016073) (lf 7674737322161552801800) (lf 16712016073) (lf 16712016073))) (node (node (lf 88521223397517) (lf 954857684640038923) (lf 88521223397517) (lf 88521223397517)) (node (lf 846776247694688404) (lf 9150566928849641881624) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 941365585509941392) (lf 7822284280641524072506) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 7453223280784909303834) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 221195) (lf 3326235) (lf 221195) (lf 221195)) (node (lf 11476983971) (lf 918839882200645643) (lf 11476983971) (lf 11476983971)) (node (lf 105015911309487) (lf 9150620974244193681436) (lf 105015911309487) (lf 105015911309487)) (node (lf 14832853197) (lf 8486457146985404858440) (lf 14832853197) (lf 14832853197))) (node (node (lf 14026940557) (lf 3178833) (lf 14026940557) (lf 14026940557)) (node (lf 58827831894059) (lf 1053962168901124186) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217821735768226848774) (lf 1008900882047959084) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1859749) (lf 8486484176279750525014) (lf 1859749) (lf 1859749))) (node (node (lf 117659959279762) (lf 864774700667502616) (lf 117659959279762) (lf 117659959279762)) (node (lf 16040583343) (lf 7822257240352062128152) (lf 16040583343) (lf 16040583343)) (node (lf 114912724082829) (lf 9150620987438333214772) (lf 114912724082829) (lf 114912724082829)) (node (lf 925803) (lf 8781316788803793485836) (lf 925803) (lf 925803))) (node (node (lf 8117414157133615939724) (lf 819754097556504628) (lf 8117414157133615939724) (lf 8117414157133615939724)) (node (lf 9076653869361651925158) (lf 7379508363183486566428) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 14698569875) (lf 9150503897146556252218) (lf 14698569875) (lf 14698569875)) (node (lf 140754200477880) (lf 891813891624452122) (lf 140754200477880) (lf 140754200477880)))))) (node (node (node (node (node (lf 90117) (lf 1810621) (lf 7674737332057157451802) (lf 90117)) (node (lf 4228128799) (lf 900818890849321012) (lf 4228128799) (lf 4228128799)) (node (lf 106115288719513) (lf 8633886960198017777692) (lf 106115288719513) (lf 106115288719513)) (node (lf 14295916693) (lf 954865383100809274) (lf 14295916693) (lf 14295916693))) (node (node (lf 1400971) (lf 3522845) (lf 1400971) (lf 1400971)) (node (lf 8338730055520019054755) (lf 963875882702389312) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12819292335) (lf 7527082324569524437036) (lf 12819292335) (lf 12819292335)) (node (lf 14832804045) (lf 8265105225299742343240) (lf 14832804045) (lf 14832804045))) (node (node (lf 14027071633) (lf 3342673) (lf 14027071633) (lf 14027071633)) (node (lf 96218878664867) (lf 1035951066443415563) (lf 96218878664867) (lf 96218878664867)) (node (lf 118211393151171) (lf 1053936878321745964) (lf 118211393151171) (lf 118211393151171)) (node (lf 61029942616103) (lf 8634085150467459645526) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 2214797321) (lf 981868287690473483) (lf 2214797321) (lf 2214797321)) (node (lf 62126769446957) (lf 9150422813661565763608) (lf 62126769446957) (lf 62126769446957)) (node (lf 14027432077) (lf 7822257256844736544822) (lf 14027432077) (lf 14027432077)) (node (lf 630829) (lf 7010456379322219577356) (lf 630829) (lf 630829)))) (node (node (node (lf 1204363) (lf 135255903944894) (lf 891813892429758502) (lf 1204363)) (node (lf 35736342749213) (lf 837769590141796363) (lf 35736342749213) (lf 35736342749213)) (node (lf 34638576115755) (lf 837755300114546716) (lf 34638576115755) (lf 34638576115755)) (node (lf 1108007568553951430) (lf 7527172407557188288576) (lf 1108007568553951430) (lf 1108007568553951430))) (node (node (lf 112711552966797) (lf 3162411) (lf 112711552966797) (lf 112711552966797)) (node (lf 11611185285) (lf 1008916277022687304) (lf 11611185285) (lf 11611185285)) (node (lf 106115557171377) (lf 7822257251347178405932) (lf 106115557171377) (lf 106115557171377)) (node (lf 123710025162959) (lf 1117002666804641864) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 29139004497941) (lf 3211615) (lf 29139004497941) (lf 29139004497941)) (node (lf 26941055131661) (lf 1117021359777448042) (lf 26941055131661) (lf 26941055131661)) (node (lf 7047094345) (lf 7527136372163099492404) (lf 7047094345) (lf 7047094345)) (node (lf 131407143526567) (lf 1053962167089184858) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 85232590831888008332066826) (lf 837755301926486044) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 3557187619) (lf 8633977029991542095896) (lf 3557187619) (lf 3557187619)) (node (lf 14966989007) (lf 9150503894947532996662) (lf 14966989007) (lf 14966989007)) (node (lf 16040911055) (lf 936849886958714892) (lf 16040911055) (lf 16040911055)))) (node (node (node (lf 11074084997) (lf 3547567) (lf 1071984267011932264) (lf 11074084997)) (node (lf 106113677910169) (lf 1053942375476805643) (lf 106113677910169) (lf 106113677910169)) (node (lf 855786745484361882) (lf 7896125283639350624284) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 8120868889) (lf 8634031095177303195712) (lf 8120868889) (lf 8120868889))) (node (node (lf 647215) (lf 3359031) (lf 647215) (lf 647215)) (node (lf 12416508069) (lf 1117004867103031372) (lf 12416508069) (lf 12416508069)) (node (lf 1728707) (lf 900814490990870572) (lf 1728707) (lf 1728707)) (node (lf 123710025212113) (lf 8634085144969901506636) (lf 123710025212113) (lf 123710025212113))) (node (node (lf 99516071190661) (lf 3260783) (lf 99516071190661) (lf 99516071190661)) (node (lf 103915728511117) (lf 7379472332187444281368) (lf 103915728511117) (lf 103915728511117)) (node (lf 50033081294923) (lf 7822338320538517733428) (lf 50033081294923) (lf 50033081294923)) (node (lf 66528037642313) (lf 6051225685288554807304) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 8043618172539877081226) (lf 810742494416699403) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 1387137825643986964) (lf 9150539907251877609496) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 101553901350691461298487312) (lf 981884781841825846) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 2023635) (lf 891813891221798932) (lf 2023635) (lf 2023635)))) (node (node (node (lf 9740205143287027277830) (lf 3244303) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 8265006124671624773776) (lf 981886982677020730) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 35738356211759) (lf 8634040082585348653084) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245066955) (lf 9150639008433912496192) (lf 122610245066955) (lf 122610245066955))) (node (node (lf 3288473613) (lf 3522881) (lf 3288473613) (lf 3288473613)) (node (lf 15637881009) (lf 1035945571368353878) (lf 15637881009) (lf 15637881009)) (node (lf 1646725) (lf 8043744281021662281772) (lf 1646725) (lf 1646725)) (node (lf 6913024035) (lf 981901274516242516) (lf 6913024035) (lf 6913024035))) (node (node (lf 12282224793) (lf 3219847) (lf 12282224793) (lf 12282224793)) (node (lf 7449468967) (lf 8486313005409049673752) (lf 7449468967) (lf 7449468967)) (node (lf 8043708269824413548682) (lf 963869283820683316) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 58830516477995) (lf 6051198665889813790732) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 103914386186381) (lf 1008900880973791243) (lf 103914386186381) (lf 103914386186381)) (node (lf 1396180759362289702) (lf 1035911484695953432) (lf 1396180759362289702) (lf 1396180759362289702)) (node (lf 5839167571) (lf 7896107285733515526202) (lf 5839167571) (lf 5839167571)) (node (lf 16712130743) (lf 828755800259641370) (lf 16712130743) (lf 16712130743))))) (node (node (node (node (lf 155655) (lf 17249001663) (lf 891813892027105312) (lf 155655)) (node (lf 6375858207) (lf 954862086377865268) (lf 6375858207) (lf 6375858207)) (node (lf 136901614297241) (lf 7379517370382741323804) (lf 136901614297241) (lf 136901614297241)) (node (lf 5839151175) (lf 963872582355566650) (lf 5839151175) (lf 5839151175))) (node (node (lf 80999653353768227677749252) (lf 3277089) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 11611185315) (lf 1008911878976176192) (lf 11611185315) (lf 11611185315)) (node (lf 35738356162593) (lf 8633886968994110799916) (lf 35738356162593) (lf 35738356162593)) (node (lf 1826911) (lf 9150548940839411433544) (lf 1826911) (lf 1826911))) (node (node (lf 1812111379) (lf 3490133) (lf 1812111379) (lf 1812111379)) (node (lf 129204227498147) (lf 123154631360608) (lf 129204227498147) (lf 129204227498147)) (node (lf 963883583378350274) (lf 7084369478396991160372) (lf 963883583378350274) (lf 963883583378350274)) (node (lf 108203214782563847118798918) (lf 1035945569556414550) (lf 108203214782563847118798918) (lf 108203214782563847118798918))) (node (node (lf 10805780617) (lf 1035911484024225803) (lf 10805780617) (lf 10805780617)) (node (lf 11216124835161333661712) (lf 7896071238244798824472) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 5436465227) (lf 8265006136212335362102) (lf 5436465227) (lf 5436465227)) (node (lf 62129856897071) (lf 8781343810401557757964) (lf 62129856897071) (lf 62129856897071)))) (node (node (node (lf 1597587) (lf 17249018081) (lf 1044936279760633894) (lf 1597587)) (node (lf 35736342732817) (lf 900819985864507403) (lf 35736342732817) (lf 35736342732817)) (node (lf 1414164371814563866) (lf 8265006121918684200988) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 5839167513) (lf 8265042170506912530496) (lf 5839167513) (lf 5839167513))) (node (node (lf 7527046286980976582794) (lf 3309867) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 10847144907794593103878) (lf 1117002668079775816) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 141300197630113) (lf 9150422824656682041388) (lf 141300197630113) (lf 141300197630113)) (node (lf 14967070935) (lf 954875278705459276) (lf 14967070935) (lf 14967070935))) (node (node (lf 46732801187861) (lf 3342687) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251149) (lf 6862891440528599253016) (lf 3020251149) (lf 3020251149)) (node (lf 14027399367) (lf 8633941016587685855284) (lf 14027399367) (lf 14027399367)) (node (lf 131407143297191) (lf 1053965465624068192) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 120407194837147) (lf 918820095219302428) (lf 120407194837147) (lf 120407194837147)) (node (lf 12550840499) (lf 7896125281440327368728) (lf 12550840499) (lf 12550840499)) (node (lf 16040714443) (lf 8486457137089800208438) (lf 16040714443) (lf 16040714443)) (node (lf 62129856913457) (lf 828747003763834900) (lf 62129856913457) (lf 62129856913457)))) (node (node (node (lf 1155205) (lf 3227913) (lf 1155205) (lf 1155205)) (node (lf 106113677893785) (lf 1116992771199516683) (lf 106113677893785) (lf 106113677893785)) (node (lf 12685107357) (lf 918820093407363100) (lf 12685107357) (lf 12685107357)) (node (lf 8120770585) (lf 8265105220901695832128) (lf 8120770585) (lf 8120770585))) (node (node (lf 1433745) (lf 3359035) (lf 1433745) (lf 1433745)) (node (lf 11879637129) (lf 981901276328181844) (lf 11879637129) (lf 11879637129)) (node (lf 15235342531) (lf 8043699245025388494892) (lf 15235342531) (lf 15235342531)) (node (lf 141302345490593) (lf 1035940071998275660) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 117108525670533) (lf 3482023) (lf 117108525670533) (lf 117108525670533)) (node (lf 846773498580123788) (lf 8043555118842196099096) (lf 846773498580123788) (lf 846773498580123788)) (node (lf 99740291233317385855918090) (lf 8633995059783214399540) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 1908967) (lf 7674539163777948139528) (lf 1908967) (lf 1908967))) (node (node (lf 15944730714125) (lf 837764092583575563) (lf 15944730714125) (lf 15944730714125)) (node (lf 103915996995733) (lf 8634040080386325397528) (lf 103915996995733) (lf 103915996995733)) (node (lf 123709085573321) (lf 9150593966940080570422) (lf 123709085573321) (lf 123709085573321)) (node (lf 1728691) (lf 1044936278552674324) (lf 1728691) (lf 1728691)))) (node (node (node (lf 10268844169) (lf 3195157) (lf 10268844169) (lf 10268844169)) (node (lf 2617548835) (lf 1053944576715079738) (lf 2617548835) (lf 2617548835)) (node (lf 11732412989545260630046) (lf 8486484144393913319452) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 999920078253867210) (lf 8265060189303468556360) (lf 999920078253867210) (lf 999920078253867210))) (node (node (lf 5435957257) (lf 3227975) (lf 5435957257) (lf 5435957257)) (node (lf 1044936280432230564) (lf 1117010363385823243) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 1745029) (lf 9150548925446248644652) (lf 1745029) (lf 1745029)) (node (lf 1859747) (lf 1008922872280514644) (lf 1859747) (lf 1859747))) (node (node (lf 14429708435) (lf 116557561364487) (lf 14429708435) (lf 14429708435)) (node (lf 12819243183) (lf 7527091320773662916632) (lf 12819243183) (lf 12819243183)) (node (lf 8634058124478159274122) (lf 981883682330198068) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 131407411765419) (lf 828743704692031500) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 121506840682645) (lf 1053936877918584843) (lf 121506840682645) (lf 121506840682645)) (node (lf 105015777091751) (lf 6641602571436743295004) (lf 105015777091751) (lf 105015777091751)) (node (lf 14698586323) (lf 900822187572265018) (lf 14698586323) (lf 14698586323)) (node (lf 16577781975) (lf 7674611231267590848538) (lf 16577781975) (lf 16577781975))))) (node (node (node (node (lf 286739) (lf 16577847519) (lf 828753601907441700) (lf 286739)) (node (lf 14966595743) (lf 1008905281906409524) (lf 14966595743) (lf 14966595743)) (node (lf 12416622745) (lf 8486322014807327686684) (lf 12416622745) (lf 12416622745)) (node (lf 65427317907527) (lf 8634085135074296856634) (lf 65427317907527) (lf 65427317907527))) (node (node (lf 81000834017453136196747268) (lf 3227941) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 12148056227) (lf 1053947875249963072) (lf 12148056227) (lf 12148056227)) (node (lf 106115691421881) (lf 7379517379178834346028) (lf 106115691421881) (lf 106115691421881)) (node (lf 12913153249393756520478) (lf 8486511190180933402696) (lf 12913153249393756520478) (lf 12913153249393756520478))) (node (node (lf 14161191059) (lf 3277145) (lf 14161191059) (lf 14161191059)) (node (lf 129205167022243) (lf 1053968765970890854) (lf 129205167022243) (lf 129205167022243)) (node (lf 1035945575865442498) (lf 7084387492795500675124) (lf 1035945575865442498) (lf 1035945575865442498)) (node (lf 128108608643239) (lf 1117010363386036310) (lf 128108608643239) (lf 128108608643239))) (node (node (lf 101715631349909) (lf 1116976278524854283) (lf 101715631349909) (lf 101715631349909)) (node (lf 12953460909) (lf 864774698855563288) (lf 12953460909) (lf 12953460909)) (node (lf 5302214727) (lf 8043681236124437119030) (lf 5302214727) (lf 5302214727)) (node (lf 13503521126143666798638) (lf 828752500785184780) (lf 13503521126143666798638) (lf 13503521126143666798638)))) (node (node (node (lf 872488965) (lf 3187075) (lf 1044936280029069354) (lf 872488965)) (node (lf 87045020344130017658339344) (lf 954863182198259719) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 105015911276715) (lf 9150449837458353291292) (lf 105015911276715) (lf 105015911276715)) (node (lf 8120885321) (lf 7822338327135587500096) (lf 8120885321) (lf 8120885321))) (node (node (lf 385041) (lf 3260721) (lf 385041) (lf 385041)) (node (lf 15503515811) (lf 981896878281670732) (lf 15503515811) (lf 15503515811)) (node (lf 9445602264933595480224) (lf 9150449846254446313516) (lf 9445602264933595480224) (lf 9445602264933595480224)) (node (lf 14967038111) (lf 8634040108973627719756) (lf 14967038111) (lf 14967038111))) (node (node (lf 86321931657363) (lf 3539297) (lf 86321931657363) (lf 86321931657363)) (node (lf 3020201997) (lf 8043483061248158040088) (lf 3020201997) (lf 3020201997)) (node (lf 114912455614601) (lf 7822320306140008218676) (lf 114912455614601) (lf 114912455614601)) (node (lf 8781695141208057757862) (lf 9150639029324633423974) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 102815008776339) (lf 1035913683047514123) (lf 102815008776339) (lf 102815008776339)) (node (lf 12282388643) (lf 918817894384107544) (lf 12282388643) (lf 12282388643)) (node (lf 8781650092566125297862) (lf 8043744286519220420662) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7583965233) (lf 6125039689778361270292) (lf 7583965233) (lf 7583965233)))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 123708011454621) (lf 900822184887795723) (lf 123708011454621) (lf 123708011454621)) (node (lf 12685058221) (lf 8265096193911231774748) (lf 12685058221) (lf 12685058221)) (node (lf 52232909840411) (lf 981890279399964736) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1695883) (lf 3522875) (lf 1695883) (lf 1695883)) (node (lf 15637733513) (lf 1053958870366240852) (lf 15637733513) (lf 15637733513)) (node (lf 14295834819) (lf 9150503889449974857772) (lf 14295834819) (lf 14295834819)) (node (lf 1013431976714698912) (lf 1117004865827897420) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 7822122132367603810436) (lf 3252619) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3288719403) (lf 6862999526919656341528) (lf 3288719403) (lf 3288719403)) (node (lf 129206509478091) (lf 8043735278220454035508) (lf 129206509478091) (lf 129206509478091)) (node (lf 16712016073) (lf 891813890416492552) (lf 16712016073) (lf 16712016073))) (node (node (lf 1279038238836817932) (lf 900814488306286603) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 846777897163571364) (lf 8486484142194890063896) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 123709085524113) (lf 9150639002936354357302) (lf 123709085524113) (lf 123709085524113)) (node (lf 8121147479) (lf 7305631313796454940698) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 900803498022609028) (lf 3244315) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11476967587) (lf 1116994971498381370) (lf 11476967587) (lf 11476967587)) (node (lf 12953575607) (lf 1008892085954936860) (lf 12953575607) (lf 12953575607)) (node (lf 999919527894007962) (lf 7896161336625625464904) (lf 999919527894007962) (lf 999919527894007962))) (node (node (lf 9731940489) (lf 3162443) (lf 9731940489) (lf 9731940489)) (node (lf 1044936280432214152) (lf 1035947767908483083) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 98530627489893313900199942) (lf 981879284283686956) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 15772442819) (lf 1053958868554301524) (lf 15772442819) (lf 15772442819))) (node (node (lf 117658348617874) (lf 810731499300257803) (lf 117658348617874) (lf 117658348617874)) (node (lf 16040452267) (lf 9150404799263056248856) (lf 16040452267) (lf 16040452267)) (node (lf 5167996941) (lf 1008905280094470196) (lf 5167996941) (lf 5167996941)) (node (lf 130857655943338) (lf 7674512144379207122956) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 6936696433977169445004) (lf 1116987273641295883) (lf 6936696433977169445004) (lf 6936696433977169445004)) (node (lf 12819292339) (lf 8486276978811053899804) (lf 12819292339) (lf 12819292339)) (node (lf 14430134467) (lf 8265060181606887161914) (lf 14430134467) (lf 14430134467)) (node (lf 206716307161192) (lf 828759098794573850) (lf 206716307161192) (lf 206716307161192))))) (node (node (node (node (lf 1138821) (lf 140753999085790) (lf 828755801064947750) (lf 1138821)) (node (lf 1564831) (lf 98963563118603) (lf 1564831) (lf 1564831)) (node (lf 136902151184537) (lf 7822257242551085383708) (lf 136902151184537) (lf 136902151184537)) (node (lf 135804653068487) (lf 9150620990736868098106) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 112711552868493) (lf 3227943) (lf 112711552868493) (lf 112711552868493)) (node (lf 12148056197) (lf 1116998270033264704) (lf 12148056197) (lf 12148056197)) (node (lf 141300197744825) (lf 8043600165833586163756) (lf 141300197744825) (lf 141300197744825)) (node (lf 123710025195735) (lf 8634112164368642523208) (lf 123710025195735) (lf 123710025195735))) (node (node (lf 12013756563) (lf 3440987) (lf 12013756563) (lf 12013756563)) (node (lf 8633913990596238000266) (lf 1117019160754192486) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453641) (lf 8633913994989921583156) (lf 44535120453641) (lf 44535120453641)) (node (lf 135805324288199) (lf 9150593986731289870426) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 50029859676187) (lf 810733704162213916) (lf 50029859676187) (lf 50029859676187)) (node (lf 864788446912544912) (lf 7896107267041817853976) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 7449731143) (lf 900819988549009462) (lf 7449731143) (lf 7449731143)) (node (lf 131407411994831) (lf 828759097855049740) (lf 131407411994831) (lf 131407411994831)))) (node (node (node (lf 2483134469) (lf 3293443) (lf 909831590682116158) (lf 2483134469)) (node (lf 87046201075363972785569808) (lf 981884780365135883) (lf 87046201075363972785569808) (lf 87046201075363972785569808)) (node (lf 855787295844221098) (lf 8486403079600620503068) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 8120967253) (lf 7896161332227578953792) (lf 8120967253) (lf 8120967253))) (node (node (lf 647179) (lf 3391797) (lf 647179) (lf 647179)) (node (lf 127005875298467) (lf 1053954472319729740) (lf 127005875298467) (lf 127005875298467)) (node (lf 5033746499) (lf 8043681230626878980140) (lf 5033746499) (lf 5033746499)) (node (lf 6510338081) (lf 8486484170782192386124) (lf 6510338081) (lf 6510338081))) (node (node (lf 117108525670547) (lf 3342697) (lf 117108525670547) (lf 117108525670547)) (node (lf 103915460059301) (lf 702645112269930520) (lf 103915460059301) (lf 103915460059301)) (node (lf 15638012041) (lf 8486403092794760036404) (lf 15638012041) (lf 15638012041)) (node (lf 1908841) (lf 5682263782215928414216) (lf 1908841) (lf 1908841))) (node (node (lf 6862900449933387776138) (lf 85769423388683) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 6863008549520194945170) (lf 8265096191712208519192) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 62128917192781) (lf 963870383332311094) (lf 62128917192781) (lf 62128917192781)) (node (lf 811059) (lf 7674566191972782178324) (lf 811059) (lf 811059)))) (node (node (node (lf 9739988966106397196292) (lf 3293453) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 123708011454609) (lf 954865381221548043) (lf 123708011454609) (lf 123708011454609)) (node (lf 1564735) (lf 9150539909450900865052) (lf 1564735) (lf 1564735)) (node (lf 1558295504352788506) (lf 1008911877164236864) (lf 1558295504352788506) (lf 1558295504352788506))) (node (node (lf 927837191354318986) (lf 3375425) (lf 927837191354318986) (lf 927837191354318986)) (node (lf 12416491657) (lf 1117009265149542484) (lf 12416491657) (lf 12416491657)) (node (lf 1745091) (lf 8486457131592242069548) (lf 1745091) (lf 1745091)) (node (lf 1153045214430625952) (lf 8634040113371674230868) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 7822230220957885309060) (lf 3449251) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 3154468903) (lf 7822230218754297856024) (lf 3154468903) (lf 3154468903)) (node (lf 120410416439491) (lf 954862084565925940) (lf 120410416439491) (lf 120410416439491)) (node (lf 1925227) (lf 8560181037701221892104) (lf 1925227) (lf 1925227))) (node (node (lf 103914654638235) (lf 954857688331354156) (lf 103914654638235) (lf 103914654638235)) (node (lf 846777897163456660) (lf 8486511163792654336024) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 1008921229322190992) (lf 8265006138411358617658) (lf 1008921229322190992) (lf 1008921229322190992)) (node (lf 7986667575) (lf 6272640667264605274138) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 352267) (lf 3375389) (lf 352267) (lf 352267)) (node (lf 12013854883) (lf 918839886428602432) (lf 12013854883) (lf 12013854883)) (node (lf 105015911309471) (lf 1053928082228723740) (lf 105015911309471) (lf 105015911309471)) (node (lf 14832853149) (lf 8634031099575349706824) (lf 14832853149) (lf 14832853149))) (node (node (lf 10805715081) (lf 3211601) (lf 10805715081) (lf 10805715081)) (node (lf 90067113590792198824411146) (lf 119854284357643) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768159698950) (lf 9150593961442522431532) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1908901) (lf 8634058128869695373398) (lf 1908901) (lf 1908901))) (node (node (lf 1253401) (lf 900803497686532120) (lf 1253401) (lf 1253401)) (node (lf 8781505959783715651750) (lf 7896044216647034552344) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14832738507) (lf 1053941276368257076) (lf 14832738507) (lf 14832738507)) (node (lf 876621) (lf 5903651734897633214476) (lf 876621) (lf 876621))) (node (node (lf 8117414155484147122316) (lf 837768490630152203) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 106115288719541) (lf 7822230220953321111580) (lf 106115288719541) (lf 106115288719541)) (node (lf 8043744303020015894674) (lf 7896161328929044070458) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 136905708339384) (lf 909828290133966874) (lf 136905708339384) (lf 136905708339384)))))) (node (node (node (node (node (lf 155653) (lf 17181671612) (lf 828753601639006240) (lf 155653)) (node (lf 6375612447) (lf 918833285130780683) (lf 6375612447) (lf 6375612447)) (node (lf 136902151184567) (lf 810733702350274588) (lf 136902151184567) (lf 136902151184567)) (node (lf 14832803989) (lf 9150539925943575281722) (lf 14832803989) (lf 14832803989))) (node (node (lf 1663115) (lf 3178785) (lf 1663115) (lf 1663115)) (node (lf 1351717) (lf 981890281211904064) (lf 1351717) (lf 1351717)) (node (lf 12819292319) (lf 7822230229749414133804) (lf 12819292319) (lf 12819292319)) (node (lf 14832803997) (lf 8486466154184659615816) (lf 14832803997) (lf 14832803997))) (node (node (lf 14027202705) (lf 3375445) (lf 14027202705) (lf 14027202705)) (node (lf 102816082665643) (lf 1053965465221333003) (lf 102816082665643) (lf 102816082665643)) (node (lf 127007486173379) (lf 9150638997438796218412) (lf 127007486173379) (lf 127007486173379)) (node (lf 57731273252903) (lf 1008923971792142422) (lf 57731273252903) (lf 57731273252903))) (node (node (lf 10805780629) (lf 981868290979348504) (lf 10805780629) (lf 10805780629)) (node (lf 11215908654132681342992) (lf 7379562404179991855128) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14832738445) (lf 837769593765707830) (lf 14832738445) (lf 14832738445)) (node (lf 1957999) (lf 7305604284502109274124) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1335435) (lf 2105593) (lf 909828290939273254) (lf 1335435)) (node (lf 18143888220177) (lf 837769595577647158) (lf 18143888220177) (lf 18143888220177)) (node (lf 34638576050203) (lf 9150422815860589019164) (lf 34638576050203) (lf 34638576050203)) (node (lf 6510272597) (lf 7822320312737077985344) (lf 6510272597) (lf 6510272597))) (node (node (lf 6346382602072256233604) (lf 3195179) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 12148056197) (lf 1035937872303685643) (lf 12148056197) (lf 12148056197)) (node (lf 106115557105825) (lf 8486340038001930223660) (lf 106115557105825) (lf 106115557105825)) (node (lf 15101321431) (lf 7896161338824648720460) (lf 15101321431) (lf 15101321431))) (node (node (lf 46731190542357) (lf 3244383) (lf 46731190542357) (lf 46731190542357)) (node (lf 3288703019) (lf 136347495825419) (lf 3288703019) (lf 3288703019)) (node (lf 5436416009) (lf 7822284277342989189172) (lf 5436416009) (lf 5436416009)) (node (lf 127008828350631) (lf 9150639022727563657306) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 85232590957988797898440714) (lf 864776894657298443) (lf 85232590957988797898440714) (lf 85232590957988797898440714)) (node (lf 3557187603) (lf 900803495874592792) (lf 3557187603) (lf 3557187603)) (node (lf 16040730831) (lf 7896161326730020814902) (lf 16040730831) (lf 16040730831)) (node (lf 16040911023) (lf 1044936278015803404) (lf 16040911023) (lf 16040911023)))) (node (node (node (lf 1122437) (lf 3383707) (lf 8560226107782356140102) (lf 1122437)) (node (lf 123705863954585) (lf 1053942377691824182) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953559227) (lf 8265060165114212745244) (lf 12953559227) (lf 12953559227)) (node (lf 8120967241) (lf 954868681635692608) (lf 8120967241) (lf 8120967241))) (node (node (lf 81605370723245044590002182) (lf 3408183) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 11208532105) (lf 963886874261880843) (lf 11208532105) (lf 11208532105)) (node (lf 1859779) (lf 9150485875051465343020) (lf 1859779) (lf 1859779)) (node (lf 123710025212065) (lf 1008918474234003532) (lf 123710025212065) (lf 123710025212065))) (node (node (lf 117108257235077) (lf 3285391) (lf 117108257235077) (lf 117108257235077)) (node (lf 103915460010125) (lf 7527046284777389129752) (lf 103915460010125) (lf 103915460010125)) (node (lf 58829979623499) (lf 7896125296833490157620) (lf 58829979623499) (lf 58829979623499)) (node (lf 1621357445551800392) (lf 6493947543058389352456) (lf 1621357445551800392) (lf 1621357445551800392))) (node (node (lf 1286173) (lf 810742500255236140) (lf 1286173) (lf 1286173)) (node (lf 169328347742228) (lf 8043744270026546003992) (lf 169328347742228) (lf 169328347742228)) (node (lf 101553901350691461298454544) (lf 9150566945342316298294) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023603) (lf 909828289731313684) (lf 2023603) (lf 2023603)))) (node (node (node (lf 10268778629) (lf 3260687) (lf 10268778629) (lf 10268778629)) (node (lf 8265006124671624741008) (lf 1008908580441292858) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 35738356211743) (lf 963856089681149980) (lf 35738356211743) (lf 35738356211743)) (node (lf 122610245066907) (lf 1116998268758130752) (lf 122610245066907) (lf 122610245066907))) (node (node (lf 5435957261) (lf 3547567) (lf 5435957261) (lf 5435957261)) (node (lf 15637815433) (lf 1053959967663112203) (lf 15637815433) (lf 15637815433)) (node (lf 1745101) (lf 8265105209906579554348) (lf 1745101) (lf 1745101)) (node (lf 1892579) (lf 9150566961834990714964) (lf 1892579) (lf 1892579))) (node (node (lf 14429708441) (lf 3416479) (lf 14429708441) (lf 14429708441)) (node (lf 7449600047) (lf 8633886957998994522136) (lf 7449600047) (lf 7449600047)) (node (lf 8634004080183119200394) (lf 9150548929844295155764) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 13355938164155175485482) (lf 6124985642184786214924) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 121506572230797) (lf 1008900883859898412) (lf 121506572230797) (lf 121506572230797)) (node (lf 105015777091763) (lf 1053925883205468184) (lf 105015777091763) (lf 105015777091763)) (node (lf 6107603027) (lf 8043681238323460374586) (lf 6107603027) (lf 6107603027)) (node (lf 2023655) (lf 7010528444612839030810) (lf 2023655) (lf 2023655))))) (node (node (node (node (lf 548871) (lf 17248936159) (lf 909828290536620064) (lf 548871)) (node (lf 10805829787) (lf 963869282075574283) (lf 10805829787) (lf 10805829787)) (node (lf 12953526453) (lf 7822239228152575868956) (lf 12953526453) (lf 12953526453)) (node (lf 6376054855) (lf 9150548933142830039098) (lf 6376054855) (lf 6376054855))) (node (node (lf 81000833945388945089052676) (lf 3293473) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12148056227) (lf 1035933474257109003) (lf 12148056227) (lf 12148056227)) (node (lf 175926223028272) (lf 810742498443296812) (lf 175926223028272) (lf 175926223028272)) (node (lf 53332690034775) (lf 8265123239698251857992) (lf 53332690034775) (lf 53332690034775))) (node (node (lf 1220755) (lf 3539285) (lf 1220755) (lf 1220755)) (node (lf 129205167038635) (lf 1117015860944044043) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035941177416278210) (lf 7822239241346715402292) (lf 1035941177416278210) (lf 1035941177416278210)) (node (lf 108203214782563847118798886) (lf 9150621006130030886998) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 12416458905) (lf 1053925882802143243) (lf 12416458905) (lf 12416458905)) (node (lf 11879702701) (lf 8265006119719660945432) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 7527172402059630149686) (lf 5436465223) (lf 5436465223)) (node (lf 61030076833839) (lf 828750301761896460) (lf 61030076833839) (lf 61030076833839)))) (node (node (node (lf 1597603) (lf 17249018049) (lf 1071957877524906022) (lf 1597603)) (node (lf 53328528777233) (lf 900819990360948790) (lf 53328528777233) (lf 53328528777233)) (node (lf 1414162721943142426) (lf 8486367050803601473564) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6510272585) (lf 8633977051981774651456) (lf 6510272585) (lf 6510272585))) (node (node (lf 7527046286980775231620) (lf 3178801) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 10847144912193109417990) (lf 954875276826345483) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 7121298999747529801888) (lf 7822284272944942678060) (lf 7121298999747529801888) (lf 7121298999747529801888)) (node (lf 122610245099679) (lf 9150539935839179931724) (lf 122610245099679) (lf 122610245099679))) (node (node (lf 83417800140907063963435012) (lf 3408225) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 26941055082509) (lf 7379400274593406222360) (lf 26941055082509) (lf 26941055082509)) (node (lf 15638012103) (lf 864790092018352180) (lf 15638012103) (lf 15638012103)) (node (lf 135805189808295) (lf 9150639026026098540640) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 102814874558611) (lf 954848892238331932) (lf 102814874558611) (lf 102814874558611)) (node (lf 12148170915) (lf 8043699234030272217112) (lf 12148170915) (lf 12148170915)) (node (lf 14966972615) (lf 8634031089679745056822) (lf 14966972615) (lf 14966972615)) (node (lf 62129856716849) (lf 7010456383720266088468) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 11074183301) (lf 3260681) (lf 11074183301) (lf 11074183301)) (node (lf 123705863938201) (lf 1116992772475125814) (lf 123705863938201) (lf 123705863938201)) (node (lf 12953559221) (lf 9150503880653881835548) (lf 12953559221) (lf 12953559221)) (node (lf 12691792315561036808216) (lf 8634040102376557953088) (lf 12691792315561036808216) (lf 12691792315561036808216))) (node (node (lf 1695889) (lf 3391803) (lf 1695889) (lf 1695889)) (node (lf 15637815463) (lf 1008922874092453972) (lf 15637815463) (lf 15637815463)) (node (lf 14161633475) (lf 8265060173910305767468) (lf 14161633475) (lf 14161633475)) (node (lf 123709890896033) (lf 9150621000632472748108) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 117110136348821) (lf 3359091) (lf 117110136348821) (lf 117110136348821)) (node (lf 846771849111306380) (lf 8633850929201975492632) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 99740291233317385788735498) (lf 918833287546896436) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 136904835915977) (lf 828750301493461000) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 18143888187405) (lf 837764098019508268) (lf 18143888187405) (lf 18143888187405)) (node (lf 99517816152213) (lf 963853890657894424) (lf 99517816152213) (lf 99517816152213)) (node (lf 123709085556937) (lf 1035927977370370102) (lf 123709085556937) (lf 123709085556937)) (node (lf 135255098540210) (lf 6272613645666841002010) (lf 135255098540210) (lf 135255098540210)))) (node (node (node (lf 110511187435657) (lf 3227925) (lf 110511187435657) (lf 110511187435657)) (node (lf 2885984291) (lf 102262098051083) (lf 2885984291) (lf 2885984291)) (node (lf 106115691405495) (lf 981870488190664732) (lf 106115691405495) (lf 106115691405495)) (node (lf 999920078253867162) (lf 8633995070778330677320) (lf 999920078253867162) (lf 999920078253867162))) (node (node (lf 3288604689) (lf 3260743) (lf 3288604689) (lf 3288604689)) (node (lf 1044931881714614408) (lf 1117010364661170262) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 954875284611940484) (lf 8265123224305089069100) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15772475619) (lf 9150593983432754987092) (lf 15772475619) (lf 15772475619))) (node (node (lf 14429905043) (lf 702645114081869848) (lf 14429905043) (lf 14429905043)) (node (lf 16040468655) (lf 7822239225953552613400) (lf 16040468655) (lf 16040468655)) (node (lf 1679437) (lf 9150566944242804670516) (lf 1679437) (lf 1679437)) (node (lf 129207851638955) (lf 7010429357724455305228) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 103914654638221) (lf 1053936880133685292) (lf 103914654638221) (lf 103914654638221)) (node (lf 12819308727) (lf 6715389547731715719196) (lf 12819308727) (lf 12819308727)) (node (lf 14295916739) (lf 9150485882748046737466) (lf 14295916739) (lf 14295916739)) (node (lf 16577781943) (lf 8191120065332397817882) (lf 16577781943) (lf 16577781943))))) (node (node (node (node (lf 548883) (lf 16577847487) (lf 828755800930730020) (lf 548883)) (node (lf 1302683) (lf 1035926877187244043) (lf 1302683) (lf 1302683)) (node (lf 16711622837) (lf 9150404801462079504412) (lf 16711622837) (lf 16711622837)) (node (lf 122609976631495) (lf 1008908578629353530) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 95117487743109) (lf 3309861) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148121765) (lf 105560632983563) (lf 12148121765) (lf 12148121765)) (node (lf 106115691421873) (lf 7527091331768779194412) (lf 106115691421873) (lf 106115691421873)) (node (lf 12913153249393756454942) (lf 8634085142770878251080) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 1269907) (lf 3293529) (lf 1269907) (lf 1269907)) (node (lf 6862972516324592599178) (lf 126451354222603) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1646665) (lf 7379535397975390371892) (lf 1646665) (lf 1646665)) (node (lf 135805726957799) (lf 8486511200076538052698) (lf 135805726957799) (lf 135805726957799))) (node (node (lf 101715631349897) (lf 1116976279800709144) (lf 101715631349897) (lf 101715631349897)) (node (lf 11879686289) (lf 9150449835259330035736) (lf 11879686289) (lf 11879686289)) (node (lf 6375989323) (lf 8265042165009354391606) (lf 6375989323) (lf 6375989323)) (node (lf 13503521126143398363182) (lf 828753600296828940) (lf 13503521126143398363182) (lf 13503521126143398363182)))) (node (node (node (lf 1409359877) (lf 3195139) (lf 8560199070791429079082) (lf 1409359877)) (node (lf 87046200935750735069642768) (lf 954863182198259723) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 105015911276699) (lf 7822320292945868685340) (lf 105015911276699) (lf 105015911276699)) (node (lf 5839069209) (lf 8633995066380284166208) (lf 5839069209) (lf 5839069209))) (node (node (lf 647185) (lf 3309873) (lf 647185) (lf 647185)) (node (lf 12282355879) (lf 1035940071326973963) (lf 12282355879) (lf 12282355879)) (node (lf 9445602264933327044768) (lf 7527172396562072010796) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 8265145767599913156766) (lf 963882477960216652) (lf 8265145767599913156766) (lf 8265145767599913156766))) (node (node (lf 99516071190675) (lf 3359079) (lf 99516071190675) (lf 99516071190675)) (node (lf 97318390292645) (lf 8264843990133075312664) (lf 97318390292645) (lf 97318390292645)) (node (lf 128106595147913) (lf 7896107282434980642868) (lf 128106595147913) (lf 128106595147913)) (node (lf 9076843046387410583718) (lf 1117019159479058534) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 120407194820755) (lf 1035913685531148316) (lf 120407194820755) (lf 120407194820755)) (node (lf 12282388627) (lf 9150503878454858579992) (lf 12282388627) (lf 12282388627)) (node (lf 1712209) (lf 8265105215404137693238) (lf 1712209) (lf 1712209)) (node (lf 62129454063665) (lf 828750302298767380) (lf 62129454063665) (lf 62129454063665)))) (node (node (node (lf 319495) (lf 3195149) (lf 319495) (lf 319495)) (node (lf 106113677861009) (lf 900822189384204346) (lf 106113677861009) (lf 106113677861009)) (node (lf 12685058205) (lf 8486457122796149047324) (lf 12685058205) (lf 12685058205)) (node (lf 1558297154224275530) (lf 9150566950839874437184) (lf 1558297154224275530) (lf 1558297154224275530))) (node (node (lf 1433759) (lf 3244351) (lf 1433759) (lf 1433759)) (node (lf 12416589989) (lf 116555749425163) (lf 12416589989) (lf 12416589989)) (node (lf 1646787) (lf 7896161321232462676012) (lf 1646787) (lf 1646787)) (node (lf 1153045214564941984) (lf 8043744303011894837332) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 7822230220957885309074) (lf 3375481) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 3288719399) (lf 7084360455804573614104) (lf 3288719399) (lf 3288719399)) (node (lf 120410282221763) (lf 8265096207105371308084) (lf 120410282221763) (lf 120410282221763)) (node (lf 2040041) (lf 1044936277747367944) (lf 2040041) (lf 2040041))) (node (node (lf 1279039888305586188) (lf 918828887084204043) (lf 1279039888305586188) (lf 1279039888305586188)) (node (lf 846777897163571348) (lf 8634058094784834912280) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 1008921229322191048) (lf 1116992771199991862) (lf 1008921229322191048) (lf 1008921229322191048)) (node (lf 8121147447) (lf 7453205266386399789082) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1138699) (lf 3277083) (lf 1138699) (lf 1138699)) (node (lf 12013838499) (lf 900825483422728199) (lf 12013838499) (lf 12013838499)) (node (lf 12953575599) (lf 9150593952646429409308) (lf 12953575599) (lf 12953575599)) (node (lf 15101305051) (lf 8043735289215570313288) (lf 15101305051) (lf 15101305051))) (node (node (lf 10805715085) (lf 3195211) (lf 10805715085) (lf 10805715085)) (node (lf 1400875) (lf 1035947770391609434) (lf 1400875) (lf 1400875)) (node (lf 98531217785703672605851654) (lf 9150566939844758159404) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 15772442787) (lf 9150639019429028773972) (lf 15772442787) (lf 15772442787))) (node (node (lf 117659959230610) (lf 810731505138958360) (lf 117659959230610) (lf 117659959230610)) (node (lf 12819226791) (lf 7379535382582227583000) (lf 12819226791) (lf 12819226791)) (node (lf 5436448781) (lf 9150593965840568942644) (lf 5436448781) (lf 5436448781)) (node (lf 129207784521898) (lf 8191020978444014092300) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 8117288054694580748428) (lf 1116987274916986924) (lf 8117288054694580748428) (lf 8117288054694580748428)) (node (lf 12819292327) (lf 8633850931400998748188) (lf 12819292327) (lf 12819292327)) (node (lf 14430134419) (lf 8633995063081749282874) (lf 14430134419) (lf 14430134419)) (node (lf 140754200477928) (lf 7453277323980437848090) (lf 140754200477928) (lf 140754200477928))))) (node (node (node (node (lf 1204357) (lf 140753999085758) (lf 828759099599880230) (lf 1204357)) (node (lf 1826975) (lf 98965375549492) (lf 1826975) (lf 1826975)) (node (lf 16711622809) (lf 8043618171436002656284) (lf 16711622809) (lf 16711622809)) (node (lf 14967038151) (lf 1053944574903140410) (lf 14967038151) (lf 14967038151))) (node (node (lf 95118293049477) (lf 3260711) (lf 95118293049477) (lf 95118293049477)) (node (lf 1482917) (lf 963880280748900424) (lf 1482917) (lf 1482917)) (node (lf 106115691323553) (lf 819749697698054188) (lf 106115691323553) (lf 106115691323553)) (node (lf 123710025195727) (lf 1035937872975020104) (lf 123710025195727) (lf 123710025195727))) (node (node (lf 14161240211) (lf 3490139) (lf 14161240211) (lf 14161240211)) (node (lf 8633913991695749628042) (lf 128650377510923) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 7047028807) (lf 837768494254080052) (lf 7047028807) (lf 7047028807)) (node (lf 135805324288167) (lf 8634112174264247173210) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 50031738724379) (lf 819740897712504843) (lf 50031738724379) (lf 50031738724379)) (node (lf 1466419) (lf 8043681219631762702360) (lf 1466419) (lf 1466419)) (node (lf 7449862223) (lf 9150485880549023481910) (lf 7449862223) (lf 7449862223)) (node (lf 131407411994799) (lf 855785093665898508) (lf 131407411994799) (lf 131407411994799)))) (node (node (node (lf 2483200005) (lf 3318163) (lf 1044943977549987910) (lf 2483200005)) (node (lf 88521357631641) (lf 981884783653765174) (lf 88521357631641) (lf 88521357631641)) (node (lf 855787295844221082) (lf 900805694897848348) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 6510256153) (lf 8043735284817523802176) (lf 6510256153) (lf 6510256153))) (node (node (lf 385031) (lf 3424565) (lf 385031) (lf 385031)) (node (lf 127005875364007) (lf 112157702848523) (lf 127005875364007) (lf 127005875364007)) (node (lf 5570617411) (lf 8265042159511796252716) (lf 5570617411) (lf 5570617411)) (node (lf 53332689952801) (lf 8634058123372137234508) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 117110136283283) (lf 3391851) (lf 117110136283283) (lf 117110136283283)) (node (lf 95119232770189) (lf 9150287705672744402968) (lf 95119232770189) (lf 95119232770189)) (node (lf 128107132035209) (lf 8633977045384704884788) (lf 128107132035209) (lf 128107132035209)) (node (lf 66528037642343) (lf 5903624711100845686792) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 8043492070650799079562) (lf 85771236016156) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 1482805) (lf 8486457120597125791768) (lf 1482805) (lf 1482805)) (node (lf 62128917192777) (lf 8265123229802647207990) (lf 62128917192777) (lf 62128917192777)) (node (lf 679987) (lf 8560009907512451268628) (lf 679987) (lf 679987)))) (node (node (node (lf 79791760533807327459983364) (lf 3326221) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 7084274890716363292816) (lf 954865384912748602) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 35738356244535) (lf 8043744272225569259548) (lf 35738356244535) (lf 35738356244535)) (node (lf 12765570287405265141786) (lf 9150593972437638709312) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1187857) (lf 3408193) (lf 1187857) (lf 1187857)) (node (lf 15637880997) (lf 1008923970718318603) (lf 15637880997) (lf 15637880997)) (node (lf 14295867593) (lf 8634031084182186917932) (lf 14295867593) (lf 14295867593)) (node (lf 1859683) (lf 963886876006727764) (lf 1859683) (lf 1859683))) (node (node (lf 10671562899) (lf 3506553) (lf 10671562899) (lf 10671562899)) (node (lf 4228243499) (lf 7896017195049270280216) (lf 4228243499) (lf 4228243499)) (node (lf 129206509461699) (lf 9150539922645040398388) (lf 129206509461699) (lf 129206509461699)) (node (lf 7181459499) (lf 8560226073697495678984) (lf 7181459499) (lf 7181459499))) (node (node (lf 121506840682651) (lf 963864884028997643) (lf 121506840682651) (lf 121506840682651)) (node (lf 1499191) (lf 8634085116382599184408) (lf 1499191) (lf 1499191)) (node (lf 1008921229322158224) (lf 9150449853951027707962) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 2040055) (lf 828753601236353050) (lf 2040055) (lf 2040055)))) (node (node (node (lf 614411) (lf 3391773) (lf 614411) (lf 614411)) (node (lf 15235080355) (lf 954868679756480523) (lf 15235080355) (lf 15235080355)) (node (lf 12819325111) (lf 9150638988642703196188) (lf 12819325111) (lf 12819325111)) (node (lf 15101305045) (lf 954873079682203720) (lf 15101305045) (lf 15101305045))) (node (node (lf 11879456905) (lf 3244369) (lf 11879456905) (lf 11879456905)) (node (lf 90068884478223274941366282) (lf 119856096477274) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 127007083520195) (lf 8634112148975479734316) (lf 127007083520195) (lf 127007083520195)) (node (lf 15571108004) (lf 981902374027870294) (lf 15571108004) (lf 15571108004))) (node (node (lf 18143619751945) (lf 918817891967762443) (lf 18143619751945) (lf 18143619751945)) (node (lf 1450033) (lf 8264979098121896673304) (lf 1450033) (lf 1450033)) (node (lf 13758980237) (lf 9150639001836842729524) (lf 13758980237) (lf 13758980237)) (node (lf 876589) (lf 6125012663782550487052) (lf 876589) (lf 876589))) (node (node (lf 8117414157133615890572) (lf 837768496066019380) (lf 8117414157133615890572) (lf 8117414157133615890572)) (node (lf 12416639157) (lf 8043591149838238384156) (lf 12416639157) (lf 12416639157)) (node (lf 1744981) (lf 8043735281518988918842) (lf 1744981) (lf 1744981)) (node (lf 140754200363192) (lf 936849887898239002) (lf 140754200363192) (lf 140754200363192)))))) (node (node (node (node (node (lf 286725) (lf 17249001711) (lf 828755800662294560) (lf 286725)) (node (lf 4228112411) (lf 918833289358835764) (lf 4228112411) (lf 4228112411)) (node (lf 12416639129) (lf 9150395794262824747036) (lf 12416639129) (lf 12416639129)) (node (lf 120960574963860) (lf 8265105217603160948794) (lf 120960574963860) (lf 120960574963860))) (node (node (lf 1155085) (lf 3211553) (lf 1155085) (lf 1155085)) (node (lf 10773132750418740527108) (lf 1008911876090232839) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 7084410014100092207262) (lf 8264952087519248678956) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 14832738461) (lf 8634040106774604464200) (lf 14832738461) (lf 14832738461))) (node (node (lf 7674638256168252833928) (lf 3391829) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 129204361732267) (lf 123152819290119) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023044291) (lf 1116987273641852972) (lf 127008023044291) (lf 127008023044291)) (node (lf 65428391780423) (lf 9150593984532266614870) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 10268876937) (lf 1008889885857349643) (lf 10268876937) (lf 10268876937)) (node (lf 11216124826914795126800) (lf 7527136356769936703512) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 990906280989769868) (lf 9150422830154240180278) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 62129856929895) (lf 7453178237092054122508) (lf 62129856929895) (lf 62129856929895)))) (node (node (node (lf 1597579) (lf 2105569) (lf 936849888703545382) (lf 1597579)) (node (lf 35736342732825) (lf 864791188308672523) (lf 35736342732825) (lf 35736342732825)) (node (lf 1414164371814629418) (lf 7379562406379015110684) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 5839167561) (lf 7896107289032050409536) (lf 5839167561) (lf 5839167561))) (node (node (lf 7526974222789667537028) (lf 3244331) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1368103) (lf 1035937874786959432) (lf 1368103) (lf 1368103)) (node (lf 106115288670369) (lf 8633913990591875072044) (lf 106115288670369) (lf 106115288670369)) (node (lf 15101321423) (lf 8265096220299510841420) (lf 15101321423) (lf 15101321423))) (node (node (lf 46732801155093) (lf 3277151) (lf 46732801155093) (lf 46732801155093)) (node (lf 24741897609229) (lf 136348770959472) (lf 24741897609229) (lf 24741897609229)) (node (lf 57729796874249) (lf 7896071253637961613364) (lf 57729796874249) (lf 57729796874249)) (node (lf 135805726941383) (lf 1117012562409291866) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 85232590957989897410068490) (lf 864776899690758172) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 3959873587) (lf 9150485864056349065240) (lf 3959873587) (lf 3959873587)) (node (lf 13893198023) (lf 8043735279319965663286) (lf 13893198023) (lf 13893198023)) (node (lf 1076488969238724782) (lf 1071957875780075532) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 10000375941) (lf 3178761) (lf 8781587038866296668234) (lf 10000375941)) (node (lf 123708011454623) (lf 100063074762763) (lf 123708011454623) (lf 123708011454623)) (node (lf 12685107381) (lf 8486421093999130017820) (lf 12685107381) (lf 12685107381)) (node (lf 6510157849) (lf 9150539929242110165056) (lf 6510157849) (lf 6510157849))) (node (node (lf 1187979) (lf 3424567) (lf 1187979) (lf 1187979)) (node (lf 15637733541) (lf 963886877818667092) (lf 15637733541) (lf 15637733541)) (node (lf 13624729795) (lf 7822338316140471222316) (lf 13624729795) (lf 13624729795)) (node (lf 141302345490641) (lf 9150593979034708475980) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (node (lf 846773498580123812) (lf 7822194189957278826520) (lf 846773498580123812) (lf 846773498580123812)) (node (lf 99739700883462732043010058) (lf 8043699249423435006004) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16712016103) (lf 828747002958528520) (lf 16712016103) (lf 16712016103))) (node (node (lf 18143888236565) (lf 819749693805658123) (lf 18143888236565) (lf 18143888236565)) (node (lf 103916265447603) (lf 8265105198911463276568) (lf 103916265447603) (lf 103916265447603)) (node (lf 114912858317001) (lf 8486511180285328752694) (lf 114912858317001) (lf 114912858317001)) (node (lf 1859795) (lf 936849887495585812) (lf 1859795) (lf 1859795)))) (node (node (node (lf 110511187370117) (lf 3293455) (lf 110511187370117) (lf 110511187370117)) (node (lf 8265006124671490523280) (lf 1035930175722176523) (lf 8265006124671490523280) (lf 8265006124671490523280)) (node (lf 34638576148527) (lf 9150548916650155622428) (lf 34638576148527) (lf 34638576148527)) (node (lf 122610245001371) (lf 7822338331533634011208) (lf 122610245001371) (lf 122610245001371))) (node (node (lf 2214731785) (lf 3162439) (lf 2214731785) (lf 2214731785)) (node (lf 15637880969) (lf 117655261069323) (lf 15637880969) (lf 15637880969)) (node (lf 14295867525) (lf 8486466138791496826924) (lf 14295867525) (lf 14295867525)) (node (lf 1925347) (lf 8486511196778003169364) (lf 1925347) (lf 1925347))) (node (node (lf 14429905049) (lf 3383707) (lf 14429905049) (lf 14429905049)) (node (lf 11879702699) (lf 810731503327019032) (lf 11879702699) (lf 11879702699)) (node (lf 8634058124478226456714) (lf 8265123228703135580212) (lf 8634058124478226456714) (lf 8634058124478226456714)) (node (lf 131407411962059) (lf 6272559594774731063308) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 88521223348365) (lf 1035922479140667403) (lf 88521223348365) (lf 88521223348365)) (node (lf 101717107957927) (lf 9150638986443679940632) (lf 101717107957927) (lf 101717107957927)) (node (lf 6107619411) (lf 8265042167208377647162) (lf 6107619411) (lf 6107619411)) (node (lf 2023639) (lf 7305676349792728727578) (lf 2023639) (lf 2023639))))) (node (node (node (node (lf 286731) (lf 17248936127) (lf 936849888300892192) (lf 286731)) (node (lf 1319071) (lf 981883680853491723) (lf 1319071) (lf 1319071)) (node (lf 106115288703129) (lf 8043600157037493141532) (lf 106115288703129) (lf 106115288703129)) (node (lf 7986667591) (lf 981886980865081402) (lf 7986667591) (lf 7986667591))) (node (node (lf 81000834017446539126980612) (lf 3326241) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1351843) (lf 1035933476740448320) (lf 1351843) (lf 1351843)) (node (lf 175926223028256) (lf 9150395803058917769260) (lf 175926223028256) (lf 175926223028256)) (node (lf 12913153249393756520526) (lf 8486484168583169130568) (lf 12913153249393756520526) (lf 12913153249393756520526))) (node (node (lf 10403094675) (lf 3178841) (lf 10403094675) (lf 10403094675)) (node (lf 129204361715875) (lf 1117015862219309152) (lf 129204361715875) (lf 129204361715875)) (node (lf 1035945575462789314) (lf 8264961099116549947444) (lf 1035945575462789314) (lf 1035945575462789314)) (node (lf 131407277777123) (lf 1053959968065929302) (lf 131407277777123) (lf 131407277777123))) (node (node (lf 12416393353) (lf 1053925885017407512) (lf 12416393353) (lf 12416393353)) (node (lf 106114751783085) (lf 8486367048604578218008) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 7822320307239519846454) (lf 6376005711) (lf 6376005711)) (node (lf 13503521126143666995246) (lf 7010483400919983849484) (lf 13503521126143666995246) (lf 13503521126143666995246)))) (node (node (node (lf 873787397950750852) (lf 17248821441) (lf 828759099868315690) (lf 873787397950750852)) (node (lf 53330676293661) (lf 918834384642424843) (lf 53330676293661) (lf 53330676293661)) (node (lf 105016045559979) (lf 8633941003393546321948) (lf 105016045559979) (lf 105016045559979)) (node (lf 8120967255) (lf 900825486107148352) (lf 8120967255) (lf 8120967255))) (node (node (lf 139275) (lf 3211569) (lf 139275) (lf 139275)) (node (lf 88859811120685952352403462) (lf 963882476215304203) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 9445602264933595545776) (lf 8633941012189639344172) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 14967070879) (lf 8265105227498765598796) (lf 14967070879) (lf 14967070879))) (node (node (lf 83418980732527781374738436) (lf 3490145) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288703013) (lf 7822122132363240767512) (lf 3288703013) (lf 3288703013)) (node (lf 13490512009) (lf 9150449850652492824628) (lf 13490512009) (lf 13490512009)) (node (lf 9076870068535266394310) (lf 1117015860944175200) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 120407060603027) (lf 981870490002604060) (lf 120407060603027) (lf 120407060603027)) (node (lf 12148170899) (lf 8265060162915189489688) (lf 12148170899) (lf 12148170899)) (node (lf 16040714439) (lf 954863184077553718) (lf 16040714439) (lf 16040714439)) (node (lf 7584161873) (lf 7305604288900155785236) (lf 7584161873) (lf 7584161873)))) (node (node (node (lf 1220741) (lf 3293449) (lf 1220741) (lf 1220741)) (node (lf 106113677893777) (lf 864793387331960843) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953559213) (lf 7896161312436369653788) (lf 12953559213) (lf 12953559213)) (node (lf 12691900407449786056728) (lf 9150548936441364922432) (lf 12691900407449786056728) (lf 12691900407449786056728))) (node (node (lf 1302667) (lf 3440955) (lf 1302667) (lf 1302667)) (node (lf 12416508041) (lf 1035944469373550603) (lf 12416508041) (lf 12416508041)) (node (lf 15235375299) (lf 8633995055385167888428) (lf 15235375299) (lf 15235375299)) (node (lf 141302345375905) (lf 1053954470507790412) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 117110136283269) (lf 3391859) (lf 117110136283269) (lf 117110136283269)) (node (lf 846773498580074636) (lf 774702706307989528) (lf 846773498580074636) (lf 846773498580074636)) (node (lf 113813212455107) (lf 9150503893848021368884) (lf 113813212455107) (lf 113813212455107)) (node (lf 16712016103) (lf 828753600028393480) (lf 16712016103) (lf 16712016103))) (node (node (lf 1279039888305635348) (lf 864785690750451723) (lf 1279039888305635348) (lf 1279039888305635348)) (node (lf 103916265447573) (lf 9150548914451132366872) (lf 103916265447573) (lf 103916265447573)) (node (lf 114912724066449) (lf 9150620988537844842550) (lf 114912724066449) (lf 114912724066449)) (node (lf 2023543) (lf 828750302701420570) (lf 2023543) (lf 2023543)))) (node (node (node (lf 13490069641) (lf 3162395) (lf 13490069641) (lf 13490069641)) (node (lf 2886000675) (lf 102263910432826) (lf 2886000675) (lf 2886000675)) (node (lf 12953575611) (lf 8486511165991677591580) (lf 12953575611) (lf 12953575611)) (node (lf 999920078253801626) (lf 918844282663174216) (lf 999920078253801626) (lf 999920078253801626))) (node (node (lf 5436088337) (lf 3293511) (lf 5436088337) (lf 5436088337)) (node (lf 1044936279761125512) (lf 1008926169741606923) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 1630279) (lf 8486484153190006341676) (lf 1630279) (lf 1630279)) (node (lf 15504007363) (lf 1035944470044786772) (lf 15504007363) (lf 15504007363))) (node (node (lf 14429905055) (lf 774702701744422923) (lf 14429905055) (lf 14429905055)) (node (lf 11745452199) (lf 8633895965198249279512) (lf 11745452199) (lf 11745452199)) (node (lf 5436448843) (lf 8486511179185817124916) (lf 5436448843) (lf 5436448843)) (node (lf 130857656139978) (lf 7305577262904345001996) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 121506840682637) (lf 94565516541963) (lf 121506840682637) (lf 121506840682637)) (node (lf 12416639143) (lf 7379472334386467536924) (lf 12416639143) (lf 12416639143)) (node (lf 14295916691) (lf 7822338323837052616762) (lf 14295916691) (lf 14295916691)) (node (lf 16577650871) (lf 8560054946807259938842) (lf 16577650871) (lf 16577650871))))) (node (node (node (node (lf 548899) (lf 16577716415) (lf 828759099465662500) (lf 548899)) (node (lf 12819095707) (lf 1053941278180196404) (lf 12819095707) (lf 12819095707)) (node (lf 12953526425) (lf 7084387479601361141788) (lf 12953526425) (lf 12953526425)) (node (lf 14967038163) (lf 9150593969139103825978) (lf 14967038163) (lf 14967038163))) (node (node (lf 95118293082253) (lf 3162407) (lf 95118293082253) (lf 95118293082253)) (node (lf 11611185285) (lf 105562445316160) (lf 11611185285) (lf 11611185285)) (node (lf 106115691421857) (lf 7822239236948668891180) (lf 106115691421857) (lf 106115691421857)) (node (lf 12913153249393488019486) (lf 1008916275210747976) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 1466515) (lf 3359067) (lf 1466515) (lf 1466515)) (node (lf 8633859947400709554314) (lf 126453166243942) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 5436416071) (lf 7822257255745224917044) (lf 5436416071) (lf 5436416071)) (node (lf 131407277777095) (lf 8634085152666482901082) (lf 131407277777095) (lf 131407277777095))) (node (node (lf 828750302635262088) (lf 774704900767711243) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 106114751766673) (lf 7527172385566955733016) (lf 106114751766673) (lf 106114751766673)) (node (lf 7449731147) (lf 8486403093894271664182) (lf 7449731147) (lf 7449731147)) (node (lf 13503516619794991923246) (lf 828755799320117260) (lf 13503516619794991923246) (lf 13503516619794991923246)))) (node (node (node (lf 2483101701) (lf 3227907) (lf 909828291610361904) (lf 2483101701)) (node (lf 87046201075363972919820304) (lf 954863185889493046) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 105015911211163) (lf 7896107269240841109532) (lf 105015911211163) (lf 105015911211163)) (node (lf 8120885273) (lf 918839884616663104) (lf 8120885273) (lf 8120885273))) (node (node (lf 253963) (lf 3326257) (lf 253963) (lf 253963)) (node (lf 15503581351) (lf 1035940073810214988) (lf 15503581351) (lf 15503581351)) (node (lf 9445602263833815416992) (lf 7822320301741961707564) (lf 9445602263833815416992) (lf 9445602263833815416992)) (node (lf 1843297) (lf 9150548943038434689100) (lf 1843297) (lf 1843297))) (node (node (lf 117108257235091) (lf 3457383) (lf 117108257235091) (lf 117108257235091)) (node (lf 103915728511147) (lf 8486204919017992585240) (lf 103915728511147) (lf 103915728511147)) (node (lf 15638077641) (lf 8043681235024925491252) (lf 15638077641) (lf 15638077641)) (node (lf 9076870068535266164902) (lf 1117021358502314090) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 120409073901723) (lf 1053928081825431563) (lf 120409073901723) (lf 120409073901723)) (node (lf 12550824099) (lf 7896161310237346398232) (lf 12550824099) (lf 12550824099)) (node (lf 53331750395977) (lf 8486466144289054965814) (lf 53331750395977) (lf 53331750395977)) (node (lf 974931) (lf 7010483405318030360596) (lf 974931) (lf 974931)))) (node (node (node (lf 581639) (lf 3244301) (lf 581639) (lf 581639)) (node (lf 123705863905425) (lf 918836583665713163) (lf 123705863905425) (lf 123705863905425)) (node (lf 12684992669) (lf 8634031075386093895708) (lf 12684992669) (lf 12684992669)) (node (lf 1558297154224275482) (lf 8486511185782886891584) (lf 1558297154224275482) (lf 1558297154224275482))) (node (node (lf 1695903) (lf 3277119) (lf 1695903) (lf 1695903)) (node (lf 11879620745) (lf 116557561593940) (lf 11879620745) (lf 11879620745)) (node (lf 14295867587) (lf 8043735273822407524396) (lf 14295867587) (lf 14295867587)) (node (lf 9445746397716005126304) (lf 8265105231896812109908) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 7822230218758660702340) (lf 3408249) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 4228259887) (lf 7379508360984463310872) (lf 4228259887) (lf 4228259887)) (node (lf 129206375243971) (lf 8486457135990288580660) (lf 129206375243971) (lf 129206375243971)) (node (lf 1908937) (lf 1071957875511640072) (lf 1908937) (lf 1908937))) (node (node (lf 88521223397525) (lf 954857684640038919) (lf 88521223397525) (lf 88521223397525)) (node (lf 828761849185206420) (lf 981868289167409176) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 8265082710607389065360) (lf 7379562422871689527354) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 7986798679) (lf 828752501724708890) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 106507) (lf 3293467) (lf 106507) (lf 106507)) (node (lf 15235063971) (lf 900825487919087680) (lf 15235063971) (lf 15235063971)) (node (lf 12953575583) (lf 1035913683719208988) (lf 12953575583) (lf 12953575583)) (node (lf 14832853205) (lf 8265096218100487585864) (lf 14832853205) (lf 14832853205))) (node (node (lf 11879456909) (lf 3342667) (lf 11879456909) (lf 11879456909)) (node (lf 58827831877675) (lf 1053962166686400523) (lf 58827831877675) (lf 58827831877675)) (node (lf 98531217821732469624815622) (lf 8634085127377715462188) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1908963) (lf 1117009263874408532) (lf 1908963) (lf 1908963))) (node (node (lf 117659959279768) (lf 864774695634010119) (lf 117659959279768) (lf 117659959279768)) (node (lf 16040452263) (lf 7527109335172172431384) (lf 16040452263) (lf 16040452263)) (node (lf 14027432139) (lf 8634112153373526245428) (lf 14027432139) (lf 14027432139)) (node (lf 1071985919098699946) (lf 8559955859918876213260) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 8117414157133615939732) (lf 819754091852234763) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 16577454263) (lf 9150359765465805717532) (lf 16577454263) (lf 16577454263)) (node (lf 14698569923) (lf 918836586081779770) (lf 14698569923) (lf 14698569923)) (node (lf 1153058410315186360) (lf 855785094605422618) (lf 1153058410315186360) (lf 1153058410315186360))))) (node (node (node (node (lf 1335429) (lf 140753998954686) (lf 8781442903887011250214) (lf 1335429)) (node (lf 14966841503) (lf 1116991671687872523) (lf 14966841503) (lf 14966841503)) (node (lf 9150449853405433594008) (lf 8264979100320919928860) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 16577716439) (lf 9150639005135377612858) (lf 16577716439) (lf 16577716439))) (node (node (lf 112710479093893) (lf 3309863) (lf 112710479093893) (lf 112710479093893)) (node (lf 1351813) (lf 981894679258415176) (lf 1351813) (lf 1351813)) (node (lf 141300197744817) (lf 9150404810258172526636) (lf 141300197744817) (lf 141300197744817)) (node (lf 15101321435) (lf 1053952271484534856) (lf 15101321435) (lf 15101321435))) (node (node (lf 1220629) (lf 3539291) (lf 1220629) (lf 1220629)) (node (lf 1417261) (lf 128652189499498) (lf 1417261) (lf 1417261)) (node (lf 4899528713) (lf 9150422829054728552500) (lf 4899528713) (lf 4899528713)) (node (lf 128108608413863) (lf 1035947768579670106) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 50031738740763) (lf 819740903416971292) (lf 50031738740763) (lf 50031738740763)) (node (lf 3691421747) (lf 8265042148516679974936) (lf 3691421747) (lf 3691421747)) (node (lf 14027448523) (lf 8633995060882726027318) (lf 14027448523) (lf 14027448523)) (node (lf 16040943823) (lf 891813890684928012) (lf 16040943823) (lf 16040943823)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 1071965575314260038) (lf 9463472261)) (node (lf 106113677910173) (lf 1008906378532012043) (lf 106113677910173) (lf 106113677910173)) (node (lf 855787295844155546) (lf 9150485866255372320796) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 8120868937) (lf 8265096213702441074752) (lf 8120868937) (lf 8120868937))) (node (node (lf 385055) (lf 3506485) (lf 385055) (lf 385055)) (node (lf 1035927981531652258) (lf 112159515082828) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1630403) (lf 8486403088396713525292) (lf 1630403) (lf 1630403)) (node (lf 6510223393) (lf 981896876469731404) (lf 6510223393) (lf 6510223393))) (node (node (lf 99516339658901) (lf 3162479) (lf 99516339658901) (lf 99516339658901)) (node (lf 103915460059277) (lf 6641602569237720039448) (lf 103915460059277) (lf 103915460059277)) (node (lf 1044949476249747592) (lf 900818889037381684) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 62129454243913) (lf 828743704423596040) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 8043618172539944263818) (lf 1116978477548142603) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 169328347856932) (lf 8634031073187070640152) (lf 169328347856932) (lf 169328347856932)) (node (lf 101553310987325458780586000) (lf 8486484158687564480566) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 1666396739890462770) (lf 828753600833699860) (lf 1666396739890462770) (lf 1666396739890462770)))) (node (node (node (lf 9740205138888510980100) (lf 3162383) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 8264866511433774596240) (lf 963872580610506763) (lf 8264866511433774596240) (lf 8264866511433774596240)) (node (lf 35738356244527) (lf 8265105201110486532124) (lf 35738356244527) (lf 35738356244527)) (node (lf 122610379350219) (lf 9150620994035402981440) (lf 122610379350219) (lf 122610379350219))) (node (node (lf 1140957193) (lf 3440961) (lf 1140957193) (lf 1140957193)) (node (lf 15637717129) (lf 1008923973604081750) (lf 15637717129) (lf 15637717129)) (node (lf 1679561) (lf 954857686519414828) (lf 1679561) (lf 1679561)) (node (lf 7181492323) (lf 9150548947436481200212) (lf 7181492323) (lf 7181492323))) (node (node (lf 12282175635) (lf 3539321) (lf 12282175635) (lf 12282175635)) (node (lf 7449468971) (lf 8043591147639215128600) (lf 7449468971) (lf 7449468971)) (node (lf 129207314800843) (lf 8265105214304626065460) (lf 129207314800843) (lf 129207314800843)) (node (lf 7181262891) (lf 5682263784414951669772) (lf 7181262891) (lf 7181262891))) (node (node (lf 86322065875085) (lf 981879282806915083) (lf 86322065875085) (lf 86322065875085)) (node (lf 11437512784544503578662) (lf 1008889886931681304) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1008921229187940496) (lf 7527172404258653405242) (lf 1008921229187940496) (lf 1008921229187940496)) (node (lf 16712130791) (lf 7453232287984164061210) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 1155211) (lf 3440925) (lf 1155211) (lf 1155211)) (node (lf 12013887651) (lf 954868683447631936) (lf 12013887651) (lf 12013887651)) (node (lf 12819325103) (lf 1116978477548830748) (lf 12819325103) (lf 12819325103)) (node (lf 15101305037) (lf 9150539933640156676168) (lf 15101305037) (lf 15101305037))) (node (node (lf 14026940553) (lf 3260753) (lf 14026940553) (lf 14026940553)) (node (lf 90068884532267570048622602) (lf 1117012562409111563) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 118211393167559) (lf 1035922479812231212) (lf 118211393167559) (lf 118211393167559)) (node (lf 1892455) (lf 9150566962934502342742) (lf 1892455) (lf 1892455))) (node (node (lf 2214797333) (lf 954846689523597323) (lf 2214797333) (lf 2214797333)) (node (lf 35737416622125) (lf 8633913979596758794264) (lf 35737416622125) (lf 35737416622125)) (node (lf 121509793849485) (lf 1116991671688364084) (lf 121509793849485) (lf 121509793849485)) (node (lf 925773) (lf 6272586616372495335436) (lf 925773) (lf 925773))) (node (node (lf 1302559) (lf 864790088797028363) (lf 1302559) (lf 1302559)) (node (lf 101717107974297) (lf 8264952078723155656732) (lf 101717107974297) (lf 101717107974297)) (node (lf 5704933397) (lf 8265096210403906191418) (lf 5704933397) (lf 5704933397)) (node (lf 2105565) (lf 1044936278955327514) (lf 2105565) (lf 2105565)))))))
set_option maxRecDepth 524288 in
private def p44213 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x46fe2458232a37b239c42351bb880e0fe28a5d14b018946e61ad9124a36f04148d851b58ada176a8d9c8e911eb258c47a51b181060d9c06d4567810a159a42fc053018a217c4b0884700be001c89448eb8202097a431c0c510be218c4b08953108e23ac02e800909e546b6062885f10c625844a9884711d646b4279456b810a15aa8d7c36901b5018e0319169047146b6004805ea35700cc04751a98d6e1a5a8cdc0e90b26466a8d2c58b00a612ec8d251a780a6469628d84f4a34723e42e0512da25a0312434c86901894686062885f12c2211c02f519f8d7a41f28cec84b11f9466e290883980a620e28ccc85f018944a689482aa929f25944a787bea323014c8c85197909622c28cac0e72327014c0315191806e016a8c7c053228d46362458388a3171af42e2514ba2960ab246bc94511ad44ce0629133047122ae49488aaa27b020c89e48f191b223c28c4c92910ed45268a480c490c321840625139884a031489c81a0a0fb03142e2907d10bd461e8b48232a30b014c06f808b00ba460e425885685f7109417d518180f60bea466c965119945fe4a288a8a2fb240c46c885ca2f722ac494885aa2c301fc07b834122c145e64ac88dea2ef440c5b28d59024a300a881d1030246049c62b5103977e04ac59c491992ca2462465d103119525664ad895890cf219c062490792ca241a85dc3a10781228e45190bb070921162468845119545d616083f8a2e70e841df511d81ea44728b8c5a501b5225e0798896a2df086c1f68170a2cf0e848b35137818a44dc452516d92c2228a8b5c953113545a6444884b92a6212a8b3c3bf04fa10a28b2c9671195444e88987f2a2c722944578386a15701048555115a22a1fca42ac96310a944868908386a2c30124052515f92c622928a5d14b1135457612984b6a2a701548a9514990be2584429489780fe00fc052483f807e01040fd483d91e2031441f88689067225c44f8833107a211c4779148a2b7218c0624839818a217c43188331072211c4759149a292017a8acc0c509ea218c8abc95311d5455644f892911dd454e13782aaa2a3022c1c2914f90aa22be4b188aea29b02142cf80daa297254c43148b5907a22d28a4c00909e9447603f81e72239451e02d911f818a447c4235145928a21d28a1c8e7110942f685e8384a25f44bc44b514192c2225a438c96310e144fe0418371227b09cc18e48e792c2239a89dc0c5227321c489bc96310c144d64428234a25b44b44335133a23e22120dfc081037d44c60868170a25f2584423486b92c621aa893c083224d4276042909ca25b0aa4895c83d113d24f64b2893ca253227c062883d10cd449e1b88318838702040e1512584de0aa20e1c1150385448e1c29121818a22b488fc96110bd447602380a4a2371de468350f5969218cc5a150c7853a431a464c0810385210e42188c884fb43d4465427b84f609f43e650d988a21a1c86c51198e9a1fd288bc19d039d44561e0911392ae22ee4b288baa2230df4246510f87520f52886c7e3105a10143fc510b8f7a0f0246dd0a1005d211642288daa213238424751078bca195a882c231091d440e42288db091d440624783e121ff236c461c967118543f6117848ea1f709240a081f6a1f3179c32b50f78bd222f634281410c0d210645e848f1082237a87ac967117143ce1cf83c0a1e301c429f50ef8cf22012484c95b1211245e48b896710f543b63ee881ca1d7247449888d0a1d3259c48b50e7922e259c4aa50e59082231c1f050e3887a10fc1db8316a1c321fc86fc95b11794376343809904a207e286dc28106e60c5a86cc24f013207e286bc451100943561b883148bbf0dbc18b45d58baa03342ef50d3803a00ac27650d184ea09cc22050cf887a1104041827306e20c5a19dc27306760c52866c46f0879432e3ff88030cfe098412f8211095d41ee263907aa19302142d384c70ad5431e20690c5889a0f4a861c185218304340a847fd90561ff27accf5b1eba14747ac50bf870e42f644b90bb92c222b285cc449088142de3ee87faa16b16b410e861d0d6942ce41490b1889e2012857c0cd01ae097a7adc5230a2e3d6a856c50d0fd6142a855c0fb032201ca854c50d214f1c4438d87cca14b111c1d583d2a147034c01750a184ea09dc3e6509f8b4e142a84ec5a90ad5426e68384491c41426607d820f0316097284bc5b101b5425633f8586a127168c848c2130d69423e41687fca11b1f9c78345c38b16170a845c0fb041e062c12f492192c22482844c18504cf04340a9426184ce03241304ddd996611246ee50878fba1fe2842c6c90b461772841c0d504c54206080839aa0ff16fc473907d92c223e283dc0850b4e158a367c6cf0d9a2012363c6c70d86201283cc21304ba097c41786c5100941c604284c120e141de2d0852b20eb12fc286507381fe14e403950718aee167c2b1506f8be617d43e5906d87a60a4e1528293005d41ae343906988ae2012833c45120cb1a1c402506386e60c62830c2790629417e33f8804a0bb151432d505b822604740fb50598b96174c06d5057823a06f282ad0551dd618a478250558c5e18ec76e50538bda17bc0175051874e1174213504f84f20dbc15f504d8d1a179c32a504ba09618bc3198e2aa097389c3228e4aa09341246c886451b69412631786331b2916e62dc85bd1d8d) (q (ReplayFast.packedGroup 6 0x46f402e529b8cea19fc0de801d014d4a6601f80a6a52f0db42d287a6a52b04540fa52938be219aa948c215022a06ea947c66520ad1b663d487010f211b4e36c87ff0da54a36045922d04694a2e10a818902e14a262038178a50f17c433a869b0cd54a160cb8170a507043c10681d70375487625f861d24394a060dd81bf023a19aa8b1c32104da458a896c07900aa0d84103912ca4ff083c24e8264a3c31bd48f0527d8e421c9c3e6527b8d0a201293cc7e91035132e35286d08993132c26487cca4ef23c4279513980f60d7489c527588aa0f4a839c07b06ba10948395273a25e0aaa938c343100912ae8cd84ec894b12ac2528804a4df1684286524b82ae1a140fc449f83ce492a24ac495093e201232ac5e50ca949b61359191225e0aa2935c7c10fed49a61d483d2a4cf16b428952658a5a1432931c58f1261498610d80daa4bf1b2413244a38946201292ec7e7104e1a9440f525ba30602321e8c04d021a0f4492cc18902a149561079254a4af08740b85255894e494e0c6825ca4a30db41cd524f8f3e206a926c775137148261ad826f00f601548ad886722d622ac904524b830a0972924c0df0066016a923c35f22b5491632881a6a4871b2413152419052207291fc21f090d48f63418804a4770dac10f91caa473087c911523782a6056c08883d2a46b1bb43ba52338d7e16fa918c10d02f147a610d91e8a45f1bfc286522d90aa221a8c3c0330392461a915c2ab002e13d2914c3dd0559489e29882f0a44b0d5438187ab0f21488e1bc9096a443464c8ce85bea43f149435f919322d208d290ec5ad0a15469e07681cd0072469a90dc3a1084d48663418606a34f0c8c8d35217811647568ea8856a42b168428552138d7e08d2908c5a10bad483e468891d0ca90d161a288048937126c40251678a52464a096d167025942fe1aa87030f5642fc1555135926244d28d1c931234547e68fc8486a41b1b9c3ba520b897e144a904c2a906020f742108486a40f10840d05205a25e46e2901c84b00bd48062d79074a31b03a4292918ca3ff1bec17851fd8fba1fd28fdc4870fce47e61bc881aa3ef1f9c40d51f5843644c28f9c37923e316bc06d516386a6458c17e51ef91f216fa8e7c4210912121a8e3c84b2325470e425805aa35703e42c180a8a34f022c8bd82fc914701ec190826d11453ee61368fb8a337131426187cca3330824498518d8f5a16442e0518b904a421a8c2c8270fce1a9440d5155918622e27dccfb905f9432e071803b065a432a8a8c17322971fbc1fc5129a2aa13d285ec0552179018e029806291470d4c45150cb80ee45427adc077238d3d6602a912892cf01548a5496581e2470a4b1c07d233520ce02b8832896b015425a42fb80f60bea4b0c58f2315256e1ab918c92a7167434c495180ee46124a6c73b1eb1252e34390ca929316348d3494780ee46aa4a2c5251eb5017e029805e80b7014c02d406180a6018202ec05300b9068603c81a085530154154408f80ee023a049c07701250bf603d82fc834701e40d141a780f2069a27bc05709ed13d602b84f4811701dc045454980fa1522279c05709e513ee02b84fa89f3015c27c42af80aa0aba156c0550559151e03e85468a9701f42a5408d80ee0232048c07701210c0603d83008a9b01f42a642ff80f60bfa0d2c079034924fe0c691ce918f256c463487d92ca21f241bc953106d24e64a989389223254c488489392a6224a436c95310d924c64b091989063258441848f392c224fa472c96111e5238e47288e291a7239446948c191ca2302441c8e5110524be498892e923b24c448e490b9262242a440c931110124de4a589369077259c41d493592ce24d246cc8d9129124ee46c893a92572364495490391b2240a494c929128d22564948894924f25144934913928a244a445c945111520d64b188349123258c44847bf92a21efa41dc94d0f7d006641d8018906f20dc00c4835906a0062418c8310031461e0738053230d46e602a91b8a1f71a1487d51ed8fc21fe286dc08321b5177e04185dea1ab020c86a433b81060cea842c1032109158e0428562815b01fc05640a980fe02a22b2c0850ac915a60428568863b020c18e431581060c5218bc083062d0c660418318a0c3020c830431b81060c6a053c07f014d029603f80a4815701fc05550578102415a0dec081037906ee04081ba838302040e0509f898e427a8f5c827100947a61bc91709147228c17e51e7841e06340b85187a30e016a8f2c20f030a44c28f1c1830469018e35f852500c54786379802ea3bf1aec11c51dd8b0617628edc325115d4626417905e83eb083c0c5817083e707d440181f2a2ff20ac892c7e10fe93ee68ea88a69f233e440e481c71ee13e467c881cb1f7122be1ab80ed09160e12452c8af1149424e417844f20bd2356364909290eb01e40d3830122fe21d244fc1030bb1226e8c4889e896b0d841038425224a11ac44d895311a912b625a8801095923de46c88f690df258443750bda24a0bdc85e51d98b4a161a8ebc07701c60cb401d808aa3ab254c4498288a3a7020410c91caa3a3043c01751cf841e0fbc0b85137841e036a839d1370601418e041906290cb011483942ab80aa0aaa062c8650189473608285a101b5472e08291c98b46036a8e3d149011d47161c880daa387146c8e0c7ad0b81) (ReplayFast.packedGroup 6 0x3db2231ca51019e0344243802302f2289492e8a65045e11942318fc1202229cc0b88189031e06344b4817b010a01fc03a808113fa3e447bd8fd51f523d04322863b0072037c52a806114ba211c97884dd1262298c2a18a589f2301fc7c88f61025619149c7ca5d271b138452a4f91810a01fc7c886450c76295452e84dd0ae62962808c023019e10740b84fc18046033c0bc8fc114e6402e3f088250ff13f065288a250046033c0b8817901a2121c04280811f82066c804c5f10d5619ca7e0c1c5019e008c0bc80d1090e031c92e82629e9b3fdc7ce81cb1f81066e03f938d107a11740cd8a62907b3e740e4900883374e340cd89690c12021403f807508c64974532822f1f1a40340e586531f6a40440c3861d1e9a402c06f86450976164c41e84f2a71b02047e78ff7045e11749c5d25d14c94e263f3881ea70f012c054538591760ccc1e2538384fe0a043e6538180f60d4c433537fa5ee115c05351b38b2612ec27d91b30a994df608285daa6f7078c19f80aca4cb12fc93253798b2e12ec38484faa6ef1c2427c53758aca15ac33c9300a6e701f42ca8930a6e30d84105915a850f09ac143536f82860f6a9b6c6b90d2d4dae07b833901514da610b843703754d9e08093658422036a9b1c10126c3084c06d535f8b5e14429aec5a10bb14d6e1b3833526b309cc18a5357808601ca9aad33501b602042205327a64e107c108825d08aa09949a9c68123d54c9e108825d04ca1a043f0882b264e112c4025351a53a13ca9a7c5af10354d3608180f51ee54a9e2c6851b254e13e29a5c76122c54d2601993478ae202329a2c6530a8d4d061919340a68701340ab5341811645ec8c0533f8e560afa99ec68110562012993c211090e4c9c0658264a6770dac24348538b2e1d841af80e50ae20234429916d11ca15242a5800d002e4adc0cf8300a67346742e051c3a386215a99bd18301154cd6041837101b54cce35588c8a6631b140f78262a65f046c464532d83da07bc4024835906a2122995c8dd091d4ca6028802ea64f121c1bc86a5264b209c40d53238fda1f32452c353070a22948c0532186a609b419082fca63f166c38084f4a29f453c1c3531d842a04540bc52fd8b4e4bf298dc3a908aa0f5298cc217086e0dc42435317886e435298ac0f701514c4e86f88dea62311b41d8843aa61f1a1c05181fca61b0e4c25b530b827e0f52984c29507a54c1e0a3840f07a94c164168804a60719f440253018be219b20adc10f037505560ad801d02a94bfe07c85daa5fb131c28652fb8eaa1fd297cc0a3069d4bde07c80a8a5eb012c2be92f3898213b2978c67725df17ac30352ed87561102975c2a107b14b6620783daa5af0a741eb52d5889a0a741ed4b19905e1b4258ac7c70dfa014426184ec962317a43034b03889a2012579c3a907ad2b8622683d4959f233c86f90ba956b0c3485c4aa59212233a546c6e70edd285612984b093cf19e42ac866a93671bac017498b962a2ad450a8829151a209c581898b11a2220496289b3162a01d403c807d00ee1e043bc89e71622028c5528af30ab248347c3830b09b213a40d7802e954b262c468891d00f201f495e84e5159d299e37586e9005d262e50a898b1012203458a807900f64b5c3c0877913ce2c4437387cd0ee20e7418692d4931728544128b19104e2c0c4c5863b159d262e53392d7142a209458c882716061ffc03c807d0c5e1924322860715c2262c55281370fce188c87b84dd02ca062483d81bd1ff54b5e50a88271606209458c863b159e17a43178ae094cf28544138b0314ce2c4496b85f10bd62b843128acea5af285458a87ff25b219aa966c5eb0cd5299e3bc8b14942b4b5c58a8a67123e234c50a8b030cfe1e044f3880500f201ec224845325994ba611086d4a5cf112440252e5a2f2123a120c2510482036a96dc14d07b14b461bc87a694cf2c5450a8b0314ce4b4457992db15694b8e09581d2a5c30a741e952db962a2854581869f0f021de44f38b110ab22014337866b08ae112494087c3042e207a96cc559156b1dfc55a52d1942a2c0c533807900fa196432d868b0bc2179c57087e70c4641dc3684a6780f201f433a867d25a1285603c807d14ce2854468891d25b128565338a1513661a1c96b4a1594ce01e403e8a15151a4b1443d90e925b32c543bf8ab50cf21a0c968caf3257a2b3a961c45b091d285653392c300f201f4968881f0d16285443d90e90cb22bcc33c92d6942b200c03c807703a6074411082290962262c2078a1502562b3c34192d7956a1dfc58a4a67a5b2299c96d89b300f201ec40292d713ce114c8598a15151a0e84962842d25bf459443d52d9900a112496c52dd861a1dc296dc80508ae4b664f392d78f022c5296ac42d14cd4b4e37386fca5a301e403d845b085611bc53352cf861a10ea966ca67142a4b2e1d0842ca59309cc18b52c7872612ba962c07900ee4b02961c7e715c21f743178b18a58308bc0e852bf8b561e9a95ec5e50cb54aee3f38822a573015447791572256456c00782aaa56f01f42cb8930a56b01fc07a80daa1b31a1c86c845101b601fc0fc52b38cf219c249bc70d0f7f24dc3df52b18096029a957c4c10ad5490e0819242a55b215447452ab89761484954c4f5254f46f402f52a58426040c8e452a3839a022a950c6ed0edd4a7e34081fca53b))) (q (ReplayFast.packedGroup 6 0x27241a5834d06fa0a1424688dd117645cc14a89f883eb066c40189fd08c601fc04183a70faa07d44d383e1118a231c46688df20a212341be8325069626620fac0cf01a2121c4fe8463004605c40bc80c7010a01fc50881f5250e098c2328189107a02047fb446580fe0204232846683eb29643ae419b819e008c0bc8f5102e2066c58881f50eba11a4565446588ca3edc0e58f8e8ebb118c4fe89af147a1f541d380d1019e01fc2438a8508ba28941f084650852233446241f5819e008c0bc819b162227f423180d103ea121c3ae925d1f211d7601180cf02f21d7492e8a5c8ebb1d740ce807f01023eb47c181cd144a497454b475d8faa0e9c0428083135a269c2f2845d07c22314466894f20a21b743ae924c83eb033c011817902e207d4234c82f04b2267a233c9691fa107d6067802302f2066c58889fd08c628c47c88023019e05e458891e7136206740fa8a370102020c7f1807f1f0211341ed829513ca0c8c2528ff283eb1f541d3819d1406020401181f523ce033c0bc8b1102e205ec042807f00ea116c23384690c7619144b587e71052207c30e8f471ff63e047d58ff9006a037c02e8593223d26c653189b09463033c011817903362c444fe84631f2220a4067802302f22c440b884171462116c258844d146e298c0ce8a4180fe02047e78f81039a3eaa51bc08113622b34509819d02563eaa518c7d5074e28c450389b09463298c508c7d5074e281e0ce8a0388524394467419b819e008c0bc89fd08c605c4068811f23ca066c22d84871052267c5088147140629043228a0694073dec509864509c2280a508c02300362c0c0ac49a99ef628440a38aca933f1a9436a419b8046033c0bc8f5113fa006c51b819b14b211340ac925d15e219142708a9e833728dc4fe84630336267c0ce89fd0046033c0b8818723ca06240bd81790036009419589c908a626a2195c08501061df4522419b946e008c0678171030e47940c481791ea227f4231817b0656066c0ce8a8b1462191453b4a8b819e008c0bc81710312479451b89fd030e05ec00d8025089a26a61dd81590bd226a24d5c5dd0b0d26a60698027010228c47a385150a52147c7ff90a91ff10cae08f802300360cac4d3844f089a26640ac925d136219144d4878309ba26aa195c07f010611747bd90311f3a266c229832b133128de51b880494b3479401180cf02e206244fe8179147a2a2c4d74a378046033c0bc8f51146e2962545c19b150929668f28023019e05c40c489fd02f22964545925d13612a2e0cd882914ef49745454a59a4ba290251bc023019e05c48f2818902f227f452c814714ee18ec51b4a778d6e29dc7a8c085010217c43384a7794ee20a454b4a778336298e31d89ac94b302148f28023019e05c40c489fd02f2006c04081590bd219c452c89f91336066c4148a0094b3033c01189fd003605640b8818723ca062408f846302f6191403f8083140e3dec22e8469146210947cb8f51230e401a518c08500fe020c0408fcf1ff63e047f18f470ae603841958a2d806601748c18946940f138451649fd88c6008c067817102f201fc0408a5913fa28c450387ff1002298a518c9fd0046033c0b8817921ee118c06980d1010a01fc041808108b6121c228824b21b229dc0f9811f027e3f04518877b148b48345224fc19ef6282c31d8a129ef71f541d383c122aa0f82565cacb0c762bc2503ca0708a2092c2584a6383f247940fd4a07a1ee01fc0408a0708aa04fc53b81f304423e445128a96940f021487b807f0106298c22b834b069a29dc1be828514ba2a5c7ce903b100a123434388dd117615cc8b98a0694c743dc5318a77152e3dec7c8ca370c76290254bca7f0c762a2a53bc07f01021a0412681f894c743dc4018a631ef629fc31d863f151629dc12686db0b9a2a5c3bf8a7a9ef71f541d3807f0106020422e8a2520623e741f08221118a231c0f988bb11be047c24683c106462712531c80321ee28dc31d863f148228b412686db0b9a29243bf8a3094bb297431d8a7f08ba28da52eca8b08ba2902512c7d5074e117488049fd8046033c0b88a5908c605e406889fd1002115c22884871449296603f8081031a06240f94a25810a020c8f68a4d153627d422e903105ee483459149fd8046033c0b8817908c60344042807f010227f412591e523ce121c0fd87ff0d0e47b45618a4d153611747ce8573207527f601180cf02e205e487b807f010207cc0fc811f027e06243ff867b23da2c0456d8a21139b179485d89a3917e242c30044638046033c0b8817900fe020423189a3139a06248f289fd14e647b43ff880103f127f623189a30046033c0b889cd23ca05e487b8a5d00fe02044fe81f90d0218ec53249fd88c6268c01180cf02e205e487b8a5d01a21144243863b2715273601180cf02e2118c4d1817921ee297403f808103e6479c1268a6513fa20044e649fd80fe02040fd87ff139b18ec8f68a7288c7118c7e0882908c63f0451289fd139a113c9864a55900612da512c0cf004605e40b884631f82150c539825914ca191431d938e93fb1e0453745438fc220b43fc446388c64044539446394aa27f4512839f0046033c0b880d100fe02043ea8417090e294423183e1118a231c45d88df0782123c0e3854294ab008c067841302e125a67d68543839a3e0a232c1c70392) (q (ReplayFast.packedGroup 6 0x41643684ad78842296492e918506f21a9441387d10faa3f5456b8fff090a373458b8f310f3e036c7678c770d02090436b85d120223b2c3c18cfe9d9f296492e918506f21f446e68b170faa2b5c7ff84851e621e7c06d8fd51e3e116c35288270f721edc0ce842911a2220448e865b0a823b3c8aa91871d953b3e3e88b170cfa19fc7778ecb0ae60744110863f0da6416474e4dcd94b249743ea87d1230a2b5c7ff84851faa10841bc845b0d4a1ee43db87a30f323c8c58f8dcd18f6067421488d11102247432d920f0cfa19fc7798ecf0ae60744110863f0da6416474f520f8a8249748c28379163e036c352882722aa3b3c8c3c5d10dae4ad484a51558ae64ba40e84dcda4ba46141bc87a30f322c7c06d86a5104e1a0412086d70ba24044681cecf0f06340a56bc42114b249748c283790d4a209c3e887d515ae373452487a30ef6368433f915504221b528aac67f090e036c81cc25b0ba21b5a56bcfd514b249748c2837908b61a943e8848515ae19fc87287a320721dec75f50398cfe1a0480387b90efa40e4401875b08421dec0ce8abf0852036c468888122aa1b4c07c810506960d3c148831ca2ab19fc34090070cfa40c41108257039e049480450e58ef63b2a56bca59230a1a944138ad70b4a1b4256bc7cf14b22ba4352882721ca2b5c3bd8abf0da2173431f8aa8a1cb209c52c925d0d4a12143688a5924ba46141bc80db0d4a209c86cc1030da9404606d824101f2404281cc77b19a140c63bd8eaaa023115c0fc929f021e2322804c77b1765401e3bd8c4a9fab108452c91850d4a19d47a89301250e16ac7ea4fff9b9a1e646e84ff38b561d9c26785649fab49748c28379104e267c120929095d31a948c2925d104e26c44cf86d123ca0fcc2f4862320ee1c843e64a59904e1f443e987d50f9e36ec5748f0b14b23bf434f881f1036120c24287a30f32036c78786750fa61dec75a85d10da129663e887d31e161f546dd87b90f6e3fcc22d8483090a11f47058fd50d161a9c40c8a590dda1ee43db8ffe94b32ba406d8a591c153f5657488270f9e206c3d18fd49fff4a843b8854105ea483c2134a599e1e1dec75a8a5908523ede7db88d09fe71f4c3e787d11e162ba4413881f103a1aa435387a51fab1e6406d8f0f0ef63ad42e88f0f0ca21df4674809b255e425252cc651033a31949578a589fa311149884fc182e6008c06d4fb7923a195a48bc91703a13eb622288049f3b1f9440d4f918bd23e3e3f787cc9f0720bc8584f4d8fc610243fc4b0b8d021b5a565c3ff263511963f4847308c92aee2f586c90cda4a0c9784a9f84224cd254bc6fd00a24bca545c6e7060e1dc253bc7ef0c45298e1d7813d07b1297622b80a30695296633f85d10132161a522c4d509c600ba520c04b015928f60428083246928de80d90250ec240b2518c82d0fed1d7603f80830eb928a614a83da942349cc02f4a07a0663e94191903893530cb47cb4999935226624d5c0d3018e021403f89aa9407096425b49fd8b9a1b6a4fcc085010648324f8c6870b0d27967da8fab03923daa4cdc675133527261cf812307812606228807f010226024d8c67d162126b62cb87951252219a4cdc08501021a7c33749818d02094c0fc49758e761bf220dc085010219dc20d496d92da266c4ba812b1301266e0928123141525b64b6899b024e26b23edc7db07c125ae03f80230036020492581f288c701fc041834a883717ac33841f580fe020c1a6419b819e008c0b8841b082e106c067846313fa066c0fa8829004605e44b587e70a8627045268b01074e067421488d1123a26c43db87d90cae2c6c345881b0f322c8c3bc8b269363118c0fa89fd0336033c01181790836150c4e08a4d074e25ac5038b0088cb20a440f441b83ea066c4fe84630046033c0b8817901a2121c232841b083a2702387c70f0f99119680589c1010225ac580819d1fed106e0c6818908c907d60cd84630046033c0b8817903ea106c4d7c82512d310748f6441b949a117454d41f59052033c011817902e2066c0fa8b2708361e044fa441b889e01fc041896883eb106c8f6419b833607d44d780cf004605e422d925d1392021404189b10f02483458f49c993e2279431d8a1113b526f62c992aa935f066c067802302f21f9c3ff81f508b6207440f8617010601fc401834d01a603440428023004a483415087a707761b943e64467810601fc401896883eb066c4fe81f508ce200c03f8083135225a44cc49a98f0226f2233c19b08c6008c067817102f226a4233432b865627224d4c11f12d626bc4fc89a9147927e64fc8a0314231a0c4f64a0394223e424fcc11f14922c2c7bd8a1d028e18ec56b49af92d619f433f89ed14922bf41d3819d08522344440891d03a627b44d78afc93db021404187790efe483455d49af95ae2afc2b992bc92d70214040900888cf066c0fa846308ce26bc4018023019e05c4042807f0106105c4f6849d072627143ba87c907aa25ac7bd8a41038e072c7c649ed9006021403f8083069648344e2c9b1163e1e044f649b18ef21df44f849af900601fc041832b139225a61c9834a88cf008c067817112d2119a4b5ca1d0f0227124b4c8030ffe062441ed1e50961119e011846523ce01fc0408f4c83eb066c23181f508ce28a23aec295069911a641e8ff688cf200c03f80830656) (ReplayFast.packedGroup 6 0x36aa4dc4cf0ad55266414881a90771b7c3e8883aa92f09f490d54918b560dcca4854958fca1ce2a49c28104e61bf2a48c31d005a15aaa47c63b0c7e3a52a46c63b0c7e3a5aa45c7c70f82188aa41c6e52905522610a81150379521e3bc8ef6a90b040c2ee54838e961cbaa26c46f28993f567ea856aa90308bc0ea545587265152a22c63d288951fe31786451ce551ee095947aa8fb00bc1dc894d8bea1f324a2c94d128951ee1179479a1e651de9898490a8eb12448bcd1790fe551ce86f891aa8e31404a03544d90525132a37d2cb04fa45caa36c7791c891d3639c87310e9a142aa35c393069d51a62e686d0a8cf1d2c37e546598fe04ac77b5463841a036aa30c12702562cd2a2fc7791ab551763bc8f129a5b1de4696545b8c7218ec61f54598c7218ec750545785321bf2a2ac299069d514e11781cea8a31d44399544f84f20dbc18e544d9042207c3f292a8a8971f7440f5449845e3992a23c6390c76189474554458c7218945cd54438c5e2edaa20c20d04c550fe14b834ea87b0e541a7543b8c7618946b254398c7218ec6a054378c7618f45b4520381d6480a002c35700094a36070928ca50b08749425139840e44e290fc0eb243d41ce103907280c703ac03153fb81d64fea9f4c5ab27d14ee607693b8a68303ac9a0537180aa4dc28f1c0e723c54db62c7936ca54f03ac95346d98b361b628d3c353234d25962c88964a8231f24a08522380fe488a93fc10124fd3f1e01d8fc6a02308248084abb8cfa2aea143c037050d4dde2cd9376a663084c998536786d64d9a4cfc827133d4a6e340929aa54700e495142fb86ba0bea4b0c0ef12c1256e076895a92a7082c4a9495180662542a16c67b285950d610c93c8a617115498553d781ee4f5a9d8c03927612b5e1078ad695d31f9c5745307889a4c1a99fc377267d4dfe07c937ea517045494552438426490a96ac40d25a949560809254928f037c4a350cd888a4332a19c7091315504e4149412a6a30eac9a84877843221da9e3c371278d47f641291fc8ebb114c3ae5431905647b2565c13f15954a3e10c928ea1b71da486d50ed904a43b2830c36f20c150be3848832a85b06c4337542b8cda1f2c220542980f201ec96554278b6250961b980daa8471f1421d54218e7a1fcaa0fc25316155076874865aa8371d1c3fa541987620fe23a7c74f216d505e53b91e4a82b11bc40e541388e63ffa9a8c4470875218e431800300224d42920c7e72481504621e84430892436aa07c7c90e694c9e24c9326a81b0eac223843ca81705dc9188196815703e40555409864222ba954c5ab06e61dac3d34833a55220caa03c7e70be21aac31154058d564c02a01c827103d500666e87811de54ffe5978b2d0c7e2cf29fec67d0c0d433e08281010da541165d3873d17412536822894c9ebb110419a90ce928b41144a28f5ca08b147c822533780664cda43bc11d10ed488e0799222a7f7149435f85c4a7f309ac1b082a8a53303cc94c53f7808204340c38152a7eb17ac33653f38432056a9f8c7cd23364fbe378802ea7db12fc90a53eb8e2e492a9f4c76b26e94f9e07f853d00e5177e13c85dea66f037c99b805a8343085c21b837107da04540bc8487119217c40d093e58fce188a24fc20f01ea127a93cd279090d4f8e08a916ea7c31bcc2ab876ea7bf09c415f53dd861a0d1a9edc24b08a220a4258507d86ae03c43da907ca7b3224444c53d786724f5602580a4a7a718ac31886371dd94f46022853b00e54f3e12f8f8304b920ee41d87f2a5571c2495553cd8d0e07f29dcc1cd27714f2e0ec80a6a76b0b8c9da53c98cce06f29e3c42f06754f168c088ab27014f0e2fd87cca783209c36d53bf912a0a229dec57720e24eee97884eca7730cb404553b7870612429dac2d50df9088e1118384a76719e42c353b1839a038404653af8d0a2c429d6c84700b53f1e196808e9f870f744b344a98952128a79fcf3f1f86146c7e353ab84de3d628a9c35b22a54ea63cc92a0a74f444c87953a583620ec421e50458a4a14a4822483b9076255239bc6e50df91cce39b87c10e65470e8e1808ca4e3161493853a38bd248629d0c5590edd4e7e1359310a73b12ec2a3539b908242ea9ccc409216d4aa600b800725514e4e2259392a72f211c47384f294634ab404644058fc6101451844198832462a9cac41d23154c3e22b930ea72719ec0d881f6a72311bc22284b2a71f19ec402538b8dca1cd29a0c84d11da146c999c4f300120172988c3551eb120ce41982aaa203081c88050ffa1fe123a986c7c70f960a0a979c3b125d3112421e52ab86c60aaa901c5bf240623f2939c03f01e601ca926d0a30a19492e2d7850ca46b15f4907c4c10ac5461e06486ab02f1455608581cb03453ffe3f4881c90ef199446441a188de4cca002c425064621dc0d0800500263ffa43bc877228a22ac42c82fb000e022a832c44b20c9404632981a688d7082c1b2846a9fff0d4c9a04fd58be6386626787cc95af06140b94a6f823218640bc4a5983be056a524c7d10faa1f3c4138a5924ba4614352837915ae38645748a4914de361470184851b9a18fc6f54ecf9fe61f32524c7cf14b21f543e8925d230a2b5c3528e1915d211f46d7882706f229242408dcd0c7e366a70cc67f1c3211f47ff8ecb8ef6368270cce191bee1e643bd8e1c9b9b)))) (q (q (ReplayFast.packedGroup 6 0x18dc76a55ebabda57ac320862b1d1557fe77b8be90c563c4a727ce4f0c562e522a7c587255e153c84e55fd96b6192c69955fbabf618fc3218b42abf732dc3258b46abf357e431f8643174557e673d864b177d2ede31f864b176d575e01195d6969357e43148643169157e666a8637168d57de76d8637177d57d6afa863f0c5232e2afaccd50c6632daaf9d5f30c7e18a474355f39cf618cc76d55f19c4a18cc71d55ef8fd61cc2af6cedf178618d473f55eb974e189c5e755e999c233ac3158b50abcf495c31155e5836219c2af1c32d266d5786340844b23d5577e36886db0d4e0902aeec4bf0a1d576e178935705d539262f285e31c915766126899eabaf006c0ab9542ab7f20acadf556388de4972265c827099544661269326a1bb1f7c88c447b88f211ec86e51199056446286ec44b2ac654540d890dd01b6154434e942cabab112c24081a9087953e62f294f8aba717942f38edeaa6b11fca9a843aaba317442e480daab9f1a1430353f18fd64fc29f7c6ef27dd5636378958c9a4706c421e4d219a46137469055cd8c5e18ec66a55cba2fa16faae4d0e9220d571e358881aa78b0d4c9e255c581e21eb41ac9120978f190c3148bc6ab37566c45c55c3818a249c34855bd904a512cade86b4ab830e7c09383c0ab7f1d643fa531388161fe2882d10526260f02adec82521da16c4a2555bb831206340fb55b98b521ad22e7c5ab1c3215aa2e3c5c70b9d56de01685faab6b1324289556b805a55aaacbd5971ce618c45cc5599ab323a0c3158b9eab63322c3c08d7aab5f1d4c8fe5515a9b65004ad895af2a2956c6a6d95b1280156ce3238e7eab63547cad7cccf20ca209431d911aab5b17941ec811f0c0156ae06b85d6ab53190469c55a581b20dccad255a78ea64492ad2c82924821ad441055a38fca2072ad0c5f32965567e2d48566ab3b17cc3e6559ba1d2195aaccc6270c822f1aacbc62d0c8e2edaacac149054a0f62ac9d57b2b23012c0fd47f7883a1fdaa64c39d2991438e23790e2ab1f16a42b2558d85661cd2ac5c2732a71562632b95878d16207aac1c7ed2b0556163e2881cab07140439a5581882e065aabfc231092155f63f39530a7b7105c9ed557b83ee07ec07a80a8aaf3007c01684ecaa4b185c3e653238dca4c8aa88d5252a2155ceab9947eaaef18ec31f8643173d5006a0087790efa337aabac7d50fa236aaab9c63d0c823a62ab8cdcb0c723672ab7c39f0faa0f7aab0d5611c7d55b678d85e51dd950e6a1c8d411aea18e46ae5439aada50e43228d32aadb34e431f8d54aac31914712555f9b5218fc6ca547f97c22e9c31c8bc29e2f1de478b5447aac2511ca3f955eaad700a42fd952caacf551421d5561aad6559cab0556b9dae3bb43198e76aad33bac3bc8ee8aacf18a431f8e82aacb142c399556381020094a8455619d32189c783555f9dbe18b473f555d8ef22fa287dc685028243ec9c381faaab7159caacc5a90b56538aaabc4b105aa12caaaac44b2a7610f410881f6aaa710f421f80832a8955460408083087d553e2d89090aa9b192431786451735552e2f494b292d7031c067826512d55526aa486370c963a0aaa4cb9f0c662f1aaa3c0cd0d6955161db83b9005d550e040807f03f555063758282aa7f09940fc50e3887e10f404187c521c55316a629530aa7b11bc258553b83ee07ec07a8264aa730d9c18b55378eaa47f2871c82908de438c21f953586e62072a99c43b21b61f32a98c82908de207aa97c4c10ac954b61db86eb0f99536e2728ccf999e1dec3be877919a133c66788f230efa33ca678c77919e1446ea76877d2235534ea6d94d2aa571fb415c95298dca1d2c3985527aa3e5452a92c77d0ef63332a91c7350e6254862d7850aaa3f1df43bc8cf8aa3b0ec423e843caa370ec423e843aaa33237424855179cc21e046574d03898215a2667cd030efe1e0466754ed9e6e1e0468254e3904a538aa26c445289a20a4a764cf18f0233c2a8accf70f023caaa89c229039d5446761878319ed543e31786451d0d54361658732aa171fb437887ccaa13110421e8371062d541e1d88f90a8eb08bca3a55058f9210eaa81c6eb051e1bf2a80c7eb0f9953fe20394d4a213220488454fd8fda4fc2a7dc3b10fc61f32a7cc5e719a953de1d88442a9cb0df4a724eff8bc63bfaa7ac92911dd535615c94d4a9e70bd41a654f180520c5aa77c0f5014953b62379422926b24d44aa52c384424b0a4d9c6fd09d226ca888c45b222153ae37294cb8fda532aa74c6690f99539e06a825ca9cb088424854e38fba206aa70c0490159537e12c86d4a9bb0e7c1df4e19899a3862a6dc77b0efa334aa6cc5ab01b5535e22283b108da10f2a6ac7ed2831534e68287831da1534602480a6a99f0df41a354cd8b3e1b42a65c2b90e69532614283bea98f17e40dc866ca98b1f1486654c38b3e1592a60c47d0fd2207a885c12b22161802a5fc4c70b4e1592a5ec299068d508ea11881ea97718a462f54b98c523c0aa5bd0b90876085c0de54b5899a0474851856aa9671f9c3e654b18fd61ce2a35c44f28d552be0d681fa967308bc59c54ad9d2a19245d150e7a1ce196a8e8c0850c0e13048e854ab805615aa982c44f260952a694186d4a94f2094a2554a58ef23c9aa51c45b07bd173e2e780daa943115c0519454a93f17cc017549d847a) (q (ReplayFast.packedGroup 6 0x4340ba572d843605daa66c69d299a19aab95d0e1222d5ca633b9404ad73096435296b90da55c9e0a383daae4b0ddc9ef57238bea5c8608b87cca3fb1cec8fe57178fc21fea935c415053a5c5c1e9880124d61bf2b8bc7c90df94c2eb1a802f026a0f5239ac44707b11bbe37785070e690ffe1ff83a926161134b8b9719105211cc983804d211212c2af4c7c70cda19c4267958e969316a42b14923969257a23dfc691034621c4491470b8f7e1c2ab8fc44d2e2d5c763739466ae371584335571987f6443ab8bc3fb24d15c56028965ca5ff15e497f571390561fd2823c5950b1e167482357118ca63f7281ec7090e0640f2b87d2a50b42188a188c311060a5452b86c25f04ba19fc252570b841a06ea8e0c0f123815c260ef81bca343014c8d05707806a042c0e380e703465a2c02e570581fe472610f91c8ae0703ec36d570181060dbc06d56ff8b2612ec27956fd8a564872b7dc10b0402068a140c319062a0a043b756f98d7608148f156f7822a50d2b7ac4a1092e2012b79c75725a55bc63ab96ef8dce515ab76c6e70ee15b4eb6988dca7eb19dc9fa56eb90525ba6228927aadcf116cac356e581d2017ab71c75927315b8637692dcadbf1f2c21e56dda1e65b6e87081ceadb3112c21e56d78b3609ac89456d58ed61592b69c8cd2d995b4609590f2ad9f19ec86b56cd874210a27a9cf4f0e123d4ab65c6770cd55b2633b8804ace70e9c22e83dea59f11249675455889e5152a34c67f28d14ee601c93b8a68316349a0553d905254f2b10c4552c41579633d95e4ab2b1154aca541f905e507aa48c76b2921488e10f9222a7bb11249ee4fc781c63f1a998c0f526614a8e07092a2a8972094a25566b8cea59ca989c67b2cd52b5e0868ad695d319f457451018fc620ac98949ad80fa26b285ec20122010be617c90bca8371f7ca0d51298e1244a49555519913a213402d8007055551de02188daa70b51dc85d433186624e14a8c438f872e0e3c06d56c78cfa1b6ab4ec8270cea5a72b62c04f21a6054aa25c7dd10360de4a2556c388ae4cf2b60c2990e6d5afe0208072a613114c98456bd8fca1e9440e56bb8bce067432b56b9904e49748c2899f08ee11d42d2880301b6041425b56b7aa062912b5ac12b2175421e4139086ad67114c40256b1809e13b2b57c6a90dad5ab610883790da25aae0819170ad53445cb53d0e1217554d640e83732a6a10fc08d81bcad4b096cb4f52e5a5ca1fca6cfcd9f0efe3742b51c82726055a861b69362ad3f11dc23a80daad3b1a7c36b553d888a54f2a47c3b50766291273dd48f1cf61914774569bad363cdc3bf8ed0ad371de43bd8ed2ad331dc48308738aa7f020403f953ead2f1654329939cac7f58b4b1f569581e602a2002c0e300095a4e37e86e909d95a46375828f05620ecc141568f8dd60a3cb46c2b105055a2e4388848ad131df4afa56878e521f32b42c45104a64a7aab0c68b0da9363e6c79560ad071a14aa1814112d55a0637582910df959fea49831cacfb0834464567b809e055ab3cc02f035a554aacec7ef2b3959260a0824d0daa07cc43b8606854b0a94b24454f8a9e1b42b3bc6491d4d59d634d967303b61b52af8d5f10c5218fc71356738d364c02b38c321091959be3c1877d1be940be3c1877d1c6925363f5894ca02b20040fe49a9a05e26a480a553f818e033ca9f565d810a59727c7d62d1f1d59b609f8264acd706bcb0855ef86ce0c627c7c5f11f1d5596af79564acd30d9c1b68770accf0d9c18a55ab819256aab32c21502e5598e139831aacc3085408a8170acbf085c464565d898200bab22d6451bce18fc6ff56458c765912b2dc371063959663b082fcacaf13342b1565584360464a4f8178aabf0fe410d81729b1f557c3228d8e908321041df564988aa5922b29d2fd2b1e188ab28c5ad0a192b2e565964f87524542b0ac3a91f1d574e33d85f9035e574cac78670aba719ecb0a866d0aca06bc8514effaba63bfc7724d95835619b26c7cd8f1b2a18ec6ce5649852658d4b24564d8fda592eb1687ccac9304e41ea5647806a0172aa6c4bf2c695526aa69548ac8b19146f0564382321f32b20d62d07f158fe3f7894cac7b1bf43e483d2ac771bf43e486e90dd60f64b1cc139005d58de65e863b196d58d61d683af005d58b61d9962ca357012c8d55633998a33ec31c8ce0ac63035c286562f8be25852b16c3b5005d56ce2d185d6aae755cc5cc86491ced55ce321863b173d487e0c1921ea8ff55cca3f95b31dd958ae0d786709c9f298c1ec83ad005d2e2e5c58e4eac532914b13c7ef0bea0ed43e656258d0a414c017813b0c0d588e05189f0ac4304fc1ed561f94ee1fbcab8c7cb07f15586ab88db09c6355847188e470c723972ab0d5610c7e18ec7155597849a1b4aa22d4452b2d218e02b8862ac3b013c27681570752466ab0dc11102261f32b0cc0cd01ae0992b0bc3b507f15276124949cac2b19ec335561384de41cab08c5f90cd950ae22b86e7061a1dc4b0881b10cf650ac40c843eac235824186960f88ae028c14c834cac1b45b4442560b902a1f32b04c30d2c0f1b9c3ba87712bdb16ac9074e4f9c9e391a5c5d5ed0c5257b43218b8a9dab1dec5d44bc59daa18a43218bc4ac0b17dc2b256039ac618cc69f55f7abee18a43218bcaac0318dc5e055ed9c7618dc5c44ed59772) (ReplayFast.packedGroup 6 0x2c7a4d3c9a70c5218ec56f49a7958e18bc56642f7810a020c040843f0886200c3e586708113269c5498a8514f6294417b808500fe020c04080891f323dfc2a2819d14d553ae28094eab01b43ac32d580ba5da066a8fed1fd30132c9cc03c77913f22c8ac02c4450335600e212848cb003137c4d557ff810602041d890b8affb0344063839aafeb5fd4237819aa81f1f14a0757fb8cea19c2a7bc083010211f4a7b57f9839208d2bfbc8f12f0144963ff9124afeb066cbf8c08301025fc2bf9c0830102112421f57f1888a10fa976c0830102111c97657ab8fca1bb4bd557ef8be219cabf6c02d00560eeabf5c2952c415fa601585f725665d9433557e788925f941849566afcb00bc0dc9552afc7154434e866aafc31b9c015830d07724b7490690b90b5606e42b153dd861a11249ee97df869a03dc05351f788a60a541a343a58d5647da090c3a502420f02beed183128d5f6e07d9356afb3154c3b757d7838a28c2889c7d522265372beac8e7121d5f4e03091bda37a5bfa7fbc57901f23fdabe8d1bd00c15f3e35b85daa0ff163483f96feaf9b160c9584a3181ca5bfc2b88a30af970afc17457c982020d3abe3c57124054b963ea92e4af8b31d40958eecaf873b9c3248bbcaf8318ec3218bdaaf7f316c0938c06af7b18ec3218bdeab03092cac057bb81ee07f2bdcc6ed0ee15ede109820d29895ed621c928f2a655ece37687990ee144461a3911126a1533e22e9051091a0bd4a6757b188ae49ea266c4cd0cc615aabd7d61b005d4b1e414844f08e64b1abd6c46f095d5eae3cc872eaf5303a48c840ad808e02b2bd3c79928255e9608f8b10ac7f58fc01756a18b625a82a16c55928595e8e3f386b3103d5e8617582ed00e2107abcfc5b10b524a82bcec7e50f321cc2bcdc5f12cad407e1af835b06a6407aba9c0e90f6a5d4abccc6bd046d5e5e02980e906a60312bcac48b06ae432abc9c02d004a007c2259566a32f465c8c857918cea1a040de5695807e5a52446c88d16215e2e02789b0a9d353a42204fcf861a10fc21d87c9023650d43ba4f8daf163f3c7c6578f821e044c336578d87fa49a2b55c08306e65aaabc5c1cd1f195e261b082acaae31f0cab84fef80f601e47f757878ed60c5abc2ca8d062d50be2cd942eaf07037c02f5781840603bc434577f8f4e16c440f577d86e60c72422d05108ba2112916c8292d3e207a86cd0d90da13e367c681c71f0144a6137859b22513f3e0e58fce847703840e693b1245a08ea8eac03b065a47547e35769806e0172baac2371333222c45944a98f022cea251c0330115062633e882f044212a436a860309465d540438999043a0434027818924ae05cc1fd83f10d360544bb49776933320bc33e86db0daa0874086804f2efa12c42568451089a113c0a8977f06da26648e5577f895a12c4222821d2efe059c0cd839123955dfe7ff940aaefb19f441786d5043a267c239940aaeef11440fc576fa7060c52bb4c081038606f42228fd108da0ec49c1919b2cf14fb62d48667241d496610b843725013ebe2d4920e895320bcbaa82212eda08842548f3b8cfa1b52254c9b10cfa087430385ef02e5128e110882f038a07240e697690952145425189b127da3cec92c851f1f5d3cee25182212eaa07140e481cd105e496479d53f38ca206f2251c82f0cfa3eb433e882f2ed212a4baa81c50392128c11086d527e65dbc24996fd2eee3d1abbdd38321a95dde0e4851f1ff1465e8cb8384aedf19f44178804894712a428a9769044220bc33e84a3095a1b542d1810509ca176292cc67d0daa4a3c3034ff78b3e1762251c67d105e088425186d49e930d5c89944a389521454bb481cd03920714baa867d094626c430393ed251e3ebc28f8f3a8947071441782210cfa128c259844d111b013c4464f45911608e27a1c52b27d912a633e882f2ede013c58184a9038a05ec86044a9905e19f407081c904425dbc36a81c51f5a4fcc581804f09121adc2fe84a92eea21344458913047207fc101888d0c9a18247fb8473246122360869258895320bc33e80e12eaa0724110976f0daa07147d693f3100a122435b8f4908b6080c11c888d116a5ddc25484ad1e8a0cb41e88f42aef312ec2c984f4aeef5ddc254c4a91e8d5dde4578f449e933d242498f46aeeb00cc02e576faede4ff2bb9ccc50f023a8abb8c0c901ae1762bb7c22101c25d54bb689b1039a07240e2882f091219f435b85ef0daa4a3c79d803303060174426888b047207fc0b9576d936220bc33e81970daa181c201821d2ed704640bc552f8b3e54babb4c221105e5b1abb3c3a708515d9610c81baaec708740bb57618112368abafc0512ebb136c0175755844220bc33e975501fe1b6abadc07b00f23dfabacc871110d229613683211149228e7b48f6311463d9ababc02d00560eec8cd57558cfa20bc11086db0daa14e42729750aea70d4c1c457518b461762637c5770bb130b66378b37046230b2ba7c0fb041e0992ba6c82b0db5484e0779212ae97458419c8282ae931b943a386fcaa7754ec10781f6accb0454b32574780824302ba2c04102ad5d0e2d384c70a2524ee49d8744ae834ae427a973f80225cf600b8f58a467145c919573b8f021df43c857398982563aa7ad4f50f21519e3729466ae6f16743cb57358ab24acab99c6750d3e19b2b98c1892e5f))) (q (ReplayFast.packedGroup 6 0x3dd47bc84c70a1601b491c58599ed60fbc7b25857a3364ca2c29c21d02e544b613583550b1a015c07885b10b563dd47b8807d225a3d84102915b22ae145cc29512d80fa163402b8517225a23bc8ab912b22b60aa410483dd252a3d7a896c4bb225a13d43828f76b0ab145c7b480f1006e017c42388e70db23de42d885ab1eea3dc4c29c60d2dfd614628b984f806e6102c26c0371379129e2538f6ab0970b947b4512d8976164cb7f84f5225a3de438482d31ec944b6304984b041e03ec0c581732cca05dc7e0801d1ebe0f741b6837906e60ddc9f38f691eda3d9c7b28f7301e209bc896584b8b6261263068f74b08303ac02f4195832a3daa83ec9d101f6145c2c680573092004400b84bb1ee2612cc2085ab309a1c147b2837701b607fc10982111eea3db435c907d308d613607d85170b1a13e4304860d1eea083c0c596651f825a8491c8f5f06ee3da47b682071eca03c49885849b092612e7bc8745308d612607d85170b1a610427a84f30e0a18243068f651eea0ddc107818b0b623f02c20c9d101f6145c2c688ef22ae44ac47e9849308a3da4c209842b093455c47e85170b1a16c47ba86b93086611e7b4984585c23daac21c0f10f6a1712c20c6b91eea084c06d835106e60ddc7b38f6504de1c14155529d8e8a3ddcc14929d1e7160fe1908386b07b0fbc7b551b38e021d8430691b2a75701ec9d553ad855a259c8a08003275960bec18982eb0771c242cd915722d613d4c1cc017255560c607883630a3650baa97c5772a5d1e3e058870322a6228446c878f0eb61d847b89831219157163d5870313a20d5402a8269001e005c003826f1ece0dc418b831d063e10dc1c38f5f1162455c425931f00be3dbc79c95c51eea16741049508ab8b0dc42d6821f2e0a4cd47b980fb0b2257141008f608f1f1eac38183550f1d60de3d5870306aa542403d8079001e3d9c7af90bf055610dc1b8831f11420c6446c875b0f2154261aa80551eb2219c9cf912104d209bc4948f63063e3d9c3c893c7262e43543ad84332a1154063818a112a0160c60ff80c1238216d4c1a934d1ec208041029830b06b169c3d5870306aa4cd47b39153114223643c8875b0aee52fac17cf3927c70b6c7b551c18f561c0c06081ff06aa3dcc3a28f6f0b4e131cc1798331eda4f8c99a8f6722a6228448188d923821e442b6875b0ac960ce105820730633dd43338f5eb05f131c2d387ab20f615ac2b6875b0b8248944948900a7c73dcc3a28f6f098e169c1be873b0f561c0c06081ff13a20d5415393e31ebe08041048f611eea1874331865f2e8660bc0b98177003a0f74b2682ad0dda2284af489030ada4702c17c0fb031a0bc29f1c7030182199c7ba82051ec204549f193691ece454c45088d90f294f8e06589d1293a4f8c7b54a118006003c508582d80fa162c42f573b81621874b32817b0316464c79c555582f229bc08b927ca667112c9e6493983423daa456c6b90b891d163d6835901e222b41c387010b1a1d144a0973a8e8b1eb4380851912721d12456c70106b21eb42c688ad11e723cc3ca46d99ed20d64078851b285e3d9436c932785863daa36ccf69253a3ddc28d83590b1a03c47b1803700be211c42888f312061b643bd91c0a53b0d64078851b285e3d9492ac2d11ed544a610d896502e2007428b851f0a3a3dcc79c93e71eed25967b58499831e069628f8f38834307fc0d08f6123ce06340158109022e045492a81771ebe3da43048209040e3dd47b6861d09324c9c7b788190196033407d934d0a2e3de42438f390f5a1a94355842104c20714aaa86870ac63dc4b7f88e911de455c438892911fa06943c9854512c906860ff8201040a080c7af8f751eda598498e817b031e182430e8f391ede147c0d0915710964cca0d0d31d0c3a06847b39661114e44a47b2837505860b2420b8f631ed2121c136832108424602894d31d0c3a06847b38f6f2cc2063c79c851f0c1205ec89488191ef144a6894937700124a7292ad6611ebe07fc100820702ee3d847b6810124aa446493f582ba5563dbac14c2e71ed5250e1b285910a161434304861d0dfe3dd4105879526da249c4a15827831e3daac12c9d10f521eac7b98f6906d647328d4c6090c3a3dd42ee859d041646a2c11cacf2d995d5624582032ea9608640792390da1607e1a091aa8e1f1c54387581d8a5a4faac0dc457012e07f2a3fd47f2ae755ccabb864b0c8a2eea7c6cb2f166a18ec59e49e59f1a2792c0cc6150c3609ea85cc4492171605e31d8d290c7604ac61558159c8e30cc0958d2e97d718843e64b47968e60545f8812717d56056091812519092d1e5a38b2902562cfa6cac67b1b29604e2128300b023163435f85170b89603e0f396c0945b037c51656c1808e0562aa1c04f02b154061b1885ea33b03ac29285c5233a0172944d17d0b8142e685c8217087547f612286d298ab091436a4b1f966e31540938c00962f046c0dd4b1385260f5a56fc57b0cbe3eba563c28f25a52afe1179116956f17a4a804a85829a2a12553d289032d27464fc89d113892a4e15c82f093a327e48fe89d10532519c26f8a930ef62afc39e8ab6952747f458f873d162527468fe873b13a22aa439e96c1154d27468fe873b0e821d0cb608b16811302244e84a8588aa1a14aa14a7b827e550a535c29d28cd29464f68abf0ef6) (q (ReplayFast.packedGroup 6 0xc8489042e181fe168c90e8f6f032a3d840ff98291eee274428e80db308a3da407682e110320ddc1b98f6d1eca3d9c101848b0e0a454c44e888b04721adc2ee42e19eee3dbc7bc87011ed203fc0ff89d101b60b84b8082c5056e3d9c1a48f63064232fa170cf771ede3de4380873327c62e840c782ea83ff604c2888f3905c2145406481ff02f60b3e022807283ff477c7b985111e7206547b086bd0b1e459c1678f6500aa07fc10d82151eda3d7c1b08079018a222cc4b82388a230b848ef85251ee50b868ef8f7305c2163cc0942e1b146477c7b991670a223ce4c4f98911ec20b3c7b2805503fe0d84062888b043a3dd435e989705c208e2c4bc48b308d1446c4f82cf1eca629c8ef8f7322ce14441678f6503fe217ac48d1df1ee6459c28882cf1eca07fc0ca820d04223ce47af8f6d00f20d8442f516781d603bc8b355ab832a3d82288c6ff2b563dbcc488f390a5e56ac7b780d701921434288802102ca01cac48d891059e629c7b258918dfe56ac7b780d7312249947bb98a500066282c4ad2a91ee1609e02e800909e956ae8ef8f730b1a08547af807903fe0b3c7b28055041e3d84077821b1eda0d840628927043a3dd4306936ca3bf477c79c98272b5561f641386d4ab57477c4328f38a7d360a479c51dfb14656ac7bb987d3122083c7b080e7043a3dd40ff848b23be62441078f6101ce08547af8079043a3dd41678f6506c201540ff8887110a222c8af89312a32625c2cc86ff1ef24fa47b7588f915e1e044ad55abab56039cc4755abb12a0b3c7b281ff2b563dbc38285212e82629e1b098a2ab576244ad58f7100fa6254c52c2cf1eca08747ba85292326212c9b898a384363db2ad5c52b2b556286c4882cf1eca01540ff9147313f01e410a8f5eb13b0d8ca8055ab8e7656aac4dd38306396266376876b0e6156ae84f92fd0aee56aca5f89b10dda2a5ac4ac0d7019208747ba85951ee2625428a8c6eb12b625c7bc80b5043a3dd42cc8f6f312a211cc489192b12f1674c095895a28221bc06182cf1eca625437f915305563d9c134801303fe035c06a8215043a3d7c7ba85951ee2131c3b59245863a15ac2109244b12b45b410d8f6d27d2604e10e8f74a7d3030c1678f6501ae1a2c2ca8f71098e5d0c10a8f5f26ea4fa43ad8f6704de604ac25c52730950b3ec1a989126220b3cbc3c0ed01d2459e7b081951e710b3ec4a81ff01aa3dac16782d105863ce47bb8f6300a6459c10e884f1eea22d410d8f6d06ae4dcc7b8820f1ec2122ca0488af23e63d9c18f8f7904f25e1ac4ac84722ce60d28f9c35923e5459e8b38f77059a0b1c7b497a91ec5459e98880e922cd612e2c791a0a247612c7bb42e1b1223ce40ff81951ec23dac10a82cf05c20b6c7af8f651ed23d8c03c805506c2122c076832f2245624e49388ecb123060cc47c20f1ec162361688f64b06b41f479c53119ed248961648f6aa3e71eac1c4478f93a2036c99a835106ea0dac7b38f651ed201ec13791f3055603a498888a10f1e236429392251ee61d84c1a8f70b1170d8c2c48794afa31c0429097d109f1622607591a0899b1dc426658878b5e144ac42c21b02f1620e0809136b1030b347b445358a6a3ddac3fc2cb05a63da43a28f76a0fb0b3c7b54195832a0114c148f7701f601cc432852f1ee641f47b7587d9ed261d61718f6aa7f7145483a51f393a21c143818f6f23e63de24a1cf790f5a03642808507128522461fa8f6c8e531cac7b787191eee037406680c90196031c3948f3901fe03ecc308f731ec23da43da835306420e1c45b890330211ca6136872b1ede1c647bb80dd006e148402f884710921ca44488f6906420a22394c1051ee61ca42c685911ede1cac7bc472982023d840828f7301ba032401b86ff00f64fec7b792a70c1261d41ae835f1eda3de4391872930f161ee40c8f74b0f30fd40bc9877822e590ac3ac053126208041018f5f1eda0fd498e53fb82023d840828f73006e1c7c7bb852730821bfc42388512282240cc398f650e561c7c7bc8f770f524feac39c26d06b60aaaaaac0fd1e7200dc0828f7301ba0324061858b0b1a163c2c88f711ede3dd47bc84c70c3a5484ba185152aaa1cac1ee8f65055244bc02f58198b1616342c78f711ede3dd4c0c9742a39f1afc30e8f750b1e081434b519786a60c848cb91cf230161c63048178a52b08241028f5f1ec24a54c2ad8551e7161be2908f76b0db14a4074884711f2464c0c18f61269a163c35c9842b0d718747ba519f8b1e467ac34c51501ba3dcc9a680ff1ec23ce4c33c183232561963ad831cb0c74f8c7b1586181fa036ac2fcf750c1a3dd44b288e72f1205ec06e84f3002200247b5805d07de0fb44258f6526e23db2c2ec20306ae24c2c2dc07b06ba456abc4c0672f1259060c68f6aa36f0d541ad8f69236e3d9a033c18b00ce61747b94067831e059c2c6858b0b223dbc7b88f79010a131cba1909f30b61fb439580672c815e260cb83ef1eca3ce40b3817b07ba02d42c4819707e20fa41f68f6d30ba3dcc2c685251ede464cada88470dfe5e22c2ec16702be058cc2e80ff154d61760b3816302f60f74c138f39032e0fbc1f883e91eca61747b784c90a564852bc4d1412f11617605a80c30b12147c2c9859b1ee23de404280db06e63d9c13782a9225e464ac2dc589010a16342c785911ede) (ReplayFast.packedGroup 6 0x16b42d18f6f1ee61c2425d91a509ea3ce428a912902be01ca41bc589021200a42d785b10b563dbc7ba8f710ca6404425d88388b8f030c7b28055022a3d7c03c811701660424014845b040e171c3928fc3228a41cc2c485af0b6216ac4348f6f1eea3dc447b8653202212ec21288370a9941ce7e191450b8e1c9408a8f5f08b6030c7b28119022e00a483986ff24fa3dbc93392151ecd499e10380b3021200ac13784252756454c0d38593113219447b8915f0ad61d6c18052158f320c5a839c02b0b8e4ba439281151ebe01e4059820701863d9402a81170232485443388ab08b600a493383171ece09bc17d877d20e5499e02a875b10261f343b49266a5d3171c39281151ebe01e4059820701863d9402a802b022e046490a886911ee3f0c8a2845b021200a47ba92e91ee2194c80884251ece0c5c3b4875b0f9a153425d8f6f0c42621a974cf5f25d24de62b585650cf219b2974c0550eb61dac933d6131ecd485690a8f750b3216547b78f7117d7621cc458beaa42b46cc7b792150b263dc28d9c61d310d3f0e2e38725022a3d7c10380c31eca015403c8119022e02cc015802303fe2134062858901b646cc7ba8fc30b1a162c7b78f710c3a49f4ba14fc38056045c08c85c7109a04547af820700f202cc0618f6500aa1c94062802303fe162406d91b31eea227422d80291f863dbc2c98f71242a1bfc8a98f670ed60c5a90ac7a70ece46de40987cca367163c2cc8f6f1f8749f4c34924a8e4b008c0ff80dd22ce036c2d28f728b8f04547af80c31eca008c0ff8f790b8e03748b380db1ee616842d1859f1ede3dd47b886530c1a1c9241bc75b062e3d9a392d3793126254a2e3cf79022a3d7c10380c31eca015403c80b3106e22a4062915b124e455c39286090b8e3dbc384973d09f5171e30481151ebe081c015802303fe18747ba895326da19443298f731ee249bc2e3907a8e4b04547af80790166081c0618f6500aa22a4433892900563f0c7ba87250e121c0c7b78f770a5a143a392c0b32e6e1d6c3924fc3915200ac9338f6f1ed6030c7b2870900aa04547af80790166081c8ad884b22ae3f0cbb1817b031e1264c138f389f87030c7b28709022a3d7c03c80b3040e3f0a454c59d0b36165c7ba8f6f1ee21874ba148378fca20da392c1151ebe081c22d80c31eca015408b80b300521c9241bc6ff1ef204547af820708b6030c7b280550232045c05980290f9a1bb4392c3171ece09bc212872506021d847b893ab0e5b00ac01181ff0b1216742c8859b0aca3dd47b98f6f0b8e187490a472580f202cc08488a922be451443081a70b36165c3288f6f21923dc218bc31d25d20c5a061d83d0232045c01482bf01863dbc387c7250e5a1f32061c119022e00a415f80c31ef21bfc08a8f5f016613bc8db907d1e7246cc38782091eea16a42d18f711ee620dc36c51b38b360424014916701d23dcc7b4859f0b460b347b88f751eee12ec329852109ea46cc4748f6710e223d480888398a9a1084c32470f818641f479c8f790b36015c37f80790e1e20e28dbc119022e00a415f80c31ef2008c0ff80db236e3ce4c3f80ff1ee546de01181ff01b6037408c811700520afc0618f790b36015c37f81151ebe01e4059870f236e20e641c91470a4200dcad5cf7726230b1c7b151b7804607fc06d820904023dd47b0934d26c61b62387c0c31ef2166c37f807903fe05ec0bb87eb0f9a1c4c7bb8521127220e2059c02906a202cc3878f79236e0afc08b8119018546de05992251ed20d5c44848379ede0afc16086ff2a1a0b347b18f39309a3dda387c70f01651c8e21b8f5e8e1f0d6498840c38e465a1a05ed2e90bbe110a059c3510056007401181ff1eca0d8c1b0835506b63de47b68f691ece46dc7b980bd26ce61847b08f39106e551421b842f2b563d747b188190f4e00dc7ba88150d7a046437f80c301661f3493e870f1ede3ddc28d89bd24063dc42b68ff2ab573d941b08f6d06c63de4c3d8f6506b63d9c1b18f790ed63dc43ad83611eda20dc21b8f5f08420d547b481ff00460d4405e98611e724d9c7b091b71ee6030c05f810900561af4329901110e621e442588f7125615343488009097618247b795210a2a624241bcf6506aa3da40ff802306a202f41b08f6d01b60d6c7b383631ef200a418e90d5072e121c1da8119313d02f67b283631ef216ac7b885af1ede12ec2d88f75236e3dcc1ad8f6706aa3da41b08f6d018602fc05e80b906a20424014879f062e0c7419a8421086e3d8c7af826b0ca640444398879106e24ac01b86951e721af4ad551b786c63de40ff85a5236d627e40a87690f99622e2d5876726e961ce05f820b03420fb47b6584982f605ca8cfc205233d236638183630556228446c988aaacb14c490a4a6f8de21bfc3c2802d005207fc8b3817902e229bc28487eb0a0205ec9c190a104f655947b38f631eca0b9479c98732282211c8c8512385823d8a170cf6504d63dbc95588a122d623c4c4f984902f60b847b991671eca3dbc13592ab1142240c0ca8f6130221eb43d49122b13f166c1b1870902f6015427d84f90022627c7ba82e10a2e3dcac4fc1951ec208148ad80ed1ed20b9428e8f76b12f0db48b8589181ce61160c1805cb0271e1427798750e655966450914111e2211c27a800900c15436172950ca3bf0d7cb2c451180f6))))) (q (q (q (ReplayFast.packedGroup 6 0x5e1c05981a705561c147b58f7705ce3ce429a817b093206348c98f61108e213c245916d116a0e243bc83008a6b030c1128f7906ee3d940d383731ece09bc05980cb06da3da415587051eee0de47b691b91ed60f7408a8f5f084a5e1c0ff817705ba3d8c4528489091649741328f60834f030c1128f7906ee3d9402a81151ebe0de47b683731ece1094137836d1ed25e1c05880d900f202cc084802b113245ac8af887122b60c040d385930eb614d22e3c0c3044a3de41bb8f6506e63d9c137836d1ed25e1c1bc8f6d01b204547af8119022e02cc37f927d1ede499c44d82aa844b030c1128f6906ce0da47b38f650b8e226434c86ff22a51a662e38899018608947b483691eca0d9c7b3826f3056030c1128f6906d61e1406c802b0a26187495d45c7822a3d7c06182251ed20dac7b683671ece10941b48f6504de02c406c80b3021200ac8af88710602069c3ad87610a6b19442b58f70844b1a647b782251eca14d479c8053022a3d7c06183751eda0dbc7b384252f0e02c406c80cb00f202cc084802b03fe0adc45485130a1a219c8ad913902c2145445a884b038a464c2e38183091209747b04699844a3d9429a8f3900a604547af80c306ea3db41b78f67084a5e1c05880cb00f202cc08481ff0b36219c89c88b5038a171c244848b1ec2494c7b545c7af0e22948f995aa8a6b04547af80c3044a3d941ba8f6d06de3d9c2128f6d032a3d842459787114a0b147b14225af0e02c406180d9022a3d7c03c802b044a3dd42ce85c71e721cb47b786990dfe1c0c29a850c8d335e1c34c472daf0e1c2434cd39f30c5171e0588055022a3d7c03c80b322b6455c433912b03fe171c7b787092556259c00b800707ba13ec8a3860902f605da2e3c0b1022a3d7c03c80b30186036408c8117005614f428a90a90a523dda29ec85f313a1bfc47b4225844a16442cd8f732dfa3dba112c2a700aa5e1c05880c301b204547af80790232045c059802b003a219c45a912b044a3db42e38f39032a3d844ad87ab0f5a3ddc7b982df0a7a4f9c7b190a905c1171e0588055022a3d7c03c80b322b6030c06c802b0b8e3dbc28f983a8b8f1874289850b0dfe145442f4225af0e03640658371306e3d9c7bb826f30524aac79c82251edd02c606180d9019604547af8119022e02cc0158023016203041048201040e3dd47b08f6d247206541ba8f791e723d941128f6f0a3e50ba112c1ff0f1e18747bb90a70a25030e08a8f5f0232045c015802303fe030c7b2822501b6037441c8f790d323dc443a8f6f0e5a3d8408198831ed2171c1048f750c3a144c28585152382429c7bb45c7804607fc11280db0e5a3d849a688391ef2620c7b487ad0b2203742e38f6d01863d9408a8f5f00f22f4ca84472d90ea3dbc34c8f7110723de4061802b0f2e16742c888a90e5a3dd47b986ed0c3a5594bce4797822a3d7c1008bd30d323dc441c8f79004607fc11280db01ba030c7b2805500f202cc084802b00520314433914512524eac3cb8f670eb649125e9c8751ede20e47bc822501863d9437f870311ef49947bb487590723de401181ff044a036c06e85c71eda030c7b281151ebe02cc384859b10e91a6641c8f79004607fc11280db01ba171c7b680c31eca04547af80b30b2e1a647b7870910eb23dc7b0820110e923de06e8195269a145ca178f388d3320e47bc8597004607fc11280db01ba171c7b680c31eca015408a8f5f0232045c059802b0d32144c28586ff0fca14543e686ed0e223ddcc1289ad0f2a08044a08f6122d6620c15595c51ed11a6641c8f790b2e008c0ff822501b603740618f6500aa04547af80790166182430e8f750412194c06289270d3121d603c89672e820f748944839804607fc11280db01ba171c7b680c31eca015408a8f5f00f2046408b80b3021200ac014881510321f347ba8209106e3dc42ca8653018a21a48a2892711ee404434c84210c1220e418e8f6727561bfc3d348398eb61bb42a6988709763dba41bc76726f11c961f68f6a844b030c7b28225106e3d9c13785890b8e3db402a81151ebe01e408c80b3021207fc3928f6f0b5a169c2d78f750ce63dc47bc82090ca61d844338f59151a21d4904912b0e0646e47bb92d50eaa35a47bd8f248e4b1c947b980c31eca089441b8f670b12015408a8f5f00f202cc41c8f790b6216ac7ba8f710412194c25d886911ee1d7c2a6483984de162408a8f5f01664aac38488a1275623c41048fc31eea12ec2d48f708e4b089441b8f670b1203342e38f6d01863d9408a8f5f0166008c2d091e90b463dbc7bc8f750e1208249d542258b8e3db40618f65022a3d7c08c91670e4a3dcc7bc85a10b46167c7b78f750ce63dc43848653044a3ce407480e71ed23d84306851f30263be474781610b9649fa112cf5f22ce3dcc2cf8f710b463dd432985a11ef206547b081f301da3da411282e50e6508960ca8f6101da3da47b291671ee616847b7870918d608b411282d71e2a2f4c7b185cb05c120de2c485c71eda02cc41b8f6b07da068241bc58901863d9402a81151ebe01e405980c510ce456c43491452256455c47b88371ef220e42d3859f1ede3dcc38498391f87162428b84f4907304547af8079016616240618f6500aa03148a2886911ee20dc7bc915b22ae03342e38f6d021200740148f71151a0c7421090111eea) (q (ReplayFast.packedGroup 6 0xb86135803730820a240cac895109d0186059806113a207fc38187051ef23dbc05ac36d23e101860ca8f7913a21cec0338f3903fe0be40308f650e660b848d880db1ece02d41b591531eda22748a088d7124e211c1c480670a523ce2030c2f9032a3de44e880671e7202c40ff91af06d23dbc290846b1ee6167c7b884bb115223c442882b905823d8c01b8061094f05ec0b8446ba2ce11ac89143698b120da44e880b103fe47342d685051ee63dd4253803121460aec53744a780ce3ce41b489d103fe47347b985270f52459cc208851120622b217cc2f9016511ae0338f390a4200dc2c480b103fe017c42388e709f260f4c3842f9832a3de44e880671e7207fc1b182e12362036c7b380b506d6454c7b6889d2282235c493884708d63dbc2cd82f888d74fec0338f390713464c0bd846a85c30d8c4e880671e7207fc06c858905c20be47b791cd0b5a169c7b98f751ee21ea4293982d11b20824105826f1ebe3db47b3843726b609ac7b142f98a4220ca170c0671e7202c40ff871d094e23bc0bd912b245205c20cac9d100ce3ce40ff883906da3dcc06d91670b1216bc2d585b11ede3dc47ba91a500fa23bc8ab912b137a00dc7b182c11eca4dc48a98f6d1ece1e7c9ad93c7086e10cc7ae418f897e00ba033d84727c660a47bb818f1ef227440338f7301fe07fc17085a101b63d8c1c498291eee1eac1a89787032a3d84381826b055642fc8b5832111623d9c4ad83711ed9063ec148f7713a2019c7b980ff03fe0b842d080db2f0e0df40ca8f6101620ddc1b983791eca3d9c7b6848b27c63d8c17588a3114a0be41ee818f02e10b860338f7301fe60a47bb89d1032a3d840ff8f6f09ea0b847bc85a501b60ddc1b983791eca3d9c7b6915322d622c4a04986285c3019c7b993e31ec6219429c907d05c113d607f98291eee27440ff87050e023d947bc837722e1019e1c498291eee1ed40ca8f61016207fc27a86111ede184c45b89030a46610c4b08f750c3a05e403381728c2706547b080b112b63db47b5818f22dd18461aa858d0a321c14c2188fd22ae45ac91545118b560db4c3044f5832a1afc7b0442383763d7a0d3cf6f1eca069c7b184231ef260c43a28796834f0d5402b91670b1202c40ff982f1ef216ac2d88f711eea01f425d851709ea5d04433893122b61c14895884722ae3ddc279987107ba069c39644f5816207fc1028f61032a183479c96ff11de23c4895885123262fac0d3442386fa44b4c2a427986fa3de42d58f710b623dd428b84bb00fa09a402b91670b1202c40ff82a704e209e47b18f6706a60c84853851110ce456c9e287b51156455c99084f309ea1d8cc3886130c2224dc2118890a14f41cc94a50119ed21ed4bc385af0b4e3de47b8901104e209e47b1934b1ecd40462d38f710b5a3dd42d78f792f0e02c415f9073306a149c808507384162242808c07d06b216248d08031097e428a7e1c5ad097e18742894713a50a3dd21f5c2c31ec6213c45a884722da02c41f58f6d07de24fc38982031ec11c4e06e80cb0e260afc82798191ece4d34a048f6087d7032c1618f6301ba07fc1f582bf209e09a48cb8f669d1f00dc06e805e98d70d54bc380b103fe212c8b59193044a2fae0bd83dd02e12e8625f9787308617147bb87ad303a3de24a9c51f1ede16849324719806e5e1c02f884722da07fc1ac9321285e3d9cb808f6480ab3dac7bb988d1eee1cbc7b48f6b0e323d84bc381ff00aa0d5417382dd1e723d8c135818324da46441ee8847109e45b48a088b50556254cc4786ff1eda20648cb8f751ece226cc4a495386f20dcc7b691db1ecd217e101885e8e33040cbc385a512a62fac7b3884722da2e847b283770e312fae0ca8f390b4a2fac02f80370df63d8a5f5c51f1ede1c5c9324ba1816245048dc83dd23cd254e0ff96aa8e3307fc38c9701058e1e9c7b38f630eb64c8247bc4bf30391cbec3a8f76896b176433f85dc894f039c7b0964113a25e1c7b491671ee607fc02c80b5239a3dbc29080dd312e3de438091cb01ce3d84c41873b016205cc0b884a72c321fbc31190590f8e1cbc5d044a7af0e3da407384a71ec102d679c97871ed202d405881ff06da0da41b38f791eca3d9c3819153114223c425a8f6f0a424ddcb2c8609309112d679c97871ed20da47b2836d1ef21c0c1b38f6722a6227449388d706d63db40738f612c8211ae05881ff02e605c4304861d07ba3dd42358953096a10843288bd28e3b07fc06e91671ee62744bc38f69312e3de48e680db1ede167c45484bb1ee11c4e029904f27be3d9c7b1807b06ba00dc8a344fba2da13ec47b8f6689f7165c27d83f5209d13ee47381ff0dfe1c7c389871d1ede12ec27d860930f123de3b088f731012f4e4648f5e91ef4c8498848a98a424c7a44dc20526e521d635d885f891608e241cc105312d006e05880250036009c04289d11ee23ddc2c98f6f0e2e14c49264797a7d23dda396c2df1e711a663b5977c8b8f1c2429ad2b92e7e13ea1c4d07d1ec9069e0d3805e844b5b940d3c0070551030e5088966816748947b240b1816604240158115022e04647af8079018602c41128f7906da0de41b983771ed23db47b38f652f0e109402a85c7034e3dbc8d98f7517d63dc480885952275069e06182251ef20db47b483771eca04547af83791eda0dcc7b3842504de) (ReplayFast.packedGroup 6 0x5904083401b80c25e1c0d38f6f0036030402a85ad07163dd202ac055034e3dbc030818f1eca0d5405881ff02f205cc1ee817b033e211c8a082ad0dfe482a0cfc055034e3dbc0338f3900c25e1c8c98515097e142a02ac0551ee6006c0d38f6f031e3d9403080671e7218747ba85250d7231ac47e8ba08183067c7b3808300aa3dcc00d81a71ede01840c78f6506aa019c79c978700a607fc25f80c122b601f47b885a7266a036c7b683731ef209bc37f89431422145484f426f834e3dbc03e8f710b4e063c7b2926513161c0c7bb40c1833e3d9c04180551ee6069c7b7806103fe0304137850d266a036c2858f6d06e6250a137c0c1034e3dbc2d38f7100fa09bc28786ff094d09be3048061031e3d941aa978700ce3ce4029801b034e3dbc2d38f7100fa21a449585ad1eea01549b68f72833f01547b9801b034e3dbc030818f1eca0d540338f392f0e014c03d93ab2702456c37f8929097e030497e924b1ee23de43b087ad0f2503060338f3900c2063c7b2851518d5015600d81a71ede01840c78f6506aa5e1c0ff85a1018201544e880db06e63d9c137819f275509be06081a71ede16840ff805513a2036c1bc8f6d06e63d9c00d818f1eca0dec1058207040609e428a8f751ebe3d848dc912f2e7503060d38f6f0182067e37f9076818303047b88f79034e3dbc2d081ff06de13d41bd93351ece1d840c78f6504de006c03083550162454c44c915f11ea0c0421085d90ada152c328819f17a513d60608f7100fa129c030818f1eca0d54bc380c11ee201f40338f3900363de40d38f6f0b4214f427a8f770dfe254a253c01b00c2063c7b2835500ce3ce4bc38053016207fc7ac8967000e0f74253914689eb0dbc0608f711ef2069c7b785a1003601840c78f6506aa019c79c978700a607fc3d587030f1e26b41bdcf6d0416080c7ba90851ec10dbe7bc81a71ede006c030818f1eca0d540338f390a2a14c46358f7712821eac381879481833de400d81a71ede01840c78f6506aa019c79c978701823db41b7974325fa14542988f772a0218741058f7486df063c0ff81a71ede4534030837d1ef203041bd8f6d0b42006c7b2835500ce3ce4bc380b10dfe0dbc28a85010a6228440bc853d0fda60ccc4c90c886df063c0d38f6f00c23de40608f6d00363d941aa80671e725e1c84f861d1eea082c1b78f770a5254021b7c0c11eda069c7b7909f00c25e1c0c78f6506aa186426385a100ce3ce485483692a32249c8d44369816207fc0bd817107d23daa060c1a71ede168400d80671e7207fc3c783691eed006e0d38f6f00ce3ce4030818f1eca02c40ff80c102e205cc1ee86190c3a3dd42c7859d0b2a3dcc7bc8f7100aa006c263914d0a520dcc7b391b92282211cb7280312c5a53f483b40c18182069c7b780671e7201840c78f652f0e02c40ff817b2f1205e430e8f750b1e16747b98f7900aa006c29491e918d63db44448f6b031a21d47b041a7816207fc0d380c106de18240b9978902f1069e0c78f65034e3dcc1c4806106aa019c79c97870a3e20ca235c59f06d10e26384838886df11ac2c9836f1ee111ae0d38f7300c2063c7b283552f0e14d42e383898e0a01547bc436f834e3dcc0338f3903fe453428f81a71ee601840c78f6506aa019c79c9787285e3de402a83730e0a3d9c8a988a1228223c442384f700125b920d3c4ef00c2063c7b280671e7207fcc1881a71ef20dbc7b3808328490dbe0c78f6504de01ec2c680671e72146c03083552f0e014c05881ff06de24c48d688470c1261248c9436f8b1a019c79c851b00c2063c7b283552f0e02c40ff8279055222848a088472dca464c004817b02e6182493b427980c2063c7b283552f0e0f7449c418f80c20df40338f3904f20ddc7bc84f51ee6063c36c8f6e831f49540c7827906ee3de403084f51ee60dd47b6836f1ece0d44bc380671e723ddc2938389056e3d8c97e846a831f09e41bb8f7900c213d47b9836f1ece01ec1ba8f6d06a20344bc380671e7202c40ff851507123d8c138929d1ede14b47bb818f1eea3f0c28082bd02f1063e0338f390162082cc258031031d0e2603d8053006e0c84136805f108e213c8b688b5264246041c4838508c21e2449844f584f20dbc7b383771ef20184bc392551eee1eac9938f6322c61d6c3b0952f1ee111ae13880671e7209e41b78f6706ee3de406880b11ee21d84028802f097e13147b787770a421c0415b8e9a84f307fc13c8f73229a3dc427a846b1edd13d613c8f7303fe168406d802713a23ddc38f853124dd11ae13c8f7303fe11ac7ba85a32e02036c7b389d100aa3de43b089d100aa3de47bb85a300c2019c79c851f0e324c42235c0671e72147c2c9807d04f23dcc030978700ce3ce42358f7700aa3de41ac84f5234200dc98844f580ce3ce405881ff20e6082c7b684fb02e2211c0bd919288d7164c030978700ce3ce40ff89d101b616947bc870106b2258c1c5d8731ed509e6030837d03fe49547bb89d101b60e2c8088f6f0e8a09e4c1e82be87173ddc05881ff07163dbc28482b902f10e2e37f858900ce3ce429380610f6a5e1c0ff87451ef216c42d5879b1eea3dc48d288ef22ae23c445a88fd10a2610c4b091930d6e3d840bd826509125d4c1c58f67063e177a1c4c353307d01860308f6886d314dc63742f98a366102030c0610e5d))) (q (ReplayFast.packedGroup 6 0x22460fc804703ed21d6026804903f521a610882630196121a419c113293d1fee209867d028e181c3e585ed0bde2c4a3cbc449061a5f84a1594b68f2b114c1508e4e8f27043c0de478f821e08340de478981ea1dde02380a68593200c1644763ac6a1f323a2c775069a16ac91a47358d423652397c02d062a0c6c1b993e08e5b10dc43b472988265882392c30d08920d32391d79123d51c7e0a480308e3b1f8c3fd471988a658d41ec4713889a4b6236cc22702464e12284c6930fa23c5428487d52a5636f2213c2f5084d1a5e22b81f68d271f543e98509230a36cc3e8952b1df1188628082b928a1171e22992ea8a97114c14a978c8a430d241a78803089252442c345098a96142429085c71e2d184e22683a92e3e0fec8ba84ae8c23095c36945df88e649722e3c5c70cfe1de43bf8ebc8b8f209c3d187a50fa61f543bc8af91df63704352925d090a436406d454b8a421f4478e87790a1114f6066925d090a1a9423288271b9a1b4c340816704b914863e987d10faa1e643d0879f15ea3c7c6df8f151df21a94413925d090a036c290877f1d7619fc36845218fa217443bf8eba8a13292478c4505805600840a844fb824a049c5ff44f789ee04940938c0489ef31640918d5a89eb13d462881231aa513d6092812717f90fbe9e983ef0c86192476b44a7810a0ddca6c44998b3e15e42b34423af825f0a1f8c0850b524d821f7d3d31e0e4f4c31e8ede87d7111425843e997d21dfc5da437b86f62f845e18625179d0e2e10c95b887130864464437b86f62f1c5dd437b8c76510a1b7cba9175e18ec5da43698ee215aa1b1c82f08a228521adc35921950c06379959c85ab35dc39e8d7a8593136c27586051c9d0b1e45e9548855b115496d42ab8ac21dba154c313148909e6186877484e315643ba426f81f20292135c44b24f5089614c946683ff163c1058930834f0de49b241a58afa340a0d0c10f2e11067e0e69794831f114425940c38ffe4052059c57925ee0084a6140b181de498a033c44d2e3101562be938680630eac39a401b84e2615a00bc01b00ce3ce400b81011ec2060c05880b31eca030c018836108fa3db2018c0b31eca00c48a080b107ba46e47b3801b002e030c02a87ef031e04047b080dd00ce3ce4029926d05523d8c00782d5126250641008722831f006c00b81051ee601542c6858f30d63dba061c0b31eca00c48a080b107ba46e47b389210036005c0808f61020a3dcc02a860901ba019c79c935b1ec609ac93693f92aaa02fc1b18f6d1ef220647ba86bd0d2d02cec1e80b1802e02cc01889210036005c0808f61020a3dcc02a86090162473c7b740c1840a4db2058c03111ce006c00b81011ec204147b980550c1203740338f390162146c2c693772dfe13e47bc8f710dfe4aa47b3835b10c608140d087128063211c00d801702023d840828f7301ba019c79c852530cd005e02a801b00ce3ce47b480171ede1864310861d1eea030442388f930da3ddc0188f730b1e14940c740318036037406380671e7202c40818f610306464c8c8805b12a63d8c018850711b503060338f39018214940618f728183015400b8f6f0c3a3dd40338f391ed203047b28c6b11fa030c7b9858f031f1ae45d040c39242015400b8f6f0c3a3dd47b480c11eca0d540338f390c12006c06e805302063d8410286bb11363dc434b86930b3a14ac3288f7925fa1e6486440179ed203047b2835500aa1824061884711ce45040c7819f07120aac00b84f6833f015430480c3108e239c0c78f6901823d941aa8067003645040588f73020e1634279801705520f748f38f6a831f019c0d240c380ce3ce400d80dd016207fc061817102f625948c940c380ce3ce47b480c11eca0154304801b01ba031c05883dd0fde030c7ba86170a3e3a3c8c98f6306d24284c2b40c386aa019c79c801b0b32030c1028f61269a145c17c8225001249dc45040c3803603740338f3900a614d41c48f730a36030a060c0b103fe0304c1e8170818746b400182f881833da402a801b0196019c79c816701823dbc30c86210c3a09ec7ba82bf267e1bfc38f8f791eee16741ac986d0f5623ca060c17b003603740338f390182211c8c88f63058e61bc8c940c180aa05ec7b48609003603740338f390162239c7b5893f09320b0c08396ff1ec63dc48c883eb0dfe13e42cd8f792a5e1ca43b58f6680ab02c40ff817930b203047b480551ede02c40ff817902e65e240bd83dd003603740338f3900a60a9c1aa80c30e120e247bc8f73020e146c124818d232631ac423914130be0aa400788190fd2456c7b69419040e108a061c0c11ed20d540338f3900aa3dbc05881ff02f205ccbc4801b01ba259441940c1816207fc0bc80c10e4a3db2060c01b00aa3dbc05881ff02f205ccbc4817b07ba03740338f3901823d941b0926d1ec6030c382818e8187006c06e80671e720d840808f61040604147b9851b0185063e16c8f76818302c40ff983d02f1015605881ff02f205ccbc4817b07ba006c06e80cd00ce3ce402a8f73269a04147b081971ed20fbc1f683f107d23d947b695b506aa080c37f93ac80ab02c40ff817902e65e241ee801b01ba03340338f390a4a01547b481011ec2065c16483ed07e20fa47b28f6d2b6a0d8410186ff01850186317863b1c75015603385b5016207fc0b9801b06fa) (q (ReplayFast.packedGroup 6 0x3eae20f8faaa53b067490ac12b24294a563ce92a09c53569c7144fb7ab4e375a6c1c19d2b3642ea684c19d0bca3edcbb34c099a1230240958d82a4f71a948fd499980f2194c2ca95c2852f0a2c14b802e870b03b41c28999047149de869954289eb13d45dc812b16bd04960928b2b16a5049609181251a2d3d6e2ba858b1eb549be86c825d0da949b622b844f1006200435290d90daa097410897a2a4d70884ab05267a176089cb9552638d164e2292fd0bb044e5b6a92ad2552f7e04940918d5ca4ab2f0c59e812b16d1494e86f9815217634ba926c45d2ecd309e61386391855491675487791d5548fe3219676a45715649d95229881247b2912c80323f14856b5381cea4231b9c3aa94569657484460d812716554846095812316f134766118e029843308416a4c23984604ac68e52098a5a1bf2610cc21025638028fcc6ab23710d8644691ec86bb0d841ae901a96732ce472c8c71044e2f728f8cbdf172608bc59d51e79e5e512463f51dba5320ba28e7d04f057e0ddcb7651cb8fc24bea7dcc3531f714706355880308ae11248dcd291260146ce9489728a35f1f143e5989aa35b1ac49a751a9822e62128cbc7c90f8a1f2c9c1944f2efa1cc249cc9390ce1464e3bc8e88a323035c06c80d32a8a58b4243517f826e051401751798f0233b27acc2011eb13a3e0818e8e92c708044b1517581de60422aac5552fd13f3e2248fcea2e301ecbcb516b81d2464a8b3c21324bd458e12c976ca2a719d4a664fc380523f0a8a7ca852d053dde3408f769ee703547b94005840e00128a3c59327394506293984e980b04146024db3905e36ca308c5d30c211c76205871c8d271adc349489d87ea2272288c0850a2144ee0829250a25f19d4bf1512d88265faa895c1872e8d44a620092c6a2471bb4bce511981be5dd2880c0332f05438e0c5974e8ddf1fac37750cb8b3e4bfa85fc1c72df53dae33f8f6aa14f20aca3447a3904e1e8a843c67725991e260f387888f1f075c3c7508580ee5d6a0e1c215038541f63aa926aa0e703e4be65039a1a6587280ac47f2a69404622a963aa017112cb3c47df876a590a3a6c7df0e993f0e00e95d29ef31a04b244f77900259d27bac25122313dce23a95a480c7060c0314f71973257aa4fec67f13f93dbe22290e29edb0ecca854f6b905e40e27b4c66929693d9e3b787750b5e50927b2c4452aa53d8e07a92b09ec314ac9084f5f8bd243dcb6581bc9ebb03d49e5438b8cce0e2a46dc04d11b53d6607097f89b9b013c0a844a38646128a6e0c44b08ae599a180c08304e60434026802f06e2435410d92c9086644c4180817298df167c6374d7d853246aa6bdc217266935c61b9876b25913566071914f01152e860a5813b27dd2e464168ba096732ce41148231185d2ce659c8b9096cb051c58842d59af60b546b88b651afa370431d8d589b8313946e04d618d5619dca0394bf259934f622e87da96cb34f45b2841d1b9a402c6b04d3d85aa35c432395af1a79373616a8d710c622d9420e8dcc9e731f2c3e195310cca433278fc4172a793c7620089409e2f19e48594efb88a20e6412784b6928320a44a04e7784e65df26e6c2d51ae218bc8c58d7c85ab0b546be8dcd1a7a39dcadf4dcd85aa35f477d8f17083a37345b24f1785aa3b5c6be4efb9cee0b546be8ef990561fe276bc75522fd3aee20e90869cef0b543ee8d7c9b9b18d46b047db874e1f6a6b4c173220205e26a5c7572d6d346e15a82b90f4d300e33f91ea942f5224a8e42d5ab62285c34f8d690d4a35842f387d3104e35ec34582d50fe6255c48c86570efe352c33f92e720d6346c0ce8c029a57137c66742d5844a0b5250bc827142d344628087eb0bd2188a645c67f25cd285e6e68a171a5635ec3c08f831915285e6e686d5044235ec50b94a7103e228c6be87e905aa1e0468891eb19161124972845d1a35285e6e686d10daa436450b8e8f1cee538c6be4e77942e373486c86d50da23a3c40d87cf1f3a39dc16a91789d1f16940d34e779b9a4b0c36a4dcd9af619fc6e0c77f1a9536fe92e81a7230936ce33e94de935b03b44d64d77889e0e4ca5e4d57a1b217643684c6b86ea413c21d41cf8256073a602c5a50bb92ede8a881708d5b1ab46ca46f18dda1bc418e4b9b822e0eea5cccb990c662eda5cccb990c6e190c7394b99973218a45cd4bfda88a566473b8bbb0c6a3b5a264d7ed09912fae08695e697a70c4c1414bc787420f0a1bac375057d2e86226841117412ebe0ce822708ba445c96f976697430f4c3e287f896c70674bb3461388e6184a4a0c941103d2c7e23789412a612c4e22d9766884f49043b8845b084d2be641484452f59285650a863b0eaa1adc3ab963295eb1aac537c5f113cd285650a8757196d285635b85150c8a1d54b194a1184e21f1cb9a49bd881647b24d6d75512b5259e1cc84b692cb05fc909496382fa5c1a4a9c123024e30a24a1c1012e191e8e3f286a70f46206a4a0c829096212bcb50881c927f16a495749398376070410c866a926f021c19189a891e7132428548ef86ea48fa46cc0cb29cd235e014802d136655e2456cb1f115a04940958b62915b2ef40918d56915720bc7d648a9881e4312452c5990d76183427997d50c99228e3f2881e914347e440f489d84360dd424348998b3e158a44ac59526890be617c858d272d) (ReplayFast.packedGroup 6 0x115c61c8c6909c2314c13dc5e50c0108b60948125028a42ec45c916521d20e849368457100210a4926845b04f608b461c8c1109c21fbc40f8c530d16441a13dc129024a051485d88b922ca493493691c11d1a36f42708ee10c86059c5e8422d825204940a290bb117245941d0842908b64b2c45f888121d249b440081d304f608b42b992630cb109ee17a87e7103e1a2c32c85410ebe483474a422d825204940a290bb117245941d0842908b643a4936880109c2137c75385e50fce56220a2c22d089249b40a28e150efe13946f9422d889249b40a296451c2a08ae3bf84df1be50516224814524da18ecb2284df2de237bc3bd8e00828b112422781450c8a13846eb41458892115c0a2864509c230620a2c6450456200c588844908a6115c3248645045a04dc1178129024a05141be947909c2013c13d414588921924322822d045e051213dd2cd1b0108b62708b74845711249c641458bd2200c5888449025204940b38145032b075404387e7026e114c224975711b645fc9c18348828b21fc86f90f309c23602094d26d08a611240948d190c76345c32284e11a2904a693691c108a604940ca8d67025235542f28145120a18020a2c453238249b422784fb12e206546948d67033a4594926822c825313ec93691c108a606546b3819d089e34a44b8817b08ae04943048803063e17f45888137028a09ec143822b08be231446e8957091a118495c8d0f0faa0e9c1ef87f306aa04a43d8864d070e22d448a44619426299a22fc8cd2ece08b2143d109222d09ee22e822d82ce343a0cad1c108a6065411684e10c8a34da116d1c108a606549368952832b25c427d8453089e0494400845f045e065431d8d24832b2004227844908a6049427d89712382115c22f822f140208b40ce817b10060c7c2f48b11026e07040b387e72eae45fc46d827b111a44ac7eb8fdd1e8e191414381952ed1117e0ce911710f6220c44090e922ca24cc470863b08be3494230868b02ce342c3f38b13103d118632c86c10c8a15bc690445f833a123c248845b08c2117c9c4868b0c8a1964360807d0ade162c07887b31432468a4b8c4fb24da4704229844f024a11244008bf916a625c44b98b5f16c22d540ce822f28a621ec441888121d224cc470848f0922116c230845f0fce207c34586590d8219142b7858b01e21ecc8d14bf988a649b42248bf90c9234625fcc4fb24da4704229844f024a20043248d291ace089c5d7819d222e343c43f887b11021fbc4ac90e911c2123c248845b103e1a2c32b87b70fe61ec46b94a25a9123ea227dd26d08a6115c5ff86450c762fe42708bfa82531d041128d6e824b3034229845724da04a4512812509f619245ad4c0d88a6115c9368129144a049427d87f1286d13ee6aa84fb16c104960b3812492a7359c31d8d52824b04a40928453144a3434936863b1a1d210eb16802f0dea3e42094c11f10062c442278457025204944a988431b12059c5c44b2b8a820bd43af920d1c8528ceb7386569087113c22b812924da114cc0b4129853230340958803023e210c588812524da1ebc5198da92aea04a411788dd12ae12443f987b11b5d28ce4218c0d024604ac401811f1622115c60f47af8e921cda094c8cd10fa3034094812b238249b4401811f16221ebc1d081250892113c400831f1b52369c519822f033a25740e8842d08b6117c230808705ea5e8c3f3834911420df43458b2b0921307eb7884df02ce3b548814c1ba0623bca606c4571006047c58881251836307c0b38c0c9a2731643bf84df1881307e60d926d08ae049431d81671821305e3a48c16983749b422b8803023e2c4460d863b28c1306e6298649165d305eb4086e52c5130269068ee89087200c08f8843162204943f8926d02ce363a595c22f11ba238443e8919125e4b0432c86c101ca3d6a4aed6d3091d210e08f87f124da200c588947e8f5f200c224845308ae49b4092811f162230243d78d1702ce2caa092d26d08ae114c2248843024a1ebe31d8c1f02563462092c8030892115c421811f024a2c4460d41259006112422984571086047c3d78b1102491ebe401844f0892114c22b8843182e1f5408f926d162237fc117895d0fe605941ee8449089e20043d7868b23f64e223d7c803089e112422984571086305c3d786c11266238c98084908f5f115c22984490f5e34724aec84324da1124400844f08a6115c4018c171bfe08bc1ee895d12be24bc47190fd0922116cbd187e711421a2c36087b31a39305e08f8c171a2604ac5888dd8908749b422b8453089e210cc0b90bd1086047c401844f0fe249b45888e310efe4c9e26f8e32a17b49b422784571086047c22988031622605c7224a2590065e92459d0710edd210e08f845708a6200c18f8b11144a0e9c3ea845d264e2334bb390bd0216414445d817f038e0f8442188c712be237c3f9848d01da1ec41a98387116222cc436888b046a18ec5fd812f007a5372993c45d074e1f5446283e0a4db11242278803100249b44cf53118b56158a7bdc45d1ef54c063d88d1c933f1f9c352881f133e084445052ff80fe0d22936c16724d94bde3bc877b1a994bae6b69117180d4ba63bc82d4a5bf0554bc58150a5b71dec6fb52d9805600840ac52cd94ce4ae2963c457100603ec9e752b9ac4e059c0a852af8ef2390a955c77f1c65)))) (q (q (ReplayFast.packedGroup 6 0x4a463381cf18b606542dec627187d065622b819509be31320cac4570329073e22b84e5039d15be18586f52d1911863f4869f2805117e03582e888530c2c141427d91e61ce20e7cc4d032b1dfc63f412988ae1124401926d024a0894214875f0252065463a8c2518f20e840e78c5b1622047c85d88b9118609f41188b3d02ce30543ec836188ba0f8213ec11f217622ec46e88bf125e31d44009385091e116c3f3881f0d161b043d98c7e839f04a422b8125032a31fc092812908ae06543bf8c4d24da31d426f945a832b49b409291c102521d7c2148449032a385c40181cf04fa047c22f427d9e36067413e90bb1b9622fc4409117044e059c5f041cf9e36067440085fd02565ad413e88b9117e372c874916511021fbc2304195a38204a409281cf032a3a44b7884df1e4a1dec76041958c720652116d4a51e49073e0e78195024a04a4224819d045a18e46f6422d8252049422484df1bf21decb788e1e839f10a40ca812b0ebe08bc09291c1025211240e7887f21be242413d96b51c2106563af822f024a47040948429089206547728e05033a2454224812502522f0c3af8e0502ce0d546d841958ebe049422b91c1025210a411284530892200c4008195045a15bc27083608adf0e840918915220a11746e24361845e0d840ce8dc51622117408f939a86c308bc588811f04fa2dcc6ce813703820f7c8f2912b0b7908b60ca875f024a470409484291006059c270822d17b25e942b7422d922a191c7484195889204a40928195170613843238dec832b11240948125085206541cf81671b0d06564018b11023e17a42248129024a29cc3af822f0852059c1e08d87117e51e4440837d032904a63af842924da470422b84530892113c401880106c2241411681291002569c4b4826102aa232c31e89150c8e378248ac1230add232e40089692b4e08bc4658915025618e45ba819d144924564b48f4d16d9232e117891511962de248ad29d0c722dd2094c90508ae2004401845306c2569c4b4891502522cba48ac63d0c8e30d2116c75f120a470493684571002200c224845306c210a4227822d183a0e84628896904c205545998231024e44147da845d0812303a116c80110061124229845706c21d7c214926d238224546fe880112d248a427a822c922b10a409589050ebe08bc40088030892114c22b836124da470422795a712d209840aa89151bca2e741d091051f6a11742048d92922b18e4482d1c124da115c40088030892114c1b0875f0852241477095a71d1a19044b48bd0920b20044018361120a25a46ff8b7d2b4e19046f349058fc220044828c530fea25a459a86410eb230e2482c801033a241448a812312d22eea48ac80104fa36a44de925f17751d7e214812524da470422b84530892113c40188010ebe376c7288c2b1cba0d8471f8905ad6a04ac2f289a28ebf47042278457024a114c40188010ebe39541b08e3d0c7238a23afc125089e2414732844f024a1d7c4828e470efe139471c49058ebe113c400880308a6115c1b0890524224aba482c8011006113c22984570ebe0d84722475fa4da113c22b84290892200431c875f0fc21fd47db89050eb2309a482c19d253a5ad435d95c911711d7e2278125063e37742148457186606742fe84530f6e5b3422d88010fce561c8839253123510a6400880308a6115c214836124da20048f6841d0ebd232e0ce83548ebf20043f087f50eb2232c3af95a91aa9232e5ab8b610c722d6a3dec19d24991d7e323863d1a6516f67e9851f1e8110a693691c108a6115c0928449089e200c2148d7f180e34bc6ba822f0ebe24b436085bd0b76350426f8d4e8ebf347c6038d6d033a34bc6ba822f10fa24649759107023e2c446ae442988a6113c936868b100204948e08d6d1aea1f9c40f845b08ae301c697822f2656114c2248d1f08ae301c0ce88cd123210a421587bd05ea196c2a0875f241a0b52446c219037d1ede4688881123a073c35d91068ae71de4731456fad4e2afa13ed0f304fa493227dcaa50c011186b66945308b63c6cab6958888bf2c44776435588ba232c926422d87422ee47708da708ba44120a2c33f25ea1dd2094c63d0c722cb2092c22d0c8a0d54116814502520494936844f08be1d041128e5688bf0e843258b8d02ce362c3ea911487bf1f9c25f91ad0a190d561168129028a0e8409291c1100242ec45c90e922ca0d54322845f07be445222fc1250252051411686451ef649b43a0864b044a371c0b38bda87bf1edc3e78509033a28cc2144355825204940a2822d1ef649b422b83551822192c0b38b3486ab1914116c129028a04948e08457045a0d547bd83df08be1384605864902ce2cb222fd0bb117e220455f84e11b2619240b38b9c87bf04a4092814506aa42ec45f8881045a470422b845f157e0f7a22fc22d08ae18ec6898c3487bf200431d90bb1176237445f892f18a208bc87e938508b61f9c40f868b0d821ecc7714355a382113c22b822d02520514092835509c21394711877f1c5d0d5631d8e3d217622fc44088b922ca43a431d8c29033a445c9658b2b050f1aec32c422d82520514092926d2382113c1168e2b1ca213844e68e3e845b49b40948145074204948e0822d050e06747468af10a1244547bd8dbd182e3c5439e8f18850f04a40928145217622fc485926d2382) (q (ReplayFast.packedGroup 6 0x12163f484850d52207a5ded4ff1db218dc5de52c3823e4b0aa7fc6430c522f22961d2c31bb953f62699624a9cf19d440254e5803a02a2a6fd3f50b525312a6cc5e9162241dca0b4891912202a4bbb46ad8be21ab2a6ac23f0961533612c96c6a98b17ac33b94c39272043c33854bd900624e2a5bd62f25225fbaa5ac5eb0f9952a6829964ca4c3120c06d447988f24982a52c12906994746a3491d0a93f18dc3258de2a8a3053ca2854798d0651e430384d722fd51e62739052a8d3013c30353938c8618fc5ab4b5d96ba2d6c31b8d5096bb18a43218b5c8383043c0e052c3a5864e4aa31c4650b62504aa30c5b106da036a5e6cedd0c862f32a29c6a516e5514609e802ea893414ca22d17f27f9510e12d912f88020e642564fd78cea3f5a1f5c46d07d52dce4138b728ab71a74335912f283e156c2af94c2a86f11f46ee4ba18d0a274439d8ba0880711cc2014ba1a7f62e84588542f88da1004a6a542d888a3c72a13c15f005d50963ef955ea7f70ae4ac153f9a2464184bd953ef84b6259a9f4d0f305a93ede12c8fb6a7c719fc36d4f8381461a1c0fc4a858cfa3e0a3d9ca850f654f7e0959114940720bc501479da52259aa3cdc79b0f3a036a39cc73925414f5623784450fd21194a0997b51fa131563548c54922f245c32d53d38772579a8d6d1ad0c45100e3f4840312814f2ebbf881ca78f414c3034b7396e6206a9d9ce890c6e2e929d6c67d104e17ac97897330d3e52a26e6d78f1b9941760ce905ca7570e341ca80daa107032c84142119042084493c53a5819a035c12e539f8d62036a9cec47303365a7a9cdd65f11921aa4a014f939f2607ea9cbc4511e394e3640f954f10394e2646497769a47112c1d8847d2baa348cade53859a822d5c31b8d34a7035374879828526ef047c9b850ff8fba2dcca7147db88ba08c487f87daa6e72e943248e96a6e34c3ca728d86a6db0c2c3ba51ef88ae47ba9b2d63122614d8617782eb008a03f4039535b9d2618bc742534facc254ea3d9c685029a1ecc303427d8f8e1f2c13e4b438f022d0a7bcc6851ef222f40a0824d0db61b54025858310ee364a79ccf39289a19aa8e2c39923894d3612d86daa6974a3c0de83b92a6506de34f81b6a68f1a0497c534588fa497299fc6f32b414cae1d5841326114c963bf8e70a60f478496e53018d3e279a97cc8272bbd4bae3c08cc4a59b1a7cb9996050cdd1ce684f8738a573089c091939aa55f0fb4b965281a50219ba78ec7e91e39454e33a869f1fae355c3e19152a4db04fc9875263863a5df41b8881ca4bf1bb4b4c52538822462a927c781197548a6204918a9e3b11cc78e46138fd2184a8f7c0a3069947b615c9122a3832d243b751af805256da8ccd7ab20f64ea28bdc7c32cae3074927515d843622828acc30d2a0a09e2895d66901ee0e6a88bc4132149444688884372e6944462ac88190ee5443e4f3942d0f8e441a884c44b271d441e33c855904e24964337510597fe5c6c01751038cea1a7c3e387c10cd61d9c48450bd88fa53fa81ed1e10f9920d61348834a0630ee41d581509faf1a7c4cd8b7312113f4e3cc96e092131a7c992475f88fe1e8440e47238cf23eb20dcc9090ebd06de22294c5037206dc3914f9d8f323e727dbc41709593ed634f987c9f53051c9784f93acfa07f27c3c437037d0bee01d832704da022c8bd82fa9ef70524b1c4f5b80520c24b3e4f41821a05ca78ad87702e53b56150963c9d3b103c226882f04b212c272ac82920cd38ae41484b69c530a841a74e23905e19f45814e1190525ec26fec82f08a245726f2c12322293786b8987c327f9377622593a49bb716342794dd78ca2158a6d3c6510345367622e967120a1364e0fb937f03e5362e41297b09b0f115c97c4d81904e568a6b7c4532221359e22d925c9aa711742474d2f840a08d2694c68108aa47aa690c3130881347e02795909a3b1f3421c976e963f11142379551163d3466b4f89409a2711340a3840f221e602c0a38713260e01441d78d132eb9345e3b7877506e65dba68ac371235d344e1d693069a1f54b4a3e4d0dac36180c46d4ce5ab9a33943148cd8928f15c44a34d0b8102518a61acf2f291a3baa190c3211f2530aea4c8486984f3a743bc8e9a984b1de47504c1f80ee01f47c34c1d8cc616a4b2b4a018d7a280260cc59b09f1305e224843a982b162c2b885bf22fa023a1f7d59d2c7d0dee1f7837a9823015c2cd9158981f179c71e4bf997f21ad2606c7cd17ff17e45ff4c0b849a1a0434b4bff8bee00ba5fdcdd51cca11747104bf9904e20725ddc40f09592ee601c81cb268d2e9e2c887ad0b892e76080849d07352dd636d82130da12dce41394032d5a1b525b6c58525612d7e13c85ab25b92d5606b856296a701ac59dc257020d2cd6325863317992cae82a8f2f1e26189477b4b13a17e5a2c4994af18dea0c2c3b84abf88920c341a54a2988a628a2552d061224e0fe2519c6292c0128962d596d49433020ca134a1380f24662500c58b01de226c8f749bd842e10d458b49738c7e18ec65e497180825eba4b4d043207a40aa4a9c4f7167604ac5b34933806a039c0be805a925b01ec1a9915a922b04142ee49098c12552474c8631174d2416414846f031d232e18696ec8f671f2c2f685ef05260ab23afd549179e3a2c3238f06839f4f542c3419588ae) (ReplayFast.packedGroup 6 0x306e92086b12d3d14f612986812d0a043cbbb412598361cf429e873b0249566e3f28c0c824b049426f873726170a64667412589be0492398c7e50e61306e29e8c1b2b89401e985802920d9306e8038c1b0a7a2744ac1c1611a9555963bd8e369b27051c4d84c1b8a7a137c803853d0186559460d89d11b2604cc6a54d9380e21a041268197263a56ec4008d4b0db600746c955658a7a401c4e8940d853a4c5420983d7026a352a9bec1fb2c32342a98ac3ad075e2912878c3412629401e29e84df09c2401c3218cfc8ddf1a9496895d30ddd401e29e85152b053c8e0ba972f0bde4ff21fac7e50f460fd25b8cb711b5d3b26a0698849b6b104c12c8e9d0436502a389c29b02861c4a60dcc1b0a7a0b5426f92f6983714f42708db518361cf4acd853c983714f460d8dd189be33f260dc53d09be306a5b8c64316e1306e60d86432ac9306e764853d1b6a4df439d90f11ba2306c7918c7b09be401a60dc53d09be306a791c53d02565b4445f890b0c02179426f94bf2b7e4a1c75f877b1e45374629e80c31ba2137c76547318f4a1cc26dac53d09be36d2aeac7e51fad57261d3842c9d933b2426f853c9d93572439e8ec91b6b08946674da59b4a36d46d44da58c7618bc6d255c98a7a5716270853d09be522e67e863b29154df629e84df26f9547ea00863b2a3d4df69be8cceaadb18ec3148d5ea6fb4df48399454a9173b143bd8f2aa6fb572429e84df0a7a030c3f889d10e760894a2b829920e641dc3e095c5071a4a5c9be882720b24f2c10f881aa6fb4df42d1948b2ada4152968d25d25a24612ae9c5d324ba47a48c255cd9ae618ec6ad55c989c214f2ae2c349209e5e82adfccfd024a18a439e8eb59d6a1dec787540d821a065a9a8d40d26a206a418880daaa470874a8cc21b103d36d63148db49627194c5894ed588a63b526e3d7b711d506ce1dc84810366110a4b3c7d112cd36ae6e3863b1b5541762f2905c9b6f1a1487b87eb0a0217a45f58b10854b0a946db54ff8d5a4c4c0b845f38be6579a798c7cb075e579a6dbc45524ea0f6c0a496349a5711547bd963507a932fe1239518984f013401749678fa61f546db453daa463cc4a91853d12ce39e414c95230fe218a43218d2b197e53fc613873d02c23a224b3d5230e861d0431f8eee8a7b259c3a095230a7956f661d873d1879366e0618d970e7a366a73cce790e7a39f2adcc77b1a61548e11295229b1b1dec6c655b7917a06e2adac4eb2eb956c60ce842cab5753149784cc1ab5632d43bd8cc0ab571df43c18e6cab4f1a7cad355a98dca1fac2f4978b09b6343aad3c9bd2805548ea918ccea69708649a5552389ca548aad2c29d0e512f7e325864517bd564626d83ad28a1555634184d72a9f45fc5884137826e54eaa91c22526534ca4a0054eba4ba1a947b5969ea65318fc4b3d3290ef21e0466049418efa33621fac9411a325a944b340c393a21cec3f483f501861b9c26d84eb2c5a1f34a81905281870fd427080c2a48b0434c2940c381863cc41fa42bb89b65892061c3f501861fa437289d10e76136ca9182bb29512f3610e86b487eb1fa44e8873b07ea1b9c96994572a061f7c373954e8ddf4e9436943f587ea1bbc0618bbd0e7a28ce5198bcca08b1a0422b91ea9a5741145d243f593a20fd41478d2b02be2912695c3f51a561bbc65f4d2b93a213640af953a92eb057c53343f59a56209c37787e912ea491415a83f527954e2e1b682f09a5734ac0af89d11a95491620389d10e76057c177806514cd34ae3f880c3288d1bbe39d87e9057208940618d2b0ddd4396b76920d20731e7c2b14cffac36054a67ed2450efe306a377c6e5271612fca91453d99fa33fa061c0c309c2030c4e886ef2aaa059c29e84230e7a558229ec82724ba4614242848320b214f43d346ef81861ceca7540c38dde55540618f3189ca32fe09287410e7a5642092cec921ca3cc2061c7e913a2030c92e816d024a0a3c1f99856824b059c39d83ed07ea4d82061d5550dde059c0618299197d030eaaa87e90e76569c81c95a90dfa5a4c374804b2aaa1fa44e8873b162a594c0b795a5197e04941a6834f071a0e54b3f80db04ca11f4a8e86b1103e030ca4455a58d564a4c3ff95a4ab531004a3184732482346c9b055a782da53faad2c7e914ee492c40d54a989b652a2949c6ab25255646ac88e9eab4717b42f7953a99131e046444d4d8f063532ad0c77d1919566e26f8ec8ab3333a43c18eb4a1af1a0486b55918ef639ba86bc82f21ad56265ff866aab0f0a74bc6558397ca2e943bd84df176533f63bc878119f92d3e5f2877d169d55b639e8ec98ef21dfc764556597661dec5f25561af7a3bac3248bc0aaab1fbc4e8873b0dce4b4ca8594572a06553ea9d971530ae130c1d88d16997f553c39e8743197d553e67f874126533a7c3be8cc28ddf1cec37282b90dde589c994553b853e0a3c017532993a21ceca339503265154d62e486d6aa67044cb3d4cff9e621df467f449b819603642ed44938926126aa54c6e509d652a261ac64518691e56a288794aa331a8436b4cbf9d361df465f550b8dce589aa84c63b0c523abaa82c9d1148954066fd862f1bfd392e31d86291d5e1dec781406180c2392c3148e3ea97752ec6294bdb985a089c1178bda988f2fcc3c18c46a9ff274439d89b389b226ca375c6eb22fd))) (q (q (ReplayFast.packedGroup 6 0x57c44a087d50f2a1fcc08f8957117643cc3148d26928351b41b7c36f1002112c7bc47958d02093498e81f703e620044fe86d50db608749bf801d02f10dbe340824d02824c740fb406186de0182377d5a506c1192653f8d4a86df1384825436186c20dbc5b7864b0c8636642708dac86df0d841b786ef0c922efc31d8bdd131e514c33f8d848c931bbc1b0836f15d22f7432286488ddf0d841b795f7179619265d184dd1b090dbe1b081250c8619241b786ef0f2a390c62b8ee9044e359c972479586de1924325836115d2138474a46ef86de192432183610dde2b4cb418ee88ddf0dbc1b087d5024a17a434287b30c0e17fe16a811f274d0dbe32486430c6e0d847818f231db50d861b085ff06c20dbc272877b16d50dbe1b0836f0bff1de45b8436f8c960d8427284e11b190d861b0836f0bfe1df4afd877b09be2d122ffc36f06c2190c2ff87950efa1bbc3bd867f198d1e563218649128117fe32185fe8ddf276ca2945ff8c6e1df466a436f86c259e41b0864b09ca1384660436192f217fc1b0879506de2cc43bc86ef166f577c5d24b318fe23dc43bd84df0ef22eca1b7c7f12ae61dec26f836e965f2cbc3148b308f2b17fc22996a30bfe1d743ca84e10dee5524505c4db09d617a4b4543618bfe0a8459b8a0b0c8618dc22989790faa04943f9895f11c62d5c1b08b5b006229acb4c967496b71dec6018dee8ddf0a843d7875d0ddd2d5e5c2877b264d2cde50596530bfd282e50595730ef6137c91f4a0b8c92192c27284e10ef639aa2ffc979024a282c5ab8b610bfe2d6c3bd939312db137c5ac45ff8faa1fcc4ab88bb0fe20e7c88990f3050a25b42ff877b2da22ea433f84df28a63dc22ffc7f127fe2cbc3d785ff10762cda5b0cb610ef613945ac4b618faa04941cf9115023e26c427084e50ef62d765d58633172d2d5e50587f112f21f5409287f312ae22ec5ab8f8d2b2a5b445b04b5796ae1a0c6734a0b92f21f540928643170e2e243f989571176282c33f877b188227246a14a0b8c6e190c5ae8b8d1416514a5c6c6370c862d743ea839f222a25b4a294b5d8faa35445ae8c4e97132e1c325863712f21f5409287f10fe6255c45d8b8913621384272811f21e656e25c4c4e1270a272461b4b878c92190c4bc87d5024a2e1c6298b5d1aa92e1e32489790faa04943f9895711762e1c341877b1a9227246224b5d873e37924bcc45726a625e43d990112ae525e622b812512f22e245c68b930d02575c717945316b938be092897917121f543f989571176257c471938119cf1de48044b9397262d6c5b0c63b16c12e4e3ea87f312be238c4ab88bb0fe24e043bd836e971b049422b868526a62d5a5c5d0530f96339c18482a72946305a5abcb8b16c219142708b5697171f543f98957117643cc08f8b1109c255225c4c45712f21f5409287f312ae22ec4af88e317124d4c32486431aaa4e043bd923e86c31f543f9895511860e9c1b04b898faa04943f989571176115c3429353170f1924325863709c234e4b498e8292f338bc4bc87f1170e2e245c5863b2d062e325c3ce2f172613943bf8b869c5f190ca36864b09c238ba55bc6e5156d5b2e58492c513755ade11396588a0f141caf356ad8f86500ab53d65d2c455a6609492d124ba300c066845b0eee12341be8e28ad275e94879568bac6a52ca4a9c95309ee2f0296dc77925b532c63bc877d19615a1e27582baad071a04a29567da8a6034c968539f8d664e7ab3cc779169d3b2e3bc8eca99331e0464c5011853a1d5c3ae9010acef025c06d56758ef23b72808d315202156563bc8bc0a023565480855658ef25592673d05306124c325f2cce70f023c2a5a6cb4d0f022f92717c7791c5d59c63bf8e6c9b0b2ec43bf8be4992336143c08c90acdf59bc6535659986208c463947958eba136cb4084eb0f29594e22996a2ac770364b1d4cbf8cea32fa62ac82718a94fee3a893faa8a71f9ca29539d88de4e725dcc0e517712e9e0788ba687bf0f7caee44a381be128a46bc02511ad13362d484cc899f1f1c267523381de48cab1cc0ef2c71569e3e295a6aa67180ca9954cd905e53327c3c2171f0d456622491588c2720a43094b9d86d62e722aac6790aa9459e08191669f8700ac7e14485904e121260fc079183d34562198d14a3530fcc8d4564d84e65e123a2c7450ee159262cd97d0ac830114b12563b81a65c3a80ac0d520291efe10487be85f3146c17c42a981060aa249bc37d126d20de076985c8163081405844cf899e20da17bc2f72fc948ce2c69232ac730814bcc563392e658cab1bd7f32fcd559eaa89566a7b34f64144563188925a8a4b9d63712e6191466c54bba97618ec3178c4eac5f013c91b4b85ac5e190c31f8b84ac5f2e243258e249bf737ec314864316f537ee5bc86371bf509f63e1827c9797192c3198bcaa87b026ca1e5629869e537c1a6561da3de361ca6fc38d06395316a62856501ae056ca6f561398060deaad3c7cb2b4e5ccab02c7cd2336180cb585601abde0baa61ac7f11869574e92e87a3104e1a940cd927b133e03248fe95d3096957aeae886d6abbf18fc3258bc0ab8b1fc4aa493fd1ee156fe14d804f07b517ce01585070be5139e2739634a6ab209c4cf4e3b890211fc9aa4c0f981e38ea803c4132c6a401a2f6c40d089a1f2c2f785ed20d956ee14c839305e5) (ReplayFast.packedGroup 6 0x1842ff82d5024a545c5c58b93994e1e0470e4b8b8faa1fcc4ab88bb29ba257c47188cd1b3a30ba541c0610bfe0b543ea81250fe6255c45d94dd2a2a2a0c5c58783065e1e045c984e518f65b44a3a8ee897270494a88947518912e2e67b863b19ba1394270864519812a0e6578e590c76390c272902e8f2b11748288325091917fe03087d506c204943ca85ff08a60a84541932b09be2e2c3f9895712be233447194cf1c0218fc6f44b8b9506390c31f8e2c8bff1e542ff831f00c21f5409282d5073e13945c59115172630bc5b58c20985f1f543f9895f11c6255c4669113073e445401e845d20a23ee42464b938faa01840928b8b0fe6257c471895710fa0b548898285073e44543ca84e5172604ac77490fd28ea116c22e837d1c0211241a780870142349c9604b9380c217fc3ca84e518ae18ec6384b8b80c21e5416a85ff09ca0e7c3ea8125185e4f7c721479580c21f541b08125174a1fcc4ab895f119a238c3ca845315061d7415094cf17163aa46fa80311ade18fc09a8309148a39b25c5c0610faa2e9409287f312ae1e54466845312be238c15094cf0efe38741b0932b0f2927b633a91ea8f7b19d47da47958faa04943f989571176018416a879518e601842ff87950faa04943f9895711762e4c16a47958f2a1f545d281250fe6255c45d806105aa43cc08f9113050a0e7c2ff8955118623344d892f127fa13842758c3d196227b43bf8b8b1d7a1ef46fa4cb19e1e31663198e9e987b30f46244795824a018416a87d50fe6255c45d879518b231ceb688cfc98b301842ff87d5024a1fcc4ab88bb05aa1e545c9cb93187b1dfc63d479580c213843ca8c239d861914736479580c213843ca84eb09b604a43bf8c231e561f545d281250fe6255c466806105aa444c142895f11c6533c43e90fd28ea116c1be834f010e4b040cc95531c39308e3bf80610bfe31ea3cac7950efe543c7954b9398925b4475445ff80c21f541b081250bfe1fcc4ab895f1176238c6118b9327021c6416a4b93a08a0d840308b9321ee30f4761863b1d5130f6030877f1e560d845c9863b21ee33f2611c11f027e4fa25c9c06117263b0c3178eb297271dfc75a862f1e5517fe03087d506c204945c9824d0bfe2e960308e350efe39825c9c06106c22e4c87b8e430c7639622ffcc3d0bfe4c3a5c9c0611c9a18bc8228e5880c301845d28b93184619fc4e2945298472e4c2728ba52a3d2efeae9967c974b2e4c0308361025232c40928061174a2e4c6738c3109ca04a46398779177e57343ea87f312be238c4ab88cd1176444c8798285299e308a5dfc7d50fe6257c4718bbf18b233547014c738ef234b427295cd0faa1fcc4ab88bb2da218ec6394d2d89ca04a43bc87d50fe6257c471895710fa3bac62c8d5b045e444c87e9475050a116c1be834f010e02840e88d2783321364aa94ce797260d84673813f0e31339e5d28b9300c21394094812518061f543f9895f11c6255c45d938128be1de431d8d7299ab08bc6a94bbf8faa1fcc4af88e312ae23346aa8dff177e444a658c75d0e32050c622c4d9200d1c6626c82a10eba13a438c4c418cf247e25b2c68316c92e96658806117262e94618c12918052e965c984e528da1de431d8e5a9727333c030836118621f5409281292aca1fcc4ab895f119a241c4718b931b260a84ad28c41299e1de43bd8cfd1d7e37dc1d595ac97271f5409287f312ae22ec0308c31188a2e943ea81250fe6255c45d8b9313612e963bc877b174a4bda622c06102524d4c6184c418cea1a6c62090a52371310633a966b0d3646e49458030986330c43bc948a98631de43bd8ec50ef61de432284e11cdd2e4e08f90f325ed01861b08061172630c42728c4109be5a22620c453180530f6126926c98631fc42729447134e5032607c63319912f7620992d69727333c1b080610eba50345c94bcb853a445a5dfc285299d2ece372959a97570ebc1d684d909d200ba5d4c7c52efa345440e4b9789b613ac727406180c22e5c27284df175218fc3198d50975334d43148d32972f4bdc030c7d5024a1fcc4ab88bb00c22e5c27284df0ef22e14b68863f18792e5e03087d5024a1fcc4ab88bb172e1de43bd8ba599fa5b446254b9789c22e4e3bc877b171b3ad43198e6e917b3a9c3178ea48f2b1e5432286331d5d1e56734862f1cd501863ea8061024a1fcc4ab88bb21e6047c4af88e306c222f4272938117121e549944b8989ca2e1e3f88b7189be511a45ec7d500c204943f98957117643cc08f8361117a2dc46674b859dba18cc73e4b71a63a302a45ecccf024a22f43bc9054917b1f543f98957119a444c142895f11c6115ca67839f12aa230c45e914f09d62e2c96d4b6f8c8a18cc7804b6b8892300a5b0c78119092d6e2258c0296af1de4ad0498f81d60172324d56d1aa218bc6aa408988ba49340e392e480c30184324898f01120d84af887fb853a104c0388757281a0bcc76a97fc81130d847d481471662139404487fa968b39246074089a5da0222598c75d0b8e2b4e26d84eb2c691926324904a9507051c4edc413145119264c7836109c21924541940c8c9332c43ae8649262a171a324c1350c5219224c7c061024a263c69687d50fe6255c45d877918625b44722498f89ca5592030c3612b4a01824bcc4d92c692506a9d946680c301841b0836f024a)) (q (ReplayFast.packedGroup 6 0x29eca9f44d1805a00ac26284d115b60a54b538c051b0d30f61528bbb8de61cbe39782f2974b01ac0cb4b8f869a07c4b59429b85360a543ca8b5d26120eb43e287cb29be30f25aed7df068d2bb634d91b885370a6c9b74adb8eea349c3b745b98b722eea4d3c9a72235280eb2e8d16934f280c68b42278452089c72e450781aa0324283497197c208bc5ca4939a1ea1e0c5ae483da0e65dc441c834e8ff356449704759805619dc2b089388e270354064839a8c2759848fa843c8a872f6c5c7450787365f2a273c79f104111363cf8d2c881f15ec402440d8fce1e7cae3413f853a04fa202c79b0e650f564d38adb161e189457643758eb21012179c5570ee90afe03782f0856f1bb494a8ba4851b3bdc5f4863d1e5d04fe09e840d218a5c7cc059314827b103409e844d051a5c7c03382d7027d0a36146813d089a0adc125962105ae38aa15bd80b054a008409e844d07aa1fe2146c13d3016431c96a87c50f920eb44b881870082136c67f413fa15638aa09ec61325aa602c09e840d089a0adc09f90c70f8a099e68c8f30827b0a3409e882f081a0adc226930302ce0ea42268266851b0a7409e840d051a11341ed882f23ca12da146d80b027a103415b96b9081a04f4c05828d093a0afc22683db218a1f243e28cc0857f20bc273867d19cd0a36206844d07b604f4417883c827b184c09e980b053a0a3209ed80b027a431c15b844d0f961f141d795e70e26311209ec613081a04f42a182b6827b0a7409e980b051b10342268d19218904f6535813d07221034146813d07260e44c05840d056e113416c90a507b6431483787c5075e0eb4bb795e702863544667428d853a431417783ad057d04f609e92d5053a103486282e9075a0dd48f284ac827b04f496a980b056e0bcc02683cd051a20cc9f8813528fd0bce206874b05e504f696a8d13081a431c1d683cd05d204f41ba840f057d04f6863814f301658d43e2813d056e17a468985069a3356fcaa64ce78db61b54082975099ab1bf439b882c989346142d292d097234bf49258a8c905b1f1c3e487c10dd20f649b28bea8823035c89843d5afb6335215bc82d081a104415b844d00ce0f6c1ea82d7075e2e44c4284ac9723092cbed482d881a104415b844d027e052485587f980e60e647154411989220b420887f9211e2e4416c8ce7089a1f141ea82b703d65bd42574c49856e1ecc7b8813f2b012eee7518e710b763a620c7c1ef031d2e969ac87748bdb1f1468b455da13e4d7c54643f59a863d3a15bc2b71c460a745c882b71a2606e61fa81b8881f31cc25643ffac6a0ffa1fad5490bd90ade15b840d089a103c1ed90c50f920fd43e2971f21563124c0583ad12e22e942ae8d18974b2e94206840f218a1f241fa87c5214a1f2c68b4ba5881a113420783db056e42ac1c98e2a881f0adc206844d05ae103cbed8e2a881f103c15b4a03810a155c803440f889a0b5c2068a03081e511a15bc2b7081a113414e8ba4915362248d080df1f451c1645487030e0a40fa454d0230e0240b215bc713053a5c7cc0588a92c6a0eb420683f51aa60ba45dd825504860adc8e74d538e260a7445483ad075e103485283f50726599c6a8d65d24190ade3cd82b72542157406d4d43a046146c8134d33a13e1c5c5464d2d8aba1dba693c373062933de3b88773010a4782673c44d082220b425b4cd5a1560f6a660c04f19fd32c607091329863404c7ca83272035103e2078c31211d32beaf98f111dea189c75044b19d9212c2653c02b0042054a63dd23707b531ce06580d504bd2eee2078ec9177531262268c4898e30cd4ac549158b422452624c0fd1c5530f61ed8143214a1e547148347014e032cc4d4c3581ce08e2618c2df172130be2d186d48c8f20bc9f745ed8bda191c3168bce8bdb2f8431a8f0689cf1a0c22685ed0c0e135c09e84e720d90ffea2883d487eb0fd49298f7087eb30bc226840f14063a741b5882f04b20ffc23b8db505ae43143e2980b07ea618435386d3252e5262617cc2f288d16de2db8ed2985f103c8c54bf58206176a133c3d307aa01341334bbf86da1e9a150c2a1174b58bc1ed4b938eb21ff25c5d48d186a39f25adc7e91fad2a0e533962d1f2124d649a87f292f339f43bf8e668ddf12143f486750dde1a7c48492810b561594966802b03751bbe23e84608bff1fa4484432b9b0e47bc1b3989a80c3018419586ef09ca25e46d6436180c20cac1b085ff06de36b4377897989be18fc6cc46ef865601846cf45ff865601846e483610bfe36e487b863b1b5917fe030832b0c5e3722195c0610bfe0cac76545ff80c21bbc3bc8daf0c5236ea1b7d0f706dd0cae2ff867f00c230c419594528f2b114c38c875d05420f4c0a189788bff1bbc2ff80610fe2137c6c746ef89ca17fe765806186c2018437785ff0f2a2f2c272867f177e137caf945ff8bfe01843ea812505aa0e7c54187950fe644544ab84e511762d6c3c094012da231ea5adcbf502563372541c06105aa17fc37781250f2a545c5c58b5b17251e562ff8cce8ddf17fc0308a830faa0d8409286ef174a1fcc4ab895f119a238c2728bcb1842384c3ca8cf6984318eca004ba58bfe0184a8b46ef8bfe018437787d5024a2e943f9895712be23344718c212cde544422e9051091e1234117832517e930865418bcb06c11bbe3778a839506) (ReplayFast.packedGroup 6 0x366449c8aa58792581249cc6e705ba5bcc4fc83fd082610541ec8b971cc20eb41d78938829b0f1c16e87c507b2013c16e83c70f8a0f641688aa5029a2bce09c96f31bca5ac4abc84c11c6929ce4e0899514e6293454d8baf16012a9609f810707fa105420982dd078e1f141ec811f13b707c46598cab16a2327c5fb8baf19e91ca6b7986052d890f3e010801f0f421e7c18a8db4878f0f3c40183c725de0ff4209844708aa489420a8e1306f50f1e394844710020ff409f83c71036207410f848701b20dc43b887730de6158a1e3c3fd1002111c39483c708261e7c4ed933f0ac629ac3738d1694d717d430b916f103d276e9579763103d267eb7984aa907b06fc10b8219103d1ca63ab87288ff343541b88487005a2d52394c7e70f860f3c40184150c0e39820f8c7830f023b4a083c107052a519c0f844d1871a0c2c39481491ef64f842ab84d08e531a1c9be93cc8e331abc6ca45c78f3e1dba253cb5d0eea1dc4010903883e3041c09f854b00c21d74229829525a61b9c0f8871909ca136427490072c6a4c241718e291b0e16142be872919fd07c60838295027e152c03086e72de236643ae84530b8e013c0f883d30ff21f2c3e283ad075e473cb2e8a8d0f3e129cad2883d0e5e4eac4cf86b30c45267e3f8880ba88e1aa48fe472f88a60a548ed8e28894f04fc083854b00c2114c14a85c703e2013c3ae87f92de21fc42538c7a83e304fc083854b00c21b9c14a92d32de21d74229841305c60f2471491f72c0a0c2c28396c525ea07c4394ca8d100e20122e3c107027e152c03096f113b6018459890d30b8e1f143e586e71b32579c5988b98820f29ac083440f995e0a0e3bc8b84820f0a7408383fd15e61fc4141840f214a0ea43f48aa50e5204d426c804f09ca137cac3880324ea059c39789c514cd1cbe3f487cd0bf638744d5968d005d1ca614e83fd15e6013c1d484e524ea054c0b6843d89ca137c7b8440f999e0a0e14e810707fa2bcc1d49275214a04fc4fc86e70592139426c87e9009e1f3467f961b0e5e0ac40b38e2b050617ec6c293d7020a48aa164c3a9053a0ff457996f30dce1fa4b024107853a04fc03089f925a61b9c16484d909d258d40838447214a00c41688bd3005e043cb0d843d102a202c207876e820f04fc03082c9053a1394b7987f1020e115439484a7a6a651fa083c13f00c227e416484d909d258d414e86e7133e104c8038bdd10023644a59818700c24b4c741904f059a5bb490685770afa47940b28107094d3a0e3f382e90e26185c4504d91827e018416484e913f2267c26c963517ba04d480388031002104c14e84e51b2262148f281871ade2082733c6db288d364603086e72de61fc46c885770ab2397440986d1288d36463cf87a12de627e46c880c902f136460e780db18aa17724cfc13f00c227e416484d909d258d414e84e50dce5bcc6c887e719fe0f6440088030fe2267ca3f4d91853a04fc03082c909ca5bcc5cc42c9853a04fc03086e72de64b4c4fc82c9088e0eac8528bcb00620b8c16882e7009e2f4c28390d32d8a12acb2e9353151a17543cf8d2d902a34b2283c4db28a10b2609f80610dce0a74b798d9913f2141c20982c9141655e4869893992721f9c3b8876f062a579c06c979a9273434cabc87e70f421e7c18a920d2f36579a164c50708260a7409f80612de61fc416487b31ee10b2614e813f00c2141c20996f305920f3cb62860523d65522164c13f00c2259c14e92d30a0e0b44209873b2de627e43f88e6115a613ac1648de505ea1fcc4ab88cd1272192c31b949f1b22414471342c9827e01844fc829d0fe25bcc2838e61059217bc3034e6188263dc272ed19b2785393641387cb0f8a345c26095a70ac63ebc06b88a08a0f04fc03086e7053a5bcc4fc85ed0a0e1f9c1ed8a032b22180ca594a03809e1b9c4fc957921a620cc50143db8fce0f5c1ed87cb1002489468b840d241d17b637389f9054a49d426084c30bd9141e14e813f00c21b9cb7989f90a0e2b4c26d83d707a6051c301860510021f3472691531cb3393c6ab80d724dd393e40991c09c9b0184b79954889cf158c7d784e68a0f0a7409f80612de655e4869850707ae013c6a88e49acba38d618a8e2f8f422a32283c13f00c20a74b79957921a61b9c3e587c51406011428381789c5b2cec06d472fa3c21cbc01742ab99ee020c8f082ab005d117e22f80da970b2e14314863f1d110fe63f48483056a0fe2715d3f705d130ce20d8c329c4711546018c3c9c3b1184242869f0bfe19d424192bf2501384e09f8fd71bde1f0c98e97329c03569c3de8fd707ae1f0c9419732987b115409f868714f630f26fad5010c5218ec7034dab8fa21f546d54def8d561f9c8fc87ff2a3222826f4c45b0ffe207a5cac69f22064c0488396ac846332ac5a887db19d5089e1138b95046231d2666c645199930ce8f094b4888311046d68792972b2e541138c329bcb1b9c1418d509b931e046804dbb8f0232ca6dcd55d17cd36d62b187748e6b1cd406d4dad8876085c2204a33946657fa6ccd2fd24021dba6c9c7811ded30966128ea292e325c459e4d8d8a6e1b6a6c2d669073535be10e940a9acf5d4436a4065a39e280c03282e89aa72fa46a1c78116a134b61d592ed087a4d440ef81d7020d34661938d0499cf0a54b0e4c4591923e4cb3681f894f7)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35418d4267904e099c369472f93f212d2394c0c92a8d1c7eb2a86228e2716942d188208c270e2ca2645ed8dda1ce22a5c55301b513ee674862d1985134643a957a896b1e843cf80da894f441422ac80d0555114e02490f0888f111c755878319bd111e3c0877f198d11063c187811bed10f69c19262882720a423a96bc87fb10b495e83d985ea0f5e2a0920c87a732743c18da0875f0ebc62785e718a10f2e3a48d32853b0a7476343c98ab219e4b9a866f0f8e20349d043c79dd61dfc75343af8bca178c62e4355845e0d52195c7c91c990a86a5c8ee8853b189475b429598ea316c3128c668463135487281b58ff2139a0a7c1f119a61dfc68341498efe332a09fcf7326b104e62e6889880630a74a33907d00610196ae890948063019422395870061041e2f894b2806301941d5844725da00c414e8bcb09be139411890a5020e1f9c66a882d05c60b44a5984e9198220cc6c38bd3078d041e0328bcb088e00c460184e509be2ff2032c149006201943438455027e1f9c0a781070a960a54673943d0eba028c6c3832b027200a41c685f1273e311406b87a70436208a083c1072236053e018806508aa300c0da8c3d0826053c14dc4df28fd05260a7806508aa00c40a4912d2c2505260838149223508c614e8bab07b1052603284550062300c0da8e2307fa05220dac13f0d0e115453d8295225a50f40518d8709a247ba0a4c13f0062019422a8c03020e388c2098148829f1ecc03241438aee2dd209ac6af036a5842032c065026a00c43ca803108a61394150413584620ebc0b383af046200c414d814307ae08c414d8031075e019408381350286047c5b2813f029e1f9c3fd83c90f961f241e589a687930a74083813f07a6200cc008a672966178420a8ef709f60f2220ac7812c650a6e14d823087af19e42aa8f51244a401a1e4cc7f1c422fec6ea8b631e4d0ebe118803109ca041c09f87fb075e1e047898ef70c4e3a8a1d7ccc519c2189c675429b80622f741d683af09b213a41e44231846201943f48031020e0f5c88d4231827e00c426f84e504620a6a1ebc29d09ca1b9c4fc84d909d233fc1eb84e92c690a6e21e803084cf4e9446c87a704210196032803109ca137c20983fd027e08c6a3f814f8cfe4d520a4c7db1b761e0411840658062137c20984e51ee100c6018814904ce019422a803105360a549848a29075a053c4128ba9171d053e133814e853700c48c5810729a6099e14d87e700ca00c420a854b261244b43ae806500620a6c22a8266882b00c4032829d0bd90f6e8c5944685370f6c14d806520fa56941bd43db9a52019214dc7b300cb01940188149853a4292032c13f00ca05242a58def07b600c40a4844108a60a6c20a44419452047c9848453052a152c083813f23165c9c539959087b705242a5845300624c243e48295094e413c18380650eba00c498487c90f960a543f396f30e5e36641ca939f0c4505266678065006205243f3829d2de61b9c50183da8293019437389f914150196018918b029e00c48c58149027e1fec220814900ca051ca234441888200c498487c9075a0524032813502861d74017844d0a960a542298b5d209e1f1425a807105d24eac12286a91d92500a25ac44108a647ac0189309029201940a387c9075a04d40a1875d005e11342a5829516ba413c3978395275612d44054441888200c48c54441829204fc3fd8441029201940a38507a88e209c8a94441829201940a3813502860a74b7996072af23922164c5ab103501960188a29199e0b2422080311452052409f829d2de61b9c9698bdd2af2434c3e587c500ca361438982e502022a9a220c4410291118e3ba876f0f424d62220c9f915a62f7220ac453054105260a4810720fa5a6a0a4c415029211041e68b008883052420a80310882569c8c5837a888300c45148415075a1f1406a9606829310540a4841b15a50526018918b082a0ea41d68107027e110408f83cd14e60522220c415075a1f140188a2901aa136c8724415882a00c483e829d2de638040dc4415882a00c4984811f027e041c83e82c913b5105601892d68273209c09c43c7878e5452018c107082a5a6c220829500624b4a118cc9f046233ea220c415020e00c414e92d329a50f260cd802e878f209c92e86a518923dd458542ada0c6449c40e4031806210540a7c1072d3504e6968925d0d4a035c8fd403185c60ff4018845308c647dc185814f02720f247bd933f2e61053e20982dd0062114c171846323ee0c2c0a48138829b1f04403876e82730b74018845307b20ebc3e487c50f960ff420984152de22cc46cc95e71ee100c61fe803108260f1c1e4861302710526b7985072d8904e601883c905a20b7409c82ad02922bca09cc2dd078e04e401883c9029a053c1fe8413082a04fc7098def06f5053e531814f1865053601887e7082a0f1c16e84132de61ca48f581b880630b7401883c707b21f1449c413985ba05341d584410e3e0ab44cf82dd029a00c41d5844105c60b9c1e392ed05a21c7c09c91e117a63dec976871f006204e48f096f309824d4c2268a8d0baa34b2220c2dd029a00c420984411603329cb7996b0888305341d583c705ba00c4220831325da141a3edce2117d239946ea8f130fb63cba06ac31521aa035406c87a117f2208a0a6c14d12730f1c16e96f30dce) (q (ReplayFast.packedGroup 6 0x19ec8594231999e06d40a18031105a27e4118823f2c0e0b1c27084eb09b62c2c25389db0faa1fcc4af88e312ae233445d8505127213eca6e44a786265892163c1b52de629aa11fc1b5028608fc2f584e1094e0b1a27dcb9709f633446ce8e3689f71e0c27d4b9799f2367472d44a78d5643dca7f423f8fe206d437389f9028600c4b79957921a608fc1b7c3bb020e511a11fc67b089644240d88d1f094d08c64fc814308a220a49c788052dd25bcc1e784ab08de093c11f81dd096a561486641b5828641140da814321ae0d820dac1430d0200c43f892d313f2435c5cb882726a6581c225906104620f3c1b784db083e06d4546879f0f42090436d977110ca20e41744231a6a6112c41390d713f21a0429b82311c5e4be25cbc14325a61a04413869f172e454a5ccc0310a092e5e29b86d0972b59146fa844d148914162828d4d19192e3e355957c96ef1e043bf8c94966304ac4d196d08f471e8c3cc87e527522424907487582c200ba282c77f0f02320a195c77f1a910bb628294c48287050c3f8832b28d635dc11283932532413c17482ed082e1d5c598887528fd2d96414846f096642bcbdb92b490eb2cc40a1832b28d64a641c982251aee413c176875705d2105c43a803102860caca358d77044a0e4c94c904f05da1d5c5988b6505d2105c3bc95f896cb113c417830d00963d8c97a84ed09662a3440a975696632cc40a1832b28d64a641c982251aee413c1768a850eae0ba420b8b6397be4dca598c143065651ac94c8393044a35dc82782ed0eae2a145988b558ef21dfc6114b3182860caca359299072608946bb904f05da2a143ab82e9082e01fc3f886e7061613ac26d9053005e2cc40dc4b518efe2dda5a7c82f082e09640388b350963502c258880318a92cd6ab1819b2d710cae1958cce92cf35cc3228d3e8657259c01881430dce0cacb798b352af2434c5a787e70d56041ca9883ba969f050c34488291f5a0f3a59ac32b02862cd433b91b30d563ce2505ca0b169b1dfc3c08ccd19692cd619584db09d62c2e2f486e713f21f9caa58d0f1615259e01881432de60cac57490d32af21b9cab183cf0776041a195d6f302861fc4414832b288e3dc48a9841704b254f41e7432b82865bcc19589db14150cae41492d30e965bcc8a996a32c0e413c195841713b6139e59a93b28487090c273454b85ca01ac9ce84ac89cf095439744ab88de111441486e72a7a4ed4259432b900613ac26d88292de64b4c4fc821108ea1254b7a82e90db64f9cb828db28423581c41484e7151a1e7c10884ad073246c42ec96ae8423091c12d872e82870844195806102862bd409480610dce136427489f90f661134017414380c2084426f84e50fe2511c5ca80610422137c27287f11ee2511c19586e7101619fc26f84e513f2300c413814318aa05141a484ab060e01ac2a580649017112418687448a4315649d08271061600bc5ff92b313ce046c8db4143900620041ca83372dda48340a1872e89570d2418395d1090e12aa283d7dd24910e161ab848b070912ae1a483070b0e14842a988210d5238b2108c06106565bc4108444d8bea2cc2108c96700c20cac50187f1042237bc283421180c20cac50189672af200c486983bb24ee27e43f8960705ea0c1c10887e7025212ac025834f06fa0e549cf844d1c62363c4229644889b1f9c413915d24b908468698795288e209c7b89607060e280c86986e7089a00840228e4f04225dc42438aa70e26227a108d447104e3dc440586d304ae1cbc108444da88e209c86995790dce27e4276965d089a2a344098d5710062d341a790731ec61b4a5a6cf71072a4eac2ec880a94074f74025872492cf0cac03092d3006220b427584e127ba280c3a592f11bde4eb408f896720921fcc4ab88bb21e6580c5a686450efe34c25a6cd5f0c6634e2501c4db09c2018437384eb13f243943a582f50616414c0178b4d1662259c824904b0fe6255c466905112721dfc5014b4d904e19f49fe94451cb2586a59bd17f25e12cc63f397209407377c3228df286570184969874b0655230e3f5947c87c3065c107817886570cac461803100c227e41f084df09b213a4aa2845918062c021f0c3e10657018446184eb13f2136caa284e109ca00c4416832b161646cc4b38a0296171f2c3e286e71a2e43942b180d92edd2b4e5f78c932da23202505ca0b0f0628a673786451d89230e51488c309be01844fc8ad316032e2c579c78112e52b4e33f945314f72e14539c7812be9230e51483e191860f84535ca631715230eb79806087c300c44168a6314922e143f9925d12aa116c461844707a618fc1f0839f1a7d298e22387810efe18fc65a4a2980620184373882d09ca138426d84eb2a96259c4cf8a03a092412c3f989571176276cb0194dd1406282e67c86451985280e3c1832f1d8a51d462549db8f021dfc6078cb4933f1b9c4fc88270cfa5a8c8a9899f08b1269e75f878319e50f3e373957921a61fe43d083cf062a35424cfd0e50626414ca248e590f9924e670a8e0b0c5a37aa46ccb5d0eee032c18e4875966e577c3218e7c906720bca73482d8e764b4c09247fb8cea19b23fcd6ed151a0c5406c920e88831104650877f19511f6e5a7877916991ece18587448f2b1b9c72e42678d4a3124133475d8fd229acab84739896a0d1c07b834c8637) (ReplayFast.packedGroup 6 0x1d464138750974b04a422c479d8f3a58a23a8c4850fd212d440d8fff0d4e49822f6c7e90f3247b415c87510bd92e8637693fa87c70e7c1f14b97a72657f2163c4730fd211945cb94130f420b1c78a4b9788020ae41fc44b184b2105c417807109612e563cc9184971b01c45b2c0ff0bb10e461cc83912fea036a3acc5eb0eb12d564178cbe899b1f1c26644cf8b56133a179c6f305e50dc61b8964c967756dca234999841226620a2c6e702892cce077919e96173444a6c4ae389122f6a53bd3d529ad28a65d08db68bff17fc8824a17a222443a505c4d32c81276e33b8dcd25e12606a318465089e5ffc7e8821d08060c141c78b65069d24161868fcf28451cd63cc8d808ab72604340855b0e691ce613c8b5f0ac51bbebfb84f28ba7174c0368b3a8d475fb470c45ff8102021433741b581aa08940da44a788ae4e3a150c41b0bd63db4a5441b581aa5c74667418f8896546a0a1d65d2b11035606a84e1094e06d4150845701aa17fc0a187f1031e276c6a5815f02da0dea253c2a102865ffc0da845701aa352c1e7c1ad2a390a86667818fade603562ff81b5031e050c3f480d50baa0a8422b83cf0d0a5ec48a784eb09b61a8cb1686ef120a5894aa48029094e0ac40a08f93060646ec0b1809701b6204440787388ddf115ca8d83092c491a8e26d84eb083658b47e18a6729690a8666780d582861fa44fc86e701aa0f3c27584db2c5a1f341509052879f17fc3f8947f0fe2050c2ff821081ab06d42ff86e702861a8c0c789f90fd20f3c3ca84eb09b658b4a5a87cd2c0a581c06a9061061e55242f787e9296a101c8dd8163172a597c87d880124f21e7c25a949d17490f3e0da85ff0fe2050c35183cf14ee511a351c1430fe21b9c3f483b1286e1bbc86986a31cb917fe0da8681104e41a42ff49db804a01fcb1448b3916618a467e499f8eae1bf249cc0e5182917fe66781b502861b9c2ff87e926a6121422584572de624e43ca8f149273209c8a983ce913b30bc36d46ef93f2136c275962d0dce099cb4345ff93f24b4c0da8681031e050c1269353104e121422584571b1a3de41e785ff08c25a7425a80ff1072101c44e82e888531f4c3e88ae2836b24e43778429036925e623e84492c6e285a375c7cd0dd6181a49cc1430fd206d40c7803113f21b9c27584e109b658b43e694b520a6581c185899f141523663c18ebe8ddf050c0da879515d21384377479d808e23623cac9f92a162242214c4e108511bbe0a1816716aa2f7c514877b295910a621486ef0ef22e32377ceb30c6639b2214c77f0ef6316475a42a1856210a2133c2b117a506d60da8cfd036a099c15086332de625e2150cedd0efe3a920dac267036a050c018882d0f3a1bbc3f4844908fa546c18293cb104e18ec82a877905411bbe3148e4b0f2a1bbc49c88b9118243a44af87f30fa21a4c7848c6120ba3ac249cc9390ef63514b5a8c4292730b54b5a8c628f3b099c0da8031105a280c314879d12ae1fcc3e88f0b120f1dfc758479d9176241c3ce877f1a8a442c62148b39616276a3cecd631c165ad463247959be21dec7044267836a050c3f882670f2a059cab08cfd0c8624e23cac12913f21b9ca858a770f662914351c16728fd099e0da818f02861a8c0b382668d4704a44fc86e71406059c3ce87b30d46121492e93ab069e0fcc3ca46a3a74a1a8c36985a5116529dea8586e713f21aac2f88107076629146cc8a7689eb13d4599479580960fba133d34504cd06d66678795036a5bccab94b95903230743b74795ade61e524f6c76f183a208a3cac7f1036a08440a141b5ade6063c0188143036a11f422c89ed079d06d60a181b50286434c1d887e9268a11843ca44b7849612da38cc0db0a7a4164a0f869d0e312dde75a8b0b8efe1de47594a6b8a761bf24edccfd0c523ad249cc7790efe2ec2482c16d112313ac26d8a828e73577468185b28e5356ac97884c129891c66b2f8361a9ca0d8229ec2530d02114444844fbac36550a253c2b12a81063e0a19129031d0fe6b0b985287a71aac232436184a61a0429e9388858f10043e087c908e60fe49e5418f999e0d840a186e7058e136c4fc84eb2c5a3e440c7941308ca4394394836f843a28621b0c1430dce0b1c26d89f909d658b43f494b4858f063c0a187f12de651fc108c167288d063e0a1818f16b6084211fc7ef2a49084626d867d09c210042398210831f435c4178143031e0e4c200844f069e3d8c25b418f82865bcc20090d3031e11cc0dac461079d063e41788ab29ae0fac12397908287063c11f8143036a063c4fc86e709b613ac1188457058e1eccb1241b5831e06d411fcecb1b3d06d60c781b525a61d5c3f88d8e84632ddc1e9418f828608c40c783611c220dbc11f8143031e0d8411881b51aee3dccb3f831d0eae55e21b7c1430462063c1b090b3072651ac0f78904847f08c40a1818f047e0d820c7c18f028608c44fc86e708ae0dbc3d9968686df08c40a1818f058f17ac22b89f90e320b1c39c96ec858f27e41859686831f1fc40a1823128560b1c37384570f6627e40da87d5105a063c3f9895712be233447196f31c62533c5ca418f8062050c118942b058e1b9c22b87450f6627e41c996f328d6434c04e92f5077600bc54684c3216620a4c4f818e858f08c40da87f1028650ac37380312de655e4869836e847f))) (q (ReplayFast.packedGroup 6 0x3b349548769061613a43438c032c46136426f8c93005e521482d87cc92bb3cd40188d7918f21184965819d1e42191e6a6842116361dfc766855519d111860188d79119e437c3bf90bb1d9a139464644258452397c79a80311af20bd421287b718f21184794822f0efe25747668199033a284479044618fd200c46bc925d08c2500c7868f210d16179c0ce89c90cad109617a84250c8e1ede6a68f350efe583c76646478452397c3f48f35006235e463c86471e5208bc90a87b71de1191e63c8f35006235e4323925d28063c84786868b0bce360c64687b78efe139476646478452397c22d845d08c2373a114cd450c8e3cd41148e1b1a9a2c6c3bc8f3309d24b3c18682f32a89191e114846f1c3508a679a822918f235342278031105235e43bc877f1e663b3437390ef180648f47908f291de2067432387b725960a1417a8744939343acb6642299e6a39546ab41d58246272411481d49aaf1dfc7664d4d9b923cd26a2cecd0efe3cd21ebc2f507ae196a69fcf330ef23cd265fc0e7226932ce3bc967098c3199c5a44c4b80f6491a165c4ef18960b9416582d70e0a406481596d72085312e7ab87010e123d541668f4e8f1b1e342a44bcd93f200c45e68cbf19660ad25e6d10d13f2033c0188c4b02ce2f3222fd1c508bd2f364fc80cf28262f341218c6098970ad43ca947e87330e646254d35821634ce32987be819f177c06789f9189d033e01882b50046033c0b94d318fce5262696ca8d20f6520a68dc32f092132e62258c0308fa546c2748cb906260c24a8a4cc39052094caab4cb989b2402a554d5371d462aa40da8e6f0f060a646614aa9aa6e3a8c55484e51cfa18ec74b867f28a62e12482d4972175202e373942b061a202c1388a02869711bc2228905103a54c465c8bbf01960dcc259834b265a41e265cc449120a4f2a54ecd331d12346c54e8e271052113c4028e890efe39a42c29454986f048c11496a8920b50ac4824a9d9a623a246968e851a6a3a2c39e87d10fe61e0465c895f11c6255c45d8a9d053206d427284d1014239cc7408de3139a5ad408f8c369a6b3a243c09211197130de9b88c369a6700c469a4d31a3263a1a696ce89044a346e3c08cb8998f0f9420f4cab9f5e41c43684295a9760a52616c1731f1e05c214ec29d1d592e6e13a8b9a978f1f34850811b2e292b8e0868a07a336236a479c17b185a2b8c1148e569197596411496b71cb51ca630a88f28e33185485446478742067432387b70a8210b417a920c8c8f04ac0ce8bc728e64af228dc44917621b9c465830d09d20bccab39545156a42e482b960a89a3136467444718c2e187c850404980924dfc36344358196032424340e381c624b2200c5ad2ca242b4a9443f981e244848d1831f0ada5a521f5c435265d0d161a284d086eb38642b143639e8e3ff428d8ff8858b049c6b242b588020ad415c40d589be0352160d6632c010ae63f4847307f2119215ac40105720ad416582c506c6137c06a82c11bfa191c1ba436385a60b1415c910d24e63dc49699455221a34a488d42b5856a34b42708d1a8583100465542b5856a44342008d2d0eae56ec394837501863f2c1bd882f0582094c1b1906708e23bec1f58718858310043ab80c305720ad45a384df01aa0b04663935929c2281a696d10d0e523dc2694c4e501a91ca616384010e51346e9cb815480d301a49e382b10c0e31663e18c5894ab1ffc52a4d11a04616648144d0f86125502681c4db22fd33fe26c84e90dee58fa67ed681005e0a8c4d94cf989d6414a5aed0a116b933a637384e90a41339e3bc8e948c8f113ca2a864725613356412906a99a3136ca24423fac5a08fa666c7e31df10dd61ba8ccb89be053a663d66529ad330664787811afd32feb79950b09aa54ea659c15f1a9532ae3ab87e9282611cca318d4b179a523ca81801d2c2e30343738d1a993b13940da4729979a1fa458f9397193a13943944ca98dce4e82375c5eb28d2136cb1686ea994f169c7b34ca1897e54ea64ec6e7296a1d64275962c992b2d1c3c0895299271364274962c83ab43840ea4c8d9de204ac63c4c8399c204ac5fb4c7b875249d2632c19d2d993186a09847318c244bc25a4bcd88ca518c5e64c63a8c61ad42324c618d5e1192145c3b3051531763428d1e8d3b1a742a89280839f03342a985c9039d11c6228847129a931663e387cb2849210e0b6884298a30ec49674c3d9aea50ec6ae45b98fd230f22dbc5b91e5e16dc7514b5da7062d722b7c3b108fa4b3a145c28b0add0b1e41785df08e6518c2429443058e036a45ed5091179313e2399463090a47147db4c4ba73e1192624c67f28a5099e1d88266988b0e6c84097ba96df2dbc9ad4b5386125e4a04dc5d101360e545a94c4385ca0b7c6c34c3d88fa5062619c08325fd30be01483b30562557a611c6f50f65305618591ee8aaf155c01743c98d0e112c40281b10791303e33d93130bfd2f7ea5588c885930fc416444b7872612da5eed3e10ee20c4c01744b788a2105c25b477397ba402a29ed66102e20ee4b6c43618a7a0d844644725896a5f62050c449061a1c94050809b05e601fcaa295671b5a38ec25a85530ee52f76189956697b73dac9164bd3905e1034a754bcb905e111482f4bb18ab209e48ac87c7142d2ebe1d5830d156a1ce485c8bab805606f25d4cb8d1add) (q (ReplayFast.packedGroup 6 0x189ca43409b85c601943aa833702c606e401882990326113c20f818d01360a641a481931006139426f86d527c615dc34f868b0892113c094831f0606204c5468061032a0e343bc8cae871b426c5fd8ef71e4e34246ea4303843a0c0a0dcc225053201941a48163209e0cdc0c9880305d206e49e888652e050c0e99a8a1917f106e619b809b044a0a64032834902c6413c17482e30326113c272875509be05341819099069211242278129100630cc62a80db060e0dcc0308821032a1a7c0df806108d206e465743039006315499a4163866e0a64032834905c6064c09484d909ca13a43aa84df1ee2026c619816301b60c0ca1343378532137c0328193025213942a842e3853201940c984490252200c61984e50eaa137c0a682e3066e511c06b80d92ba21a742a743378aa6476454642e38532160c032819309ca137c06b80cd0252113c4018755029a399c13186a70da108fea328d7e83731de45fd4193900a16141a74065a4e2064c171833700ca200c389858680cb49c41c6819305c6034c06b80650372136427284e909be08942b688050b020f7c11f43af8a4a480a1bdd62d229508fe0698a8d05ca0e4c3aa8225063e16cca23823f075d0196032834320bd0b8e0dc8395059a0b8c14c82e5071a0e4c1be84d900621d54272873b09be0534112856d063e14341bd93ab2362008c03f9543294a602403f802308521fcc7e0895f02f62a9c471850704421244547437b844a137c26c850d032606e454682e5072613943aa856d063e0deca238129100a16140b783af859a0b8c03082290a0e05eca3f437b8d520cdc0dc8820866f086c19b819303722a341ca82e3071a0e4c14c84e50eaa1cec0a6822500624cd49d58081004601fc0fa9543294a200c224858730024cec93c87e91336490c72e89e5073a27044dc83af107626d219bc0d701a606e40c98395059a0b8c172838d0726137c112814d06f6121c1ef833725ce098c2c085b30d62502a1bdc4e909b20e4c8c880d701a60e541c684e5006205341fb87df2a86428cb47974b0612019493c8263032e1ac4c2941b983260e5416682e305ca0e341c984d909ca13a43aa84df029a089401881b906f61f0c3e595710fbe086caa1871f0b4a428cba5909504c6065ca3f471f8e5e1e9a1bdc38d09b213a4112837b0f4e1fa44fc964a86f7136427480d3042358b43f487cc8373137c26c93eb03260b8c172875504220e541c6822503721e9c10d872e8373206440a8395071a0e4c14c84e509d2137c018814d01a6035c19b848704c611249738585069a13ec18481970e3e06e2108c4df03260e541c684e50eaa0894108872f177e5dfc06987e7288e0cde33f91eb06860192108c4df03260e342728755044a035cbd187a7241a0cdc82f944683270e54272875509be02142bd8577100a04a419b81930ee212d45ba9446832708940c985ab177d064e2bd92e709b2064c042838d07260844410893f0b521abc9d542118f86205c93c80d7042e4de20c9c085071a08949e5881b0b52087c9d5414dac1e053498784571f06043c040819309b20a5a0c9c14d261e115c7c1810f0102064c6c3836708ae05347c18081261e043c4d984e506f6084405181b10356626c2f8866909be01942a8c755288d0dee0a684571f0602043e1960f0532361c1b3837b035627242a893aa93931a1cb1191d30cd50deeb078457029a3e0c040930f021e064e27484d9005e0c240e1414d832641140a68211026604ec908829a8423136427489f9052e3054017414d89b2115c34380a303f608340c989f909ca411437384e9100a50ac10885211f264cbc08e87cd2966201c0a68a8b0aa652741bd4211a422064e4e4823d0492064c27482110532115c34380a303f627c48f78d87236215447ad9629035a5a9a108c1851391064e4e484d90326028c343845705321d540fa968119fa58a409994ae832713644e4824d01461a1c22b9801032608440c881fb0532310cb408cfd035a58a20c9c9c9049a1a1c0518457032607ec343980129420a6420391ef1b0e4c641b382e309d259fcb40900a8423272412684d918ca284427284df042131964e4824d0d0e600405184572d0233f409981fb035a2c6e14c96289423528403089c9049a1a1cc00823d02f6028c2b6831f0df647bc6c38367239a0b3411282292d56141e5088f570a0e3e9a508cf530a0e3e7c3848f949393411466a84e505352576101893087b35ad445c90e922ca4af41ec92ca8453353421282291c362c6c79a87790efe3ccc28d8ecc8f6f13946a2446190fe220486f88e11a360f12212c2291c363cd43c08d010ef250ac79942299a9a11841148e5f084a373c22e80310f6e35e2230c2291cbe10946e7845d006235e463c84611e5208bc1aa848f033a237479088bb2176047c9788c8c88c331e41148e5f084a373c79a8461249a06640ce8f212e661f0c7eb4425884a34fa323c7ff08ae025cbe4981a884b191c212845b1a9a00c46bc82291cbe1ede79a87b70efe0bd4766921b119e233486f88dd05324ddc85d4647884a116c79a8c79006235e4323846118ca3c82212c4251392257417a96ec939310947ff882710021ffc3f488231a9a2bc479a8b1b0efe3b3437384e9151a4f842a98ca92c5a00bc1f787cd2122416a212c7e91e6a353458d879f084a257422b877f0f6e) (ReplayFast.packedGroup 6 0x88c2c3c009312111a611180f9204e03dc80e8ba7205a163c06e85bf0ada3fcc07a9005040a03cc7a780cd019213cc4a486090dfe4aa480d9171124e1a5432896570ac61f3401587e902f10c0607a900501e63d3c02b80f9204e163c11180dd11fa23e48ab8301016216cc509801102f63f7427986092cc90c0607b901d019a0d5c1ac8353204240b480d876b0afa159440a8e1880bf40a42ce8301204a131c02f8f9501ee40741ac8353205a406c2be8a2480bf40a42ce8301204a03e4813858f0b0e215c42e884b1206017c80e810101fa11a47a74587a05216741809025098e031c2c38f4f01fa03ec80e900506b20d4c816901b144a1dac2b690c91f8e4ec433c90131f7e5e3c1398c268b0f0c0481280f9204e163c353901d0202161a353c22300be23f434ec84b2201161e1809025017e03e4813858f04460374234884710a2248448185bf0ada41ec32886948a1b07247ee4469a00a00cc1119890860303e4813858f0446161c47e88fb10962154180901d01ee040407e8f95200a3d3c01998908603088c07c902706ae0d641a99021205a406c1808f950ae23f1c809827300a244047a780fb0a1a11a4802450d819a031c25f852f005e143485687212c350c0680d822301f2409c07980f51e9e401434e902b22d64504499817b20263efc19e83008d3b23dc8164587844603e481380dd0b7e15c47ca80f7203a0d642c3459d81f2409c814858f044600347ca80f301ee03d480e859d1e9e401407c9027044603740c185b280bf088c07c902701ba16fc2b6805e8b67014c47e88f9109602c4001805c80bf41ec11180f9204e2e9cc21902d20561c5c7f981072e85003607c90272052163c11180dd019a032c063800d200a03ecc418f4f203a00cc02f8851120616765d38587b08640b447b902a87bf06047df406f9e9e00cc07c90270b1e088cbe3400d80ee03e481390290b1e088c06583df0c12161c47280b100a600040068f4f01fa407403790250ae224e42a4831f065a0c8c3ad90132592406a037c0531e9e01bc84f4587844603e481380dd108e23e42df8571204a427c2978f4f006661121efd029040a01dc07c90270b1e088c06e85871262570c47c86510b7e15b42b883de8b0f088411180f900a63d3c03786d31541088e07c9027019a145428b8523204640ac25f850b0b0e088c30c90a88b0f03e481385518a2e408c28a921c8a9f3efc2a1c59b2049088e07c90270a4a3d3c0228517204612fc28a80cd0a16148c81592650e3623dc11192ba87bf41ec81242238192032c06395452c5a30aa081c4c1144a159480d875b0df64c8480940f981f203fc7ca8f4f07be4924111902d01fe3d3c08181058a52147c81588f72045040e111902d02064014082820504061542082c223205a03fc07c8f9502064014082901d01ba153c2a185868b3707140e48fdd021e4f222c3c84910aa212c7a780532a5e41c43b5901b125a128c68881c90cce3f722b9ca2d1f8e0c7c19190131ae2406a2a1c223205a03fc08284c70a8603fc08292268a9f40942b9854f204515ce42388e7044640b407f8f4f00a603e47ca807702064014082901d0b265bfc41b860d0aa3408440c90288a9f088c81680ff020a23dc1784543a7d60bc21efc0ff1e9e040c0c1900484ef023c0468323038a4da480d4223820a40741ac80ff1e9e014c07c8f95006601dc081900501ba0f7c811859b0a3e62444238849109e239c41b893110aa22d48108205040240a47ee82772026475c196822284ef045407f8103018e09dc0cb92852cca1fbc1f9847130ad09de08a80c704ee182430f861709e612e446d4277822a03fc08180c9018e502c8d483f730ae466c13b90a11a1a19948d745079e823efa234d3b11f7d0f7e7a1852b243a03fc7a78103200a060c3048105203a0d6402980f91f2a01dc06e90290d76167410291352b8607140e4865129123f721c6d0051e9e05f48988fbe867f2094832433782ce51c4a3f430397fe58ac01742e3853206d2170c1af0bf25cd2141c3c92a29064eb4087532af1058e6c38e7714b90516142882c81371364a9d89b280cb137c03294570f82058c0a287f5013505160c6806502c6515c3e087f702520a6427292d309be08940c981250452309439f81450c4e3bda0c9c12905324b4c27284df044a515c36e8caf0f8200c41418192837318a431f8a9c832704a46578449045230940a287d709e2189c77b8d5d1c0a1e1c1d0870b1fae3bfa0c6c06509be058c09494570f8213945fe87f7288d058e14c806502c613a4a2b87c909ca4b4cb4084df029a089418f880520be50f42c085852c52063403981931e9a51fa0c9c03102aa098463582e10326254c0dc88cb23e10b860aa8261115a06e4479854283733ec47dd8fb31e7a3ef429382e083271de40aa826122ee2ce47de8fb11f763ecc79e873f05c1063614c8065100a161496996812c52064c1be81f520be058c27494570f82139426c814d006206343fb8979037215cc3bc82d51e5a374c77a947b18f906e677b8e651afe375463f947b1e5d0636969897500c1058e22783930325026e272809a828b5174788409b82523dc2032c6f709be0a6427484e509b201946198193089e026c0a2833f02c60184b16968f005e1fa4b2141638532026c032819309ca137c0a28755025232bc612945d195e)))) (q (q (ReplayFast.packedGroup 6 0x17c3e487c50f96088c07c9027019a032c063902100c63e54062900501f64d8c7a7901d06ae038c1038fdd0c3a408c1809119108e239c6ed96ff097240946308bc70ada1672180c17b030259847df83b12505038e7a7803300ee088c06e91a0818b408411080c51e9e03f402284ad018a3d3c07e901d09160d5c10180631f2a01dc304805f044603e481380c9018e1afc071817b02fe3efc30e9131204658b402b84b90ddd038e03b8cb1150e29d42e98976818b080c0318f9500ee017c11180f9204e037402980330d7e060cc488847109a24c4445835d1eb2478c7ee81c508724a42031c0f9204e03cc07b80f51e9e4074802848b0406018a02fc22301f2409c06e805f018a3d3c0718f9501ee03d480e90050d7e060c180854707ee1434c489021109a122c1018f448a8f16442c6858b205a408c81286150c3615f4767450d81c63e540628f4f01ea40140c180f9204e1afc07b901d00be0fdc8ce87ad02050fde18080c51e9e017c0638035006e3efc809861f0c2e2b8a180c0c51e9e038c7ca80f5200a060c07c90270d7e03dc80e805300be088c06e80c9018e0c04811858d0a1a40b41ac87ad174e467447c8003006a00dc41b893128163efc8099021040204341fb8fdd2336236c33281a08a1b038c7ca80c51e9e03d480281830446465407c902701c63e540628f4f01ea40140c186bf01ee407402f80dd109a222c40c885f20410c060628f4f01c63e5407a9005030603e481386bf01ee407402f8223019a12fc285852d20561ed48b5884f10a222d4481895b174e0c02071c543018e033402f80cb0a1a40149b1901d018a3d3c11180f9204e151c88c8a2d10a20c7c19683231206404c80d918d259240b437d876b01c61a9e2c590248a8f150c06380cd00be032c286900526c603147a780f9204e03240bd81811f7e3d04086861f0c3a185c8cd88db0b3a408a2a1c0f90aea409a286c0c51e9e00cc02f822301f2409c35f989103062124426885110aa222c4818f591fba14342b685710a8d143611180f9204e037406493b1011a16fc7df858b0a8508de2cd8fbe818b031481180fd203a017c11180f9204e033425f852f0a161c6435340c581e63e5403b80fb200a03f480e805f01f2409c06e80c7008a14342b68571204a130460e97391f5e31843288fdd0392080406290bf03463efc084903d0c3e061cc2940c58b1a015c35f8879228a21bc48180c5110a45d41c082368a1b03e4813858d01f640140798f9500be088c064923311fa23ec8ab88f510aa4ec47df850d001213cc30481871e8114360798f9501f640149d88fbf01ba0324046850d038a0724328870b8f263f7236ec7ad15511a9e81587b51551167680e90130d4e460c7e3454f9fba151e9f690248a1b037406493b1011a451c2a745078c125bfa180d02102072064816405f81f2409c81486b900bd038e11180f9204e037481591010f6a4ce202fd02900be408c1808f950206401407d80c100de4092060c0fb1e9e00cc06080f9204e163c11192030202407407d8f4f00ee015c07c90270b1e088c06e80cd0192031c2b685b31fe6406c260920f06a615943ad80e3114e457c425886122321a9c104817b00a23f7408a8c2c81c70c8c1a9805705fa4c8413490132e2a1a740718209022a3f72081c0c100ee015c07c90270b1e088c06e80cd040a141c59980b122b6218447c827722be16fc7a7856d0ae203f4812901d0f6a040c8154507818203e4813858f0a0e3d3c07e901d06ae0d4c810901b0b3a23ec47a88550a1a409425d8571112a151c7ee8651086e070a286c0dd01961dac2d98fc7202609cc9648699063e10dc28680908b6715b42608a248b3b088c07c902701ba16fcc21856d0ae240ac2d990248a0f03e4813858f0446037413b88fd0aea16fa13bc0330446212cc4840c180ae03e4813858f044603748168277203a040407e90051e9e030481284bb0ae216fc50088fd11f61b7447a878c818340b413b901d01fa3d3c080900500ae088c07c902701921674385896111fa23e442589212232141c060470b84ee40740809005040a03f47a780f9204e163c11180dd019a1e2c36e88fd124a16fc34a856d0dff194490746dd844603248ab884b18324464283c60902f605f4283459d9e9e00cc802807701f2409c11180b1108e624213bc07700ae03e4813858f0446037406680c906b21eb45d38b3311fa23ec47c9005109621540ff8a1301f61a9c8108fdd1e9e01bc0199119204a045413b817b0ada05c4b3283f72f364284b8a430180be408c02b9029044603e481380f701ea40748028301204a01f42ce902d06b21eb4599459da052409425d80f5200a081407b901d00ae03e4813858f044603742ce901b125a455c30684f28b3b409407a900501ee40740798f4f01f2409c2ce91ff0d4f3d3cc2890128b3b12ec03e820500ae03e4813858f0446037406680c90196211c426885111ce226c41b888b1206469427990210b8a1bfc30483810f4e08e440a876908d305ec78a430181ea401410280f7203a015c07c90270b1e088c06e8301108e214442588e7120624b423485bf174e406c25c856d144a40b2180c0f5200a081407b901d00ae03e4813858f0446037418085bf30862e9c2b6902b205a16cc80d892d0b3a455c23445b3944a4aa438a8e188b3b03d480280f31e9e) (q (ReplayFast.packedGroup 6 0x1c814804d200a081407c90270d7a00342c7805f04460374064806f203601b418f9195070a211c42688512042222c48183eb047225847ee8381142501be02982050b1e24b4425919480db00047ca80f31e9e014c07b901d000e40a40269005040a03e481386bd0b1e017c3e487c50f960374065827f062a34742198fdd204201e42458f48807700047ca80f7203a03cc7a780072052013480280f9204e1af42c7822301ba00ec444888f1096240cc21902b00da5da437d901280db017c0008f9501e63d3c07b901d01f2409c00390290b1e013480282050076222c8b8901b04fe045c06480cb02f605f41c68fbf07620ea40238315012e054201dc0011f2a03dc80e80f3000e40a40269005040a03e481386bd00be03740649639046a122c0bd902107e60e32000c0072052013480280f9204e1af42c7822301ba01dc2a185bf11f623e447f8855111601b4b1c808d000200ec01980b120263d3c16b901d06fe0242036c06d1f7e0134802800d019207140e4870a80db03e481380072052013480286bd0b1e088c06e8039039a150cae5808c809b001c814805f019a032406592b502023e5480e804d1f7e01bc439808f063e0c8c036901b1fba082413f83150396042c903408f80de215c06480cb019a4ad47ca80fb1e9e00cc00680f9204e03744a3808f204a15b4907406f809a3efc06480cb019a4ad47ca80fb1e9e088c425818122310136006800720521e3c7ee820900be013413a80c90196033495a8f9500ee03ec7a780330202407407c9027000e40a42c78223220222a4424835706b20d4c42a9021205a406c68a8433062a1dac18f89472049013606480cb019a4ad47ca807701f63d3c0198101203a03e481380072052163c11180dd20264404454832d10920d641a98855205a406c4a3808f0b664092006c651001a01bc7ee80ad1f2a07240e590051f7e03ec08080c1009a0ba2060c05f0ca200340378fdd015a3e540e58fbf0222001c9fa83f6815b001c02f87cb0ca201bc336867910064fd43398fdd001a071406380f5200a071c7df8111008e02b4b6083cd075658d41d685610f3901be00681c501f2409c00390290b1e017c064811b137a06ec81084390762082c80d806f1f2a03cc07b80f51e9e407480291710d7a122c4458c3502f60e32037c05f001a07144de9021023603240dd84392036001c814820b01f2409c2c780dd00de407408080fd200a3d3c029827730b501be02f800d038a046c06481bb0872406c03d89bd20420d740039029041603e481380dd00de3d3c07d90050d7a0d2424581cd04723efc0bd8041206101be07c9027000e40a42c7822300666222006c0f9204e001c81486b9018a401407d81ff1f2a001c81480e3017e0034037902301824092071c0f9204e088c00390290b1e07fc7ca80c5200a03ec7a78101203a11a402f86910c1246a4810835701c511a634e8924818b03e481380072052163c02f80dd01921af423480c5204111a6003902901f2409c1a496390916407407e96f91e9d0d260039029040a03e481386bd0b1e22144908694846f015c81141ff81f2409c00390290b1e017c06e80c901e603dc07a8f4f203a401402986bd018a4084256848b06ae58e444281ff0da62a22062c117040a46a41f9860902e21a440bd892b00c7223c11a400788d23d3c0798f9501fa407402f806306924014377822301f2409c06e80c90d7e03140e281c9046e3f74812806d162e162c49c84210872000400393c52035031606284691e9e03cc7ca805f00c60d2480286ef01f2409c909888f120612e430d84bf0982408c8128571246512e607c9027018a0d24802805f00c61bbc909888710aa1afc2348f4f01e63e5407e901d01ba4a3404684b90ae2130481246ef840646a4810461b81e63e5402f87c50f96031c01d803920263efc0889476846f073411b454792c63f72234c0590692018c02f811730a611a40cb450da04a01f441b446980be018c064811702f20ea48d4902106924014063804f2c5a11a40e284db2a8511a610180f9243e409a1a4c06300be1f243e280c908d2031c06680cb26c6407406492b51f2a03ec7a7805f0f8a1f2c11180f9204e4464423916d069215b42b8902509823184ac78fdd0eb612e44a881cb1f7e0444027802f11b609fc8099321203512e602f80cb018e0c7c19683232026406c13a80512a8a0c521a4c2232232212442a803300be037406580c7145a3f1c046831f064601b480981c520363f7413a8051062a072caa284db07564b647df40c58192018c02f87c90f8a11a2036c05f0f921f143e580cb063e0c8c036406381f2409c031858d0c3a408a036cd1d2035018e031805f00da3d3c0628183030240141f991e51f7d01b607c902701f6401435f80fb200a03cc7ca80fd203a0114304805f0f8a1f2c11180f9204e032c06383f3022e1874af3902300da061c7df81cd007228c481284c12cba51dc13f8937069232f49a38bee818b018c304805f044603e481380c91e9e031480286bf07e6045c30e92852046013c9a0888b122619342fe84b904023f748c383ea8973484c1fbc1c5006205621b4c84d2329031611180cd0192032c95a8f952232211c473860900be1f2411180f9204e03341f981170c3a495c811825704aa09246ed96ff10d2206425c90250866501c1b440638c12) (ReplayFast.packedGroup 6 0x6ea034c0f9203a017c80280e31e9e083c0069027000a172c000817f266a406c1a986c920521adc0c08fbf15ae18240348f9501be014c7ee966b13324094260813882ff0034813805f200a001436490290b9a1adc07c901d01c63d3c0c08fbf15ae18248f2810d041e01a47ca80df00a605ec8108bb72ae2587c1ab817e800b00040bd805f200a003481380691f2a038c7a7820f03023efc07c901d15ae47943f7810d04be09940e281d709123f740ff90212ae22b2c002963b20362fd4b5584dd205a4d0c1ad901283ff017c80280e31e9e06047df800102f6083c12f81eb03075bd413240f980be40140718f4f03023efc56b820f001a409c0bd800101f21b2436685cd0b962c2c8d88183093a4d9c5ce825d0062115caeb4183801a409c02f90050d9240a435b80e31e9e06047df8ad70c124794086820f00d23e5406f805302f640845db95712c3e0d740bfc3010ff641ec7ee8999204903e602f900501c63d3c0c08fbf15ae47943f7810d041e01a47ca80df001a409c0bd800104be49fc0e281d7204255c45658fdd2c7646c45fa901b09ba0bec9a1901280d3017c802806903ce3efc07180f882fb114c17740e3801a409c0bd886480d30034813805f200a05ec00080691e9e05f412f81811f7e1e242e680f680d30034813805f200a05ec93992990b9a422a006c05f200a05ec000800d00d2038c0bf8f4f2532225c33f894b072609820bfc0e300d2003402f900502f600040be825f0cfe1ddc1ef40e382f60004034805f200a05f4071825c82fb017c107900481c701a4006805f200a038c02594ee81c700040bd805f200a01a40718247279d05d69e7889681c7017c802800102f601a4107825e80d3003402f900503ce3efc07c806902f60034939851500be40140f780e302ea1294037d02b200a1224811858d00ae407407887b500de40b438291f3127622da0bac17b01f901be80e81d91fba01e40f681ef03ce1cec3da806f09424084103835707f101be175901d01e23efc7ee810b038a12bc1a292230ada40a4104806e80d3003402f900521c607bc2da84cb00d103f600093d080d305ec02f900521c6083c000817727a200340bd807f00be40140f7927303ce01a45c980311f7e038c811902b01864cb436590290c1a0b1476f40e3801a05ec071852f24e503de02381e7093e04f486140e3801a017c80280f91f7e44740f3878902f60004107849f2126097a056d36705e10036056805f200a003456b8fbf01f205ec02f9005041e05cc011802902ee3164b328ad700024f4416b803127320ad4871825d0d024ff40fd92c71b8230c4491400d80be4014107817b0002038c0b89131003a3efc00681811e9e14bc039400d9f2a017c802820f02f6038c8988fbf007259847ee81cb015a05c4011808f003a182407285b50002408c02b800d204a28c428a807307e9003602f9005041e05ec8988fbf007259847ee81cb02e20424015801d0052000407b9021040e44e480d8367001a14f47b2825c81ef083c0b8802306d64d9c93f87e7104e0b22071c609015a3e5402f900502f61fbc0b680e31f7e00e407b81c501fa40ac4e880c302fa4d9c93f943102fe408c0ba85192b1a28c421290250b561c120bfd431205616bc27f902d0a461ea4751417d81fa40ac4e88f95015a038c07b81c51f7e00e40b6860900be4014107817b176e0ecc0ba84bf06f6011407c4175a056274400090230a3228c4812965d008a3d3c953870502030db42d5913681fb038c7df817b00024f4407cc1811e9d03de7df805f200a083c0bd800111d60974a1889b100ce4954061902b05b2250c0da40e382da182402f9005041e02b47ca85b502f6000402780e327a203cc06e8081010602147ee901b204a03dc0e2825d02a21274b2740f79e9e00cc07285b52692214c42b902d22ae23dc81183f52dfd03ce7a78033009e18242da84c3098a130425f9615204a408c1fa97d72185038e027816d015a3e542da805f200a05ec000902b13a2030c06e802d0986131426084bf2c2a409481190c32cf615c428c971729fa135c73840dd809e083c1bd836b093a49fc9a3825c8193182426084bf204a28c481140b1810a408c027862311b640f42ce856d2e7102b6058800102f64f44aed852f2046163480e902b0f6a2744175805f200a011405680311f2a083c0608fbf00721be4147945709c2541408a8fdd039603142b8902509ee0324132908f2ac20a32064c4e109be1a045c9957b146620047bb8caa818b0394944808c818314bc0228ad7021a430c0ab9533282e11c450540b1a3fe0ba2056c17b00021454aed93d1012314947a7408f8b22163c81696a1205101be03c902b203a0bac3da83f90b820d5c1a988fb2042406c4388273067a481c86a406da05a1444812405f80be05fc7df405f83063d3c0bd80010082043401880732e8a0544297805f24ae614cb71853b09a640ac4e880c314520dec3db92390e09017e0bd81831e9e0004020807300620434ba281510a5e408c110902910ca4f44a99902720561b4c35e89d10c1a282c9f28175185e5b8c061908c809b00c40aa403b8ae216fa006c077062a1a6418f902d01160d948a440078062055a000c0c900be013480280011f2a03cc7a7803b038a001c0bd817d071a3efc1d480472181001e0008f9501e63d3c02980f7203a))) (q (q (ReplayFast.packedGroup 6 0x3047ca81e7200a077c7ee8201000e1adc00281c501de08d444489110da6145c0208187043a17f47a086090c9903760608f9503ce011c03f8007000212fc06e8f4f0a5e1b4c03996510266250206ec0c11f2a079c80281df1fba080400386b7000a071481380ef046a222442580dd232903ce2b6857d0d4e16fa06ec525204d030600381c50d6e03047a780dd200a03cc813852501ef037c0029119028e2134814888b1a5d03ce0798fdd03c2037480280c11e9e001c04080df038a1adc002800101ee03e4811851f223221244268855111608d4b7c8203205240842d18d7b2476054e80d84a3203903e6295935c81ef00cc06f856d011a1b1c42c902911165be2079c0dd200a03047a7803301be021c0038681038a1adc002800103323d640fc8889110e200442588552232023428a856d1ace1a0436d40dd81823d3c019804f038a001c002824d03ae07a47ee810d23ca2b5c304966b01ba409c0798091007615b42b89025010a15a483d8faf1086505c83781568123024481340dd849a037c02986b7000a1b248389029204a017c4cc865320460d444c285a104810306003800100d203dc802824d27a240ac4e8803127a242ac02091e515ae030426980dd05d503de0348007010e1a0411086d30db620040fc8081021e086402081871e82224489840e3a0f6188a058c0411e9d00ee88c80df24b500363248c3c80130d4406d400780760004003857701f1001e00080b1001200ec00390050a56408c29c8f4f0a2a001481280f7042a054c0e281df01c63e548149119001a168c42386090d6a239432891b5228d054e002907325223e5400686090b724c7207bd0250162002401d8537000e4014086852b204614e47a7804f0a2a00147ee80f720e6054c7ca800d03921824306829520521c746b740f7800202c4004803b0a6e40ac4e88007200a3f74100852b204640942c985391e9e039c28a8005038a038c81485a3043a036c1a888630c1235bc35a84830cf655c433840e38c1a03dcb7c4007821a013c003403b8162409c027803b0d7e40140868007830a001a01dc0e3205202c4002803b009e0434844818523ca2b5c0ab89890fde0ea463d8617140d04f62b88f94807702c40209027200a03bc0719029001214540028f4f027a06ec7ca9119028e214410e89030b3640942c5803a837703bc00280010eee060e2b6857d204a162c910413d9e9e409c80280e32052002428a81c5028e04f47ca414781de001401991191092213442a888b011a4d247ac856d0a9d04f60e28f4f204e077c7ee8201243d038e81380b101c607140208f4f028e04f48024147800202c408680e3009e07ac0c291e5041e055c1d4818322a104f6102921e827314b481540e38162038a020c10d0082061c00340379e9e00148e3400981620f6c304810d006e408c0588005000204e47a7851f028e15b40dd90270b1a07fc07590050012455c47888fd10a216fc88c86b91f2a40a40f3980f042604f413140098ada00dc811804f01620014b7f84f3204a002497a805d1f2a212442a808d038a42220ffc58d0a3e48cc47e91571096161c27941bb800a160c2bb8f9500be40920a3c0372046147c058800500025ac4260902500be5bfc7ca88ed0f124ac40ef888b200a07147ee96f9040240a490995b3204d04e602780010227061c03940f7a2865bfa01bc0b1006e038e08680c98062550a01bc0b1009e12fc2768687300202c402784bf09da05340028001006e04ccb5f8f4f01921bec37c902b2c3642b406b85a10b4e16bc7b390272a2a0b042938a371745032600081332d7e032437b82ee8193044c08884bf2c361bf438d94b30a1d00de058804f097e0a94276802f02ae061c65088d711ee40b48098269097e15b47a7803701922504200891525fa40a481390470d720eba064cf4f202615b4002901d2f5247544288f951206160c8c690268163038c81380010162148c292902b1e9e061c9e840b181c6409c27080b12046487481486b9000a2e7c0a0818701ee3d3c064909e81ef409481490871d1a5224b8840c981c6409c29280b1204613842fe80050c12187481486b9173e19340c2891306d24012058c4e101c6409c002800109de145c09c86090bd204340a386bf0d72401481490ab042603dc0c291e50c3e3d3c7ca897b04be00cc02f81c502960324812962d01ba02c20a3c1390c12038c813851709c217f40028b9f0c9a061c48993411e9d04e607190270a2e138408f8a9d0c1a182c09c9029028e050456b821d2462401435f8aa31a7230e40dd86770fd21baa0ddce8d0b72360c6f34181830e04e20bfc00522322134428888b120605fc306902915ae401435f8f5924663f742b88c61204905fe0029119109a244c32686bf15ae401209cc60d248a40a2071c4e50002038c07cc59f0bb5038e07185391e9e145427280011ec2408c2fe902501f240a42d185da81f312ec002860d114a017c80287891f29038e27285d480d3061c432405f8a3e00368de9118800b00040bd805f200a003481380e31e9e06041078fbf15ae47943f7800500d20994886947f0bd258eca42406980be4014006902701c63d3c0c08fbf15ae0014000817b041e043403481e90d9d01a612e813d25bd001602f900501c63d3c0c08fbf23ca0434107800d204e000400285cb02fe01a404081d708f2) (ReplayFast.packedGroup 6 0x6163d6902c830700140038fbf0072409c812857103023d3c02285fd01ca023442e89030b16021c2df86b90c4a40a45189023097e14bcb2884ed0e9e27c4a2d41818a4a00ea0bfc085000e3efc01c8005223200ec2b6907b18c2194409e8fdc82c715d401d415b8a2a00040488c6f07e905667a79013000a578c80e41538002001c0a9857d25624e1c0ad867b02b1056e000800702a6012c2be84c1010a4ac49c3815b02b2001c2f886ad262619b414b8a6703b229ac0cb8c2c82b715f42608c61280a3eba0acd6f10349055eaf687f881ef001c7df81cd0d7a03da0a9c57d25624ebc97a4147a5ea3e542609023000e3efc000804500e613b42b6818b200a4ec48be92328123145484f92fd0982021400081470122011403981611281051e28a92fd0982021408a894081233d3c0a3851502a615dc0484153a5fa130484f800120f659ac9fa8f6109da409c0289749036a16da0a3c515213e0004292902720e215dc333966b2b6504f60038fbf0396042c423884910de21540d180071f7e072c0008209040e40a481085a9153e4d9c0a94133a9124ccc0e140f9800e3efc0e380f9021a3d3a089c00506da0de480e80dd2041043626080450a724ef207cc0071f7e08044b290272df240a4b7e90712046194428f896281bb03b48df40c1800e3efc08585990c1a1efc05ac65120e102c60008083247240a40038fbf000a3a3c2d290051af603b41028fdd038e194c11a9759217d01a603488e500ae4074000893106a20d641a9902d2036020c0589025097602d48f4886f0002020c91c90290162409406080071f7e0004340867525623e1c7ca8fdd0ca64552060c001018103267ee810b0ca6068a060c083304102d68128001010648e4814856d0cfe22542a48fdd0eb610dc92c8163063102c6260876b0b5654bc2b58a9f2d3901a6000807b00ee01f403c901b1f2a40947ee804b0afa085c9bd929b23d501560038fbf000a00040cf848b070a3e5411c831f00aa1434442404d8ada15c4276804180963e52019c4bf0066142c2d69521205a162406b909f204a57748138f4f01d6001c7df80350d6e001400086d30a4a467402e87a910a240ac481871b0e2216fc78a856d0ae209349588f948067409c7a780eb000e3efc01a86b7000a000428a852d00ba40ac42889d1120600cc01b85890b22036c9c5902c806f274400085c530861ea480e80b5205900ce10e820f0da5001e0208007009e00cc3028675009a408c0348037204a41c456f90890da501a600380330cfe18140208515006249da026c007006619fc3028803009e010425f810d2d62550c296963d205627440604037806618140588593008200040198b6d1f2a001c002911900be214430689032052032436190268067010400386b7000a0004019902300ae00dc81390731f2a01dc02690250b2603740348f4f2232037c02f8847109a1824306888b2052168c364821d200a35bc7ac8fdd0102056c06d847906a225748104069806e01a481340dd8066408c01b90270a3e0372047c56d1719013601b90270066408c000804d1e9e147c0008037204e01347a784c10aee54bc042804120e63e540199023009e001488c884d1116244c04785fd2d6214dc969810d01830a4c0ac408f8082001c35b80050c9a1824306810d15ae40a4a1a8112809b14e463740378066408c02080050002145c01b804d11fa212c047902501823e5488c80b0818315f43bb404d8066408c01b80f90a2e16342da80070d6e00140268f4f01d6030406485bf1f2a40942b691192d62213429f888b12261bec0da864f0c1218348148c6115ae044e7ee8f59200901360199023006e03e4020804d03224014919856d00e25ac207cc04100624b62064c0070d6e03ac060813d0b7d023e28b8041000e1adc002915710965bfc30481811e9e2b5c88c900503763e5201bd0230a2e163402080070d6e000401b802b0982135c81292b11f2a03942b8808f0b7e3d3c47e80f922ae141a01bc5fd2046145c06480f91e9e03ac01b80eb0a2e163400386b7018216fc7ca856d02fd03e681185170302138454e40c98c0617f481185170b1a16d400386b7000a1824326890f1222239c47e96ff204a03e434d80c881f3505c36940c98b522d2491a856d1f2a03942df4033809e00040198f4f0a5e044a019c10d008200cc81380c909ca14ac2d080010bb100ce07c8f950066016408684bf0082001c35b80050a4a44644288903011e15b42b89025010a169c83d94bf026646740a3902d0f5240ac29692650192142cad48aec828f16d425f86b7000223dc8159843203a0db406d8b5524a20a5c17741338002163c2c89029205a1a6c350879b0a25023e002852522322144481884d1116212442a80df0082001c35b85bf0b1e16442c59029205a4094a1a80850ae63f7480e8f59011e401207cc041021a00043bb84e5019103060209073204e00043bb80070d6e03ac29280f28093001428a852f1e9e03ac0c14037806e23f2020c0c11f2a079c80281df1fba08040e28007000201042c180f9009203760348f4e8093408c35b800501ce08d4444888b10960124809851f2ed101268d58583303e0cf4024901d203634448b8404181823e540f3900503be3f7410081c5000e1adc002902701de08d4444884b01ba01047a783f52329010681380dd2046)) (q (ReplayFast.packedGroup 6 0x3e5401090290cce16a491a40ab896a4c1a010c021204e021c7ca8541000a1ae404880df015607648028205098203bc11a8889110a223c4888903042a04542be818312c202d42d38237020102d6042800101b602d42b240ab810e3e542a08021204e02ac04840df810e3e542a08021204e02440e280ab8afa4a62048cf4f01d6016a010c0871f2a15040008579004240a4048866101be071494c80ab1e9e016c07480e7203a401425283430d9e510206fc0910cd200040438f950042037c6ca907281bf00040438f95229a41cc0488001010e3e5401090290af2167c042854103b24c4c80282050982159405a8f4f01ce016a05ac75b06a200fcb4a802f063e0c1c1348af120360bf4b0681128123021c7ca859f246900862bc80850cce086463084990056008437988c9015212d496e4087800e3efc0008087012240140e68139001640a405a8fdd0432453433396f70266070c225929f093502d60489005000e3efc0e6800b0216080407c888720e221c46d34091810a001c7df800502b23d3c04890230a3e446406f8fdd039604f405a800a81bf05642a080df2052199c838854102b2037c0b19028812315040ac80df20523d3c0488fdd02b6058e00581c52ded056e33386c92169024626380071f7e072c048817e82b3001c08680071f7e002c0e281cb1fba0834b7b909921160454bc88b18828f062c00082ce8273150406f80071f7e0734086800a81bf3d3c06f805a817f15e47fb85310a663d3c074817d2039016e81280071f7e3d3c01a8053000a016c81385250d72163c02e919d108e213448980bf02032484473858f0d72409400285a70b56408c816860d0f5230643838ddb0c9e1e2c3f9868f097a284c87340bf80b6409c35c8f4f0a4a163c00280071f7e00d402e8851120616fc2b68847109a244c04280530002483c32892f1017e036c1a88a131fba045407b9579028e5c5481181b50c1a193a07bcf4f204e14940038fbf000a00d402e8847017e214448189210d72163c07b90230c1a1a3a07bc037027102fe0038fbf041e08542a3900480b700042cf805b0aee176a02dc0071f7e3d3c01a800500b6211c49086b71e9e41c4328868b010a001c7df8035000a00042358c6f205614ac8118d110c1a5924348902d041647a481040b1800e3efc01a80050b3e168481290230a3e1834047d1bd00b901b6815806d1e9e02fc177406d863e002c04380010a7221940368c3105d60d9c1cd8259200a062446b92d32a7101b6005853910ca023c3fe902b063e0b5c37c901d0646406c81687ab0d6e000463783710ede408409289ad00da31fa047d02b13a21adc18f800b000e3efc00280010b4a03dc16b901d0646406c6b88373204a036c058824520424014245808f047503de2d286b7063e021c0038fbf000a000461882eb236244ecbb88245091215b411d9004817f14a400a4093811a404c196901d0a2a024c815800b122a147481140938016001c7df8039000a0b942ea8f4f0ada037c8e1408da0260cb480e800b000e3efc01c800501260234815853705ca17547a7856d0075024e809832d203a021c618800b000e001400080bf0a6e024a05fc367063e31bc1cd9685165a2a3412c953d2bdd024e07b800a811b001c7df8039002a404c816808d203a1cec0058087012602fc07bc53905dd02fe6188367063e1cec0038001122a1754637839b0e661c142c08281094a11140fe8c3a8127002c00289511e9e14e40038fbf00720054809902d011a407400089150baa31bc81187050ada4094bbc92ad0125023619683590f563562036c24d2009005600580151e9e0b5c80e85390f622aa200ac0071f7e00e4002803b0f062542005c06d00160bc437d8014801701b47a78015204e002c293807185b240aa005c06d02b20c7c7a7801500a2001c7df808d02163f74040800b0212409c0728039000a000401d91190ada15c442590250982597463082732052406c2c780f7200a04045ce902d2042082c625406d802a001c7df808d02163f74084902705be40ac00282d7203a1ed40368523155101b610a80712cca05c4b8b80c317d100560038fbf011a042c7ee82150102042481380870002404c00a80bf02b60c7c618832d203a0d9c1cd848900da01c4b32839902e101b681580071f7e00149b0818b200a148c35f8aa904761ea42b8806c82b7404c0038fbf011a004c81380e50072485a05fc0152026001c7df808d02163f74040902701ca00e4002800105ca4f4480e818b065a475c802885b0d7e4a340cf88b5017e08148108387205248e40c24015802a05667a78005266d00560ac8f4f000e3efc046810b1fba085400a902701ca00e40438005000230c48d8805b108e21244738855269240940ad85a70b52408c814860d1bb5023681380071f7e00e40028181030602340b18f4e828f15b455480c5213e16ec0288609036a193a046d0270302060c046852f25fa2aa43a5946720560b5c3da901c818b13049dd907a811b409c2ba9027204616340c0818301ca001c7df8039000a000404680c510ae21748ab886d120604bc2df92330bfa1ae43129005205213e41f881470a7640ac3da870506da40720c1c5170122408a0c0d02701ca001c7df8039000a40942b8808d10ae21744368903025e06047a781830a2e148c31c90232056170c17288f7203a) (ReplayFast.packedGroup 6 0x409c81185170042409425d91570012409c00a8dda80d312fc90088f70b5e54843f5872101b618643b187cd02de05ac39b954504ea0eea02cc009010e3e54025807f0026409c35e80ef040a1a2c0109025000e3efc0028001111223f411a82390b8607140e38381014a2db47ee901d06720d0408a948902864c34335405586a200240438f95009600041b2835f2042406c9b583390b0a12541cd404980b2408c28a8009010e3e5400990270d7a08140038fbf000214bc7a7808b0092015202cc5150012021c7ca8013204e1af40778205004240940028001097618346ed88ed22ae222c47e8071242501560e292b0802b1834009400980b200547a780551fba020410a80e700a6008481280130b2a081403e800500021aec0588009197d01567a780071f7e00848128b130025005602c8021204a004c2ca80071f7e1aec03480151a6a3f7200ac865008a005428a80130d1600840408215022a015481185a1097e3d0c83b90ad005e3d7c30c94770e96235a02ac0130d76005402c8021204a1654102807d000a000402b851d20560b7c1729013203a03b402a913520420d648f4902c80d318243068f432045005602c8013040a001c7df80050d76022c7a780450a72219400a823501c203b47ca901d20e6160c6be91ab05ca5dc403685d5022a302a00ac059002608140109025000e3efc44388710192221c42a80150b06001c7df8013040a016435d808b1e9e14e48d59771063e01146be888510ca00848128595000a045403682e5203a2e342ea80ed070a16848108069204501b603f802120560bac41c93ab26d6168467b8a372a1a1c1474d40158442001c7df8013040a016435d808b1e9e3e5495193b10ada01b40f98081042a023416f8015205502360038fbf25460164809808d277220e480e406d8a7230e403682df0eaa06d461f408b806a62448b491e280b3001c7df81c5039a00e68398f948027008481290290026164c2c590232dfa409a009c039205a01640828f4f012214540099021040640a4010902500fa000410e921d1432408c80d835d00ae1474433902b116a0b7c17290132812407202cc039205a004c810820320520084812807d000e3efc00080591e9e00d407380b50125016601c902d0026408481480010122016404580b586de0d7202cd02900ae01648114091a05203bc07080ed204e3e5480e807f043a20e2045d029007240b42d880132042080c010902500fa001c7df800110c2219c4988855116a22140458f9500fe00fc04881c5038e02947ee831f0432036c1b688af203902461018021204a01f44988885000a44d406e92130d6e407481385391809022e10180071f7e00140e6808725460374119831f203a122489d40398026408410190290042409403e80071f7e00143c2836501163e5401c80e1039a021c04880932dfa408c02b84bb18224adc165888501ba4072049c053017d0246814851501223d3c28f80b48123022c7ca8087000e3efc0e680e1002640841b28785040640a4010902500fa0014b7e902300ae147443091352056215435b82df01264a8a045d0290002022c28a8551204e168c8d590730b060242045c01320420d941018021204a01f40038fbf01163d3c029803501ce02fe88f98908117004c81083652052000402c902300ae022c81385a3235641cc2c185390123115c36385d68117080c010902500fa001400080ef0d7e5e0489a890300e3071407992b080b314bc90e4013a052087c00080590b464cd480d8021204a004c7a796fd204612ec038902b13a2147491c923b205a28dc80f8705203a4c7c3d594f480e314e410f80010b464cd480d82df05ca404c80e810304da008481280071f7e00043b091a723ba3e52009d02900b2004c28f96fd2045004e07380071f7e00d4814821f000201642d1933520366244424885500263e540e6808b094630c480e801500e1004e424886b108e45b442580e7000e3efc01a8053043e00042d193352036116c0109025000a01fc8d590732472472491d831f038a40b451b8351203a477c62582ff2642004c100812c80b340a40109025000e3efc0028001204e021c07786bf1f2a01fc91c902d00b23d3c01a85253122467442388510f5a012c8b68903203a03cc054936b08a60c7c80d901304da477a02cd027000240a40438f9500fe48e481685510d7e02448118021204a12ec05f902b0a76016205fc7a901824c7a02cc021204a40a481386bf010e3e542a88091204612ec02c800100fe48e481680bf05ca0b2c81597790f5203068ab88fd22e902fe0438f952052409c2a8800100fe48e481686dd20390246000807f247240b410f85ad0122036c1a8836b203a2e9c3d6890112521e4425f852f245d02d690e9022812300840009223043e4cd451b4087800e3efc0e6800a80b7274400087b50f524074a30902c8043001c0438f9500b600fc010857d0a5e0312010c0871f2a016c01f8001004215f40534021816a40a4811860d1a22016c0038fbf00423f7408580871f2a00140e281530afa043481381830d722a743df853b0ca240acaf687050e662f24acb8f0080b702d481480211fba021c7ca85410002016c04890270b3e15e405f902320e60714be780c0816b021c7ca857d0042021c7ca8085000e00049c38adf2e724ac434b83f1042612d45454021810e))))) (q (q (q (ReplayFast.packedGroup 6 0x40a433585dd0d6e1b3c01c8fdd03b6522201cc10b039634ca01bc0370072409a01dc58326b900e600585a12056274425f80071f7e00547a7803500124014010902500fa0014000820f243a44dc81483510b2a00e4810820b007620e480e80e9231d00ee00590ad104500e600585a12056274400a8009015a401201bd02b000e3efc00a8f4f006a002c004900500424094002858b01d6149c02e88511206083c90e80370d7240a200ac00b0012401400080450a5e062c039400b8012401400580150316219200ad0231e9e147c0038fbf006a0054010902520460014be9400b802a408c0109025000e3efc002902700925bfc478885100163d3c01a898e80170084812801520460124b7f915711fa23b448980390012401401d824d0d6e07140058f9500fe409c1078593000a0004939864f01fa40acc218125203a101416b80d4809300248028515028e0fd201dc039001240140e2800b1f2a07bc813803b01d603c47a7901d094a438a01dc021204a005481196ff11e2214401c8009200a07140058f9503da07bc0ec9027000e3efc00280012c8e3d3c0c5883f21c600ec2b680a907264f44037403b8012401400280071f7e0084812801520465bfc47888512c8e3d3c0c58039038a002c7ca915711fa23a447a81d91fba409c10785932d2e1704814805b01fa40aa01cc015204600248028021204a001c7df80050072409c01d908b1e9e0fd401a80eb011d00ee01c9027002a0024802820f2046008481280010d6e00ec0c580491f2a03942b8907f0a2a051a024d2990b0a05d201dc039204e008481290230b263d3c1fa8040807300548118009200a0084812800500761b243669029009200e40049005041e008481280071f7e0014000825d02ee05c4b308b11250e045c7ee8ae10ca613d2024c009200a00ec3648001041e0124232825c8093002480280152046008481280050073062c01c403b802a00248028021204a408c002908b00733d3c02f8038802b0024802820f2046008400380010c12005430690290076098c12f8049204e168c46a92f123160f5414a969f00a6057c2dc84032ae252f2029c009200a083c01080071f7e0004bb58179263a00747ee92b30396029c7ca4049a046002480280150076422c7a7851f000e3efc01a8001041e098c305860f0c12008481284bb0b26015c03e800501d6010402e862f0c4a211c42488e710aa21acbbc804902f24c7400e81091fba20c40988bb90dc60e8c7ca894f1ec62db4a7788c5260a0f8c6d8976b243101268118009200a005401d908b1e9e147c00280071f7e00d4075805d108e212442a88e50002083c12f826302be01247ca8b6d009642cca774049801240141079023004240940038fbf177215c47ee93f3228d00ee811860d205200543048009200a083c01090250b261adc36490270a2e01047a7818b02ee316401d4041801240140109025000e3efc002803501d6017442889030b7e15b42b88f631f2900ee00393fd0012401410780211f7e0014000825d02ee5994a6b910d00ce3f74bfd9255165e2f140ce8dfa802b01247a781c50c1200248029023000e147c3069029002a0074c2983e1049a092c020957100760162020c05300810056811860d205201247a78609001240141078007002a0154126817718b23334ae78f7080ab408c28f8009200a083c02c976b0232001c7df8035038a00248028021204a408c25d805700fa001402a4059a3162cea00ac60900124014107801504960ae40bb40158c120124811860d205200540e28009200a083c010800700b25dac0bc931d2b9e00a4011802b021234ac034867b0ce101a630690290c16183c7a7851f000e3efc01a86090042409425d80570012401403e800511aa462c813800d01d60174423884911ce20c443597790dc60e8c097894f0c4a18a446283e31b9501660049005041e0004304804920461834814801504ca3d3c28f80071f7e00d40e28021204a12ec02b807d000a057c01d8055aae2014c7ca807f03b23f740858055204e03ac261805d106a00ba02ac4832549014e00490050042409481184bb0b260014000800b2232168c46a8847153e194440c88e5146e153201dd0230c1a40a40248f4f0a3e001c7df8035038a001400080531f2a002c01d85a32369014e0038009200a083c000826502be408c306902900923d3c28f8fbf006a182401090250976015c03e800500fe07649988fdd0ce2042c46a902701d60174423883104d2291200ac1c50012401436486cb002901260e28609001240141079023000e062c0bb81732636008c15a90e30c1a40a43659167002b002c9968f94802710dcb2d4009800a000400982050012409c04380ef0d7a3e54029856d2562071411a8889002a004c0049027010e3e5400080530ada4ac402580a9009201fc34582210042409400384bf009a1a14843869703860454aa29625052e343a029c0090092004c81386bd0d16088402a805300ae3d3c81186d31542148c81582e511ee407481687ad160d01560098009204e1af40778021204a1654102807d000e3efc002805522b6218489a915f038a071c7ee8015097e000400480871f2a012c052831f00fe0454a449291005e58dc210843704d2460480d40558012021c7ca804b009201fc000835100b20054034902d06b2015480e40158012) (q (ReplayFast.packedGroup 6 0x5cc319817509c213946598aa882eb05d426f88b282eb1fc4207417389ca2dda0b7c031021105ae85d80a482c717a45f5415ba2e602920acc7791e49054e3c08cb6828b0334069879f000904c60d682f320ca4784ab3880f0ee104be5c08145025e484409841478062107a0a2c77916fd050e3dc813d81861fca09cc7d5026504be5c08b51170604bc3c08b410252300c052863b09ca2de2097cb83025e209c5c0878101c62d02099d0df12b253740a287f282632d043c08b80825f02945bd862f170504b60758ba324222d0a089c68120d1029e4fc80a6808b0f24022410f8cfe073a086c6f504cd042e005939a821301046bf4105842e0faa081d34b111904063e189ec81fb1f0472740f98bbe2cd207bc12b0bca06746c196e7304503ce2a0941d117103c6091951281df449458840ed876201243cb40eb8ef22aa2074c1b52d35039e1428c9c81cb1e043bf8cc5029a39c2071c29900ca06d2070c7d12841037e1868d76807300e46b940bf873a1f3201cc0bf0efe352401c80dd89ca50e201cc0390efe352406ac82500c903260a6851a817f137c1954039817e321a004c7990fca002401c40c18f3254aa05fc7811ae502d65e682d48163155429040ad90021ffc62240a9afda4cfa053c0491015029670a822b014a54dcb228e16814b0294a9b8e16814b379c325863316fa381c27281b502c20a3c53295b480175754005405d993e323c6708b3117ed002e3de8b5b00ba1a7c4138675001619bc335820d0f86207c450843129cd002e00589090f865ccc8c2931c80171a7c41386750b56002c86c899b0d3e342c0d396ad2e65002e95485ab104e19d400587a106f21f0c3e29733014a41a460b970b005601942b240a58b56002c3e197330d3e1e843e283772552209c33a80a50aca1b444cd889f0056352a052c03100ba1a7c33a8c0303b61164a63899b0d3e19d42748143051e550202ec69f104e19d4368805d0d3e1ef41298675036e091c940882713365a94410825b01b61e84a0187c32e665c2c0158565294e36fc12c8abb0b9a3dc2049c73d0e822aa2048c7430e822f8a02ec0910d3e11940db88270cea036406680d701265a742cf85c90e26169402e92808127209c06b869f036e19d412992810b565bd44104091904e19d4858408f8ef22f9a045cd270ff1021e045856d011e2da44b68086811f2d9c3bc878105aa484459f408d90524e42045cb590efe2d9a044c4d528f9021e2728b9680e717ac58a407197b23b943208e9080df00c46a0400780a21bf2000c3dd20823d547d2903300021494003406d833a0f62034c70512d1017e19983c280bb30ac1b087c30ab501060208d5b143a01745b3863f0c522aa4ac18d6280bb01043218d5a80b7246c46783fc807320a43cc84131f3a1f9401c4055829a0b8a026c055009a0b5402cc2991015015e26f81b480ab01046ad863f1552137c282405390520192026c04d00825732026cb570892300c97b40498dce09e414882a32fc21584017404782ce0182022c14d0506435c03083b108f63772020c0410a0a0b8c020c0411ae62ba426e960280831adc26e89668077011c08781df02a100e637297b324be5e7c830976f26b2482430a827c806f1f4449a870c806b5e6c07140219dd600840198cd90ef2484477440219dda00846d487d5006633640188d55006a37fc01b814d18a600e488993a70fe60a144ab88cd011238fc22790b30cf23b840ce92cb05ea0d34775857f0ef2302201cc03319b20a6441640379dda00cc1718cd8806b00cc66c8299006633644059568804355a40108eed018600dc71f80391bfe00ec3cc8ee70fa23bac3bf8ea70fe6257c47189571232233445d803319b22b341d09115023e45cc142804126e20bd42688c53006a10b2020ceeb0fd200cc66c8acd0dce48342a0877f1d4e05341798ce909d2314c770962d033a1f342f0865a807700e46ff80311aaa1fa41e38a8d0a825bb417a86e700663364566814d19524f842748c531dc258b40ce87cd25961784c064039806615bc66c40379dd61de45e68ee8806b067477040338f023baa010c0311aa9005633f81b480171a7c4848379280500264149414800f48148804005983634c2000c001004240940049005001600cc29584bf0a5a409c81589d1000a15b42b88f95270e3d8c0f7804b002a5a048148303000d005600580330a56409c0109025000a15c47ca804b0ada00248028f5d1fba00547a780eb0ca603da003c009200a00142b6800b006614ac8138021204a15c47ca8f63265a1b2c85a4005800a00547a780330a2a001c7df8035001614ac81380eb00ba21444818021204a162c296902b001240142df85c10d7240a4109805a8067001c7df80151e9e00d40058005097e00cc3048f432bba142ca9090270b1216b481690290d7246743d4874b205500ce022803b006600e48138021204a002c01b88f7205a165c25f80151e9e0014292804920521ae47358b9f008243dc0264049807618740054045807600547a78039204e03ac0109025001600dc47b902d0b2e001c7df8035000a15b4292805d10a2240c2df86b90c3a40a201dc039204e00547a78525153900ce01c800b006e005401988f7230900e600580010b421764000800b00763e547a185a10042409401b88f7205a165c0049005000e3efc2c0921d0c32) (ReplayFast.packedGroup 6 0x42143ee8cd5294e04141ba41938152004c055949129c502a600980ab014601e403b807b0152086410f8c1f1efe524487640a981561f7400980a300f201dc03d8cd5032616a4acf8b490d6a00ac70c80a907123dfc7c0949107ca43b20c9c7dd00fa01dc03d8f99183e2324997887700521f3441286e724c5004e19f80a300ee01f40c9807b1f320c241868c1f00260c143ee882528364f2a0e0c4091f41064e05580a32ab201d42b38abf061a42140d493aa8157115c412938e8147115c412938f015607040518d8b0326484441287dd00f201f403d955b24c63fa2055c8250382025c04e80a308ae0c7c057800f000602e403a807900fa01ec05591092ab63fa419e83391fb23fd41448893116207341c341d78efe2ae2055cab5061a0ee421f84810155075601889fe839f1dfc53c41cd8efe07320e0c825038107363bc8ab883830794834413bad86019c01881c102764374340882b267a07340e786d503aa0864225811503863ddc6b441d5889643748d5898b00f201dc03d8f7f183e41849548f7d1f161c243818f850a623e220e7c0750d021b2487f41cda67a112c4c58681105601e403b807b2e9a1b445ba8251265a076c7bf8c1f143241847c58f7d0e123e14ba18f7720f50706415813b13fa094434085cd16ea429c03c807700f64cf499681db212a3dfc2d48a19266a43b209dc13b0289059692689f682774cf475d844b03823b5c2258165105604ec0e68a5f0c6a294a0e6c1c9023e1d546f041c1838205160a289c28383059409381c913961e04536416b8ef229a20b2c96f0f02264209dca7d158a296ca1488cf118e34f47a68a3480cf1064592814b02d6059409d882f089e2a1456c81cd11a2019c538909329ce26fc03c807d00ee2bfc95e891f11064b8c50f86e7175d019e2278165027620bc03c807700f61084a14842b085a287c22d83a7149620cc1fd926900ce07042579161066a3dfa0e6c13b105e01e403e891d257a539c57f4165a1ae04ee03c807d00ee059420c8aff039a264c09d8ad9257a247c44181cf14e200c42378a1f25c64f6c4df41cf80fa01e40b2841915fe04ec56c92bd123e234c0b8d42902e104ee0b28419039a264c57f807900fa01dc6898a1f2dd626fc09d81d1122e21ec2f390e922ca2bac32c94290fce1a2ca988a70827704ec0b2841915fe01e403e8221050e10640e689931a26287c48f88d328523c7c53841cd8276106431e8ad9039a18c457541cd806204ec0b2841915fe287c03b96eb000a26fc0ea8c37149629dc53841c9959e50a20b2c41902c906de3bc8b2482cb05944df81a3964a05ac0a6877f1581067e3c089f282cb05940b8c031143d05960b2816b93e61e04592416582d6059456c416b80f201dc971887b22ca50a4538816b15821dec0538b2082d72ec40a58b2482cb2c943bf84e51581052e3bc8b20828b1e0450d413b88322c3208bc16b007103d66268e39045e3b1a050c77f17d1012e0b680f521ee598408b403b822e04a407a90f715d21a1402596eb2a7e05b405080a90fce00c42f4814b027600ec0d188db0616529208bc12901ea43dc574868500965baca9f816d014202a43f380310bd23174b9481170276068c46d8c15036d045e87b868515d24d3a07ac16d0142012c3f38031025217a48d980f50dce552c1dd81172a9503d68508c22812b1b9ca594005809604a48598467000a0e5c07a8095287d03d60b6804b014202a409488292d9248f407a90e4815300c405440f581ea012c09490b308ce20a491e96c9039205142b1802f151a17a408b989e81eb012c09490b308ce20a40a292412f461e841c784b3256a5152050c04b061a2ba43f384e102da04a42f480f50d062bd405082f3214201444d595552c4a059207ac04b285603d20b2c30d29122ad421f83b9090205c207ac7e70bd2012c50190a101ea19dcb9491d1252503d6b04804baa6e00960b68129004a0184414923d05c500960c28ae9006205b4094802501ea02340258a21161e2a6c52689c12aa20e7c117845b10820a140fa404b804a03d40cf94791ac2012c1ca819f0fce04a42f48165039a51a43ff9015273e46b406d41cd8fce04a40b28161005e07349cf80db0a06188a0e6c47f060a072a025c025009603d40cf81cd02c25d720e6c129287d02363f38129105255f423786ab0d661ac4aa89015071e4e7c12a808c8097009407a816100fe067c025975c833f1f9c2f4952c81eb00943f381290bd203d400f84e516b903d60b6819f01ea01fc3f380312eae012c43a419f8fce00c42f48083270610f43ff97572a9d03d614c94a4804b00945748393033e0234bdb825f01ea51520e5d567175610fa0cfc02510521f9c2f4843d1aed0096574816d09c213940cf8261028e17542db900e8047009401181a2839300b40dbc6f5061606da0b6c4eb02520a640fa81c91f221ba40b68a8283930ed40e4807f112107261d983b10f2a04a458d41c7877e04220ddc0850aad06de3b893110ee9068e017896b02a1067e113897083234ba408440e981d227e452889f93002200c4e2829903e9062ea0086430fb506265a9951481d30624ad784df0dce1be40744189ac4e352a0c3c7cb27a50616b4d814d223500160a287e7245a00143d0939e83071fac2f941818426425a0bfc2f52b6105f608b894c82f31fa4a01417382ea))) (q (ReplayFast.packedGroup 6 0x13e1e98172802700fc027801282e3233443e807900ee50a40c940df9232233403c807d016605c4a1480de82e324644668a5b285202ca009c03102e2255c45d887d002606da0e0c07900ee26749718a34836f004450d8a4729ba06a6142946700ae34a4554863f15a9004e03a8bcd07623f44a6b846d14362c743be89ef061206dc15180131376435c0d8900b03521ba4ace8c62802701e403b92e315aa139400941b7888a00440da814d231226020d3d467131505c6536803112ae2334a1480410021052e36f876481bf4af453040b380f201f40a5404f92ae2464466803f00f201f405981710ef200c441490b30346037c0d0804f2dd6129ca14814a8343233403c807b034227dcae489fa834724640d18af70cf2075a0d1c07900fa4af432d85e715a2012c57241a1919a50a445d887d002201e403b8a23134253749718285193a296a0cfca5709ca296a0b8c77902e1064e97189a082e305c43c089ea82e301e400889571232233443e807d00ee1e044e38171006206d464e804593862764a1492e3257a272c4cb804513bd05c64ab8919117601e403e828502e2277c95e89d90efe27544148683160653744e1417182e21dfc4ea41718dce32a4138837326b220a4391414b94124af450740b3816600fa05ac2d5285229a2059c0310ef202d44ab88cd285202ca027c14d009d02ce0598bcd14d102ce03a942c807f2a540a58031039a064c5278171134a004401f80c313fe02cc0e488cf0256256453e87f302da1f4c54041938ade00fa0b8c17112ae233401f8a95006202cc2b7819282e3004401f80c300ea1fcc3e98a812d0605b4544863b14f900fe0ea8a95007e052e3c089ce807f0ef4513801100c22a5403a803f0272233c059851b039d00fe008807900f650ac0a68a4f007e06d209dc031138502ce4ff9429149d02b695e8ad481532bdc3bc8afa802354dc008406780622822031c0a714ad013e3bf8a56807f0a14a3740138ef62af2008cb25033e00445928075036e2c843bf84d115810046592878113e6052c00889bf00ce2a6403c807715fe00fc0e892c5161a08840e9811f009e2b644138012809f004403c8b2500ea01f495e891f11a61dfc0b88ac10a3629c201fcb2500f201f443d90e90f024af432d89f315b2179c0258aea802719f4b6393fd20e641c436a928f183d00460d180670276018c0d3918b104a0044577826b159218f420e89828023018c4128031002600448c5833f04d6013c41280a90c7a107401f40a9947e00e41358021015210744c340a980f201f495e94732b81028e05489c6813f271c3c18a2e809f27643c18aac807f25bc19f878312f9004600980632a2a076c0088437007e1dac876403f80fa01dc0e081db00c6004421b804f0622028c009844b00fa07940ec8805015a102481d900d091640da008c07900fa02cc027806307621f8c0d3844b00f201dc00881fb1f0207cc343840b2c320dd2008c1df00c60ec43f18e190342069c009951503b61db4a7d85fb062601d4017803f013e41ec44c84090c12004400180791e8e3fe417c8ffc83bf018c22583ce8343018c342804f1622348a027c063034e013c204807900fa01dc7fd8fa103520682027c01300c654540ed831307621f8c03a8e190eda586c027802e83b7063c03141a780c6004ca8a83c9023a27543bf89ee823b1e04082c783157902ce2048ffa81531e0452340a38026076a04ad74300d1018e00981c5015e02ec05b807500f201ec01887dd104a028caac80950152529ca7184cf020a42147f680ab086a1a8c0d38fcd023a4de405993750ad63fac32885eb0d7a1a540108add125618ac031411da10a01e403d90cb22563fac7f086bd1512278c1c18b08820b1dac15640ab80f201ec1f68fe2815302540519559002620943ee807900f602a405590ed1fca077c082811c83bf01ec03c8fe5210a1d9c996912b1f9a3f8424581db939e1e0454a411d80621a8c03c807b210a01d408e86af2b1e4cb404c8fcd01b60db47f0848b039b2a540c9c779152104762e797ed213904162048fe28157025400980a301524214aac87dd006201d410f80ab020a1aacaad8fd5213a026493097ec820b01e403d80950026028c0549085015602cc7f588191fe2087caac87dd006201d435a867b020a57a404c80db06d63f843d689ef0efa2c72082c4cd00f201ec3e6810507ca3f8a082c07b00f23fc4bf688ef1fb61d344c597430e123f9a055c0a300260254054881900f601e47f880ab0ee201e403d86ed13165d0c7f387090e023f6c7f782d11fc502ae05490852ab21aac91a40a9aab220943ee807900ee4184156876d0ed643b410f977b266a307433180990d6a3df47c58615296250cc7c24095814620943ee8013012a0ab43b594e321da1cb4bbd4095814602acaac80a90cce0e2c10c8877265e02545ef40a980ee01eca53944b042e121c2048f968147209400980a3015201f403c807b1fd2004c08290d500523fec20e916e820b004c03c807d00f643b40828fe91a4e1d54a4941058026028c055c8250153078c0f28804814720943ee807d00ee01ec7cc8c1f055a028ca5390ed10ee436c68b40a380ee01f403d8f99183e070498c401380fa01dc03d80a30156004c05481931f32307ca5394e32896597c0828029023a627c18e4193aab202a405580a30326) (q (ReplayFast.packedGroup 6 0x27ea00ac031002a019c0a24015813e019c00a8011006258c401c804b0c5e283204fc031013e019c00a88cd0006004c008807500f201ec4fd924d085a27dc1ce87e90dce327427587cd0522414a04fc06700620512033c09f00ce00542b688cd285217f40cf409f80ce2334a14801114ae1e0c17189ca80cf02a40338011002a06d400888bb050a1be4a6e84e1013e541c08e89d30c662772054c4e50029019e00188bb002a018e4058285077e0e742728045814e1e5a00ac8cd000601d400a804500c62ab403380c914b5019ea14806680c7005403e807912324af402288cd000601d4373803100c6053427480a880c700c40018a05156250a403140ad829a0a8c01880030dce01d4054c0c90162037a022c045015602a403bc78100622af4147829f00fa01e448c92bd00061b9c43e807500ee2bec50d855917fe4b8c56d95e5137502ae4ec878115a902a64ea813b014701f403c8919257a277c466887d000601dca1492e313960f244cb40459232233443e801100f201f403b81b5006201143c08ad50f020044027c057007f18fc554401592be238c008856d002a00fc0da807d00f2246495e88cd117621f40098077050a1e0c4ef803113865374a1492e3078a271c4e592c3132d00fe2b6804f050a00fa027c1b5002100fe2b688cd117621f4001803f0062013ca6e9429038250ac511404f92322334001801300ea01ec4fb80b320a201244fd403f8ada00fc018804792322334001807500f201ec05986e705460a440768bff13f610b43f480be807f15b446694290efe000c03a80ed14d900562b688cd1176000c0088075036a0a143c189d900622824a6e9429146a03b452d40038022004c244806100f201ec018800312ae233400a845b08fa02d43bc842b14d9005600a898b0006255c49e88cd10fa00c400880130912018401f80b50ef2011c3c2877d0ef63ffc4f78abd104e013a01fc00312ae2464466887d002600fc3c0877913d611240d191eb160a4b143bf89b7029a2ae201fc03100262c743be803f13de11243bd96a3157a013e0a696ca808f01f403d814a802b000c4ab80150022004c2448061009e028c1d89323015602a402389910ef22632054c0ad0762547405e831710021d7401498531145011e0088013091201841d893230bc2246403c807d008e1a2c332865d0151011e0088013091201841d8932300ea2464466887d006205e405781b12a2a062467c803f008e02ca057c01300f25b2c3bc82d5136e03c458240ad8762546c0c7844310024a3c45140a380220494009848900c201f403d80a3264654aca33874b053e0a3cbbe90351ed23fba055d3230dca1fa406c87a5057a1cc4a4a88230e921ca2051c0a30e96465a051c0110026122403083b5024a01d403e807b01460f9ca33874b2a76503c263903481470044092807b0145013e0088013091201843f48031024a1fc403d847d0906013c991989b198e028e3a59032809f0044009848900c211f401880a301be17c402740a3802201d4ad18c9c809f05cc00840479232233443e801100261224030807900fa01dca14877915a229a495e92e325e62bdc0d889b6807f0044009848900c201e403e807715aa2c7450d877d257a4b8ca1489ef15f626ec53681b125e5005600881730022004c2448046801f39ec3bc8b8a80070044009848900c204f43e88173131600540078003076242f400880e9156e55ca007c7f105420cda001c003038601e403e807700f63dfc0d28fe88007070ca27803f0022004c2448061027a1f444c5817307ba013c18c86f100064324a4894b080070c7c0078003017201e403e8fd91fbe4f64157404f8022004c2448061027a1f444c581730fa602bc05d80b7017201e403e80d909061e9495d804f1fbe14d430e9000807f0044009848900c204f43e8898b02e600fc139944f2cc644f4bbe833d01b2070c60f804fa192526ca58403f83860044092807900f63f8c16e8fee802b0044009848900c205cc03a800b24ba1214a298681268a06fc00a913f0155004e0098011035200c40098a1b002200fc0278afb014601d403c807b28de29b42228f1d2226291a051c0311436004403c807d018620b45238285053227bca6e878311722af487484e50159004e008801301461fcc3a1873d131608940b5878113a505ae009801101461fcc39e898b024a1bb403a8d4b02fa138426f816b0efe2aba0b5c0a30026004409e803f0c6e18bc314897f09620082051c011007e1fc43ea87d11316028c07080312f4e0642070c03113ed028e00887d113161f4c3ea803f0146038451c8a2308de49043cc87791485038605180110fa2262c01f942f007e05ac00887d12f4e262a051c07900f651bc14280110fa2069a027c011007e01d4051844501c220cc0278b09131618bca3386e515ce0a3c14f863b1186136c56a404f8022013c0708a470faa00fc0518445002620cc58487f30c76024c2708ad481c3004400981b701c2262a0dbc0a3007e2e3c01f80a3088a20cc0db81c9888a20a4b6441b780221fc4a239467051e01d414f84d5026755145d940a3802200fc01887f10146042441480e30f02270a051c04f002200fc41480e301461f540db8a6d285204cc46741b7802600fc00887f3024a1cf4004898a83271e044e3404f8022030c009803f009e5e9c3f987d11315) (ReplayFast.packedGroup 6 0x3434b7488052986054417689db07a204d42af8813102e4714b7684ad18e60cea096c1c90cee42cc2728ccf10525b3c3ac8c9d08360a3c59b410582b600e207cc6450c723b92078cbe501f203c4171822881e32f9414c80f91d621d5496980f081f3139476c80f91e0218ec31c82292b5e2a7207cc0f91002300a07cc06517c903c63bd8f0881c3313c16340df8dce037a06ac0d51c8a29fc0188d250ef21dfc3c08e431c6632b4373814d09d215bc61480b11bb238f41d0819d01c2391c05a895712aa22ec46680ab077e4b2c5a2828505ea04a43a240e1a452035672292ab1c8a038405c80d51c8d02e66c481051c821f640788e251c8a1cfc53f80610fe6255c46680f9006234941cf86e70172444c3bf828500aa038c02c8e33185220046ec80b10e8a05fc71e411d88961dca082ce45044a0382078c0f11c8e03e49088dd081f3038472240f180fa137c22340ed85a6065a070c7811959037e224830d16be09e406494e906e902fe8b98440816b02d40b985ed01be209c09e80b5017e05cc3e887d308521d440708bbd1db2095c31f8a9d13fa241a070c0b5027a02fc3e887d30efe139475840df827a02d43e887d301be3c045b7863b09c23b6206fc0b5018317b40b940bf8fa61fc45248b2b1e0a13843228a9c816b02d457480b501d213940b6816701772d345b140b5816a02ea05ec645004102ee09e87d10176059c21140bb814202ca05cc2a3016f13a40da40b5844a02ce05980b5172a27146248cce816b1fc405a40b38fe202cc05ac0e9082a2e2a059c13d0fa21f3c35b8a4900164d14413850901661e0466d8ca513d203dcb418bf2816700c409e87d1191102be20b80f8802b20a43f384452afa3dbc2378b8f2a2a405435981bd29e2005200ccb8f1881000e001801880031ebc26a800113a2138cb169323023254ea000c7490dca532c37287ed09fa1f7c00089f9128100063a4952b0e56137c295852f05de2a4c2298c71000102b612c8db3299a168c5d440aba2ca43a40ce83d7259502a6789878119d501e667c8d030c0d006e00d80791e4e56bc55440a7888a11bc661407980f23afc3c181b5053233ca03cc4df1551006e00d807901420b8c03e8e8d0c76139473a40a1904e038a03cc0791d22006cb78807902b1006e00d8079013d006e3c0801a80f71fa41d8847d00f6063ca44844280f7436c1b987cd25920464154401b814201ec65d801b024a1cf467784df0fca1e64696401b80ae0a1405389e122261fcc64d89570fd20ec423e88bb078a02a45a591bb02be006a054c12709c2335a053c7d50fa61f443498c9b19c633bc23e93fb17421884a0895152911028603c924f0142015c04f40a3af6e11bc41484e11f5a137c34486c504b61cbc41040a1811e33c204fc78119e9023e14786e708c6137c0ab407b806201ec69b407d8532015a03dc77f09be351a03cc0792b5e20943ee87550fee5c4c09686311d1901e641295af23962a7203ac6a30ac5019e1478cd0809f26a449b8327202d01367928c7d1c3e5aec78840498efe3b02023c2312226141201fd5af028d00560df81bd003a072a009cbe9011e0fa400a8bd90062021c01f812f00262cf403684e5178500fe5f489950192350a00ac01509ca0fa200ac00b17c22f0c3128bcf0be21aac0508bb513ce36e2009c14d1aa500463c0810880070044001801512ae004c09e87d10182262a009c01512ae000c008803f002601243ea87f30e761cf43a1898b008e3f4cbd589d30a02138426f87a319c90126009803f000601640c940478f02004e5238011002a255c009898b0faa1fcc00180932de2137c08289ee80270044009801512ae1f543f9873b007e2314001807500621e64891804d054e0accab7845b28ce0a7c54684c102721cd4805887f2d9500fe01f8a6d002200fc511801512ae1f543f9873b00061cf44c5822527f100fe00a8957118a000c0088013007e1f54b3987f3054e1cec02380312246286c39e898a808f01ec0088013007e414409c88ce807f00544ab8003002201e403d803113ee51bc142803f0fe61f4c3e88a3913162e5451f864500ae28aa01fc03113ee01ec03c946f050a20b400840158062000c0238285007e202c466801300f2012400a816513f500560248047050a005446680112852288c3ea882d0fe501260238285009e00fc00a88cd002204f43e980492852296c0258a5e8093000c50487951419011e00a8011009222ec023807d013e019c001803f0dce029c26d8738813f2824a6e8a3480cf00fc00180672856019c01f800300ea146a03ec03f0ade000a033c0150022012603388cd1176004c03c809e808f00fc2fe804f009202b4023404980fa01e448c92bd0bfa00fc45d800301be02cc2b794dd1475011e0278003007e012437382a30522011c22b84a70cf6303c40688092dda2a34155833d0cce01deb0d81fa80cf019c09e4049809e00fc00180750091011e02785fd007e05c402381a0809f17f401f8003002201d440581b509a2037a01fc011015e00c401f80a90f021e0c0558077009d00fe05780ab050a00c400881b5007e028c4e1403f80220a1402b8781007d02be0088c9d050a00c405487810f06139455e40a9802a22ec00889c329ba0efc0a189c6813f027c926942901c1027e4fd94dd1445019e46688bb00f201ec3dc842d077e)))) (q (q (ReplayFast.packedGroup 6 0x28401a80b512ae22ec1e280370256111a01bc031014206d41428035016a255c45d83bf0f760f14006882700ea11f440e878507624d1406180c1192a311c01b82a7237500d60508145006a00fc31481510f462f9201fc0a1088d00d605081b5028a27e44138075001a1d7c14294e1001249743529185172a1034240972501b600d486781030e7604f42e9803f057d00d60058009014200c40a2863f0036209c03a800d0ebe1a94206925d0902190ca4480350fe2036c0458155028e024c0958fab1f92194c7e2409389522ca2045c63f0c22298c554407580ea209c050925d036a0a14018800900a223044af80b3043649ea03ac0a1001606d403a81250e7646640618285088e08c4047808a80eb06d41428031008a255c05a80a6808b06d414288bb00a1005e0648044801b003403a80a1002e00c4049850480eb00c43ee801700ea024e00b800d01261f74413803100ca3302049c7e701e2025200bc0950fce005c04980f189be06e2053d1130461024e00b80a7012a1fa43f287e7012618a407896f102a306d4142823122261cf4acc4093836a0a1414c82310117444c049862901e1005e05381592de61f74006800b02a21f9c77f8095104e1f1400b8113008a055c0958601121a2304b5a8df90efe388200bc7e902a2029c006800b02b2581cb7995790fce1f7477f80950062022caf092771482055c095801700ba2cc4bb041598fba054414c814e82af16f4633415189be003441380650fce1f74054800d104e01943ee80950c4e5dca0a5c09f1e4d029e3f480a7028b002403040a7812a1f743f387c1014e3c4c0a28ed30c4e2aa43ab94570f06341a0a2c7dd0fce3c4c04a84df0c4e2aa209fc82700c9029e0068781014e1de441387dd00ca341204ac7dd027e3bdc04a878119c104fe04a813f088d050e3f9895f11c6255c4668a731b5e337c6ce8e02827f1f743f2813f006202543f487e702760a1402b8a7a827f137c09ece7901261d0c777413b820600460088c848207444c6d780fd8f02325a04ac00d104e038c3ee800d104e3bdc0328094814f1f74b4d40338c4a3c42006c00d05321f743f394470f82267a006c00d0fba1f9c6659446801b1f9c3ee8b2b00620034a2387e90fca369402b828522261cf403e80f119ca18a43178032813722f414e40958efe3ab203ac1090efe353a027c095151900664d4804f06423e6a004c82901c60022007c03100e9002605380090136003c0b384e50315003e04d8019014e066c051800e81a33084a9340bf8f9a55042fa802e814720a482f867f29d61a9492e84972a69003e053800909be1394007409b801205ca00cc009014e395405180191052111423795311ede040c40e4009979a27e40538e55014600644148009088a11bc58f9531103a040c86683b9017e026c20b88f7030d02fe0538bcb08de028c00c8829271a12aa004c6e7014e028c05f8c9d09be20a44fc8009103a206c3b796ed08ea11dc2d485770af64184b7a849308be1b6cab94009814e02fc26f8c9d13f200245c58bd31709002601880a7017e137c64e80090f02320431f8c84801302fc41680a71caa002437384df193a033c05b86fd0146006441480d101fa1e045f8863f17dd03f63f98957117643ccb6887810f3e1b9c0538e550062028c27d800917762e444148019107a335c5a38cb71946105c121819d13ca152c137836281a31e046488c9717da03dc64d40cf8faa1f44aba863f1b2d02fe14780a70dce118c2a989f90146033c0688bdb0dce02fc23140d1814e2e24067c0a7019e2eec4fc85f52a75033e37380a30062034205fc01901460c6cb7680a709be20a42bb857b017e1aa49a6872e814f028c00c8829006206d405380cf199e1b9c231917b01a32e6c3e640cf81fa177c0608473014620a406780d101c103f66678019036a029c09f80a300621b9c23190e5179a1a8a053c1b5014620a423797f12a62207405380fd2a2a1d7c255824f030103f60da80a7014620a4237881d2a625fc422280190206433486883b91f5a5d7c34440a7814620a4237881d025e54c4bf884450032029c35490150206036c7b7825b0955028e09e813b036a028c3e080fd004e00ac0a284db1a96333c2318a9705ba0b640a140fd827a04ec0da87e70032051407e90e502e503f609d81b5003220a49ac966304e6349c23a80fc828b20a4222846f2aad050e41484ad14aa205c36a413d814609643f387e9048e05da09dc0a30fd21f9c09d824704b205da09dc829014619fc09d86a90da904ee26f80a30fe21fa4414905f300a04ec27287e7027a1c4c1c88fb71ee104f641493e2827719fc414847508ee205caf5413581ae1c92051c0a3026a04ec00c81b5027e581a09dc7e7171102fe27287f1288d028e09a89f902761f1486687e70c262a343cf80bf00321f0c255841701461e3cae240bfaa7a2be405f8dc6827704ec72a81b5026a1f0400c8463027e1304872413b905204d422888050f8a43340ee84aa826b1f9c0b9412f903e16c440e40fd81fa2082067c0cf279502fe20b80bf2f6e54f205fc417238a2be2028c0bf0a090066414803100a20f4c5c783a50d5652dc00c81b51fe62e6c08340199caa0062028c00b00a21fc4a2384df025b22f43bf8b2a80a3327433b88291f5a01440968677083617ac005882900624bc427284db0df2) (q (ReplayFast.packedGroup 6 0xda022c0110083139400140378efe32d200ccc9d000500460378aa90022039461f401181d63a843738011084207145548aab0f02331400c877f1ce213a40584019955203ac75080111d2201b473f84e5264900466f68aa925d62aa455587790efe3a840648e70800700440a280b512be238c00780030012006401080d5006e1de462b822f276e337403e8e7a806f3bcc3be8cdf00fa2e2a00cc003002200640088145000618ec0b9804501d2339a00cc14502e603a4a464011800600c400c80b512ae004401b804109be2e1c0b39576808322ec0da82850532014201bc6e7006a00644fc80030fe2003423e83b10ade1f3401b81b502020a3c60683ef00f6511a01bc00d00320ec423e80030fe2137c01b91bb28fd00de3738035003227e400182b107de2e1a008c6e7006a00644fc800d00220a140da8c9309b21f3401b810d023200ba01bc00f00220a140da86e709b200644fc80350082038c14580b1100200bc3a2943d060e04d40b480da8023000c00c87f10062011c01b801100fa50e201bc0b512ae22ec8b980372c89011e0078019016a255c45d87f1000600c42b78011078a111c64a8167170d006600c89f90dce000c3f8800d0062011c14c84630d4654ec02b86e72e46511a02bc04705320064007800300121fc426f808f1bde04b2023c0030dce00d400c89f9001e00243f8800d006206d402b944717165d5c5d2972315ea00bc3c087b312e500de02b84df2de200da00fc2db05ce1bf200cc04706265bb43cf89f9001a0edc06f920d005a00a400f80030dce01d4083828f2a06352c05f9235059a0b4400c897280eb011c189800d0dce55ac138828f0369011e373800d13f2011c9068075000e1304b2e947d2a8a06cc0454075808e27e4373800d00ea00d4a3e802b1aa101d63ab87f10006511a023c7f10006011ca238047061a1fc400184df19ca1e0c04d404793f21b9c00680470eae001c0444047861a000c5804035853e02da007c04709be011c3438035028a01d40078003001a26ac03b4093876e348203bc68708961b9c83284e909b204744078a8d17ba15f403b408baed61f32040c4d9005d011e01a8003028a06d414289f9010200ac6a586fb097e5eac02280468103003401a8145001e06d44fc86e7053e54ecaa2964280eb01d4040829f036902062748075801e00d40a2800d0126022c01a81450102003c0d681b1001a54ec8cd84392c0d011e01a8003001e01d40188aa9008e1cf409e863b1d25022e007803501160512049c1ad0102112c09883130872466c017408b8102112c0da813109b20c4c21b900a80eb50ac0a2400f801e1fc40018035028a27e403a82e115ea352ca234075806a003c02a814513f21b9c0da84630ac254ec98986ab0fe2000c67287811655003e02a8031000600d4007873b01161fcc03a828500ae2c02045c0030e9636aa03ac7f112ae22ec082863b0275003e0018035028a27e43738031001e1fc400692d32eae4d6487284df288e5c8ca9d400f806a051400680d90f422a2c37396ed151a0c3c18d800f09d25c8c0dd403580ea00d40c78313089654740d694f70762003404598570369022ea7b8cb880eb000c03a814d0116024c02b8af2812700c403a80b512ae000c1428035029a024c020408b806a01d40a680410062000c05a895711760254142808a812b015ca464041977600c400489f90dce000c05a895f11c6255c46688bb001a008406a80950082337c701917321760ca41978285023e486cabf84910dfa02dc22d8bc1044258b48dd840701d90256001802100621b9c05a8957117602543c08c8522e60a1450a86fc812b1e0465140939176022e31d810480eb06d40188285016a255c45d805500a100d602a8034808b18fc05e403581a2000e0019045006900fe34095d8806b00d401f80030d0257840049354806b00fc0a2800b008a01d401a808f170901d603a80090062011401f87f1011602e42238781192e328c642845d0272237c24687b10276137c0a1408b8c521dfc3c080f1199101d601f87d30faa3262022d5e1000500fe0018827001602d44ab8919007e4d14a60844b2a3a1a2c0cc80450f0201d432b90f90bca3b7203ac03f268a000c225951d104e5304345800b016a255c48c8199008a1e0400d8ee30c4e3bf2022c0450036335c3138ce2808b53e432b403f8062000c340803f008a2714a298174808b27e43a880cb0ba24d1a01fc0b5008a255a01ec1b5006f0a14028403580ae2e12001c0370142000c5398003006e2e12001c0310012028401a8003268a11646014003806e000c01e925d170900f60a28037155200d4413905f001202840188459007e00343af86e709f6043c4fc867f0fe2120421780db2ba20bccb768b9110321b5c12b80fb028e254c79f4003806a0514413905f001202840188459007e000c01e403faf6610bc39a403d8016006c31f800b01421e0466b4003806e00c4050800302a6179401e873d2b7a366c5988d3a807b033c3f989570f0222ec569403789be00d2001c009014200c4413803520be11640a286e713f2003428a8743019e00dc05b84d92a8a1f342f0863f0fe6255c45d803101421fc45b080fd02761e04879839f007a2fc466d89d7129e048437186e1277e000a01bc0310e8602843f882850c7e04ea01ac03501422e6201ac1b5050a) (ReplayFast.packedGroup 6 0xc633400b8006316a002c003004a398c0058f2d000a387c0358ef5005a0054019402d8006009473180051c3e11bc414806b001a04bc0168225069500b600180251cc6001470f806b1dea002c7968009011a00ca002c003004a398c01a802d000a446a016c003006a1f9c0128e63105200c416a800918fa3bd40168003008200947318f172d350106001911a806b000c79b80030082000c0058f2d00663bd2005c003004a398c414803105aa002463e800b001e01bc039801302460f1445c90e9006a2ba433e80711c3e013493596a880e3000c0384035800601cc00980251cc63bd401a862b1c3e558c7884073800600947318b2301c22d3c0578073195d01be00180251cc62c8c03780e1169e02bc0088f1100e6189c77a407389ca01da037c003004a398c009806f1c3e11148c4969a80df000c01882d5001231f4091800b001e0094731819d217600d445c88bf0cfa459444090b3259634640e94025800601bc79680251dea5a6c26f945880e3209c79b877f00e23b42012c00300de3cb403980251e223cdc3bf8ed109ba00f2039c00329d901be001882700de5a6c00180719916446a037c00300de3cb4413911b00ca5a6a037c0031c3e00c416a800918fa08bc0358ef5001a5ad494e92150c4a22ec00781991e222374a0286ab1bd2123a035c0031e6e01063bf84e51da100f63168010806f000cb4d40358006002c007882700620b540048c7d006a3bd2004c1850007010401b80090762000c0da828f053e53dc3f490530df21f32004c009000500de00180370013138400440378006139405a8957117600dc01e4069a626003a033c5eb001d01861d887cc807b00c401e405586265a42029c7cd16be09e4b2b844904f20c34a74404f94de003a024c66b001d01169fa800e8087189c0084035801a03da016c0f7001d00ae19884612901009e09598228033002c00740098032002414c802709ca02ea004c009005a01144fc80350032136c8bf82990dce5d7c015889700d6007c01380110c8a18cc0ae826302c204544f28c5e805b0a3c00c402780320a3c00c803500860124013944909ca031c06989f90bb253340304027805a009c66840498cfa006401a93572fb603fc9e0403589ca00d400c80310022192c0438049050a0a6405340498022192c024804513f200d43a1809109b6139c4a08ab7022226c2024c0190532139401a80ba808b1394022403589ca00d2022d30b003100d6004806113f201142ea80190df6136c37c8035002225146cc80491a1a03149d44049a15a1c9c2d38a8c808b006401a804500c227e403340458cfa006426d88ab22c6066c09b402b805627e426d84eb2c4a006437d8ac680570154a6d401b87961572003c679001d00060078001000e157c3cf8a8c800f006c4fc8d4b216e006c2708003045200343ff86e7000e27e401485f9181a523c08d91cf280a19b4905880d00d1006e00d807300561ffc3738007008a11542ff4045a5a6524c85088072dd900ae00d80730ffe00a4869802b0cd64744336402badde006c869802b13f22004373800700520ffc0398011216e1ffc9698829104e203440888090d561dc43b782f7181a586c5e3976f20c258b4ac980cb2106534402789e5045231dc60980451801006e373800725a627e4654827104e62ffc40689e68003003c00082250dce2004024801b09b6001c3ff92d313f2540ca9d8053056e01bc84f97aa80df1facb0d8b1080a727e409940498dce001c96989f909b2156415b950305ee2ffc50b401b8dce2a5c9d44001801e1b9c00392d313f21354000950328ae5eac5ff80310092006c93e404997fe5ee4891870f2a8a418200dd5451735003ea9b8049003601546788049006a27e400d800f193a0a3c15d801a809301c4793801b029a027a00dc053003601bc75d8049029501be029882700de0124793877f00ca3b0200dc0490036004c5eb807516961de49088bd480eb006c3c08bd68093000c272804900a6006c0da82a3052201d43bf8afd19a22f5a03ac01b00a62eb455980468093139403a89a68037012400d40719d821dfc793404980de192c793807109ca0122038c17b00de1454001807080df014c41587dd25f5014e029803100de01e403d8e531ad631b4707822f2a6e3c9c31d8ee301ce0e848b98841118211744af80b51b8501ee03c801b0c8a54dc3bf8ec109ca03e203cc06f1e3201e45e89179272a0a6400c8f1a80f3014c7288031007231a405280791b7a048c36c811707062304676895f0efe02d475c8f1b104a063203cc45d25722f4400d8045272a3c6a037d53700f2014c0378061045901e603780791e4e3c6431d80591dc633cc27288d880f3006c03c8dbd0c8a371203cc01b00f200c46b68645007101e600d804500b2027a022c0030e860112037c06f00f254dc793407980de11f491487791e4a314404f406f800601bc2b7816d02e501be00d806f0c8a3c62037c01b0f0219146764053883200240298f270ef22f34792405380de002420c8053013d01de20b80ac80a71064004806f00a6012203ac781029101be20c8f2700de01d40da82851b86444c39d81252dde269a03ac4e509be3b8c31f801080df00c46b5405780063bda028c51f0021011e33e8078802354dc008404581ce444a01bc00305323272008c011155201140da82990f02))) (q (q (ReplayFast.packedGroup 6 0xe8401180af018200dc0e383c1050a047c96984e1003601143d18085021a0362022c03d0125005e0378093006e1b9c06080d1038a027c03380cf09d642cc03f80e1002e013426d821101360d5422e8199091e0114470868b125e138406186c0802f1b9c00b804b04f101be3bf805700c3008c057805d8126138401e4053905207141d085fd2d6a003445c803701ee43a48b290b30032014c049862500ba02bc3bf808e80bb1b9c2108031012252cc21380e70c4611940758b9b2411015600390b2809703ecaa2402b8002012c08c8023018e01cc03c805501420174015806a80bb01cc02e80b31006514a02ecc03018901562228055105e417c0604055809601ac01180c109be020a025c78101da008c08c80cb00de012c06086e700c2178402e83c5050a4b4c02a8cfe80bb008c4d180748097012c02e80230f020304034c4df2c65017602e878100de514a02ec67f003d012e08c83bd0046012c034878100b9012e073957c80770d342be87748047008c01d93a3009500ee272802300760302025c04b0181008e01189af09c21f84044809702c6104483a40978eaa03ba011c9af09ca13843f0841901121d3ca0d87470dca060c400882b01de13ac37e8aa500463432044d22909ca05b4060408788ae4d4c0358009010e012c00e8056810f115c9a98b2b00120c2c0599686810b58c405984e5011201e401a8019033a4ff400c867d0f861f1c67c85ef02162dcc60e90010a8a4db400240538ffe4ea47ce8fd30a821a2c07c80850caa00ca028c6e700a65324405401f804a00c406080370072021c17a830d009a007c02880c901161dfc03e809580da027a045c07900da015a028c031006e003401c80c10ffe041c08a805108b6207c07396f1288d0146482812b01be1dfc04f401f8062030401b8087061a013417a8039004a200c067804b2d46022c27092d300364a4406185d50dce04540ce8ffd2006007c0288f4a81170094142946f033a0452043c0c1004a200c14c834d068e0e5495840858caa19640ce800a804b0374343803700fe0094b76920d0f3e1bfa03fc08b0efe0282012c687018200dc18382f50002013406881c500620094342800d010a1a0406e87ff012a116c097808700ae01ac31e8013293a01fc142833d28de06640f9811f1399021e34380370d0a1a0404281c50062009406082f50002013404a845b060e03443bf809f010e18f4009829900ff1a1400687ff025e527440f80dd1006273408f807f069e07cc10c93aa80ff1a1400687ff025e548c03f404d8236013204ac685001a037434388032436233c46888cd21be247446e9173091a0a141be834f012e025404f877f00ad02563ff86550a822a34a91872e8127021c3bf806a810b1a2c34080dd0d0a1a1c3ff800d1036021404f80b5010e02243468781011e025401b86e70f3e1bfc906810906165c8c52240858d0a1a04343877f018200dc02b806b003b5bc40844001820a112c9a99515000203d406e8093100a026406680851a3e0072066c0dd01ea112c069810310225b7a04cc0f101f6040a000c10508964d4ca8a80d10182419404c880f10225bb45468313262e000204cc44b26a65454066843b06260262066c3b701331364274900a810704240719632800304a40068001020a112c9a9951506260c44041803125521db4411881b090210cc3ff87cd1c3203342a980db013207e40fd949d2a6503366eb8d1f2146586cabd40698bca049200ec11d005e20440344001820a112c9a995152f660c4c3cc93a90dda04a40069483019a131c00e874b1bae448c39b80dd05860004402401d898e54543768a3d09be427ca3e801d128104a608284e501810496071807480ff01fcb3b4105a856002206bc75728ad034e07a80dd0209033606b80cd01a6329a090c0ab1171046e3bf8034823300c401c411580fa1dfc03c411180d6413405741018202001c56d8103009200a4bb240618fde0182087c82728063cec006400f8122039c00740118c820042086c4f10021042631c8010820f1944344400f8cda003a082c66f001d040e338800e8203156400740ff8abe003a07ec1ab001d03ee2b0800e81f3197c00740f58362003a078c5f7001d037633d800e819f19dc00740c98cea003a048c5f1001d005e4fc801680ef27e4064403982121dfc04884e502121dfc04880cf007204a460181090efe024406781912de2037201cc10900ee1dfc04880cf287604fc01c4025804a0424067877f029a0242076c779000903ae264924a81cf1aac00740e5835e003a015c22f0055000e00197c481c7000c6c940a9800602a2009c0030025038600180f480bb000c02e40df800608fa06cc003045103460019808819f000c66040cb8006320a063c00328c9031600181f08187000c2db40c18006053a05fc00317f502f600191e68177000c92a40b98006065205bc003300d02d60018ac28167000c59340b180063b7a057c0031e2502b60018e0c814f000c78340a18006399204fc0031d59026e0018da2812b000c66940918006353a047c0031d6d022e0018e388113000c769408780063b1a03ec003189901ee0018c7480f3000c63f40778006357203ac00319c101ce0018d0680e3000c67d406f800627d2035c0031e5d01360018df8806b000c710403380063812016c0031ba900960018c06802b) (ReplayFast.packedGroup 5 0xc08b40158022001c948800e8027004433f80d128a5002e00880250016006c00985df0336028a009c029004a002c00d8019104e005c00680ad016203dc00a400b804a209c00b80110016322c01580a8801700c401480bb004a006400b8013001a002c0088031005e02b45d28c02805f004433f8019104e00c407b8015174a47aa005c03301aa499c0054029804a005c413801120d60344b4180a8804b0a6c008402381ce013a00fc14d0021006e5e58010802f18247b884df002300dc060801100b20132008c01b018200c401c80250efe004485980dd019e01e40298056802300943bf803100720e84210803701821b9c00d80470032024c068807f00960f0445d88dd002e007c01782210026123c05f803d00ae189400880e9015d007e00b803100720e8402583c11172459400f80250efe006c00c8093006e030406880290092015c0118141008a02ba024c45708421b9c2fe8625001a02bcb0d809101ce003c024819901fa296407d92cb052e53ca00bc031003e00943bf801b0032024c01c8079017a005c90a86250332003c057404b8062007c012877f0036006406080370072034408f804b005201e409580168053115c014404b804a1dfc01b80c10dce006c02380310072034401e8057018e049c0178012808f03fc2e3403d804a1dfc00d801900c100be124823d293a1cbc54540298d2e606c0fe80e501fa1cbc04e8a8d15e203ec01740258036006404980370dce030406b8025013e008c01e808e804b00dc37380c10036006406b81090125006e01b80310072006c3bf802500fa01440268095006200e400d877f00a201341d0802500fa030401b80d10046023c2f380ab009622e441384e10cfa0f0408f81230026011c62a802915e21cbc12b867d00465b1c44e8b65154d01460608059006d012e00d877f00460174047402580361dfc012809f0046012c04740258182115c9a98093003a00da00dc051117e242c00d8057006200e403180c108ae4d4c049863d002600dc082804d0742437c02d819900ce047c14c802480cf09ec02b406380a222fc485801b00ae179401880df0c01014600d8057001a030401b80310072018c413811300f20144036804c80c7024c00d8057006e1b9c06080d70211009601b80c100c61ffc25b802480c71b9c83481f70c8e08f4043872f0ee1006e01b80c1006200e400d8063009a067403c80b926a60182031c0230dce09e422480630a825a8c45c90e90221006e01180af0bce00dc37380c1006200e4025801b04f203cc031404b81821a1422b91eb00b9011631880128037013401180af0bce00dc018803900f204840188039009a)) (q (ReplayFast.packedGroup 4 0xd40ce929d1b06009c11080bd0d16116c08740078006015c0068b6b00d6137c0844005800a003400180090002031c03c8007002600d45b580bd001e002c0cc96dd002d004e2108014801b000c00080050056010401a86e70116004a004c003000201e402b8005006200e406f8009005601cc02080350dce0e8400985e5033a02ac43d88b900be074a004c0310072000c000807900ae001400680551052002c04680f70069000672a8003000a00040b7803f0015000608c80030142000c00083a1029a001402b80730012008c005801b077e22ec86f88dd00b6006419298028033000c00083a1000a0534039800b00360efc45c916520a200b4074801880370cbc1948845002f059c0164001800200d2002c00300ae006c057400380061adc00e8b71016e1de4002801f003a005c27480810ef20014373844c803b007c0018779000a1dfc00e809e802f005c4008064803f1e0400180c10d6e01a2001c7810006007c060807100ea00c401c800b104e00fc12680a913fa010a009c0910201000e0018119004200ac00940218f02030403a80a90037137c02140038006046200bc6e705220c2c01d4003802204fc3bc8005002201dc00983bd0042029c00180170bc6268a009c0110ef200140118013004201ec03680a4803301ac0848056802f) (ReplayFast.packedGroup 0 0x54dc00084e500210006008811900060024000807900ae031c00285e5000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok44213 : (runProg 6 (evenMask 217) (s44213,get4 s44213 0) p44213).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H4_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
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
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z532 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z696 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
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
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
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
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1080 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1086 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1320 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1641 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1642 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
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
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1826 := (m.upC 35 0 [34, 43, 51] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1838 := (m.upC 35 0 [43, 51, 3] (by decide))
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
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z1927 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1934 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1940 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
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
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2077 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2197 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2255 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2384 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2422 := (m.lowC 46 0 [47, 44, 42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2424 := (m.lowC 46 0 [47, 44, 42, 62, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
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
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2666 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2726 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2729 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2772 := (m.sepC 53 (by decide))
  have Z2774 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2786 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2787 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2890 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2891 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2894 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3181 := (m.upC 61 0 [60, 53] (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3730 := (m.bitC 43 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3918 := (m.poolC true [28] [2, 4] 0 1 (by decide))
  have Z3934 := (m.poolC true [41] [2, 4] 0 1 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4000 := (m.poolC true [11, 31] [4] 0 1 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4007 := (m.poolC true [11, 37] [4] 0 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4019 := (m.poolC true [11, 44] [4] 0 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4196 := (m.poolC true [21, 26] [4] 0 1 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4320 := (m.poolC true [26, 31] [4] 0 1 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4436 := (m.poolC true [31, 42] [4] 0 1 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4444 := (m.poolC true [31, 47] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4452 := (m.poolC true [31, 50] [4] 0 1 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4519 := (m.poolC true [37, 42] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4536 := (m.poolC true [37, 50] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4632 := (m.poolC true [44, 50] [4] 0 1 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4661 := (m.poolC true [47, 55] [2] 0 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4696 := (m.poolC true [50, 52] [4] 0 1 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4819 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 12, 15] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 12, 51] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [9, 12, 15] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [12, 15, 20] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [12, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h46 h54 h64 h75 h84 h98 h108 h114 h120 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := posOk (f:=f) (i:=114) ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mpr h114)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u11 := (R u75 Z493 75)
  have u20 := (R u84 Z970 84)
  have u34 := (R u98 Z1712 98)
  have u50 := (R u114 Z2560 114)
  have u118 := (R u54 Z2772 54)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u54 Z3181 54) 62)
  have u58 := (R u62 (R u54 Z3188 54) 62)
  have u63 := (R u127 Z3211 127)
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u122 := (R u126 (R u121 (R u114 Z2996 114) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s44213 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u126 Z3203 126),Z7377,(R u1 Z3 1)⟩,⟨(R u7 Z707 7),Z4264,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u84 Z1425 84),Z4947,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R (R Z2161 u34 34) u46 46) u58 58),Z5547,(R (R (R Z2161 u34 34) u46 46) u58 58),(R (R (R Z2161 u34 34) u46 46) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3456,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z856 65),Z4435,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u127 Z1595 127),Z5196,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u126 Z2390 126),Z5672,(R u126 Z2390 126),(R u126 Z2390 126)⟩⟩,⟨⟨(R u71 Z368 71),Z3694,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1049,Z4644,Z1049,Z1049⟩,⟨Z1799,Z5305,Z1799,Z1799⟩,⟨Z2619,Z5797,Z2619,Z2619⟩⟩,⟨⟨(R u44 Z561 44),Z4012,(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1191,(R Z4823 u120 120),Z1191,Z1191⟩,⟨(R u98 Z1961 98),Z5419,(R u98 Z1961 98),(R u98 Z1961 98)⟩,⟨(R u62 (R u54 Z2787 54) 62),(R Z6922 u28 28),(R u62 (R u54 Z2787 54) 62),(R u62 (R u54 Z2787 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u127 (R Z3261 u125 125) 127),(R Z7588 u28 28),(R u65 Z23 65)⟩,⟨Z758,Z4308,Z758,Z758⟩,⟨Z1447,Z4975,Z1447,Z1447⟩,⟨(R u75 Z2235 75),(R Z5584 u120 120),(R u75 Z2235 75),(R u75 Z2235 75)⟩⟩,⟨⟨Z292,Z3506,Z292,Z292⟩,⟨(R u114 Z908 114),Z4485,(R u114 Z908 114),(R u114 Z908 114)⟩,⟨Z1642,Z5224,Z1642,Z1642⟩,⟨Z2431,Z5703,Z2431,Z2431⟩⟩,⟨⟨Z446,Z3750,Z446,Z446⟩,⟨Z1077,Z4715,Z1077,Z1077⟩,⟨Z1828,Z5340,Z1828,Z1828⟩,⟨Z2651,Z5830,Z2651,Z2651⟩⟩,⟨⟨Z620,Z4067,Z620,Z620⟩,⟨(R u57 Z1242 57),Z4844,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u71 Z2010 71),(R Z5461 u120 120),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u127 Z2866 127),(R Z6995 u28 28),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3333,(R Z7761 u28 28),(R u65 Z63 65)⟩,⟨Z788,Z4344,Z788,Z788⟩,⟨(R Z1498 u125 125),Z5002,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u44 Z2257 44),Z5612,(R u44 Z2257 44),(R u44 Z2257 44)⟩⟩,⟨⟨(R u7 Z315 7),Z3570,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R u84 Z997 84),Z4547,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5254,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨(R (R Z2478 u46 46) u64 64),Z5730,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩⟩,⟨⟨Z479,Z3821,Z479,Z479⟩,⟨Z1114,Z4770,Z1114,Z1114⟩,⟨Z1871,Z5361,Z1871,Z1871⟩,⟨Z2674,Z6764,Z2674,Z2674⟩⟩,⟨⟨Z650,Z4116,Z650,Z650⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),(R Z4865 u120 120),(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2053,Z5484,Z2053,Z2053⟩,⟨(R u121 Z2955 121),(R Z7128 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3384,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z807,Z4391,Z807,Z807⟩,⟨Z1556,Z5024,Z1556,Z1556⟩,⟨Z2330,(R Z5647 u120 120),Z2330,Z2330⟩⟩,⟨⟨(R u7 Z336 7),Z3618,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u84 Z1013 84),Z4603,(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R u114 (R u98 Z1752 98) 114),Z5275,(R u114 (R u98 Z1752 98) 114),(R u114 (R u98 Z1752 98) 114)⟩,⟨(R u57 Z2521 57),Z5761,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u75 Z523 75),Z3866,(R u75 Z523 75),(R u75 Z523 75)⟩,⟨(R u7 Z1146 7),Z4792,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z1914,Z5386,Z1914,Z1914⟩,⟨Z2735,Z6886,Z2735,Z2735⟩⟩,⟨⟨Z684,Z4224,Z684,Z684⟩,⟨(R (R Z1364 u11 11) u28 28),Z4887,(R (R Z1364 u11 11) u28 28),(R (R Z1364 u11 11) u28 28)⟩,⟨Z2083,Z5522,Z2083,Z2083⟩,⟨(R u121 Z3047 121),Z7332,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),(R u127 Z3243 127),(R Z7444 u28 28),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),Z4275,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1429 84),Z4952,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨Z2189,Z5555,Z2189,Z2189⟩⟩,⟨⟨Z267,Z3471,Z267,Z267⟩,⟨(R (R Z887 u20 20) u50 50),Z4443,(R (R Z887 u20 20) u50 50),(R (R Z887 u20 20) u50 50)⟩,⟨Z1606,Z5203,Z1606,Z1606⟩,⟨Z2396,(R Z5677 u120 120),Z2396,Z2396⟩⟩,⟨⟨Z387,Z3710,Z387,Z387⟩,⟨Z1054,(R Z4663 u120 120),Z1054,Z1054⟩,⟨Z1808,Z5313,Z1808,Z1808⟩,⟨Z2632,Z5807,Z2632,Z2632⟩⟩,⟨⟨(R u75 Z575 75),Z4024,(R u75 Z575 75),(R u75 Z575 75)⟩,⟨(R Z1207 u20 20),Z4828,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z1977,Z5433,Z1977,Z1977⟩,⟨Z2828,Z6930,Z2828,Z2828⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u127 (R u126 Z3294 126) 127),(R Z7594 u28 28),(R u65 Z31 65)⟩,⟨Z771,Z4320,Z771,Z771⟩,⟨(R (R Z1470 u30 30) u61 61),Z4981,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u44 Z2245 44),Z5590,(R u44 Z2245 44),(R u44 Z2245 44)⟩⟩,⟨⟨Z296,Z3522,Z296,Z296⟩,⟨(R Z938 u20 20),(R Z4504 u120 120),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1650,(R Z5232 u120 120),Z1650,Z1650⟩,⟨(R u127 Z2437 127),Z5713,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨Z457,Z3756,Z457,Z457⟩,⟨(R u54 Z1083 54),Z4734,(R u54 Z1083 54),(R u54 Z1083 54)⟩,⟨(R u44 Z1838 44),Z5345,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨Z2657,Z5845,Z2657,Z2657⟩⟩,⟨⟨Z628,Z4076,Z628,Z628⟩,⟨(R u121 Z1265 121),Z4849,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u71 Z2018 71),Z5466,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2884,Z7053,Z2884,Z2884⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3352,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z795,(R Z4360 u120 120),Z795,Z795⟩,⟨(R u126 Z1535 126),Z5008,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R u44 Z2261 44),Z5617,(R u44 Z2261 44),(R u44 Z2261 44)⟩⟩,⟨⟨(R u71 Z320 71),Z3579,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1001 84),Z4559,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1700 65),Z5259,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2489,Z5743,Z2489,Z2489⟩⟩,⟨⟨Z483,Z3825,Z483,Z483⟩,⟨(R Z1125 u118 118),Z4775,(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨Z1894,Z5366,Z1894,Z1894⟩,⟨(R u114 Z2695 114),Z6770,(R u114 Z2695 114),(R u114 Z2695 114)⟩⟩,⟨⟨Z654,Z4196,Z654,Z654⟩,⟨Z1317,Z4871,Z1317,Z1317⟩,⟨Z2058,Z5490,Z2058,Z2058⟩,⟨(R u121 Z2962 121),(R Z7134 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),Z3390,(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z811,Z4407,Z811,Z811⟩,⟨Z1565,Z5029,Z1565,Z1565⟩,⟨Z2339,Z5654,Z2339,Z2339⟩⟩,⟨⟨(R u7 Z340 7),Z3644,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u84 Z1017 84),(R Z4612 u120 120),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u114 (R u98 Z1757 98) 114),(R Z5282 u120 120),(R u114 (R u98 Z1757 98) 114),(R u114 (R u98 Z1757 98) 114)⟩,⟨(R u121 (R u114 Z2541 114) 121),Z5770,(R u121 (R u114 Z2541 114) 121),(R u121 (R u114 Z2541 114) 121)⟩⟩,⟨⟨(R u75 Z531 75),Z3918,(R u75 Z531 75),(R u75 Z531 75)⟩,⟨(R u71 Z1161 71),Z4797,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1922,Z5393,Z1922,Z1922⟩,⟨Z2758,Z6890,Z2758,Z2758⟩⟩,⟨⟨Z690,Z4236,Z690,Z690⟩,⟨(R u75 Z1370 75),(R Z4901 u120 120),(R u75 Z1370 75),(R u75 Z1370 75)⟩,⟨(R u121 Z2112 121),Z5528,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7337,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u127 Z3247 127),(R Z7450 u28 28),(R u1 Z14 1)⟩,⟨(R u71 Z739 71),Z4284,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1433,Z4959,Z1433,Z1433⟩,⟨Z2200,Z5564,Z2200,Z2200⟩⟩,⟨⟨Z271,Z3489,Z271,Z271⟩,⟨(R u114 Z897 114),Z4455,(R u114 Z897 114),(R u114 Z897 114)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5208,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2423,Z5685,Z2423,Z2423⟩⟩,⟨⟨(R u65 Z421 65),Z3727,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1064,Z4695,Z1064,Z1064⟩,⟨(R Z1816 u67 67),Z5323,(R Z1816 u67 67),(R Z1816 u67 67)⟩,⟨Z2642,Z5812,Z2642,Z2642⟩⟩,⟨⟨Z583,(R Z4039 u120 120),Z583,Z583⟩,⟨(R u84 Z1213 84),Z4834,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1987 7),Z5445,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2848,Z6940,Z2848,Z2848⟩⟩⟩,⟨⟨⟨Z35,Z3317,(R Z7643 u28 28),Z35⟩,⟨Z777,Z4328,Z777,Z777⟩,⟨Z1476,(R Z4988 u120 120),Z1476,Z1476⟩,⟨(R u44 Z2249 44),Z5596,(R u44 Z2249 44),(R u44 Z2249 44)⟩⟩,⟨⟨(R u7 Z304 7),Z3547,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z945 84),Z4523,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1655,(R Z5244 u120 120),Z1655,Z1655⟩,⟨(R u127 Z2444 127),Z5720,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨Z464,Z3763,Z464,Z464⟩,⟨(R u54 Z1092 54),Z4742,(R u54 Z1092 54),(R u54 Z1092 54)⟩,⟨Z1850,Z5352,Z1850,Z1850⟩,⟨Z2661,(R Z5863 u120 120),Z2661,Z2661⟩⟩,⟨⟨Z635,Z4096,Z635,Z635⟩,⟨(R u121 Z1274 121),Z4855,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u71 Z2023 71),Z5471,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u54 Z2891 54),Z7068,(R u54 Z2891 54),(R u54 Z2891 54)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),Z3359,(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨Z799,Z4372,Z799,Z799⟩,⟨(R u126 Z1542 126),Z5013,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨Z2295,Z5625,Z2295,Z2295⟩⟩,⟨⟨(R u71 Z325 71),Z3595,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u84 Z1005 84),Z4575,(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R u98 Z1739 98),(R Z5265 u120 120),(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨(R Z2501 u108 108),Z5748,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z487,Z3839,Z487,Z487⟩,⟨Z1129,Z4782,Z1129,Z1129⟩,⟨Z1899,Z5373,Z1899,Z1899⟩,⟨(R u84 Z2702 84),(R Z6819 u28 28),(R u84 Z2702 84),(R u84 Z2702 84)⟩⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z4204,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,⟨Z1328,Z4876,Z1328,Z1328⟩,⟨Z2071,(R Z5503 u120 120),Z2071,Z2071⟩,⟨(R u57 Z3020 57),Z7298,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),Z3443,(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u65 Z840 65),Z4415,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1585,Z5038,Z1585,Z1585⟩,⟨(R Z2346 u125 125),Z5661,(R Z2346 u125 125),(R Z2346 u125 125)⟩⟩,⟨⟨(R u7 Z344 7),Z3651,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u84 Z1021 84),Z4624,(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1773,Z5288,Z1773,Z1773⟩,⟨(R u121 Z2548 121),Z5781,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u75 (R Z540 u67 67) 75),Z3985,(R u75 (R Z540 u67 67) 75),(R u75 (R Z540 u67 67) 75)⟩,⟨(R u71 Z1169 71),(R Z4810 u120 120),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z1928,Z5399,Z1928,Z1928⟩,⟨(R (R Z2767 u118 118) u125 125),Z6895,(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨Z696,(R Z4244 u120 120),Z696,Z696⟩,⟨(R u75 Z1377 75),Z4927,(R u75 Z1377 75),(R u75 Z1377 75)⟩,⟨(R u121 Z2121 121),Z5533,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨Z3071,Z7342,Z3071,Z3071⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u127 Z3257 127),(R Z7529 u28 28),(R u1 Z18 1)⟩,⟨(R u71 Z746 71),(R Z4301 u120 120),(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u84 Z1438 84),Z4967,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R u75 Z2230 75),(R Z5578 u120 120),(R u75 Z2230 75),(R u75 Z2230 75)⟩⟩,⟨⟨Z288,Z3500,Z288,Z288⟩,⟨(R u114 (R u84 Z903 84) 114),Z4463,(R u114 (R u84 Z903 84) 114),(R u114 (R u84 Z903 84) 114)⟩,⟨Z1638,Z5213,Z1638,Z1638⟩,⟨(R Z2427 u63 63),Z5691,(R Z2427 u63 63),(R Z2427 u63 63)⟩⟩,⟨⟨(R u75 (R u65 Z428 65) 75),Z3735,(R u75 (R u65 Z428 65) 75),(R u75 (R u65 Z428 65) 75)⟩,⟨Z1073,Z4703,Z1073,Z1073⟩,⟨Z1824,Z5333,Z1824,Z1824⟩,⟨Z2646,(R Z5820 u120 120),Z2646,Z2646⟩⟩,⟨⟨Z599,Z4056,Z599,Z599⟩,⟨(R u84 Z1225 84),Z4839,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u7 Z1995 7),Z5450,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u127 Z2862 127),Z6976,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3322,(R Z7695 u28 28),(R u1 Z40 1)⟩,⟨Z783,Z4335,Z783,Z783⟩,⟨Z1490,Z4995,Z1490,Z1490⟩,⟨(R u44 Z2253 44),Z5606,(R u44 Z2253 44),(R u44 Z2253 44)⟩⟩,⟨⟨(R u7 Z309 7),Z3563,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R u84 Z952 84),Z4539,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1659,Z5249,Z1659,Z1659⟩,⟨(R u44 Z2459 44),Z5725,(R u44 Z2459 44),(R u44 Z2459 44)⟩⟩,⟨⟨Z472,Z3795,Z472,Z472⟩,⟨Z1105,Z4747,Z1105,Z1105⟩,⟨(R u98 Z1857 98),Z5356,(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨Z2665,Z6713,Z2665,Z2665⟩⟩,⟨⟨Z644,Z4108,Z644,Z644⟩,⟨(R u121 Z1280 121),Z4860,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2042,Z5477,Z2042,Z2042⟩,⟨(R u57 Z2941 57),Z7076,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨Z141,Z3376,Z141,Z141⟩,⟨Z803,Z4380,Z803,Z803⟩,⟨Z1547,(R Z5018 u120 120),Z1547,Z1547⟩,⟨(R (R Z2319 u46 46) u61 61),Z5634,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z332 71),Z3613,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u84 Z1009 84),Z4583,(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨(R u114 (R u98 Z1744 98) 114),Z5270,(R u114 (R u98 Z1744 98) 114),(R u114 (R u98 Z1744 98) 114)⟩,⟨(R Z2505 u108 108),Z5756,(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨Z491,Z3860,Z491,Z491⟩,⟨(R u7 Z1139 7),Z4788,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z1905,Z5378,Z1905,Z1905⟩,⟨(R u84 Z2712 84),Z6864,(R u84 Z2712 84),(R u84 Z2712 84)⟩⟩,⟨⟨Z680,Z4215,Z680,Z680⟩,⟨(R Z1339 u122 122),Z4881,(R Z1339 u122 122),(R Z1339 u122 122)⟩,⟨(R Z2079 u120 120),Z5511,(R Z2079 u120 120),(R Z2079 u120 120)⟩,⟨(R u57 Z3033 57),Z7314,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3449,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),Z4427,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1590,Z5049,Z1590,Z1590⟩,⟨(R u126 Z2382 126),Z5667,(R u126 Z2382 126),(R u126 Z2382 126)⟩⟩,⟨⟨(R u71 Z364 71),Z3689,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1038,Z4636,Z1038,Z1038⟩,⟨Z1790,(R Z5295 u120 120),Z1790,Z1790⟩,⟨(R u114 (R u98 Z2596 98) 114),Z5791,(R u114 (R u98 Z2596 98) 114),(R u114 (R u98 Z2596 98) 114)⟩⟩,⟨⟨(R u75 (R Z545 u67 67) 75),Z4000,(R u75 (R Z545 u67 67) 75),(R u75 (R Z545 u67 67) 75)⟩,⟨(R u71 Z1175 71),Z4816,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1954,Z5410,Z1954,Z1954⟩,⟨(R u62 (R u54 Z2774 54) 62),Z6900,(R u62 (R u54 Z2774 54) 62),(R u62 (R u54 Z2774 54) 62)⟩⟩,⟨⟨Z702,Z4256,Z702,Z702⟩,⟨Z1389,Z4940,Z1389,Z1389⟩,⟨(R u121 Z2128 121),Z5540,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R (R Z3120 u108 108) u122 122),(R Z7355 u28 28),(R (R Z3120 u108 108) u122 122),(R (R Z3120 u108 108) u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u126 Z3209 126),Z7378,(R u1 Z4 1)⟩,⟨(R u7 Z713 7),Z4268,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1426,Z4948,Z1426,Z1426⟩,⟨(R u98 Z2171 98),(R Z5548 u120 120),(R u98 Z2171 98),(R u98 Z2171 98)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3458,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z859,Z4436,Z859,Z859⟩,⟨(R u127 Z1597 127),Z5197,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u126 Z2391 126),Z5673,(R u126 Z2391 126),(R u126 Z2391 126)⟩⟩,⟨⟨(R u71 Z369 71),Z3696,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1050,Z4655,Z1050,Z1050⟩,⟨Z1802,(R Z5307 u120 120),Z1802,Z1802⟩,⟨Z2620,Z5798,Z2620,Z2620⟩⟩,⟨⟨(R u44 Z564 44),Z4019,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1197,Z4824,Z1197,Z1197⟩,⟨(R u98 Z1963 98),Z5421,(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u62 (R u54 Z2792 54) 62),Z6923,(R u62 (R u54 Z2792 54) 62),(R u62 (R u54 Z2792 54) 62)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u127 (R Z3263 u125 125) 127),(R Z7590 u28 28),(R u65 Z28 65)⟩,⟨Z761,Z4315,Z761,Z761⟩,⟨Z1458,(R Z4976 u120 120),Z1458,Z1458⟩,⟨(R Z2236 u108 108),Z5587,(R Z2236 u108 108),(R Z2236 u108 108)⟩⟩,⟨⟨Z293,Z3517,Z293,Z293⟩,⟨(R u114 Z909 114),Z4488,(R u114 Z909 114),(R u114 Z909 114)⟩,⟨Z1643,Z5225,Z1643,Z1643⟩,⟨Z2432,(R Z5705 u120 120),Z2432,Z2432⟩⟩,⟨⟨Z452,Z3752,Z452,Z452⟩,⟨Z1079,Z4716,Z1079,Z1079⟩,⟨(R u44 Z1835 44),Z5341,(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨Z2652,(R Z5832 u120 120),Z2652,Z2652⟩⟩,⟨⟨Z621,Z4068,Z621,Z621⟩,⟨(R u57 Z1244 57),Z4845,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u71 Z2012 71),Z5462,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u127 Z2868 127),(R Z6996 u28 28),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3339,(R Z7768 u28 28),(R u65 Z64 65)⟩,⟨Z790,Z4355,Z790,Z790⟩,⟨(R Z1499 u125 125),Z5003,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u44 Z2258 44),Z5613,(R u44 Z2258 44),(R u44 Z2258 44)⟩⟩,⟨⟨(R u7 Z316 7),Z3572,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R u84 Z998 84),Z4548,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5255 u120 120),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2482,Z5734,Z2482,Z2482⟩⟩,⟨⟨Z480,Z3822,Z480,Z480⟩,⟨Z1116,Z4772,Z1116,Z1116⟩,⟨Z1873,Z5363,Z1873,Z1873⟩,⟨Z2683,Z6765,Z2683,Z2683⟩⟩,⟨⟨Z651,Z4191,Z651,Z651⟩,⟨(R (R Z1312 u28 28) u58 58),Z4866,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨Z2054,(R Z5485 u120 120),Z2054,Z2054⟩,⟨(R u121 Z2956 121),(R Z7130 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3385,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z808,Z4392,Z808,Z808⟩,⟨Z1558,Z5025,Z1558,Z1558⟩,⟨Z2332,Z5648,Z2332,Z2332⟩⟩,⟨⟨(R u7 Z337 7),Z3619,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u84 Z1014 84),Z4604,(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R u114 (R u98 Z1754 98) 114),Z5277,(R u114 (R u98 Z1754 98) 114),(R u114 (R u98 Z1754 98) 114)⟩,⟨(R u57 Z2522 57),(R Z5765 u120 120),(R u57 Z2522 57),(R u57 Z2522 57)⟩⟩,⟨⟨(R u75 Z525 75),Z3868,(R u75 Z525 75),(R u75 Z525 75)⟩,⟨(R u7 Z1148 7),Z4794,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1919,(R Z5387 u120 120),Z1919,Z1919⟩,⟨Z2738,Z6887,Z2738,Z2738⟩⟩,⟨⟨Z686,Z4227,Z686,Z686⟩,⟨(R (R Z1365 u11 11) u28 28),(R Z4895 u120 120),(R (R Z1365 u11 11) u28 28),(R (R Z1365 u11 11) u28 28)⟩,⟨(R u57 Z2086 57),Z5523,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u121 Z3048 121),(R Z7333 u28 28),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),(R u127 Z3244 127),(R Z7446 u28 28),(R u1 Z9 1)⟩,⟨(R u7 Z725 7),Z4276,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1430,Z4954,Z1430,Z1430⟩,⟨(R u44 Z2191 44),(R Z5556 u120 120),(R u44 Z2191 44),(R u44 Z2191 44)⟩⟩,⟨⟨Z268,Z3472,Z268,Z268⟩,⟨(R u84 Z891 84),Z4444,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1614,Z5204,Z1614,Z1614⟩,⟨Z2401,Z5678,Z2401,Z2401⟩⟩,⟨⟨(R u1 Z392 1),Z3713,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1056,(R Z4664 u120 120),Z1056,Z1056⟩,⟨(R Z1813 u67 67),Z5314,(R Z1813 u67 67),(R Z1813 u67 67)⟩,⟨Z2634,(R Z5808 u120 120),Z2634,Z2634⟩⟩,⟨⟨(R u75 Z577 75),Z4031,(R u75 Z577 75),(R u75 Z577 75)⟩,⟨(R Z1208 u20 20),Z4829,(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨(R u7 Z1981 7),Z5436,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2832,Z6931,Z2832,Z2832⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u126 Z3302 126),(R Z7595 u28 28),(R u65 Z32 65)⟩,⟨Z772,Z4323,Z772,Z772⟩,⟨(R (R Z1471 u30 30) u61 61),Z4984,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u44 Z2246 44),Z5591,(R u44 Z2246 44),(R u44 Z2246 44)⟩⟩,⟨⟨Z297,Z3524,Z297,Z297⟩,⟨(R Z940 u20 20),Z4508,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1652,Z5233,Z1652,Z1652⟩,⟨(R u127 Z2439 127),(R Z5714 u120 120),(R u127 Z2439 127),(R u127 Z2439 127)⟩⟩,⟨⟨Z459,Z3757,Z459,Z459⟩,⟨(R u54 Z1086 54),Z4737,(R u54 Z1086 54),(R u54 Z1086 54)⟩,⟨(R u98 Z1845 98),Z5348,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨Z2658,(R Z5847 u120 120),Z2658,Z2658⟩⟩,⟨⟨Z629,Z4080,Z629,Z629⟩,⟨(R u121 Z1268 121),Z4850,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u71 Z2019 71),Z5468,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2885,(R Z7058 u28 28),Z2885,Z2885⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z3353,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨Z796,Z4363,Z796,Z796⟩,⟨(R u126 Z1536 126),(R Z5009 u120 120),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u44 Z2262 44),Z5618,(R u44 Z2262 44),(R u44 Z2262 44)⟩⟩,⟨⟨(R u71 Z321 71),Z3589,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1002 84),Z4560,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1701 65),Z5260,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2490,(R Z5744 u120 120),Z2490,Z2490⟩⟩,⟨⟨Z484,Z3830,Z484,Z484⟩,⟨(R Z1126 u118 118),Z4776,(R Z1126 u118 118),(R Z1126 u118 118)⟩,⟨Z1895,Z5369,Z1895,Z1895⟩,⟨(R u114 (R u84 Z2696 84) 114),Z6774,(R u114 (R u84 Z2696 84) 114),(R u114 (R u84 Z2696 84) 114)⟩⟩,⟨⟨Z657,Z4199,Z657,Z657⟩,⟨Z1320,Z4872,Z1320,Z1320⟩,⟨Z2061,Z5492,Z2061,Z2061⟩,⟨(R u121 Z2963 121),(R Z7135 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3413,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨(R u1 Z814 1),Z4408,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R Z1579 u63 63),Z5031,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2342 u125 125),Z5656,(R Z2342 u125 125),(R Z2342 u125 125)⟩⟩,⟨⟨(R u7 Z341 7),Z3645,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u84 Z1018 84),Z4615,(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨(R u114 (R u98 Z1758 98) 114),Z5283,(R u114 (R u98 Z1758 98) 114),(R u114 (R u98 Z1758 98) 114)⟩,⟨(R u121 (R u114 Z2542 114) 121),(R Z5771 u120 120),(R u121 (R u114 Z2542 114) 121),(R u121 (R u114 Z2542 114) 121)⟩⟩,⟨⟨(R u75 Z532 75),Z3934,(R u75 Z532 75),(R u75 Z532 75)⟩,⟨(R u71 Z1163 71),Z4802,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1923,(R Z5394 u120 120),Z1923,Z1923⟩,⟨Z2761,(R Z6891 u28 28),Z2761,Z2761⟩⟩,⟨⟨Z691,Z4239,Z691,Z691⟩,⟨Z1372,Z4921,Z1372,Z1372⟩,⟨(R u121 Z2115 121),(R Z5529 u120 120),(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨(R u121 Z3058 121),Z7338,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u127 Z3254 127),(R Z7491 u28 28),(R u1 Z15 1)⟩,⟨(R u71 Z740 71),Z4288,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u84 Z1434 84),Z4961,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2206,Z5568,Z2206,Z2206⟩⟩,⟨⟨Z272,Z3491,Z272,Z272⟩,⟨(R u114 Z899 114),Z4456,(R u114 Z899 114),(R u114 Z899 114)⟩,⟨Z1633,Z5210,Z1633,Z1633⟩,⟨(R Z2424 u63 63),Z5688,(R Z2424 u63 63),(R Z2424 u63 63)⟩⟩,⟨⟨(R u65 Z422 65),Z3729,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1067,Z4696,Z1067,Z1067⟩,⟨(R Z1817 u67 67),Z5327,(R Z1817 u67 67),(R Z1817 u67 67)⟩,⟨Z2643,(R Z5814 u120 120),Z2643,Z2643⟩⟩,⟨⟨Z584,Z4043,Z584,Z584⟩,⟨(R u84 Z1219 84),(R Z4835 u120 120),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1990 7),Z5446,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R Z2849 u63 63),(R Z6949 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3318,(R Z7650 u28 28),(R u1 Z36 1)⟩,⟨Z779,Z4329,Z779,Z779⟩,⟨Z1484,Z4989,Z1484,Z1484⟩,⟨(R u44 Z2250 44),Z5598,(R u44 Z2250 44),(R u44 Z2250 44)⟩⟩,⟨⟨(R u7 Z305 7),Z3548,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z947 84),Z4524,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1656,Z5245,Z1656,Z1656⟩,⟨(R u127 Z2446 127),Z5721,(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨Z467,Z3764,Z467,Z467⟩,⟨(R u54 Z1095 54),Z4743,(R u54 Z1095 54),(R u54 Z1095 54)⟩,⟨Z1851,Z5353,Z1851,Z1851⟩,⟨Z2662,Z5864,Z2662,Z2662⟩⟩,⟨⟨Z637,Z4103,Z637,Z637⟩,⟨(R u121 Z1276 121),(R Z4856 u120 120),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2024,Z5473,Z2024,Z2024⟩,⟨(R u54 Z2894 54),Z7069,(R u54 Z2894 54),(R u54 Z2894 54)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z800,Z4375,Z800,Z800⟩,⟨(R u126 Z1544 126),Z5014,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2310,(R Z5629 u120 120),Z2310,Z2310⟩⟩,⟨⟨(R u71 Z326 71),Z3596,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u84 Z1006 84),Z4576,(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R u98 Z1740 98),Z5266,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨(R Z2502 u108 108),(R Z5750 u120 120),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z488,Z3854,Z488,Z488⟩,⟨(R u7 Z1132 7),Z4785,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z1900,Z5374,Z1900,Z1900⟩,⟨(R u114 Z2706 114),(R Z6841 u28 28),(R u114 Z2706 114),(R u114 Z2706 114)⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z4207,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R Z1336 u122 122),Z4878,(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨Z2074,Z5504,Z2074,Z2074⟩,⟨(R u57 Z3021 57),Z7300,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R Z189 u67 67),Z3445,(R Z189 u67 67),(R Z189 u67 67)⟩,⟨(R u65 Z843 65),Z4416,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u127 Z1586 127),(R Z5039 u120 120),(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R Z2347 u125 125),Z5663,(R Z2347 u125 125),(R Z2347 u125 125)⟩⟩,⟨⟨(R u71 Z361 71),Z3661,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u84 Z1022 84),Z4631,(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨Z1787,(R Z5289 u120 120),Z1787,Z1787⟩,⟨(R u121 Z2550 121),(R Z5783 u120 120),(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u75 (R Z541 u67 67) 75),Z3987,(R u75 (R Z541 u67 67) 75),(R u75 (R Z541 u67 67) 75)⟩,⟨(R u71 Z1171 71),Z4811,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u54 Z1934 54),(R Z5400 u120 120),(R u54 Z1934 54),(R u54 Z1934 54)⟩,⟨(R (R Z2769 u118 118) u125 125),Z6896,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨Z699,Z4247,Z699,Z699⟩,⟨(R u75 Z1379 75),Z4932,(R u75 Z1379 75),(R u75 Z1379 75)⟩,⟨(R u121 Z2123 121),Z5535,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7343 u28 28),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u127 (R Z3258 u125 125) 127),(R Z7568 u28 28),(R u65 Z20 65)⟩,⟨(R u75 (R u71 Z748 71) 75),(R Z4303 u120 120),(R u75 (R u71 Z748 71) 75),(R u75 (R u71 Z748 71) 75)⟩,⟨Z1439,Z4969,Z1439,Z1439⟩,⟨Z2232,Z5579,Z2232,Z2232⟩⟩,⟨⟨Z289,Z3501,Z289,Z289⟩,⟨(R u84 Z904 84),Z4464,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1639,Z5214,Z1639,Z1639⟩,⟨Z2428,Z5698,Z2428,Z2428⟩⟩,⟨⟨(R u65 Z430 65),Z3737,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1074,Z4704,Z1074,Z1074⟩,⟨Z1825,Z5336,Z1825,Z1825⟩,⟨Z2647,Z5821,Z2647,Z2647⟩⟩,⟨⟨Z603,Z4060,Z603,Z603⟩,⟨(R Z1232 u120 120),Z4840,(R Z1232 u120 120),(R Z1232 u120 120)⟩,⟨(R u7 Z1996 7),(R Z5451 u120 120),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨Z2863,(R Z6982 u28 28),Z2863,Z2863⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3325,(R Z7735 u28 28),(R u1 Z41 1)⟩,⟨Z784,Z4339,Z784,Z784⟩,⟨(R Z1495 u125 125),Z4997,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u44 Z2254 44),Z5608,(R u44 Z2254 44),(R u44 Z2254 44)⟩⟩,⟨⟨(R u7 Z310 7),Z3564,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z958,Z4540,Z958,Z958⟩,⟨(R u1 Z1672 1),Z5250,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u44 Z2461 44),Z5727,(R u44 Z2461 44),(R u44 Z2461 44)⟩⟩,⟨⟨Z473,Z3800,Z473,Z473⟩,⟨Z1107,(R Z4748 u120 120),Z1107,Z1107⟩,⟨(R u98 Z1860 98),Z5358,(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨Z2666,Z6732,Z2666,Z2666⟩⟩,⟨⟨Z646,(R Z4111 u120 120),Z646,Z646⟩,⟨Z1282,Z4861,Z1282,Z1282⟩,⟨Z2044,(R Z5478 u120 120),Z2044,Z2044⟩,⟨(R u57 Z2946 57),Z7077,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3378,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z804,Z4383,Z804,Z804⟩,⟨Z1553,Z5019,Z1553,Z1553⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5635 u120 120),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩⟩,⟨⟨(R u71 (R Z333 u67 67) 71),Z3614,(R u71 (R Z333 u67 67) 71),(R u71 (R Z333 u67 67) 71)⟩,⟨(R u84 Z1010 84),Z4584,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u114 (R u98 Z1746 98) 114),Z5272,(R u114 (R u98 Z1746 98) 114),(R u114 (R u98 Z1746 98) 114)⟩,⟨(R Z2506 u108 108),Z5757,(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨Z492,Z3861,Z492,Z492⟩,⟨(R u7 Z1141 7),Z4789,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1908,(R Z5379 u120 120),Z1908,Z1908⟩,⟨Z2719,Z6867,Z2719,Z2719⟩⟩,⟨⟨Z681,Z4216,Z681,Z681⟩,⟨(R Z1340 u122 122),Z4884,(R Z1340 u122 122),(R Z1340 u122 122)⟩,⟨(R Z2080 u120 120),Z5514,(R Z2080 u120 120),(R Z2080 u120 120)⟩,⟨(R u57 Z3034 57),Z7320,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3451,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),Z4428,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1591,(R Z5051 u120 120),Z1591,Z1591⟩,⟨(R u126 Z2384 126),Z5668,(R u126 Z2384 126),(R u126 Z2384 126)⟩⟩,⟨⟨(R u71 Z365 71),Z3690,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1044,(R Z4639 u120 120),Z1044,Z1044⟩,⟨Z1791,Z5296,Z1791,Z1791⟩,⟨(R u114 (R u98 Z2602 98) 114),Z5792,(R u114 (R u98 Z2602 98) 114),(R u114 (R u98 Z2602 98) 114)⟩⟩,⟨⟨Z546,Z4004,Z546,Z546⟩,⟨Z1177,Z4817,Z1177,Z1177⟩,⟨(R u98 Z1955 98),(R Z5412 u120 120),(R u98 Z1955 98),(R u98 Z1955 98)⟩,⟨(R u62 (R u54 Z2780 54) 62),Z6917,(R u62 (R u54 Z2780 54) 62),(R u62 (R u54 Z2780 54) 62)⟩⟩,⟨⟨Z703,Z4259,Z703,Z703⟩,⟨Z1421,Z4942,Z1421,Z1421⟩,⟨Z2131,Z5542,Z2131,Z2131⟩,⟨(R (R Z3121 u108 108) u122 122),(R Z7356 u28 28),(R (R Z3121 u108 108) u122 122),(R (R Z3121 u108 108) u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u126 (R (R (R Z3210 u118 118) u122 122) u125 125) 126),(R Z7413 u28 28),(R u1 Z5 1)⟩,⟨(R u7 Z714 7),Z4271,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1427,(R Z4949 u120 120),Z1427,Z1427⟩,⟨(R u98 Z2180 98),Z5549,(R u98 Z2180 98),(R u98 Z2180 98)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3469,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z864,Z4440,Z864,Z864⟩,⟨(R u127 Z1598 127),Z5198,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u126 Z2393 126),Z5675,(R u126 Z2393 126),(R u126 Z2393 126)⟩⟩,⟨⟨(R u71 Z370 71),Z3707,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1051,Z4659,Z1051,Z1051⟩,⟨Z1803,Z5308,Z1803,Z1803⟩,⟨Z2623,(R Z5799 u120 120),Z2623,Z2623⟩⟩,⟨⟨(R u75 Z573 75),Z4020,(R u75 Z573 75),(R u75 Z573 75)⟩,⟨(R Z1203 u20 20),Z4826,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u98 Z1968 98),(R Z5428 u120 120),(R u98 Z1968 98),(R u98 Z1968 98)⟩,⟨Z2825,Z6925,Z2825,Z2825⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u127 (R u126 Z3291 126) 127),(R Z7591 u28 28),(R u65 Z29 65)⟩,⟨Z769,Z4316,Z769,Z769⟩,⟨Z1461,Z4977,Z1461,Z1461⟩,⟨(R u44 Z2243 44),Z5588,(R u44 Z2243 44),(R u44 Z2243 44)⟩⟩,⟨⟨Z294,Z3519,Z294,Z294⟩,⟨(R u114 Z910 114),Z4495,(R u114 Z910 114),(R u114 Z910 114)⟩,⟨Z1646,Z5230,Z1646,Z1646⟩,⟨(R u127 Z2433 127),Z5708,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨Z453,Z3753,Z453,Z453⟩,⟨(R u54 Z1080 54),(R Z4723 u120 120),(R u54 Z1080 54),(R u54 Z1080 54)⟩,⟨(R u44 Z1836 44),Z5342,(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨Z2655,Z5833,Z2655,Z2655⟩⟩,⟨⟨Z624,Z4071,Z624,Z624⟩,⟨(R u57 Z1245 57),(R Z4846 u120 120),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u71 Z2013 71),Z5464,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u127 Z2869 127),(R Z6999 u28 28),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3341,Z7825,(R u98 (R u65 Z65 65) 98)⟩,⟨Z791,Z4356,Z791,Z791⟩,⟨(R u126 Z1530 126),Z5005,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u44 Z2259 44),(R Z5614 u120 120),(R u44 Z2259 44),(R u44 Z2259 44)⟩⟩,⟨⟨(R u7 Z317 7),Z3574,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R u84 Z999 84),Z4555,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5256,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2484,(R Z5735 u120 120),Z2484,Z2484⟩⟩,⟨⟨Z481,Z3823,Z481,Z481⟩,⟨Z1119,Z4773,Z1119,Z1119⟩,⟨Z1879,Z5364,Z1879,Z1879⟩,⟨(R (R Z2689 u20 20) u50 50),Z6768,(R (R Z2689 u20 20) u50 50),(R (R Z2689 u20 20) u50 50)⟩⟩,⟨⟨Z652,Z4192,Z652,Z652⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z4868,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨Z2055,Z5486,Z2055,Z2055⟩,⟨(R u121 Z2957 121),(R Z7131 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z3386,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z809,Z4396,Z809,Z809⟩,⟨Z1559,(R Z5026 u120 120),Z1559,Z1559⟩,⟨Z2334,(R Z5650 u120 120),Z2334,Z2334⟩⟩,⟨⟨(R u7 Z338 7),Z3620,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u84 Z1015 84),Z4607,(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨(R u114 (R u98 Z1755 98) 114),Z5278,(R u114 (R u98 Z1755 98) 114),(R u114 (R u98 Z1755 98) 114)⟩,⟨(R u121 (R u114 Z2535 114) 121),Z5766,(R u121 (R u114 Z2535 114) 121),(R u121 (R u114 Z2535 114) 121)⟩⟩,⟨⟨(R u75 Z526 75),Z3875,(R u75 Z526 75),(R u75 Z526 75)⟩,⟨(R u7 Z1149 7),Z4795,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1920,Z5388,Z1920,Z1920⟩,⟨(R Z2745 u61 61),Z6888,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨Z687,Z4228,Z687,Z687⟩,⟨Z1368,(R Z4898 u120 120),Z1368,Z1368⟩,⟨(R u57 Z2089 57),Z5524,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7334,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u127 Z3245 127),(R Z7447 u28 28),(R u1 Z11 1)⟩,⟨(R u71 Z733 71),Z4279,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u84 Z1431 84),Z4956,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u44 Z2194 44),Z5557,(R u44 Z2194 44),(R u44 Z2194 44)⟩⟩,⟨⟨Z269,Z3473,Z269,Z269⟩,⟨(R u84 Z892 84),Z4451,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5205 u120 120),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2402,Z5680,Z2402,Z2402⟩⟩,⟨⟨(R u75 (R u65 Z415 65) 75),Z3715,(R u75 (R u65 Z415 65) 75),(R u75 (R u65 Z415 65) 75)⟩,⟨Z1058,Z4667,Z1058,Z1058⟩,⟨(R Z1814 u67 67),Z5317,(R Z1814 u67 67),(R Z1814 u67 67)⟩,⟨Z2635,Z5809,Z2635,Z2635⟩⟩,⟨⟨(R u75 Z578 75),Z4035,(R u75 Z578 75),(R u75 Z578 75)⟩,⟨(R u84 Z1209 84),Z4831,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1984 7),Z5443,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2838,(R Z6936 u28 28),Z2838,Z2838⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u126 Z3303 126),(R Z7596 u28 28),(R u65 Z33 65)⟩,⟨Z773,Z4324,Z773,Z773⟩,⟨(R (R Z1472 u30 30) u61 61),Z4986,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u44 Z2247 44),Z5594,(R u44 Z2247 44),(R u44 Z2247 44)⟩⟩,⟨⟨Z298,Z3545,Z298,Z298⟩,⟨(R Z942 u20 20),Z4515,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1653,Z5237,Z1653,Z1653⟩,⟨Z2440,Z5715,Z2440,Z2440⟩⟩,⟨⟨Z461,Z3759,Z461,Z461⟩,⟨Z1088,Z4739,Z1088,Z1088⟩,⟨(R u98 Z1847 98),(R Z5349 u120 120),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨Z2659,Z5848,Z2659,Z2659⟩⟩,⟨⟨Z631,Z4084,Z631,Z631⟩,⟨(R u121 Z1270 121),Z4851,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u71 Z2021 71),Z5469,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2888,Z7059,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3355,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z797,Z4364,Z797,Z797⟩,⟨(R u126 Z1539 126),Z5010,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u44 Z2264 44),Z5621,(R u44 Z2264 44),(R u44 Z2264 44)⟩⟩,⟨⟨(R u71 Z322 71),Z3591,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1003 84),Z4564,(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R u65 Z1703 65),Z5261,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2495,Z5745,Z2495,Z2495⟩⟩,⟨⟨Z485,Z3833,Z485,Z485⟩,⟨(R Z1127 u118 118),Z4780,(R Z1127 u118 118),(R Z1127 u118 118)⟩,⟨Z1897,(R Z5370 u120 120),Z1897,Z1897⟩,⟨Z2700,(R Z6783 u28 28),Z2700,Z2700⟩⟩,⟨⟨Z663,Z4200,Z663,Z663⟩,⟨Z1322,(R Z4873 u120 120),Z1322,Z1322⟩,⟨Z2067,(R Z5500 u120 120),Z2067,Z2067⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7295,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩⟩,⟨⟨⟨Z185,Z3415,Z185,Z185⟩,⟨(R u1 Z817 1),(R Z4411 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1580,(R Z5033 u120 120),Z1580,Z1580⟩,⟨(R Z2344 u125 125),Z5659,(R Z2344 u125 125),(R Z2344 u125 125)⟩⟩,⟨⟨(R u7 Z342 7),Z3647,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u84 Z1019 84),Z4616,(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨(R u98 Z1760 98),Z5285,(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u121 Z2544 121),Z5772,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u75 Z535 75),Z3976,(R u75 Z535 75),(R u75 Z535 75)⟩,⟨(R u71 Z1165 71),Z4803,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1924,Z5395,Z1924,Z1924⟩,⟨Z2764,Z6892,Z2764,Z2764⟩⟩,⟨⟨Z692,Z4240,Z692,Z692⟩,⟨(R u75 Z1373 75),Z4922,(R u75 Z1373 75),(R u75 Z1373 75)⟩,⟨(R u121 Z2117 121),Z5530,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u121 Z3059 121),Z7340,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u127 Z3255 127),(R Z7502 u28 28),(R u1 Z16 1)⟩,⟨(R u75 (R u71 Z742 71) 75),Z4295,(R u75 (R u71 Z742 71) 75),(R u75 (R u71 Z742 71) 75)⟩,⟨(R u84 Z1435 84),Z4964,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2226,(R Z5569 u120 120),Z2226,Z2226⟩⟩,⟨⟨Z285,Z3495,Z285,Z285⟩,⟨(R u84 Z901 84),(R Z4459 u120 120),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1634,Z5211,Z1634,Z1634⟩,⟨(R Z2425 u63 63),Z5689,(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R u75 (R u65 Z424 65) 75),Z3730,(R u75 (R u65 Z424 65) 75),(R u75 (R u65 Z424 65) 75)⟩,⟨Z1070,(R Z4699 u120 120),Z1070,Z1070⟩,⟨Z1818,Z5328,Z1818,Z1818⟩,⟨Z2644,Z5818,Z2644,Z2644⟩⟩,⟨⟨Z589,Z4044,Z589,Z589⟩,⟨(R u84 Z1220 84),Z4836,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1992 7),Z5447,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2850 u63 63),(R Z6961 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3319,Z7676,(R u1 Z37 1)⟩,⟨Z780,Z4331,Z780,Z780⟩,⟨Z1485,Z4992,Z1485,Z1485⟩,⟨(R u44 Z2251 44),Z5604,(R u44 Z2251 44),(R u44 Z2251 44)⟩⟩,⟨⟨(R u7 Z306 7),Z3550,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u84 Z948 84),Z4535,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1657,Z5247,Z1657,Z1657⟩,⟨Z2449,(R Z5722 u120 120),Z2449,Z2449⟩⟩,⟨⟨Z469,Z3784,Z469,Z469⟩,⟨Z1103,Z4744,Z1103,Z1103⟩,⟨Z1854,Z5354,Z1854,Z1854⟩,⟨Z2663,(R Z5866 u120 120),Z2663,Z2663⟩⟩,⟨⟨Z638,Z4104,Z638,Z638⟩,⟨(R u121 Z1277 121),Z4857,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2030,Z5474,Z2030,Z2030⟩,⟨Z2897,(R Z7072 u28 28),Z2897,Z2897⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3373,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z801,Z4376,Z801,Z801⟩,⟨(R u126 Z1545 126),Z5016,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R (R Z2316 u46 46) u61 61),Z5630,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z330 71),Z3609,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u84 Z1007 84),(R Z4579 u120 120),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u114 (R u98 Z1741 98) 114),Z5268,(R u114 (R u98 Z1741 98) 114),(R u114 (R u98 Z1741 98) 114)⟩,⟨(R Z2503 u108 108),Z5753,(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z489,Z3858,Z489,Z489⟩,⟨(R u7 Z1135 7),Z4786,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1902,Z5375,Z1902,Z1902⟩,⟨(R u114 (R u84 Z2707 84) 114),(R Z6846 u28 28),(R u114 (R u84 Z2707 84) 114),(R u114 (R u84 Z2707 84) 114)⟩⟩,⟨⟨(R (R Z678 u30 30) u46 46),Z4211,(R (R Z678 u30 30) u46 46),(R (R Z678 u30 30) u46 46)⟩,⟨(R Z1337 u122 122),Z4879,(R Z1337 u122 122),(R Z1337 u122 122)⟩,⟨(R Z2077 u120 120),(R Z5506 u120 120),(R Z2077 u120 120),(R Z2077 u120 120)⟩,⟨(R u57 Z3022 57),Z7301,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨Z194,Z3446,Z194,Z194⟩,⟨(R u65 Z845 65),Z4421,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u127 Z1588 127),Z5040,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u126 Z2377 126),Z5664,(R u126 Z2377 126),(R u126 Z2377 126)⟩⟩,⟨⟨(R u71 Z362 71),Z3663,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1023,Z4632,Z1023,Z1023⟩,⟨Z1788,Z5290,Z1788,Z1788⟩,⟨(R u121 Z2551 121),Z5784,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u75 (R Z543 u67 67) 75),Z3988,(R u75 (R Z543 u67 67) 75),(R u75 (R Z543 u67 67) 75)⟩,⟨(R u71 Z1172 71),Z4814,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u54 Z1940 54),Z5401,(R u54 Z1940 54),(R u54 Z1940 54)⟩,⟨(R (R Z2770 u118 118) u125 125),Z6898,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z700,Z4248,Z700,Z700⟩,⟨(R u75 Z1384 75),Z4933,(R u75 Z1384 75),(R u75 Z1384 75)⟩,⟨(R u121 Z2125 121),Z5538,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R (R Z3118 u108 108) u122 122),Z7347,(R (R Z3118 u108 108) u122 122),(R (R Z3118 u108 108) u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u127 (R Z3259 u125 125) 127),(R Z7578 u28 28),(R u65 Z21 65)⟩,⟨(R u75 (R u71 Z749 71) 75),(R Z4304 u120 120),(R u75 (R u71 Z749 71) 75),(R u75 (R u71 Z749 71) 75)⟩,⟨(R u84 Z1440 84),Z4971,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u75 Z2233 75),(R Z5581 u120 120),(R u75 Z2233 75),(R u75 Z2233 75)⟩⟩,⟨⟨Z290,Z3503,Z290,Z290⟩,⟨(R u114 (R u84 Z905 84) 114),Z4480,(R u114 (R u84 Z905 84) 114),(R u114 (R u84 Z905 84) 114)⟩,⟨Z1640,(R Z5219 u120 120),Z1640,Z1640⟩,⟨Z2429,(R Z5699 u120 120),Z2429,Z2429⟩⟩,⟨⟨(R u65 Z431 65),Z3739,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1075,(R Z4711 u120 120),Z1075,Z1075⟩,⟨(R u44 Z1826 44),(R Z5337 u120 120),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2648,Z5828,Z2648,Z2648⟩⟩,⟨⟨Z609,Z4063,Z609,Z609⟩,⟨Z1235,Z4841,Z1235,Z1235⟩,⟨(R u7 Z1997 7),Z5452,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2864,(R Z6992 u28 28),Z2864,Z2864⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3326,(R Z7752 u28 28),(R u1 Z43 1)⟩,⟨Z785,Z4340,Z785,Z785⟩,⟨(R Z1496 u125 125),(R Z4999 u120 120),(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u44 Z2255 44),Z5609,(R u44 Z2255 44),(R u44 Z2255 44)⟩⟩,⟨⟨(R u7 Z312 7),Z3566,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z961,(R Z4543 u120 120),Z961,Z961⟩,⟨(R u1 Z1674 1),Z5251,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2463,Z5728,Z2463,Z2463⟩⟩,⟨⟨Z476,Z3803,Z476,Z476⟩,⟨Z1108,Z4749,Z1108,Z1108⟩,⟨Z1863,Z5359,Z1863,Z1863⟩,⟨Z2671,Z6733,Z2671,Z2671⟩⟩,⟨⟨Z647,(R Z4112 u120 120),Z647,Z647⟩,⟨Z1288,Z4863,Z1288,Z1288⟩,⟨Z2047,Z5481,Z2047,Z2047⟩,⟨(R u57 Z2947 57),Z7080,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩⟩,⟨⟨⟨Z163,Z3380,Z163,Z163⟩,⟨Z805,Z4384,Z805,Z805⟩,⟨Z1554,Z5021,Z1554,Z1554⟩,⟨(R Z2321 u61 61),Z5636,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨Z334,Z3615,Z334,Z334⟩,⟨(R u84 Z1011 84),Z4595,(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R u98 Z1749 98),Z5273,(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2507,(R Z5758 u120 120),Z2507,Z2507⟩⟩,⟨⟨(R u75 Z520 75),Z3863,(R u75 Z520 75),(R u75 Z520 75)⟩,⟨(R u7 Z1143 7),Z4790,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1909,Z5380,Z1909,Z1909⟩,⟨(R u54 Z2726 54),Z6876,(R u54 Z2726 54),(R u54 Z2726 54)⟩⟩,⟨⟨Z682,Z4219,Z682,Z682⟩,⟨Z1341,Z4885,Z1341,Z1341⟩,⟨(R Z2081 u120 120),Z5519,(R Z2081 u120 120),(R Z2081 u120 120)⟩,⟨(R u127 (R u121 Z3045 121) 127),(R Z7322 u28 28),(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3452,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),Z4431,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u127 Z1592 127),Z5052,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u126 Z2386 126),(R Z5669 u120 120),(R u126 Z2386 126),(R u126 Z2386 126)⟩⟩,⟨⟨(R u71 Z366 71),Z3691,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1046,(R Z4640 u120 120),Z1046,Z1046⟩,⟨Z1794,Z5303,Z1794,Z1794⟩,⟨(R (R (R u114 Z2608 114) u118 118) u122 122),(R Z5793 u120 120),(R (R (R u114 Z2608 114) u118 118) u122 122),(R (R (R u114 Z2608 114) u118 118) u122 122)⟩⟩,⟨⟨Z557,Z4007,Z557,Z557⟩,⟨Z1182,Z4819,Z1182,Z1182⟩,⟨(R u98 Z1957 98),Z5413,(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u62 (R u54 Z2781 54) 62),Z6919,(R u62 (R u54 Z2781 54) 62),(R u62 (R u54 Z2781 54) 62)⟩⟩,⟨⟨Z704,Z4260,Z704,Z704⟩,⟨(R u84 Z1422 84),Z4944,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2136,Z5543,Z2136,Z2136⟩,⟨(R (R Z3123 u108 108) u122 122),(R Z7357 u28 28),(R (R Z3123 u108 108) u122 122),(R (R Z3123 u108 108) u122 122)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u127 Z3242 127),(R Z7424 u28 28),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4272,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u84 Z1428 84),Z4950,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2185 u108 108) u122 122),Z5552,(R (R Z2185 u108 108) u122 122),(R (R Z2185 u108 108) u122 122)⟩⟩,⟨⟨Z247,Z3470,Z247,Z247⟩,⟨(R Z885 u20 20),Z4441,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨Z1600,Z5201,Z1600,Z1600⟩,⟨(R u126 Z2394 126),Z5676,(R u126 Z2394 126),(R u126 Z2394 126)⟩⟩,⟨⟨Z386,Z3708,Z386,Z386⟩,⟨Z1053,(R Z4661 u120 120),Z1053,Z1053⟩,⟨Z1805,(R Z5310 u120 120),Z1805,Z1805⟩,⟨Z2630,Z5800,Z2630,Z2630⟩⟩,⟨⟨(R u75 Z574 75),Z4023,(R u75 Z574 75),(R u75 Z574 75)⟩,⟨(R Z1205 u20 20),Z4827,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z1974 u118 118),Z5429,(R Z1974 u118 118),(R Z1974 u118 118)⟩,⟨Z2826,Z6926,Z2826,Z2826⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u127 (R u126 Z3293 126) 127),(R Z7592 u28 28),(R u65 Z30 65)⟩,⟨Z770,Z4319,Z770,Z770⟩,⟨(R (R Z1469 u30 30) u61 61),Z4979,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u44 Z2244 44),Z5589,(R u44 Z2244 44),(R u44 Z2244 44)⟩⟩,⟨⟨Z295,Z3521,Z295,Z295⟩,⟨Z917,Z4496,Z917,Z917⟩,⟨Z1649,Z5231,Z1649,Z1649⟩,⟨(R u127 Z2435 127),Z5710,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨Z456,Z3754,Z456,Z456⟩,⟨Z1082,(R Z4724 u120 120),Z1082,Z1082⟩,⟨Z1837,Z5343,Z1837,Z1837⟩,⟨Z2656,(R Z5835 u120 120),Z2656,Z2656⟩⟩,⟨⟨Z625,Z4072,Z625,Z625⟩,⟨(R u57 Z1248 57),Z4847,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u71 Z2016 71),Z5465,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R Z2874 u120 120),(R Z7000 u28 28),(R Z2874 u120 120),(R Z2874 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3351,Z7836,(R u65 Z66 65)⟩,⟨Z794,(R Z4359 u120 120),Z794,Z794⟩,⟨(R u126 Z1533 126),Z5007,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R u44 Z2260 44),Z5615,(R u44 Z2260 44),(R u44 Z2260 44)⟩⟩,⟨⟨(R u71 Z318 71),Z3575,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u84 Z1000 84),Z4556,(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨(R u65 Z1698 65),Z5258,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2488,Z5736,Z2488,Z2488⟩⟩,⟨⟨Z482,Z3824,Z482,Z482⟩,⟨(R Z1124 u118 118),Z4774,(R Z1124 u118 118),(R Z1124 u118 118)⟩,⟨Z1893,Z5365,Z1893,Z1893⟩,⟨(R u114 Z2694 114),(R Z6769 u28 28),(R u114 Z2694 114),(R u114 Z2694 114)⟩⟩,⟨⟨Z653,Z4195,Z653,Z653⟩,⟨Z1315,Z4869,Z1315,Z1315⟩,⟨Z2057,Z5489,Z2057,Z2057⟩,⟨(R u121 Z2961 121),(R Z7132 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨Z182,Z3388,Z182,Z182⟩,⟨Z810,Z4403,Z810,Z810⟩,⟨Z1564,Z5027,Z1564,Z1564⟩,⟨Z2336,Z5653,Z2336,Z2336⟩⟩,⟨⟨(R u7 Z339 7),Z3642,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u84 Z1016 84),(R Z4611 u120 120),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u98 Z1756 98),Z5280,(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R u121 (R u114 Z2538 114) 121),Z5769,(R u121 (R u114 Z2538 114) 121),(R u121 (R u114 Z2538 114) 121)⟩⟩,⟨⟨(R u75 Z529 75),Z3881,(R u75 Z529 75),(R u75 Z529 75)⟩,⟨(R u71 Z1158 71),(R Z4796 u120 120),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1921,Z5390,Z1921,Z1921⟩,⟨Z2757,Z6889,Z2757,Z2757⟩⟩,⟨⟨Z689,Z4235,Z689,Z689⟩,⟨Z1369,Z4899,Z1369,Z1369⟩,⟨(R u57 Z2095 57),Z5525,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7336,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R u127 Z3246 127),(R Z7448 u28 28),(R u1 Z13 1)⟩,⟨(R u75 (R u71 Z736 71) 75),Z4283,(R u75 (R u71 Z736 71) 75),(R u75 (R u71 Z736 71) 75)⟩,⟨Z1432,Z4958,Z1432,Z1432⟩,⟨(R u44 Z2197 44),(R Z5563 u120 120),(R u44 Z2197 44),(R u44 Z2197 44)⟩⟩,⟨⟨Z270,Z3475,Z270,Z270⟩,⟨(R u114 (R u84 Z894 84) 114),Z4452,(R u114 (R u84 Z894 84) 114),(R u114 (R u84 Z894 84) 114)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z5206,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R Z2422 u63 63),Z5682,(R Z2422 u63 63),(R Z2422 u63 63)⟩⟩,⟨⟨(R u65 Z418 65),Z3725,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1062,Z4668,Z1062,Z1062⟩,⟨(R Z1815 u67 67),Z5320,(R Z1815 u67 67),(R Z1815 u67 67)⟩,⟨Z2640,(R Z5811 u120 120),Z2640,Z2640⟩⟩,⟨⟨(R u75 Z580 75),Z4036,(R u75 Z580 75),(R u75 Z580 75)⟩,⟨Z1210,Z4833,Z1210,Z1210⟩,⟨(R u7 Z1986 7),Z5444,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R Z2847 u63 63),Z6937,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u67 67),(R u126 Z3306 126),(R Z7633 u28 28),(R (R u65 Z34 65) u67 67)⟩,⟨Z774,Z4327,Z774,Z774⟩,⟨Z1475,Z4987,Z1475,Z1475⟩,⟨(R u44 Z2248 44),(R Z5595 u120 120),(R u44 Z2248 44),(R u44 Z2248 44)⟩⟩,⟨⟨(R u7 Z302 7),Z3546,(R u7 Z302 7),(R u7 Z302 7)⟩,⟨Z943,Z4519,Z943,Z943⟩,⟨Z1654,Z5243,Z1654,Z1654⟩,⟨(R u127 Z2443 127),Z5718,(R u127 Z2443 127),(R u127 Z2443 127)⟩⟩,⟨⟨Z462,Z3762,Z462,Z462⟩,⟨(R u54 Z1089 54),Z4741,(R u54 Z1089 54),(R u54 Z1089 54)⟩,⟨(R u98 Z1848 98),Z5350,(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨Z2660,(R Z5850 u120 120),Z2660,Z2660⟩⟩,⟨⟨Z632,Z4092,Z632,Z632⟩,⟨(R u121 Z1271 121),Z4852,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u71 Z2022 71),(R Z5470 u120 120),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u54 Z2890 54),Z7061,(R u54 Z2890 54),(R u54 Z2890 54)⟩⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z3357,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨Z798,Z4371,Z798,Z798⟩,⟨(R u126 Z1541 126),Z5012,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u44 Z2267 44),Z5623,(R u44 Z2267 44),(R u44 Z2267 44)⟩⟩,⟨⟨(R u71 Z324 71),Z3593,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u84 Z1004 84),Z4571,(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u65 Z1704 65),Z5264,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2500,(R Z5747 u120 120),Z2500,Z2500⟩⟩,⟨⟨Z486,Z3835,Z486,Z486⟩,⟨(R Z1128 u118 118),(R Z4781 u120 120),(R Z1128 u118 118),(R Z1128 u118 118)⟩,⟨Z1898,Z5371,Z1898,Z1898⟩,⟨(R u84 Z2701 84),(R Z6808 u28 28),(R u84 Z2701 84),(R u84 Z2701 84)⟩⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z4203,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,⟨Z1326,Z4874,Z1326,Z1326⟩,⟨Z2069,Z5501,Z2069,Z2069⟩,⟨Z3018,(R Z7297 u28 28),Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),Z3441,(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u1 Z823 1),(R Z4412 u120 120),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u127 Z1583 127),Z5037,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R Z2345 u125 125),(R Z5660 u120 120),(R Z2345 u125 125),(R Z2345 u125 125)⟩⟩,⟨⟨(R u7 Z343 7),Z3649,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u84 Z1020 84),Z4623,(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1765,Z5287,Z1765,Z1765⟩,⟨(R u121 Z2547 121),(R Z5780 u120 120),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u75 Z538 75),Z3983,(R u75 Z538 75),(R u75 Z538 75)⟩,⟨(R u71 Z1167 71),Z4809,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u54 Z1927 54),Z5398,(R u54 Z1927 54),(R u54 Z1927 54)⟩,⟨(R (R Z2766 u118 118) u125 125),Z6894,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨Z693,(R Z4243 u120 120),Z693,Z693⟩,⟨(R u75 Z1375 75),Z4925,(R u75 Z1375 75),(R u75 Z1375 75)⟩,⟨(R u121 Z2119 121),Z5532,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u121 Z3060 121),Z7341,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u127 Z3256 127),(R Z7512 u28 28),(R u1 Z17 1)⟩,⟨(R u71 Z745 71),Z4300,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u84 Z1437 84),Z4966,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨(R u75 Z2228 75),Z5570,(R u75 Z2228 75),(R u75 Z2228 75)⟩⟩,⟨⟨Z287,Z3498,Z287,Z287⟩,⟨(R u84 Z902 84),(R Z4460 u120 120),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1635,Z5212,Z1635,Z1635⟩,⟨(R Z2426 u63 63),(R Z5690 u120 120),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R u75 (R u65 Z427 65) 75),Z3733,(R u75 (R u65 Z427 65) 75),(R u75 (R u65 Z427 65) 75)⟩,⟨Z1072,(R Z4700 u120 120),Z1072,Z1072⟩,⟨(R u44 Z1823 44),Z5330,(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨Z2645,Z5819,Z2645,Z2645⟩⟩,⟨⟨(R Z598 u108 108),Z4055,(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1222,Z4838,Z1222,Z1222⟩,⟨(R u7 Z1993 7),Z5449,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R Z2851 u63 63),(R Z6972 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3321,(R Z7691 u28 28),(R u1 Z38 1)⟩,⟨Z782,Z4332,Z782,Z782⟩,⟨Z1487,Z4993,Z1487,Z1487⟩,⟨(R u44 Z2252 44),(R Z5605 u120 120),(R u44 Z2252 44),(R u44 Z2252 44)⟩⟩,⟨⟨(R u7 Z308 7),Z3551,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R u84 Z950 84),Z4536,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1658,Z5248,Z1658,Z1658⟩,⟨Z2454,Z5723,Z2454,Z2454⟩⟩,⟨⟨Z470,Z3789,Z470,Z470⟩,⟨Z1104,Z4746,Z1104,Z1104⟩,⟨(R u98 Z1856 98),Z5355,(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨Z2664,(R Z5869 u120 120),Z2664,Z2664⟩⟩,⟨⟨Z641,Z4107,Z641,Z641⟩,⟨(R u121 Z1279 121),Z4859,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2041,Z5476,Z2041,Z2041⟩,⟨(R u57 Z2940 57),Z7073,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3375,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z802,Z4379,Z802,Z802⟩,⟨(R u126 Z1546 126),Z5017,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R (R Z2318 u46 46) u61 61),Z5633,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩⟩,⟨⟨(R u71 Z331 71),Z3610,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u84 Z1008 84),(R Z4580 u120 120),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u98 Z1743 98),Z5269,(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2504,Z5754,Z2504,Z2504⟩⟩,⟨⟨Z490,Z3859,Z490,Z490⟩,⟨(R u7 Z1137 7),Z4787,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z1903,Z5377,Z1903,Z1903⟩,⟨(R u114 (R u84 Z2708 84) 114),(R Z6847 u28 28),(R u114 (R u84 Z2708 84) 114),(R u114 (R u84 Z2708 84) 114)⟩⟩,⟨⟨Z679,Z4213,Z679,Z679⟩,⟨(R Z1338 u122 122),(R Z4880 u120 120),(R Z1338 u122 122),(R Z1338 u122 122)⟩,⟨Z2078,Z5509,Z2078,Z2078⟩,⟨(R u57 Z3032 57),(R Z7310 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3447,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z847 65),Z4424,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u127 Z1589 127),(R Z5048 u120 120),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u126 Z2380 126),Z5665,(R u126 Z2380 126),(R u126 Z2380 126)⟩⟩,⟨⟨(R u71 Z363 71),Z3670,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1032,Z4635,Z1032,Z1032⟩,⟨Z1789,Z5294,Z1789,Z1789⟩,⟨(R u114 (R u98 Z2589 98) 114),(R Z5786 u120 120),(R u114 (R u98 Z2589 98) 114),(R u114 (R u98 Z2589 98) 114)⟩⟩,⟨⟨(R u75 (R Z544 u67 67) 75),Z3997,(R u75 (R Z544 u67 67) 75),(R u75 (R Z544 u67 67) 75)⟩,⟨(R u71 Z1174 71),Z4815,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u98 Z1951 98),Z5408,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R Z2771 u125 125),Z6899,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z701,Z4255,Z701,Z701⟩,⟨(R u75 Z1386 75),Z4935,(R u75 Z1386 75),(R u75 Z1386 75)⟩,⟨(R u121 Z2126 121),(R Z5539 u120 120),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R Z3119 u122 122),(R Z7353 u28 28),(R Z3119 u122 122),(R Z3119 u122 122)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u127 (R Z3260 u125 125) 127),Z7587,(R u65 Z22 65)⟩,⟨(R u71 Z751 71),Z4307,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1443,Z4972,Z1443,Z1443⟩,⟨(R u75 Z2234 75),Z5582,(R u75 Z2234 75),(R u75 Z2234 75)⟩⟩,⟨⟨Z291,Z3505,Z291,Z291⟩,⟨(R u114 (R u84 Z906 84) 114),Z4484,(R u114 (R u84 Z906 84) 114),(R u114 (R u84 Z906 84) 114)⟩,⟨Z1641,Z5220,Z1641,Z1641⟩,⟨(R u127 Z2430 127),(R Z5702 u120 120),(R u127 Z2430 127),(R u127 Z2430 127)⟩⟩,⟨⟨Z440,Z3741,Z440,Z440⟩,⟨Z1076,(R Z4712 u120 120),Z1076,Z1076⟩,⟨(R u44 Z1827 44),Z5338,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨Z2649,(R Z5829 u120 120),Z2649,Z2649⟩⟩,⟨⟨Z615,Z4064,Z615,Z615⟩,⟨(R u57 Z1239 57),Z4842,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2007 71),Z5460,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u127 Z2865 127),(R Z6994 u28 28),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3328,(R Z7753 u28 28),(R u65 Z62 65)⟩,⟨Z787,Z4343,Z787,Z787⟩,⟨(R Z1497 u125 125),Z5000,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u44 Z2256 44),Z5610,(R u44 Z2256 44),(R u44 Z2256 44)⟩⟩,⟨⟨(R u7 Z314 7),Z3569,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z969 u67 67),(R Z4544 u120 120),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z5253,(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨(R u44 Z2472 44),(R Z5729 u120 120),(R u44 Z2472 44),(R u44 Z2472 44)⟩⟩,⟨⟨Z478,Z3818,Z478,Z478⟩,⟨Z1110,Z4768,Z1110,Z1110⟩,⟨(R Z1869 u108 108),(R Z5360 u120 120),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨Z2672,(R Z6738 u28 28),Z2672,Z2672⟩⟩,⟨⟨Z649,Z4115,Z649,Z649⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4864,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2052,Z5483,Z2052,Z2052⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z7097 u28 28),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3382,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z806,Z4387,Z806,Z806⟩,⟨Z1555,Z5022,Z1555,Z1555⟩,⟨Z2323,Z5645,Z2323,Z2323⟩⟩,⟨⟨(R u7 Z335 7),Z3616,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u84 Z1012 84),Z4596,(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R u114 (R u98 Z1750 98) 114),(R Z5274 u120 120),(R u114 (R u98 Z1750 98) 114),(R u114 (R u98 Z1750 98) 114)⟩,⟨(R u57 Z2518 57),Z5759,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u75 Z522 75),Z3864,(R u75 Z522 75),(R u75 Z522 75)⟩,⟨(R u7 Z1145 7),Z4791,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z1911,Z5383,Z1911,Z1911⟩,⟨(R u54 Z2729 54),Z6885,(R u54 Z2729 54),(R u54 Z2729 54)⟩⟩,⟨⟨Z683,Z4223,Z683,Z683⟩,⟨(R Z1363 u28 28),(R Z4886 u120 120),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R Z2082 u120 120),Z5521,(R Z2082 u120 120),(R Z2082 u120 120)⟩,⟨(R u121 Z3046 121),Z7326,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z3454,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z854 65),Z4432,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u127 Z1594 127),(R Z5054 u120 120),(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u126 Z2388 126),Z5670,(R u126 Z2388 126),(R u126 Z2388 126)⟩⟩,⟨⟨(R u71 Z367 71),Z3692,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1047,Z4643,Z1047,Z1047⟩,⟨Z1796,(R Z5304 u120 120),Z1796,Z1796⟩,⟨Z2613,Z5794,Z2613,Z2613⟩⟩,⟨⟨(R u44 Z559 44),Z4011,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1184,Z4822,Z1184,Z1184⟩,⟨Z1959,(R Z5415 u120 120),Z1959,Z1959⟩,⟨(R u62 (R u54 Z2786 54) 62),Z6920,(R u62 (R u54 Z2786 54) 62),(R u62 (R u54 Z2786 54) 62)⟩⟩,⟨⟨Z705,Z4263,Z705,Z705⟩,⟨Z1423,Z4945,Z1423,Z1423⟩,⟨(R u44 Z2140 44),Z5544,(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨(R u126 Z3202 126),(R Z7360 u28 28),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p44213 ok44213)
