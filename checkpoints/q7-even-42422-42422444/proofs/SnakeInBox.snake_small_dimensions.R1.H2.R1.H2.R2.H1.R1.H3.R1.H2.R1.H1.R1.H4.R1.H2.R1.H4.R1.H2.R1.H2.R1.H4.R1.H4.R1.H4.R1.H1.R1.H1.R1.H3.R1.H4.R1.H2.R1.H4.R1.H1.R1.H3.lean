import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1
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
private def s35899 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3309867) (lf 90117) (lf 90117)) (node (lf 12013887651) (lf 105564659515436) (lf 12013887651) (lf 12013887651)) (node (lf 34638576148527) (lf 8781280757807751200776) (lf 34638576148527) (lf 34638576148527)) (node (lf 15772459235) (lf 7674638250666331865110) (lf 15772459235) (lf 15772459235))) (node (node (lf 9740205143287027277830) (lf 3490135) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 58827831894059) (lf 117660227125306) (lf 58827831894059) (lf 58827831894059)) (node (lf 98531217785703672605851654) (lf 7969741112153366380552) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 129207851638955) (lf 828753601907441700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1812111379) (lf 1116976279532273688) (lf 1812111379) (lf 1812111379)) (node (lf 62125695688749) (lf 128658296356966) (lf 62125695688749) (lf 62125695688749)) (node (lf 13893198023) (lf 7674521151578461880332) (lf 13893198023) (lf 13893198023)) (node (lf 2007251) (lf 891817192172601406) (lf 2007251) (lf 2007251))) (node (node (lf 119307280507017) (lf 15704342539) (lf 119307280507017) (lf 119307280507017)) (node (lf 135802102669463) (lf 134704133701664) (lf 135802102669463) (lf 135802102669463)) (node (lf 66526426882121) (lf 7674593213570546450452) (lf 66526426882121) (lf 66526426882121)) (lf 3195139))) (node (node (node (lf 1335429) (lf 3522869) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 8855401020266358947884) (lf 99517413499043) (lf 99517413499043)) (node (lf 1581121) (lf 675614713043927048) (lf 1581121) (lf 1581121)) (node (lf 15906676933) (lf 7674755344256643710998) (lf 15906676933) (lf 15906676933))) (node (node (lf 1206988890263601156) (lf 3359083) (lf 1206988890263601156) (lf 1206988890263601156)) (node (lf 8633913990596238000266) (lf 8855491099955487916090) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 44535120453641) (lf 855785093397463048) (lf 44535120453641) (lf 44535120453641)) (node (lf 1957999) (lf 7674737337554715590692) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 12080021511) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 1103473177297993736) (lf 106114751766673) (lf 106114751766673)) (node (lf 101553901350691461298454544) (lf 828753600296828940) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986798679) (lf 7969885257028256448574) (lf 7986798679) (lf 7986798679))) (node (node (lf 14698143899) (lf 1117018060974129252) (lf 14698143899) (lf 14698143899)) (node (lf 12416639129) (lf 1103500667102363686) (lf 12416639129) (lf 12416639129)) (node (lf 1117015867454570648) (lf 972878684514615316) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3260681))) (node (node (node (lf 2483101701) (lf 3506497) (lf 2483101701) (lf 2483101701)) (node (lf 10846928735012479320070) (lf 125356405981236) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1597507) (lf 7231817306008113594376) (lf 1597507) (lf 1597507)) (node (lf 16040911015) (lf 792723697592205344) (lf 16040911015) (lf 16040911015))) (node (node (lf 1433745) (lf 3473779) (lf 1433745) (lf 1433745)) (node (lf 130303739125901) (lf 14362001480) (lf 130303739125901) (lf 130303739125901)) (node (lf 14698537163) (lf 8781532959386884407304) (lf 14698537163) (lf 14698537163)) (node (lf 16175194319) (lf 7305793449980110340134) (lf 16175194319) (lf 16175194319))) (node (node (lf 47832447000599) (lf 1116992772475125814) (lf 47832447000599) (lf 47832447000599)) (node (lf 12282388643) (lf 1103478675124649996) (lf 12282388643) (lf 12282388643)) (node (lf 14430134467) (lf 7305793435686459179020) (lf 14430134467) (lf 14430134467)) (lf 25233924184)) (node (node (lf 2214846491) (lf 102264782405656) (lf 2214846491) (lf 2214846491)) (node (lf 1414164371814629402) (lf 134704134553680) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15101255887) (lf 693636808134836246) (lf 15101255887) (lf 15101255887)) (lf 3195157))) (node (node (node (lf 13221666949) (lf 3162443) (lf 13221666949) (lf 13221666949)) (node (lf 1450151) (lf 123157516910646) (lf 1450151) (lf 1450151)) (node (lf 8338874188302428700867) (lf 6272631650169745866760) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 1974501) (lf 108863999754272) (lf 1974501) (lf 1974501))) (node (node (lf 5435957261) (lf 94567060045835) (lf 5435957261) (lf 5435957261)) (node (lf 7449468971) (lf 136353804124246) (lf 7449468971) (lf 7449468971)) (node (lf 129756332376260) (lf 6272559594774731063308) (lf 129756332376260) (lf 129756332376260)) (node (lf 16175194321) (lf 7969876238833885413418) (lf 16175194321) (lf 16175194321))) (node (node (lf 1253401) (lf 963875882433953856) (lf 1253401) (lf 1253401)) (node (lf 9002857885867424645268) (lf 1103500665894404116) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 16577667287) (lf 7674539170375017906196) (lf 16577667287) (lf 16577667287)) (lf 2023663)) (node (node (lf 10625756950164884619280) (lf 8855401009271242670104) (lf 10625756950164884619280) (lf 10625756950164884619280)) (node (lf 12953559227) (lf 1103500669920936016) (lf 12953559227) (lf 12953559227)) (node (lf 6510223393) (lf 6493992586751244533782) (lf 6510223393) (lf 6510223393)) (lf 3244321)))) (node (node (node (node (lf 155655) (lf 3440941) (lf 155655) (lf 155655)) (node (lf 29140078338083) (lf 1008900880974020652) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691372703) (lf 6051198663690790535176) (lf 106115691372703) (lf 106115691372703)) (node (lf 15504007363) (lf 936849887629803542) (lf 15504007363) (lf 15504007363))) (node (node (lf 106507) (lf 3318163) (lf 106507) (lf 106507)) (node (lf 90068884532267569981440010) (lf 126456320278586) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 127007486173379) (lf 7231889363602151653384) (lf 127007486173379) (lf 127007486173379)) (node (lf 1062978719843958954) (lf 7305676355290286866468) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 3422740499) (lf 11543085063) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672337) (lf 136355146301546) (lf 62125695672337) (lf 62125695672337)) (node (lf 16040714439) (lf 738667307118886924) (lf 16040714439) (lf 16040714439)) (node (lf 2023603) (lf 936856486981271620) (lf 2023603) (lf 2023603))) (node (node (lf 828746454143238280) (lf 16644104312) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925158) (lf 134702523777060) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 53332287234073) (lf 7231889370199221420052) (lf 53332287234073) (lf 53332287234073)) (lf 3285391))) (node (node (node (lf 1335431) (lf 3359035) (lf 1335431) (lf 1335431)) (node (lf 15369347237) (lf 8634103141776224976940) (lf 15369347237) (lf 15369347237)) (node (lf 175926222913568) (lf 6493929528659879837704) (lf 175926222913568) (lf 175926222913568)) (node (lf 61029808365639) (lf 855768595756744730) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 1155205) (lf 3539307) (lf 1155205) (lf 1155205)) (node (lf 26941055131661) (lf 123158187999296) (lf 26941055131661) (lf 26941055131661)) (node (lf 48933166948361) (lf 936849886690279432) (lf 48933166948361) (lf 48933166948361)) (node (lf 62129856897071) (lf 828755801064947750) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 99516071190675) (lf 963869282075574283) (lf 99516071190675) (lf 99516071190675)) (node (lf 132504104607889) (lf 1103486371437723656) (lf 132504104607889) (lf 132504104607889)) (node (lf 15101206673) (lf 828755799320117260) (lf 15101206673) (lf 15101206673)) (node (lf 16712130775) (lf 7674737355146901635140) (lf 16712130775) (lf 16712130775))) (node (node (lf 120409073868947) (lf 1117021359509012586) (lf 120409073868947) (lf 120409073868947)) (node (lf 106115288703129) (lf 1103500667370799146) (lf 106115288703129) (lf 106115288703129)) (node (lf 6107586587) (lf 7305793440084505690132) (lf 6107586587) (lf 6107586587)) (lf 3195149))) (node (node (node (lf 4630618117) (lf 3195205) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120685952352403462) (lf 136351522422836) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 5033746499) (lf 738665108095631368) (lf 5033746499) (lf 5033746499)) (node (lf 131407143526567) (lf 792724797103849504) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1695883) (lf 3375481) (lf 1695883) (lf 1695883)) (node (lf 8707709976289488486564) (lf 15435874376) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 15772377291) (lf 8781541966586139164680) (lf 15772377291) (lf 15772377291)) (node (lf 16040943823) (lf 7674737338654227218470) (lf 16040943823) (lf 16040943823))) (node (node (lf 84023517546404981246148614) (lf 963872583899070522) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 6863008549520194945170) (lf 1103490769752735756) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 981902380672499858) (lf 7969903243938975268876) (lf 981902380672499858) (lf 981902380672499858)) (lf 2105581)) (node (node (lf 4228112411) (lf 963853888912949272) (lf 4228112411) (lf 4228112411)) (node (lf 105016045559987) (lf 1103490773108179006) (lf 105016045559987) (lf 105016045559987)) (node (lf 1843359) (lf 7969687076654419230742) (lf 1843359) (lf 1843359)) (lf 3211543))) (node (node (node (lf 188423) (lf 3293515) (lf 188423) (lf 188423)) (node (lf 12416589989) (lf 131953610063926) (lf 12416589989) (lf 12416589989)) (node (lf 1459205866317692932) (lf 7231862342004387381256) (lf 1459205866317692932) (lf 1459205866317692932)) (node (lf 1925227) (lf 891817184522125344) (lf 1925227) (lf 1925227))) (node (node (lf 3288604689) (lf 117656804573195) (lf 3288604689) (lf 3288604689)) (node (lf 11879702699) (lf 128657491050586) (lf 11879702699) (lf 11879702699)) (node (lf 129756332327052) (lf 7231790286609372577804) (lf 129756332327052) (lf 129756332327052)) (node (lf 17248952529) (lf 891813893100847152) (lf 17248952529) (lf 17248952529))) (node (node (lf 18143619768329) (lf 1116998270033264704) (lf 18143619768329) (lf 18143619768329)) (node (lf 34638307581975) (lf 1103489670912180246) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134471) (lf 909808493555613716) (lf 14430134471) (lf 14430134471)) (lf 2105593)) (node (node (lf 1335331) (lf 8634112137980363456536) (lf 1335331) (lf 1335331)) (node (lf 12953559221) (lf 5682227753418909384712) (lf 12953559221) (lf 12953559221)) (node (lf 17248821465) (lf 7969732112650693017622) (lf 17248821465) (lf 17248821465)) (lf 3195173)))) (node (node (node (node (lf 548875) (lf 3211569) (lf 548875) (lf 548875)) (node (lf 55528894341157) (lf 125355869110316) (lf 55528894341157) (lf 55528894341157)) (node (lf 105015911309487) (lf 7010429355525432049672) (lf 105015911309487) (lf 105015911309487)) (node (lf 8634112179769926238370) (lf 7674701301061115166742) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1155211) (lf 3391845) (lf 1155211) (lf 1155211)) (node (lf 129204227498147) (lf 8412697184591615311930) (lf 129204227498147) (lf 129204227498147)) (node (lf 1035941177349128326) (lf 7969759126551875895304) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1941739) (lf 855785095276511268) (lf 1941739) (lf 1941739))) (node (node (lf 12013707411) (lf 963864887317676076) (lf 12013707411) (lf 12013707411)) (node (lf 11216124835161333678096) (lf 8855491120846208843872) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 62127843434569) (lf 891789696731185164) (lf 62127843434569) (lf 62127843434569)) (node (lf 1108019663920054450) (lf 972886383511928902) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 972878684850651272) (lf 1026938369496236043) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 9076653868811560468630) (lf 1103492970386636836) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 136904298930391) (lf 7305703368091958116372) (lf 136904298930391) (lf 136904298930391)) (lf 3350935))) (node (node (node (lf 1597579) (lf 3522875) (lf 1597579) (lf 1597579)) (node (lf 99517413499013) (lf 100067638165556) (lf 99517413499013) (lf 99517413499013)) (node (lf 106115557171377) (lf 7305586267904576503816) (lf 106115557171377) (lf 106115557171377)) (node (lf 61029808136231) (lf 828753601236353050) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 253963) (lf 3408241) (lf 253963) (lf 253963)) (node (lf 1351106279510458380) (lf 131954281152576) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 12101460469257547055112) (lf 7305766411889671651336) (lf 12101460469257547055112) (lf 12101460469257547055112)) (node (lf 110620845065368920025317422) (lf 7969786164642314584102) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 99516071190661) (lf 12214919222) (lf 99516071190661) (lf 99516071190661)) (node (lf 3959857203) (lf 1103496267042521096) (lf 3959857203) (lf 3959857203)) (node (lf 1728595) (lf 7674638245168773726220) (lf 1728595) (lf 1728595)) (node (lf 2023607) (lf 7969930296323065118788) (lf 2023607) (lf 2023607))) (node (node (lf 12684845197) (lf 94568200896536) (lf 12684845197) (lf 12684845197)) (node (lf 136901614280857) (lf 1103490772168654896) (lf 136901614280857) (lf 136901614280857)) (node (lf 14698504347) (lf 8781532965983954173972) (lf 14698504347) (lf 14698504347)) (lf 3326221))) (node (node (node (lf 9463472261) (lf 3211591) (lf 9463472261) (lf 9463472261)) (node (lf 12282355879) (lf 105565330604086) (lf 12282355879) (lf 12282355879)) (node (lf 13624713411) (lf 855758700152094728) (lf 13624713411) (lf 13624713411)) (node (lf 131407143297191) (lf 936839987327189024) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 1433759) (lf 3473785) (lf 1433759) (lf 1433759)) (node (lf 8707709976289488437388) (lf 1008923970718318664) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 15906513099) (lf 7969930263337716285448) (lf 15906513099) (lf 15906513099)) (node (lf 8855513644349823500462) (lf 7969930279830390702118) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 100615985504407) (lf 1080966172666970123) (lf 100615985504407) (lf 100615985504407)) (node (lf 169328347856916) (lf 1103472078591655956) (lf 169328347856916) (lf 169328347856916)) (node (lf 65426780905495) (lf 6272568606372032331796) (lf 65426780905495) (lf 65426780905495)) (lf 1941693)) (node (node (lf 1302683) (lf 119856968712216) (lf 1302683) (lf 1302683)) (node (lf 105015911276715) (lf 1103500669115629636) (lf 105015911276715) (lf 105015911276715)) (node (lf 1794255) (lf 101165136347158) (lf 1794255) (lf 1794255)) (lf 3490073))) (node (node (node (lf 1237127) (lf 3244369) (lf 1237127) (lf 1237127)) (node (lf 1515685) (lf 8855401025763917086774) (lf 1515685) (lf 1515685)) (node (lf 125357547602052) (lf 6272640657369000624136) (lf 125357547602052) (lf 125357547602052)) (node (lf 1630363545428901930) (lf 909834881834975264) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 11879456909) (lf 774702707851493400) (lf 11879456909) (lf 11879456909)) (node (lf 11745452199) (lf 126458870415456) (lf 11745452199) (lf 11745452199)) (node (lf 7449747535) (lf 7969660049559096819724) (lf 7449747535) (lf 7449747535)) (node (lf 974931) (lf 7674728336952530599984) (lf 974931) (lf 974931))) (node (node (lf 48930482233365) (lf 1138760) (lf 48930482233365) (lf 48930482233365)) (node (lf 11437512780695877238806) (lf 134702523695130) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 14430036119) (lf 7305649324896429572116) (lf 14430036119) (lf 14430036119)) (lf 17249018097)) (node (node (lf 3422871587) (lf 8486313016404165951532) (lf 3422871587) (lf 3422871587)) (node (lf 1548469) (lf 6272523563778688778248) (lf 1548469) (lf 1548469)) (node (lf 1859683) (lf 7674593214670058078230) (lf 1859683) (lf 1859683)) (lf 3211559)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3375413) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10773348923200854310916) (lf 136350985551916) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12819325087) (lf 7674512142180183867400) (lf 12819325087) (lf 12819325087)) (node (lf 195719848542244) (lf 7969876227838769135638) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 1155085) (lf 3359079) (lf 1155085) (lf 1155085)) (node (lf 129205167022243) (lf 8855446063959214129210) (lf 129205167022243) (lf 129205167022243)) (node (lf 44535120453701) (lf 7305703361494888349704) (lf 44535120453701) (lf 44535120453701)) (node (lf 16175177901) (lf 7674701308757696561188) (lf 16175177901) (lf 16175177901))) (node (node (lf 14161207443) (lf 1053936877918584843) (lf 14161207443) (lf 14161207443)) (node (lf 16174686383) (lf 1103464381204840456) (lf 16174686383) (lf 16174686383)) (node (lf 62127843385361) (lf 828752500785184780) (lf 62127843385361) (lf 62127843385361)) (node (lf 2023543) (lf 1071971072872398928) (lf 2023543) (lf 2023543))) (node (node (lf 10404224882845061103626) (lf 1080987064931844192) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 136901614297269) (lf 134702523793446) (lf 136901614297269) (lf 136901614297269)) (node (lf 136354476007638) (lf 882806691967041556) (lf 136354476007638) (lf 136354476007638)) (lf 3383707))) (node (node (node (lf 7158066364012550996100) (lf 3375425) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8412526040113556504708) (lf 12080185396) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1153027620231151800) (lf 8781325793804024987656) (lf 1153027620231151800) (lf 1153027620231151800)) (node (lf 13208400238163494748198) (lf 1071957876719599642) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 81605370723245044590002182) (lf 3539313) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 103915728511147) (lf 8634085138372831739968) (lf 103915728511147) (lf 103915728511147)) (node (lf 12175328513094792527882) (lf 7305793433487435923464) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175194347) (lf 909828290939273254) (lf 16175194347) (lf 16175194347))) (node (node (lf 30238247673875) (lf 1008906378532012039) (lf 30238247673875) (lf 30238247673875)) (node (lf 12550840499) (lf 1103464381473275916) (lf 12550840499) (lf 12550840499)) (node (lf 6107586627) (lf 891813890684928012) (lf 6107586627) (lf 6107586627)) (node (lf 2039929) (lf 8781623070961850581072) (lf 2039929) (lf 2039929))) (node (node (lf 12617728140) (lf 8855211858086892765208) (lf 12617728140) (lf 12617728140)) (node (lf 9150449853405433594008) (lf 134702926594110) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 23354671194) (lf 8781541973183208931348) (lf 23354671194) (lf 23354671194)) (lf 3260687))) (node (node (node (lf 10000375941) (lf 3342663) (lf 10000375941) (lf 10000375941)) (node (lf 11879637157) (lf 12214403126) (lf 11879637157) (lf 11879637157)) (node (lf 14161600707) (lf 936823494652723208) (lf 14161600707) (lf 14161600707)) (node (lf 1892581) (lf 936845484885409824) (lf 1892581) (lf 1892581))) (node (node (lf 1187857) (lf 3219847) (lf 1187857) (lf 1187857)) (node (lf 4228259887) (lf 125358687682646) (lf 4228259887) (lf 4228259887)) (node (lf 15906513093) (lf 5682263784414951669772) (lf 15906513093) (lf 15906513093)) (node (lf 202317723713584) (lf 855785095679164458) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 7895918115861830975622) (lf 12885426183) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 101716973625493) (lf 1103486372243030036) (lf 101716973625493) (lf 101716973625493)) (node (lf 12618104419557713690646) (lf 7674521155976508391444) (lf 12618104419557713690646) (lf 12618104419557713690646)) (lf 17249001663)) (node (node (lf 35736342749209) (lf 128653061865496) (lf 35736342749209) (lf 35736342749209)) (node (lf 855787295844221098) (lf 1103500669249847366) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 1008926177661403294) (lf 936831191234117654) (lf 1008926177661403294) (lf 1008926177661403294)) (lf 3277083))) (node (node (node (lf 9739988966106397196292) (lf 3195219) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1515657) (lf 8855464076158700388406) (lf 1515657) (lf 1515657)) (node (lf 47834058006599) (lf 7231871349203642138632) (lf 47834058006599) (lf 47834058006599)) (node (lf 130307900137643) (lf 936857579513495584) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 14027202705) (lf 963853892201398296) (lf 14027202705) (lf 14027202705)) (node (lf 16040452263) (lf 126459138850916) (lf 16040452263) (lf 16040452263)) (node (lf 14027448523) (lf 6124994649384040972300) (lf 14027448523) (lf 14027448523)) (node (lf 679987) (lf 7969885249331675054128) (lf 679987) (lf 679987))) (node (node (lf 84122774184073) (lf 15033491552) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091751) (lf 16443179040) (lf 105015777091751) (lf 105015777091751)) (node (lf 1777753) (lf 828753600833699860) (lf 1777753) (lf 1777753)) (lf 17248952513)) (node (node (lf 15235063971) (lf 8412535047308448284716) (lf 15235063971) (lf 15235063971)) (node (lf 35738356244527) (lf 7305541231908302716936) (lf 35738356244527) (lf 35738356244527)) (node (lf 7181492323) (lf 7674611229068567592982) (lf 7181492323) (lf 7181492323)) (lf 3326247))))) (node (node (node (node (node (lf 155653) (lf 3326251) (lf 155653) (lf 155653)) (node (lf 15235113123) (lf 8043645201829859950636) (lf 15235113123) (lf 15235113123)) (node (lf 11732417495893667069982) (lf 5534689829625983565832) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 15369789635) (lf 7969786155846221561878) (lf 15369789635) (lf 15369789635))) (node (node (lf 10268778629) (lf 3277145) (lf 10268778629) (lf 10268778629)) (node (lf 58827831861283) (lf 119859250413626) (lf 58827831861283) (lf 58827831861283)) (node (lf 98531217821732469624815622) (lf 8781397851398063046664) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1071986469458690250) (lf 7305658340891777351716) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 3422724115) (lf 810742499986800684) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446959) (lf 131956831289446) (lf 62126769446959) (lf 62126769446959)) (node (lf 1695947) (lf 7969669056758351577100) (lf 1695947) (lf 1695947)) (node (lf 2007219) (lf 936853188446388286) (lf 2007219) (lf 2007219))) (node (node (lf 119309428007063) (lf 16107233392) (lf 119309428007063) (lf 119309428007063)) (node (lf 105015642841239) (lf 134704670638112) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106505241) (lf 8781397857995132813332) (lf 48934106505241) (lf 48934106505241)) (lf 3219847))) (node (node (node (lf 1597573) (lf 3359031) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 8412697176895033917484) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738356162593) (lf 6051207670890045292552) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369543845) (lf 7969903249436533407766) (lf 15369543845) (lf 15369543845))) (node (node (lf 11611021453) (lf 3391851) (lf 11611021453) (lf 11611021453)) (node (lf 8633913991695749628042) (lf 12885491776) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 48933166964745) (lf 882806691161735176) (lf 48933166964745) (lf 48933166964745)) (node (lf 62129856929895) (lf 7969885242734605287460) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 29138736029715) (lf 12080701492) (lf 29138736029715) (lf 29138736029715)) (node (lf 12953460881) (lf 1103475376321282056) (lf 12953460881) (lf 12953460881)) (node (lf 15101206735) (lf 7305658327697637818380) (lf 15101206735) (lf 15101206735)) (node (lf 7986798647) (lf 7969930293024530235454) (lf 7986798647) (lf 7986798647))) (node (node (lf 12550627475) (lf 1080990363466727526) (lf 12550627475) (lf 12550627475)) (node (lf 16711622839) (lf 1103512761730449446) (lf 16711622839) (lf 16711622839)) (node (lf 136354476007576) (lf 1071957876316946452) (lf 136354476007576) (lf 136354476007576)) (lf 3293449))) (node (node (node (lf 4630585349) (lf 3522881) (lf 4630585349) (lf 4630585349)) (node (lf 10847144907794593103878) (lf 126455917625396) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 4765294659) (lf 7305604282303086018568) (lf 4765294659) (lf 4765294659)) (node (lf 16577781959) (lf 882795691481792544) (lf 16577781959) (lf 16577781959))) (node (node (lf 1695889) (lf 3506547) (lf 1695889) (lf 1695889)) (node (lf 103915728511117) (lf 14630469704) (lf 103915728511117) (lf 103915728511117)) (node (lf 15772278987) (lf 7453376393276635529224) (lf 15772278987) (lf 15772278987)) (node (lf 16175194287) (lf 7674728331454972461094) (lf 16175194287) (lf 16175194287))) (node (node (lf 47832447049751) (lf 864793392096739386) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 134702523580428) (lf 12282388627) (lf 12282388627)) (node (lf 14430134419) (lf 7969876222341210996748) (lf 14430134419) (lf 14430134419)) (lf 16711884985)) (node (node (lf 2214846487) (lf 8633913979596758794264) (lf 2214846487) (lf 2214846487)) (node (lf 1414164371814563866) (lf 134704671424600) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 1843415) (lf 7010456384819777716246) (lf 1843415) (lf 1843415)) (lf 3227925))) (node (node (node (lf 13221798021) (lf 3195211) (lf 13221798021) (lf 13221798021)) (node (lf 12416508041) (lf 125356540198966) (lf 12416508041) (lf 12416508041)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (node (lf 2040037) (lf 114361557975072) (lf 2040037) (lf 2040037))) (node (node (lf 2214731785) (lf 100064618266635) (lf 2214731785) (lf 2214731785)) (node (lf 4228243495) (lf 123159932829786) (lf 4228243495) (lf 4228243495)) (node (lf 114362766885004) (lf 6493920523659648335884) (lf 114362766885004) (lf 114362766885004)) (node (lf 16175194289) (lf 7969885246033140170794) (lf 16175194289) (lf 16175194289))) (node (node (lf 18143619768341) (lf 1008911878707740736) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 1103472078725873686) (lf 1499191) (lf 1499191)) (node (lf 14564384919) (lf 765693303332274196) (lf 14564384919) (lf 14564384919)) (lf 2023615)) (node (node (lf 10625756967207516225552) (lf 8412697165899917639704) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 12685107381) (lf 1103512765085892696) (lf 12685107381) (lf 12685107381)) (node (lf 53332287299617) (lf 7231862349700968775702) (lf 53332287299617) (lf 53332287299617)) (lf 3277089)))) (node (node (node (node (lf 548871) (lf 3457325) (lf 548871) (lf 548871)) (node (lf 55528357404707) (lf 117659287601196) (lf 55528357404707) (lf 55528357404707)) (node (lf 12953575607) (lf 6124985639985762959368) (lf 12953575607) (lf 12953575607)) (node (lf 15504007331) (lf 972878684648833046) (lf 15504007331) (lf 15504007331))) (node (node (lf 221195) (lf 3490145) (lf 221195) (lf 221195)) (node (lf 102816082665643) (lf 128655343566906) (lf 102816082665643) (lf 102816082665643)) (node (lf 127008023044291) (lf 7305676339897124077576) (lf 127008023044291) (lf 127008023044291)) (node (lf 1071985919098699946) (lf 7969759141945038684196) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 5570224147) (lf 11543830572) (lf 5570224147) (lf 5570224147)) (node (lf 11215908654132681342992) (lf 136355548954736) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 1958095) (lf 747674506507845644) (lf 1958095) (lf 1958095)) (node (lf 1859795) (lf 972885284000301124) (lf 1859795) (lf 1859795))) (node (node (lf 972861642219094152) (lf 16643981323) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 9076653869361651925142) (lf 1103486373316771876) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 66526963769369) (lf 7305676346494193844244) (lf 66526963769369) (lf 66526963769369)) (lf 3293443))) (node (node (node (lf 1597575) (lf 3391803) (lf 1597575) (lf 1597575)) (node (lf 12148056197) (lf 8855464070661142249516) (lf 12148056197) (lf 12148056197)) (node (lf 106115691421881) (lf 828744803935240200) (lf 106115691421881) (lf 106115691421881)) (node (lf 61029808365607) (lf 882790193923620890) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 1417357) (lf 3285391) (lf 1417357) (lf 1417357)) (node (lf 24741897609229) (lf 125357211287616) (lf 24741897609229) (lf 24741897609229)) (node (lf 48933703852041) (lf 972878683709308936) (lf 48933703852041) (lf 48933703852041)) (node (lf 61030076833871) (lf 7969759143044550311974) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 12147925139) (lf 1026919677798285323) (lf 12147925139) (lf 12147925139)) (node (lf 8855301943827497320592) (lf 1103489669972656136) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 16174948497) (lf 7305676342096147333132) (lf 16174948497) (lf 16174948497)) (node (lf 16712130743) (lf 7969885260326791331908) (lf 16712130743) (lf 16712130743))) (node (node (lf 8043618172539877081226) (lf 1117021359777448042) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 136902151184565) (lf 134702523875376) (lf 136902151184565) (lf 136902151184565)) (node (lf 6107521051) (lf 7453367392674450538516) (lf 6107521051) (lf 6107521051)) (lf 3244301))) (node (node (node (lf 2483200005) (lf 3227973) (lf 2483200005) (lf 2483200005)) (node (lf 11745419427) (lf 8486511179185817124916) (lf 11745419427) (lf 11745419427)) (node (lf 5570617411) (lf 747672307484590088) (lf 5570617411) (lf 5570617411)) (node (lf 127008828350631) (lf 101166210138144) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 1302663) (lf 3408249) (lf 1302663) (lf 1302663)) (node (lf 8707655931444491223180) (lf 15704342600) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 129207314768067) (lf 7674755336560062316552) (lf 129207314768067) (lf 129207314768067)) (node (lf 16040943791) (lf 7969885243834116915238) (lf 16040943791) (lf 16040943791))) (node (node (lf 84023517546408279848181766) (lf 981886979388424203) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 1482805) (lf 1103496267310956556) (lf 1482805) (lf 1482805)) (node (lf 1761367) (lf 7969930265536739541004) (lf 1761367) (lf 1761367)) (lf 2105533)) (node (node (lf 4228112407) (lf 981868287690866712) (lf 4228112407) (lf 4228112407)) (node (lf 105016045559979) (lf 1103496270666399806) (lf 105016045559979) (lf 105016045559979)) (node (lf 14698602703) (lf 738672804677025814) (lf 14698602703) (lf 14698602703)) (lf 3227927))) (node (node (node (lf 319495) (lf 3342667) (lf 319495) (lf 319495)) (node (lf 11879620745) (lf 136351656640566) (lf 11879620745) (lf 11879620745)) (node (lf 11953940559313576148996) (lf 7305649318299359805448) (lf 11953940559313576148996) (lf 11953940559313576148996)) (node (lf 61030076604459) (lf 936853181466918944) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 5436088337) (lf 123154362793995) (lf 5436088337) (lf 5436088337)) (node (lf 11879702695) (lf 131956025983066) (lf 11879702695) (lf 11879702695)) (node (lf 1695823) (lf 7305577262904345001996) (lf 1695823) (lf 1695823)) (node (lf 16174948529) (lf 909828291610361904) (lf 16174948529) (lf 16174948529))) (node (node (lf 48930482233367) (lf 589831) (lf 48930482233367) (lf 48930482233367)) (node (lf 65424633159703) (lf 1103490770423824406) (lf 65424633159703) (lf 65424633159703)) (node (lf 14430134423) (lf 936830091722489876) (lf 14430134423) (lf 14430134423)) (lf 2105585)) (node (node (lf 2617548835) (lf 8855473066865280729112) (lf 2617548835) (lf 2617548835)) (node (lf 12953559213) (lf 630578716770140168) (lf 12953559213) (lf 12953559213)) (node (lf 17248821457) (lf 828753600967917590) (lf 17248821457) (lf 17248821457)) (lf 3227941)))) (node (node (node (node (lf 286739) (lf 3244337) (lf 286739) (lf 286739)) (node (lf 55528357404677) (lf 126455380754476) (lf 55528357404677) (lf 55528357404677)) (node (lf 105015911309471) (lf 7231790284410349322248) (lf 105015911309471) (lf 105015911309471)) (node (lf 1876069) (lf 7969849206241004863510) (lf 1876069) (lf 1876069))) (node (node (lf 1269899) (lf 3424613) (lf 1269899) (lf 1269899)) (node (lf 129205167038635) (lf 8412724206189379584058) (lf 129205167038635) (lf 129205167038635)) (node (lf 1035945575395639430) (lf 828759097586614280) (lf 1035945575395639430) (lf 1035945575395639430)) (node (lf 15906726061) (lf 891813892295540772) (lf 15906726061) (lf 15906726061))) (node (node (lf 14161191059) (lf 1008900883591462956) (lf 14161191059) (lf 14161191059)) (node (lf 11879702701) (lf 8855491123045232099428) (lf 11879702701) (lf 11879702701)) (node (lf 62128917192783) (lf 909804095509102604) (lf 62128917192783) (lf 62128917192783)) (node (lf 2040053) (lf 1071965575314260038) (lf 2040053) (lf 2040053))) (node (node (lf 1269787) (lf 1035945571099918422) (lf 1269787) (lf 1269787)) (node (lf 106115288719541) (lf 1103496268921569316) (lf 106115288719541) (lf 106115288719541)) (node (lf 123709622509721) (lf 7453277320681902964756) (lf 123709622509721) (lf 123709622509721)) (lf 3449251))) (node (node (node (lf 1335443) (lf 3244351) (lf 1335443) (lf 1335443)) (node (lf 125906229502117) (lf 102266661453876) (lf 125906229502117) (lf 125906229502117)) (node (lf 141300197695665) (lf 7453160220494521352200) (lf 141300197695665) (lf 141300197695665)) (node (lf 65427854647335) (lf 891813891624452122) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 385055) (lf 3441009) (lf 385055) (lf 385055)) (node (lf 1351104630041640972) (lf 136352327729216) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 12101460473106039078920) (lf 7453340364479616499720) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 13503521126143666798638) (lf 855785095410728998) (lf 13503521126143666798638) (lf 13503521126143666798638))) (node (node (lf 12147925125) (lf 12214255627) (lf 12147925125) (lf 12147925125)) (node (lf 3959873587) (lf 1103500665089097736) (lf 3959873587) (lf 3959873587)) (node (lf 6107619411) (lf 7969786150348663422988) (lf 6107619411) (lf 6107619411)) (node (lf 16577781975) (lf 8781623064364780814404) (lf 16577781975) (lf 16577781975))) (node (node (lf 12684796045) (lf 7895981166252251250712) (lf 12684796045) (lf 12684796045)) (node (lf 12953526425) (lf 1103496269726875696) (lf 12953526425) (lf 12953526425)) (node (lf 120410684874907) (lf 7453376399873705295892) (lf 120410684874907) (lf 120410684874907)) (lf 3162383))) (node (node (node (lf 10000343173) (lf 3227975) (lf 10000343173) (lf 10000343173)) (node (lf 15503581351) (lf 7896071254737473241142) (lf 15503581351) (lf 15503581351)) (node (lf 14161584323) (lf 882780298318970888) (lf 14161584323) (lf 14161584323)) (node (lf 135805189808295) (lf 972868784883023904) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 1695903) (lf 3506553) (lf 1695903) (lf 1695903)) (node (lf 1433647) (lf 1026940568519524424) (lf 1433647) (lf 1433647)) (node (lf 14027415693) (lf 8781587002582412951560) (lf 14027415693) (lf 14027415693)) (node (lf 1974385) (lf 8781623047872106397734) (lf 1974385) (lf 1974385))) (node (node (lf 118208171548823) (lf 105557948628999) (lf 118208171548823) (lf 118208171548823)) (node (lf 169328347742228) (lf 1103473178103300116) (lf 169328347742228) (lf 169328347742228)) (node (lf 12618104419557713788998) (lf 828744804740546580) (lf 12618104419557713788998) (lf 12618104419557713788998)) (lf 140753864851644)) (node (node (lf 12819095703) (lf 123155503644696) (lf 12819095703) (lf 12819095703)) (node (lf 105015911276699) (lf 1103512763743715396) (lf 105015911276699) (lf 105015911276699)) (node (lf 1794207) (lf 855766396733489174) (lf 1794207) (lf 1794207)) (lf 3162395))) (node (node (node (lf 1368199) (lf 3260753) (lf 1368199) (lf 1368199)) (node (lf 1351817) (lf 8634058111277509328950) (lf 1351817) (lf 1351817)) (node (lf 1630279) (lf 6494001586253917896712) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 936856480001851424) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 14026940557) (lf 810731504870522904) (lf 14026940557) (lf 14026940557)) (node (lf 12819226795) (lf 128657893703776) (lf 12819226795) (lf 12819226795)) (node (lf 5302214727) (lf 8781316788803793485836) (lf 5302214727) (lf 5302214727)) (node (lf 974899) (lf 7969876242132420296752) (lf 974899) (lf 974899))) (node (node (lf 48929945329673) (lf 117656804573256) (lf 48929945329673) (lf 48929945329673)) (node (lf 105015777091763) (lf 1103489671180615706) (lf 105015777091763) (lf 105015777091763)) (node (lf 16577650839) (lf 7674584206371291693076) (lf 16577650839) (lf 16577650839)) (lf 17249018081)) (node (node (lf 6644097059) (lf 8855247897879028072492) (lf 6644097059) (lf 6644097059)) (node (lf 1548461) (lf 6493884492663606050824) (lf 1548461) (lf 1548461)) (node (lf 6913040483) (lf 7969741119849947774998) (lf 6913040483) (lf 6913040483)) (lf 3227943)))) (node (node (node (node (lf 1106053) (lf 3391797) (lf 1106053) (lf 1106053)) (node (lf 10773348927598900822020) (lf 8265105209906579554348) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12819292335) (lf 7969660047360073564168) (lf 12819292335) (lf 12819292335)) (node (lf 1603336999258325028) (lf 8781532967083465801750) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 9887652990688889487364) (lf 3408231) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 6862972516324592599178) (lf 8634103149472806371386) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 48933166964805) (lf 7453277314084833198088) (lf 48933166964805) (lf 48933166964805)) (node (lf 1941733) (lf 7305793448880598712356) (lf 1941733) (lf 1941733))) (node (node (lf 12013756563) (lf 1116987274648551468) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 1103466580228128776) (lf 12953460909) (lf 12953460909)) (node (lf 12396644407632502259728) (lf 7305649320498383061004) (lf 12396644407632502259728) (lf 12396644407632502259728)) (node (lf 8121147495) (lf 1071975470918910040) (lf 8121147495) (lf 8121147495))) (node (node (lf 10404368998033136959498) (lf 1117015861950873696) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 12953526455) (lf 1103489671985922086) (lf 12953526455) (lf 12953526455)) (node (lf 123159866687640) (lf 891813891221798932) (lf 123159866687640) (lf 123159866687640)) (lf 3178761))) (node (node (node (lf 1089541) (lf 3408193) (lf 1089541) (lf 1089541)) (node (lf 1368103) (lf 117659824472116) (lf 1368103) (lf 1368103)) (node (lf 1153027620231151792) (lf 693629111553441800) (lf 1153027620231151792) (lf 1153027620231151792)) (node (lf 15504007367) (lf 7969876230037792391194) (lf 15504007367) (lf 15504007367))) (node (node (lf 1187979) (lf 3359091) (lf 1187979) (lf 1187979)) (node (lf 103915460059301) (lf 8855446067257749012544) (lf 103915460059301) (lf 103915460059301)) (node (lf 12175328519692063694858) (lf 7453367386077380771848) (lf 12175328519692063694858) (lf 12175328519692063694858)) (node (lf 132507192090831) (lf 936849888703545382) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 47830433718291) (lf 1008906378532012043) (lf 47830433718291) (lf 47830433718291)) (node (lf 12148170915) (lf 134699569905676) (lf 12148170915) (lf 12148170915)) (node (lf 6107586579) (lf 972878683977744396) (lf 6107586579) (lf 6107586579)) (lf 206716307161176)) (node (node (lf 103364428988556) (lf 98966247473176) (lf 103364428988556) (lf 103364428988556)) (node (lf 1531963) (lf 134703329247300) (lf 1531963) (lf 1531963)) (node (lf 15101288663) (lf 8781559987581718446100) (lf 15101288663) (lf 15101288663)) (lf 3293455))) (node (node (node (lf 11074117765) (lf 3408201) (lf 11074117765) (lf 11074117765)) (node (lf 12416508069) (lf 981884780365283382) (lf 12416508069) (lf 12416508069)) (node (lf 15235342531) (lf 972852292208558088) (lf 15235342531) (lf 15235342531)) (node (lf 1974503) (lf 972874282441244704) (lf 1974503) (lf 1974503))) (node (node (lf 1140957193) (lf 3416479) (lf 1140957193) (lf 1140957193)) (node (lf 7449485359) (lf 126458199326806) (lf 7449485359) (lf 7449485359)) (node (lf 14027366541) (lf 666609712812425228) (lf 14027366541) (lf 14027366541)) (node (lf 1657386792661942320) (lf 972878685991010346) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 7896026202252887867526) (lf 12886007872) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 9002857885867424759972) (lf 1103489670777962516) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 14564384979) (lf 7969669061156398088212) (lf 14564384979) (lf 14564384979)) (lf 2105583)) (node (node (lf 53330676293663) (lf 131951596797976) (lf 53330676293663) (lf 53330676293663)) (node (lf 855787295844221082) (lf 1103512763877933126) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 1843297) (lf 972859988789952534) (lf 1843297) (lf 1843297)) (lf 3293467))) (node (node (node (lf 79791760533807327459983364) (lf 3277139) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 828759099600830600) (lf 8855491097756464660534) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 56630151028807) (lf 7305658325498614562824) (lf 56630151028807) (lf 56630151028807)) (node (lf 131407411962059) (lf 972886377069330464) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 936845489248239752) (lf 1008889888475185176) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 16040583343) (lf 128658162139236) (lf 16040583343) (lf 16040583343)) (node (lf 14027448519) (lf 6272568601973985820684) (lf 14027448519) (lf 14027448519)) (node (lf 1666396739890462770) (lf 7969903263730184568880) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 101715094462613) (lf 15301640203) (lf 101715094462613) (lf 101715094462613)) (node (lf 105015777091735) (lf 134703328296992) (lf 105015777091735) (lf 105015777091735)) (node (lf 53332287348809) (lf 7231871355800711905300) (lf 53332287348809) (lf 53332287348809)) (lf 17248821441)) (node (node (lf 11476983971) (lf 8855256905078282829868) (lf 11476983971) (lf 11476983971)) (node (lf 35738356244511) (lf 7453115184498247565320) (lf 35738356244511) (lf 35738356244511)) (node (lf 6913024067) (lf 7969759134248457289750) (lf 6913024067) (lf 6913024067)) (lf 3162411))))) (node (node (node (node (node (lf 286725) (lf 3375405) (lf 286725) (lf 286725)) (node (lf 8338730055520019054755) (lf 11543314476) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 106115691405495) (lf 5682263782215928414216) (lf 106115691405495) (lf 106115691405495)) (node (lf 15369789603) (lf 882806692101259286) (lf 15369789603) (lf 15369789603))) (node (node (lf 10268844169) (lf 3391835) (lf 10268844169) (lf 10268844169)) (node (lf 90067113590792198824411146) (lf 123157785346106) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 98531217821735768226848774) (lf 6494019600652427411464) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1071986469458690218) (lf 7969741127546529169444) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 5570207763) (lf 810742500255236140) (lf 5570207763) (lf 5570207763)) (node (lf 35737416605713) (lf 136354877866086) (lf 35737416605713) (lf 35737416605713)) (node (lf 16040714443) (lf 8781325796003048243212) (lf 16040714443) (lf 16040714443)) (node (lf 2023651) (lf 972881985465417790) (lf 2023651) (lf 2023651))) (node (node (lf 119307280490633) (lf 16107044875) (lf 119307280490633) (lf 119307280490633)) (node (lf 135802505322647) (lf 1103473179177041956) (lf 135802505322647) (lf 135802505322647)) (node (lf 66526426882073) (lf 6494019607249497178132) (lf 66526426882073) (lf 66526426882073)) (lf 3227907))) (node (node (node (lf 1138823) (lf 3408183) (lf 1138823) (lf 1138823)) (node (lf 125906229436579) (lf 8855446056262632734764) (lf 125906229436579) (lf 125906229436579)) (node (lf 175926223028272) (lf 6124994647185017716744) (lf 175926223028272) (lf 175926223028272)) (node (lf 9003074083391570215076) (lf 7969930271034297679894) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 1187981) (lf 3441003) (lf 1187981) (lf 1187981)) (node (lf 1417261) (lf 117660629778496) (lf 1417261) (lf 1417261)) (node (lf 48933703852101) (lf 891813890416492552) (lf 48933703852101) (lf 48933703852101)) (node (lf 62129856929871) (lf 7969930278730879074340) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 1243006692703223812) (lf 12080021515) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 16174817457) (lf 1103478674856214536) (lf 16174817457) (lf 16174817457)) (node (lf 16174948559) (lf 7674593209172499939340) (lf 16174948559) (lf 16174948559)) (node (lf 7986667575) (lf 8781623061066245931070) (lf 7986667575) (lf 7986667575))) (node (node (lf 14698111123) (lf 1117019160485757030) (lf 14698111123) (lf 14698111123)) (node (lf 136901614297241) (lf 134702523826218) (lf 136901614297241) (lf 136901614297241)) (node (lf 1794139) (lf 7305766418486741418004) (lf 1794139) (lf 1794139)) (lf 3326217))) (node (node (node (lf 1409392645) (lf 3547567) (lf 1409392645) (lf 1409392645)) (node (lf 10847144912192639614982) (lf 128654940913716) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 5033730115) (lf 7453178234893030866952) (lf 5033730115) (lf 5033730115)) (node (lf 15503777959) (lf 936838887815544864) (lf 15503777959) (lf 15503777959))) (node (node (lf 1302667) (lf 3539315) (lf 1302667) (lf 1302667)) (node (lf 103915460010125) (lf 15033172040) (lf 103915460010125) (lf 103915460010125)) (node (lf 14698504387) (lf 7674737322161552801800) (lf 14698504387) (lf 14698504387)) (node (lf 16040943847) (lf 7969876236634862157862) (lf 16040943847) (lf 16040943847))) (node (node (lf 84022336846697872777953286) (lf 12482723851) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 12550824099) (lf 1103486371706159116) (lf 12550824099) (lf 12550824099)) (node (lf 14698569923) (lf 7674737324360576057356) (lf 14698569923) (lf 14698569923)) (lf 9445854497302812229816)) (node (node (lf 4228128799) (lf 105563317338136) (lf 4228128799) (lf 4228128799)) (node (lf 1414162721943142426) (lf 134706147819630) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15101255839) (lf 7305604289999667413014) (lf 15101255839) (lf 15101255839)) (lf 3277077))) (node (node (node (lf 1105927) (lf 3244363) (lf 1105927) (lf 1105927)) (node (lf 1515687) (lf 126456051843126) (lf 1515687) (lf 1515687)) (node (lf 55530236715075) (lf 828752500516749320) (lf 55530236715075) (lf 55530236715075)) (node (lf 2040049) (lf 118759604551712) (lf 2040049) (lf 2040049))) (node (node (lf 3288473609) (lf 105562176487435) (lf 3288473609) (lf 3288473609)) (node (lf 7449468967) (lf 125358956118106) (lf 7449468967) (lf 7449468967)) (node (lf 129756332376204) (lf 828743704692031500) (lf 129756332376204) (lf 129756332376204)) (node (lf 132507191877809) (lf 7969903260431649685546) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 13745439023113) (lf 1035933476472012864) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307680295) (lf 1103478675795738646) (lf 34638307680295) (lf 34638307680295)) (node (lf 119311441649815) (lf 101165002129428) (lf 119311441649815) (lf 119311441649815)) (lf 1958079)) (node (node (lf 87046201075363972919787536) (lf 8634103130781108699160) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 12685107373) (lf 5460866824533992112136) (lf 12685107373) (lf 12685107373)) (node (lf 1585320401054597152) (lf 7305649325995941199894) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3326241)))) (node (node (node (node (lf 155659) (lf 3522861) (lf 155659) (lf 155659)) (node (lf 55528894275619) (lf 119858310889516) (lf 55528894275619) (lf 55528894275619)) (node (lf 12953575599) (lf 6493920521460625080328) (lf 12953575599) (lf 12953575599)) (node (lf 15772442819) (lf 7231979443291280621590) (lf 15772442819) (lf 15772442819))) (node (node (lf 352267) (lf 3514795) (lf 352267) (lf 352267)) (node (lf 129204361732267) (lf 131953878499386) (lf 129204361732267) (lf 129204361732267)) (node (lf 127008023109831) (lf 7453250292487068925960) (lf 127008023109831) (lf 127008023109831)) (node (lf 16175177963) (lf 7305703376888051138596) (lf 16175177963) (lf 16175177963))) (node (node (lf 10134659219) (lf 11543085067) (lf 10134659219) (lf 10134659219)) (node (lf 11216124826914795126800) (lf 8634085150467459645526) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1712209) (lf 792710503452639244) (lf 1712209) (lf 1712209)) (node (lf 1859763) (lf 1071964475802632260) (lf 1859763) (lf 1859763))) (node (node (lf 972878684850667668) (lf 16644137080) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 9076626847213796245654) (lf 1103489671851704356) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 66526426767385) (lf 7674611227969055965204) (lf 66526426767385) (lf 66526426767385)) (lf 3318163))) (node (node (node (lf 1204363) (lf 3440955) (lf 1204363) (lf 1204363)) (node (lf 15369412773) (lf 8634112148975479734316) (lf 15369412773) (lf 15369412773)) (node (lf 106115691421873) (lf 7010438362724686807048) (lf 106115691421873) (lf 106115691421873)) (node (lf 56631493189671) (lf 891797393312579610) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (node (lf 26941055082509) (lf 126456722931776) (lf 26941055082509) (lf 26941055082509)) (node (lf 12101460473106039095364) (lf 1071957875511640072) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 61030076833839) (lf 828759099599880230) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10268876933) (lf 1116991672695062580) (lf 10268876933) (lf 10268876933)) (node (lf 1466419) (lf 1103490769484300296) (lf 1466419) (lf 1466419)) (node (lf 132506252353681) (lf 7969759128750899150860) (lf 132506252353681) (lf 132506252353681)) (node (lf 2023655) (lf 8781541999571487998020) (lf 2023655) (lf 2023655))) (node (node (lf 10403094669) (lf 1117024658043895920) (lf 10403094669) (lf 10403094669)) (node (lf 12416622745) (lf 1103486374122078256) (lf 12416622745) (lf 12416622745)) (node (lf 1558295504352788506) (lf 7674728321559367811092) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260685))) (node (node (node (lf 4630683653) (lf 3342661) (lf 4630683653) (lf 4630683653)) (node (lf 12282290339) (lf 102266795671606) (lf 12282290339) (lf 12282290339)) (node (lf 6644359235) (lf 792708304429383688) (lf 6644359235) (lf 6644359235)) (node (lf 135805726941383) (lf 882796790993436704) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 1433735) (lf 3424633) (lf 1433735) (lf 1433735)) (node (lf 8707709976289488486540) (lf 16107044936) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 8634058124478159274122) (lf 7969903241739952013320) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 16040911055) (lf 8781541983078813581350) (lf 16040911055) (lf 16040911055))) (node (node (lf 84023517546408279781031942) (lf 1008908580441292858) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 29140480991253) (lf 1103500665357533196) (lf 29140480991253) (lf 29140480991253)) (node (lf 48934106488855) (lf 8781623033578455236620) (lf 48934106488855) (lf 48934106488855)) (lf 2007277)) (node (node (lf 10671579287) (lf 1008889885857742872) (lf 10671579287) (lf 10671579287)) (node (lf 105016045559963) (lf 1103490773510832196) (lf 105016045559963) (lf 105016045559963)) (node (lf 1794263) (lf 747680004065984534) (lf 1794263) (lf 1794263)) (lf 3277079))) (node (node (node (lf 581639) (lf 3178833) (lf 581639) (lf 581639)) (node (lf 1450149) (lf 8265105215404137693238) (lf 1450149) (lf 1450149)) (node (lf 15369543875) (lf 7453223270889304653832) (lf 15369543875) (lf 15369543875)) (node (lf 1630363545429098570) (lf 972881979022753824) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 5436219409) (lf 126452897726475) (lf 5436219409) (lf 5436219409)) (node (lf 12819243183) (lf 136354072559706) (lf 12819243183) (lf 12819243183)) (node (lf 5436465227) (lf 7453151215494289850380) (lf 5436465227) (lf 5436465227)) (node (lf 9445818464107209818288) (lf 972878686393663536) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 48929945346057) (lf 1105992) (lf 48929945346057) (lf 48929945346057)) (node (lf 11437512784544503578662) (lf 1103496267982045206) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 118211661586583) (lf 972858889278324756) (lf 118211661586583) (lf 118211661586583)) (lf 2105569)) (node (node (lf 2885984291) (lf 98967589650476) (lf 2885984291) (lf 2885984291)) (node (lf 1581245) (lf 6051162634893771505672) (lf 1581245) (lf 1581245)) (node (lf 141302345441489) (lf 7231871356900223533078) (lf 141302345441489) (lf 141302345441489)) (lf 3260709)))) (node (node (node (node (lf 548883) (lf 3260721) (lf 548883) (lf 548883)) (node (lf 55528894275589) (lf 128654404042796) (lf 55528894275589) (lf 55528894275589)) (node (lf 12819325111) (lf 7305577260705321746440) (lf 12819325111) (lf 12819325111)) (node (lf 55531981545509) (lf 7305793441184017317910) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1400971) (lf 3457381) (lf 1400971) (lf 1400971)) (node (lf 102816082649251) (lf 8486511182484352008250) (lf 102816082649251) (lf 102816082649251)) (node (lf 1035945575865442438) (lf 7010555456314998652936) (lf 1035945575865442438) (lf 1035945575865442438)) (node (lf 16175177957) (lf 936849888569327652) (lf 16175177957) (lf 16175177957))) (node (node (lf 10403111059) (lf 1026915279751708683) (lf 10403111059) (lf 10403111059)) (node (lf 106114751783085) (lf 1103458883646619656) (lf 106114751783085) (lf 106114751783085)) (node (lf 62128917192777) (lf 936825693675978764) (lf 62128917192777) (lf 62128917192777)) (node (lf 2007269) (lf 972888582535184458) (lf 2007269) (lf 2007269))) (node (node (lf 50031738740763) (lf 1080981567373705302) (lf 50031738740763) (lf 50031738740763)) (node (lf 12416639157) (lf 1103500666968145956) (lf 12416639157) (lf 12416639157)) (node (lf 136903762043033) (lf 7674638249566820237332) (lf 136903762043033) (lf 136903762043033)) (lf 3482023))) (node (node (node (lf 1597587) (lf 3309887) (lf 1597587) (lf 1597587)) (node (lf 125905692565637) (lf 8264979113515059462196) (lf 125905692565637) (lf 125905692565637)) (node (lf 869299194305118384) (lf 7674521149379438624776) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 13208400242012121219142) (lf 936849887898239002) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 647199) (lf 3457393) (lf 647199) (lf 647199)) (node (lf 1351106279510409228) (lf 8412697187890150195264) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 1663051) (lf 7674701293364533772296) (lf 1663051) (lf 1663051)) (node (lf 13503521126143398363182) (lf 882806693175001126) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 810731505810817156) (lf 12214951990) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 3959840787) (lf 1103512759717183496) (lf 3959840787) (lf 3959840787)) (node (lf 5839151171) (lf 855785093665898508) (lf 5839151171) (lf 5839151171)) (node (lf 16577781943) (lf 7969930297422576746566) (lf 16577781943) (lf 16577781943))) (node (node (lf 10335977612) (lf 8412490000317058220056) (lf 10335977612) (lf 10335977612)) (node (lf 16711688377) (lf 1103500667773452336) (lf 16711688377) (lf 16711688377)) (node (lf 120410617757850) (lf 7674737328758622568468) (lf 120410617757850) (lf 120410617757850)) (lf 3211535))) (node (node (node (lf 11074084997) (lf 3260743) (lf 11074084997) (lf 11074084997)) (node (lf 15503646887) (lf 8043645207327418089526) (lf 15503646887) (lf 15503646887)) (node (lf 15235326147) (lf 891787497707929608) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 882802288551657504) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1695919) (lf 3539321) (lf 1695919) (lf 1695919)) (node (lf 3288719403) (lf 119861129461846) (lf 3288719403) (lf 3288719403)) (node (lf 13624713357) (lf 8781623031379431981064) (lf 13624713357) (lf 13624713357)) (node (lf 62129856716849) (lf 828759099868315690) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 118209782161559) (lf 105562176553024) (lf 118209782161559) (lf 118209782161559)) (node (lf 101716973740181) (lf 1103478675661520916) (lf 101716973740181) (lf 101716973740181)) (node (lf 12618104419557713788950) (lf 7305586274501646270484) (lf 12618104419557713788950) (lf 12618104419557713788950)) (lf 17249001711)) (node (node (lf 1302679) (lf 125354526933016) (lf 1302679) (lf 1302679)) (node (lf 105015911211163) (lf 1103492972668338246) (lf 105015911211163) (lf 105015911211163)) (node (lf 1761487) (lf 882787994900365334) (lf 1761487) (lf 1761487)) (lf 3195163))) (node (node (node (lf 1630343) (lf 3293521) (lf 1630343) (lf 1630343)) (node (lf 1515697) (lf 8855446061760190873654) (lf 1515697) (lf 1515697)) (node (lf 47833655337027) (lf 828753600028393480) (lf 47833655337027) (lf 47833655337027)) (node (lf 13355938164155175485482) (lf 972885277557686304) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 11879456905) (lf 83571943997464) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 131956428636256) (lf 16040452267) (lf 16040452267)) (node (lf 7449731147) (lf 675616912067182604) (lf 7449731147) (lf 7449731147)) (node (lf 811091) (lf 7453376415266868084784) (lf 811091) (lf 811091))) (node (node (lf 48930482233353) (lf 123154362794056) (lf 48930482233353) (lf 48930482233353)) (node (lf 101717107957927) (lf 134701180551200) (lf 101717107957927) (lf 101717107957927)) (node (lf 135804116066455) (lf 6272640663966070390804) (lf 135804116066455) (lf 135804116066455)) (lf 17249018049)) (node (node (lf 11476967587) (lf 6863008545114027376684) (lf 11476967587) (lf 11476967587)) (node (lf 1564735) (lf 828739306377019400) (lf 1564735) (lf 1564735)) (node (lf 7181475939) (lf 6494019608349008805910) (lf 7181475939) (lf 7181475939)) (lf 3260711)))) (node (node (node (node (lf 1138821) (lf 3424565) (lf 1138821) (lf 1138821)) (node (lf 12148056227) (lf 8412679162496524402732) (lf 12148056227) (lf 12148056227)) (node (lf 12819292319) (lf 8781316786604770230280) (lf 12819292319) (lf 12819292319)) (node (lf 195719848296484) (lf 7674737329858134196246) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1206973497100812292) (lf 3424615) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 8633859947400709554314) (lf 8855464078357723643962) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 40136939708425) (lf 7674638242969750470664) (lf 40136939708425) (lf 40136939708425)) (node (lf 15906676909) (lf 7674728330355460833316) (lf 15906676909) (lf 15906676909))) (node (node (lf 14161240211) (lf 1116987274916986924) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 134699301470216) (lf 11879686289) (lf 11879686289)) (node (lf 12396716465226540187664) (lf 7969732107153134878732) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 8121147479) (lf 7305793463174249873470) (lf 8121147479) (lf 8121147479))) (node (node (lf 85232590957989897410068490) (lf 1053967664244621323) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 106115288719513) (lf 1103490771497566246) (lf 106115288719513) (lf 106115288719513)) (node (lf 1117015867454570648) (lf 909828289731313684) (lf 1117015867454570648) (lf 1117015867454570648)) (lf 3211529))) (node (node (node (lf 872488965) (lf 3440961) (lf 872488965) (lf 872488965)) (node (lf 30239724199971) (lf 119858847760436) (lf 30239724199971) (lf 30239724199971)) (node (lf 1153027620231119024) (lf 6493947543058389352456) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 15504007335) (lf 7969885237237047148570) (lf 15504007335) (lf 15504007335))) (node (node (lf 1187975) (lf 3391859) (lf 1187975) (lf 1187975)) (node (lf 95119232770189) (lf 8855464081656258527296) (lf 95119232770189) (lf 95119232770189)) (node (lf 99740291233317385788735498) (lf 7674728314962298044424) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 132507192090799) (lf 972878685722574886) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 30238650343447) (lf 1026920777309929483) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170899) (lf 1103472078054785036) (lf 12148170899) (lf 12148170899)) (node (lf 12470404365078690807826) (lf 1071957875780075532) (lf 12470404365078690807826) (lf 12470404365078690807826)) (lf 25233924214)) (node (node (lf 12617678988) (lf 100065759117336) (lf 12617678988) (lf 12617678988)) (node (lf 34638576050203) (lf 134703463465030) (lf 34638576050203) (lf 34638576050203)) (node (lf 15101288655) (lf 7969930269934786052116) (lf 15101288655) (lf 15101288655)) (lf 3326223))) (node (node (node (lf 13221601413) (lf 3457353) (lf 13221601413) (lf 13221601413)) (node (lf 1368229) (lf 117659958689846) (lf 1368229) (lf 1368229)) (node (lf 14161633475) (lf 1071931485487104008) (lf 14161633475) (lf 14161633475)) (node (lf 2040039) (lf 104465953177632) (lf 2040039) (lf 2040039))) (node (node (lf 2214731789) (lf 3383707) (lf 2214731789) (lf 2214731789)) (node (lf 3154468903) (lf 128657222615126) (lf 3154468903) (lf 3154468903)) (node (lf 15906513037) (lf 6051198665889813790732) (lf 15906513037) (lf 15906513037)) (node (lf 202317723467824) (lf 7305766430581369323562) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 7896026205551489900678) (lf 12885426187) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 9002857885867424759956) (lf 1103490770289606676) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 119311441748119) (lf 8781325800401094754324) (lf 119311441748119) (lf 119311441748119)) (lf 17248936127)) (node (node (lf 53330676293657) (lf 136349643374616) (lf 53330676293657) (lf 53330676293657)) (node (lf 855787295844155546) (lf 1103496271471706186) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 6510288977) (lf 6125057705276382412822) (lf 6510288977) (lf 6510288977)) (lf 3178785))) (node (node (node (lf 9740205138888510980100) (lf 3342675) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 1400875) (lf 105565599039546) (lf 1400875) (lf 1400875)) (node (lf 56630687899719) (lf 7453232278088559411208) (lf 56630687899719) (lf 56630687899719)) (node (lf 131407411962027) (lf 936859778536783904) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 1204243) (lf 1035911486239457304) (lf 1204243) (lf 1204243)) (node (lf 1450033) (lf 131956697071716) (lf 1450033) (lf 1450033)) (node (lf 1712335) (lf 6493929530858903093260) (lf 1712335) (lf 1712335)) (node (lf 2023669) (lf 7969930285327948841008) (lf 2023669) (lf 2023669))) (node (node (lf 119307280507029) (lf 15436144742) (lf 119307280507029) (lf 119307280507029)) (node (lf 101717107859607) (lf 134703462531104) (lf 101717107859607) (lf 101717107859607)) (node (lf 66526963769431) (lf 7305658332095684329492) (lf 66526963769431) (lf 66526963769431)) (lf 3162371)) (node (node (lf 12013854883) (lf 102266124582956) (lf 12013854883) (lf 12013854883)) (node (lf 35738356211759) (lf 7674476113383164837896) (lf 35738356211759) (lf 35738356211759)) (node (lf 7181459523) (lf 7231916392896497319958) (lf 7181459523) (lf 7181459523)) (lf 3195179))))) (node (node (node (node (node (lf 548869) (lf 3391789) (lf 548869) (lf 548869)) (node (lf 1351717) (lf 981879282807144492) (lf 1351717) (lf 1351717)) (node (lf 12953575611) (lf 666607513789169672) (lf 12953575611) (lf 12953575611)) (node (lf 15772475619) (lf 891813891356016662) (lf 15772475619) (lf 15772475619))) (node (node (lf 684626317392527492) (lf 3277149) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 90068884478223274941366282) (lf 125356808634426) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 98531217821735768159698950) (lf 828755799051681800) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1071986469458493610) (lf 828755800930730020) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1812127763) (lf 819749699241558060) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446957) (lf 131957099724906) (lf 62126769446957) (lf 62126769446957)) (node (lf 1695943) (lf 7305604284502109274124) (lf 1695943) (lf 1695943)) (node (lf 2023635) (lf 891820490707484740) (lf 2023635) (lf 2023635))) (node (node (lf 119309428007061) (lf 16643981319) (lf 119309428007061) (lf 119309428007061)) (node (lf 7010591510958326464662) (lf 1103478676735262756) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 66526963769417) (lf 828755799856988180) (lf 66526963769417) (lf 66526963769417)) (lf 3260675))) (node (node (node (lf 1204359) (lf 3424567) (lf 1204359) (lf 1204359)) (node (lf 12148121765) (lf 8486529189186280128556) (lf 12148121765) (lf 12148121765)) (node (lf 175926223028256) (lf 6272568599774962565128) (lf 175926223028256) (lf 175926223028256)) (node (lf 1892455) (lf 8781623039076013375510) (lf 1892455) (lf 1892455))) (node (node (lf 11611021453) (lf 3457387) (lf 11611021453) (lf 11611021453)) (node (lf 26941055131685) (lf 119859653066816) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535120437257) (lf 909828288926007304) (lf 44535120437257) (lf 44535120437257)) (node (lf 62129856929839) (lf 8781623046772594769956) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 10268876947) (lf 963869285364187188) (lf 10268876947) (lf 10268876947)) (node (lf 16174686353) (lf 134702523547656) (lf 16174686353) (lf 16174686353)) (node (lf 16175079633) (lf 7969741114352389636108) (lf 16175079633) (lf 16175079633)) (node (lf 2040055) (lf 7453376426261984362564) (lf 2040055) (lf 2040055))) (node (node (lf 14698373275) (lf 1080992560946429963) (lf 14698373275) (lf 14698373275)) (node (lf 12953526453) (lf 1103496269324222506) (lf 12953526453) (lf 12953526453)) (node (lf 6107586635) (lf 7674701299961603538964) (lf 6107586635) (lf 6107586635)) (lf 3178765))) (node (node (node (lf 2483134469) (lf 3178821) (lf 2483134469) (lf 2483134469)) (node (lf 10847144912193109417990) (lf 131953475846196) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5570601027) (lf 7674539163777948139528) (lf 5570601027) (lf 5570601027)) (node (lf 131407143526599) (lf 972867685371379744) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1433739) (lf 3252619) (lf 1433739) (lf 1433739)) (node (lf 6936768500368374268044) (lf 15301640264) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 15772246211) (lf 7969885227341442498568) (lf 15772246211) (lf 15772246211)) (node (lf 131407411994799) (lf 7453376409769309945894) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 84023517438318590189256710) (lf 12483387450) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12550824083) (lf 1103489670241091596) (lf 12550824083) (lf 12550824083)) (node (lf 14698569875) (lf 7969885229540465754124) (lf 14698569875) (lf 14698569875)) (lf 2105589)) (node (node (lf 2080595991) (lf 10201137176) (lf 2080595991) (lf 2080595991)) (node (lf 11584834533905444192282) (lf 1103489673596534846) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 1843407) (lf 7674539171474529533974) (lf 1843407) (lf 1843407)) (lf 3162391))) (node (node (node (lf 73735) (lf 3260747) (lf 73735) (lf 73735)) (node (lf 1368201) (lf 128655075131446) (lf 1368201) (lf 1368201)) (node (lf 55530236715013) (lf 7010501413119470108680) (lf 55530236715013) (lf 55530236715013)) (node (lf 136355549855972) (lf 130854232637472) (lf 136355549855972) (lf 136355549855972))) (node (node (lf 5435957257) (lf 9060286475) (lf 5435957257) (lf 5435957257)) (node (lf 7449600047) (lf 126458467762266) (lf 7449600047) (lf 7449600047)) (node (lf 129755929673868) (lf 7010429357724455305228) (lf 129755929673868) (lf 129755929673868)) (node (lf 16175177937) (lf 882806693846089776) (lf 16175177937) (lf 16175177937))) (node (node (lf 48929945346069) (lf 1116998269764829248) (lf 48929945346069) (lf 48929945346069)) (node (lf 30239992635415) (lf 134702523662358) (lf 30239992635415) (lf 30239992635415)) (node (lf 135804250415255) (lf 891794094777696276) (lf 135804250415255) (lf 135804250415255)) (lf 140753999085758)) (node (node (lf 10625756967207516176400) (lf 8855464059666025971736) (lf 10625756967207516176400) (lf 10625756967207516176400)) (node (lf 1548475) (lf 5534653800828964536328) (lf 1548475) (lf 1548475)) (node (lf 15101272273) (lf 7674584207470803320854) (lf 15101272273) (lf 15101272273)) (lf 3178789)))) (node (node (node (node (lf 286731) (lf 3178801) (lf 286731) (lf 286731)) (node (lf 29140078338053) (lf 123156845821996) (lf 29140078338053) (lf 29140078338053)) (node (lf 12953575583) (lf 828743704423596040) (lf 12953575583) (lf 12953575583)) (node (lf 15772442787) (lf 7305766419586253045782) (lf 15772442787) (lf 15772442787))) (node (node (lf 614411) (lf 3375461) (lf 614411) (lf 614411)) (node (lf 102815948431523) (lf 136351925076026) (lf 102815948431523) (lf 102815948431523)) (node (lf 963883583311200390) (lf 7674611221371986198536) (lf 963883583311200390) (lf 963883583311200390)) (node (lf 15906726117) (lf 7969786163542802956324) (lf 15906726117) (lf 15906726117))) (node (node (lf 10403094675) (lf 11543863340) (lf 10403094675) (lf 10403094675)) (node (lf 91882494649641645491191824) (lf 8634103170363527299168) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 53331750412361) (lf 882782497342226444) (lf 53331750412361) (lf 53331750412361)) (node (lf 1728691) (lf 936857586492899398) (lf 1728691) (lf 1728691))) (node (node (lf 972878684850667656) (lf 1008923973335646294) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 9076653869361651826838) (lf 1103490771363348516) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 12691792317210438467608) (lf 7231916391796985692180) (lf 12691792317210438467608) (lf 12691792317210438467608)) (lf 3326211))) (node (node (node (lf 1335435) (lf 3473723) (lf 1335435) (lf 1335435)) (node (lf 15369281669) (lf 8855473077860397006892) (lf 15369281669) (lf 15369281669)) (node (lf 106115691389105) (lf 7231799291609604079624) (lf 106115691389105) (lf 106115691389105)) (node (lf 65428391780423) (lf 7305649328194964455450) (lf 65428391780423) (lf 65428391780423))) (node (node (lf 647185) (lf 3375473) (lf 647185) (lf 647185)) (node (lf 1351106279510458404) (lf 128655746220096) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 12101424440460528091144) (lf 7231979435594699227144) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 13503521126143666995246) (lf 7305703377987562766374) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 12147957909) (lf 12214255623) (lf 12147957909) (lf 12147957909)) (node (lf 3691421747) (lf 1103492968507588616) (lf 3691421747) (lf 3691421747)) (node (lf 1080987069898670224) (lf 7305703363693911605260) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 2023639) (lf 7969903274725300846660) (lf 2023639) (lf 2023639))) (node (node (lf 12684845205) (lf 6715389545532692463640) (lf 12684845205) (lf 12684845205)) (node (lf 16711622837) (lf 1103489672657010736) (lf 16711622837) (lf 16711622837)) (node (lf 14698569883) (lf 7969876226739257507860) (lf 14698569883) (lf 14698569883)) (lf 3293453))) (node (node (node (lf 4630814725) (lf 3162439) (lf 4630814725) (lf 4630814725)) (node (lf 15503515811) (lf 8855274924974350483510) (lf 15503515811) (lf 15503515811)) (node (lf 13356277955) (lf 101164196823048) (lf 13356277955) (lf 13356277955)) (node (lf 135805726941351) (lf 891803990382395424) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1695879) (lf 3449251) (lf 1695879) (lf 1695879)) (node (lf 8707709974640019669132) (lf 16643981384) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 14027415749) (lf 8781559980984648679432) (lf 14027415749) (lf 14027415749)) (node (lf 16040911023) (lf 7969903258232626429990) (lf 16040911023) (lf 16040911023))) (node (node (lf 100615582834835) (lf 1026922976333217803) (lf 100615582834835) (lf 100615582834835)) (node (lf 169328347856932) (lf 1103464382010146836) (lf 169328347856932) (lf 169328347856932)) (node (lf 47834326425623) (lf 675621310113693716) (lf 47834326425623) (lf 47834326425623)) (lf 2007229)) (node (node (lf 12819095707) (lf 117657945423896) (lf 12819095707) (lf 12819095707)) (node (lf 103916399583387) (lf 1103496271069052996) (lf 103916399583387) (lf 103916399583387)) (node (lf 14698602655) (lf 792716001010778134) (lf 14698602655) (lf 14698602655)) (lf 3293463))) (node (node (node (lf 1122439) (lf 3211601) (lf 1122439) (lf 1122439)) (node (lf 12416491657) (lf 8486466144289054965814) (lf 12416491657) (lf 12416491657)) (node (lf 15369543813) (lf 7969732104954111623176) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098538) (lf 891820483057057824) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 9731940489) (lf 136348502523915) (lf 9731940489) (lf 9731940489)) (node (lf 16040468655) (lf 125359358771296) (lf 16040468655) (lf 16040468655)) (node (lf 5436465223) (lf 7674512144379207122956) (lf 5436465223) (lf 5436465223)) (node (lf 974947) (lf 7305793455477668479024) (lf 974947) (lf 974947))) (node (node (lf 18143619751945) (lf 589835) (lf 18143619751945) (lf 18143619751945)) (node (lf 11437512784544503578646) (lf 1103500666028621846) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 16577650887) (lf 1071938082556870676) (lf 16577650887) (lf 16577650887)) (lf 2105537)) (node (node (lf 2886000675) (lf 8412526040109193527340) (lf 2886000675) (lf 2886000675)) (node (lf 12685058221) (lf 6124949611188743929864) (lf 12685058221) (lf 12685058221)) (node (lf 140752589619408) (lf 7305658333195195957270) (lf 140752589619408) (lf 140752589619408)) (lf 3162407)))) (node (node (node (node (lf 548899) (lf 3309873) (lf 548899) (lf 548899)) (node (lf 10773132750418740527108) (lf 131952938975276) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12819325103) (lf 7453151213295266594824) (lf 12819325103) (lf 12819325103)) (node (lf 195719848542276) (lf 7674728322658879438870) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 1663115) (lf 3539301) (lf 1663115) (lf 1663115)) (node (lf 129205167055019) (lf 8634085135074296856634) (lf 129205167055019) (lf 129205167055019)) (node (lf 8486466157489704943750) (lf 7231916385199915925512) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1974509) (lf 972878685588357156) (lf 1974509) (lf 1974509))) (node (node (lf 12013723795) (lf 1053936879865249836) (lf 12013723795) (lf 12013723795)) (node (lf 12953460911) (lf 1103463281693196296) (lf 12953460911) (lf 12953460911)) (node (lf 53331750363153) (lf 972854491231813644) (lf 53331750363153) (lf 53331750363153)) (node (lf 2007221) (lf 972891881070067792) (lf 2007221) (lf 2007221))) (node (node (lf 50031738707987) (lf 1117010364392734806) (lf 50031738707987) (lf 50031738707987)) (node (lf 101717107974297) (lf 1103478676869480486) (lf 101717107974297) (lf 101717107974297)) (node (lf 136904298930329) (lf 8781442893991406600212) (lf 136904298930329) (lf 136904298930329)) (lf 3514795))) (node (node (node (lf 1597603) (lf 3350935) (lf 1597603) (lf 1597603)) (node (lf 125906229436549) (lf 105565196386356) (lf 125906229436549) (lf 125906229436549)) (node (lf 9445602264933595545776) (lf 7969669054559328321544) (lf 9445602264933595545776) (lf 9445602264933595545776)) (node (lf 13208400242012121219110) (lf 972878684917268506) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 647215) (lf 3482023) (lf 647215) (lf 647215)) (node (lf 97318390292645) (lf 8634058116775067467840) (lf 97318390292645) (lf 97318390292645)) (node (lf 12175256455500754599946) (lf 7969849198544423469064) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 13503516619794991923246) (lf 891813892429758502) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1237015) (lf 963870384875814966) (lf 1237015) (lf 1237015)) (node (lf 12282405043) (lf 1103463281961631756) (lf 12282405043) (lf 12282405043)) (node (lf 5839151123) (lf 882806691430170636) (lf 5839151123) (lf 5839151123)) (node (lf 16577650871) (lf 8781623065464292442182) (lf 16577650871) (lf 16577650871))) (node (node (lf 12617728148) (lf 8486276976612030644248) (lf 12617728148) (lf 12617728148)) (node (lf 16711622809) (lf 1103512762401538096) (lf 16711622809) (lf 16711622809)) (node (lf 794715) (lf 7969885233938512265236) (lf 794715) (lf 794715)) (lf 3244303))) (node (node (node (lf 13221568645) (lf 3293511) (lf 13221568645) (lf 13221568645)) (node (lf 8486322024707295297670) (lf 8265006136212335362102) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13624729795) (lf 909801896485847048) (lf 13624729795) (lf 13624729795)) (node (lf 16711999717) (lf 891809487940616224) (lf 16711999717) (lf 16711999717))) (node (node (lf 7600842271574581133446) (lf 3187075) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 3288719399) (lf 123159664394326) (lf 3288719399) (lf 3288719399)) (node (lf 15906463885) (lf 5534689831825006821388) (lf 15906463885) (lf 15906463885)) (node (lf 202317723713616) (lf 7969786166841337839658) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6715326495144419672198) (lf 105557948629003) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916265447573) (lf 134702523645972) (lf 103916265447573) (lf 103916265447573)) (node (lf 103367511405016791359471638) (lf 7453160227091591118868) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 2105591)) (node (node (lf 1564831) (lf 126454038577176) (lf 1564831) (lf 1564831)) (node (lf 102816351084699) (lf 1103496271203270726) (lf 102816351084699) (lf 102816351084699)) (node (lf 1761439) (lf 891795194289324054) (lf 1761439) (lf 1761439)) (lf 3244315))) (node (node (node (lf 1122313) (lf 3342673) (lf 1122313) (lf 1122313)) (node (lf 1450121) (lf 8486529194683838267446) (lf 1450121) (lf 1450121)) (node (lf 56629748359235) (lf 7010510420318724866056) (lf 56629748359235) (lf 56629748359235)) (node (lf 131407546245291) (lf 1071964470836232224) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 14026940553) (lf 10201653272) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 136354475212896) (lf 12819226791) (lf 12819226791)) (node (lf 7449731143) (lf 6051207673089068548108) (lf 7449731143) (lf 7449731143)) (node (lf 811059) (lf 7674737344151785357360) (lf 811059) (lf 811059))) (node (node (lf 10330573015638421454868) (lf 14630838362) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 101717107957911) (lf 134701985955872) (lf 101717107957911) (lf 101717107957911)) (node (lf 9076770979996205891734) (lf 6494001592850987663380) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 17248952545)) (node (node (lf 12013838499) (lf 100067101294636) (lf 12013838499) (lf 12013838499)) (node (lf 35738356244535) (lf 7231754255613330292744) (lf 35738356244535) (lf 35738356244535)) (node (lf 6778806339) (lf 7231889371298733047830) (lf 6778806339) (lf 6778806339)) (lf 3309863)))) (node (node (node (node (lf 1204357) (lf 3473717) (lf 1204357) (lf 1204357)) (node (lf 15369281699) (lf 8634040091381441675308) (lf 15369281699) (lf 15369281699)) (node (lf 7084410014100092207262) (lf 5682272789415183171592) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15369789637) (lf 7969885235038023893014) (lf 15369789637) (lf 15369789637))) (node (node (lf 9887652990688889487364) (lf 3457383) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 8633913991695816810634) (lf 8634112156672061128762) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 48933703852103) (lf 7969786148149640167432) (lf 48933703852103) (lf 48933703852103)) (node (lf 1941677) (lf 7969876235535350530084) (lf 1941677) (lf 1941677))) (node (node (lf 7748434236364146507923) (lf 864790093561856052) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 1103472077786349576) (lf 16174686381) (lf 16174686381)) (node (lf 12396716473473078771728) (lf 6272640659568023879692) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 8121147447) (lf 7969876249829001691198) (lf 8121147447) (lf 8121147447))) (node (node (lf 12550660251) (lf 1080989262411497483) (lf 12550660251) (lf 12550660251)) (node (lf 136902151184567) (lf 1103496269055787046) (lf 136902151184567) (lf 136902151184567)) (node (lf 136354006220952) (lf 936849887495585812) (lf 136354006220952) (lf 136354006220952)) (lf 3227913))) (node (node (node (lf 1409359877) (lf 3473729) (lf 1409359877) (lf 1409359877)) (node (lf 56628540203047) (lf 123157382692916) (lf 56628540203047) (lf 56628540203047)) (node (lf 1153027620096901296) (lf 828747002958528520) (lf 1153027620096901296) (lf 1153027620096901296)) (node (lf 16040911047) (lf 747687700647411744) (lf 16040911047) (lf 16040911047))) (node (node (lf 1302673) (lf 3424627) (lf 1302673) (lf 1302673)) (node (lf 103915460059277) (lf 8855491103254022799424) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893198019) (lf 7969876220142187741192) (lf 13893198019) (lf 13893198019)) (node (lf 16175194343) (lf 1071957877524906022) (lf 16175194343) (lf 16175194343))) (node (node (lf 47830836387863) (lf 1080963975187660854) (lf 47830836387863) (lf 47830836387863)) (node (lf 12550856883) (lf 1103473177566429196) (lf 12550856883) (lf 12550856883)) (node (lf 14698602707) (lf 7305766414088694906892) (lf 14698602707) (lf 14698602707)) (lf 206716307161176)) (node (node (lf 1302559) (lf 8264961083723387158552) (lf 1302559) (lf 1302559)) (node (lf 1414164371814629418) (lf 134703731900490) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 1843419) (lf 8781587009179482718228) (lf 1843419) (lf 1843419)) (lf 3178773))) (node (node (node (lf 11074183301) (lf 3490121) (lf 11074183301) (lf 11074183301)) (node (lf 12416589991) (lf 119858981978166) (lf 12416589991) (lf 12416589991)) (node (lf 15235375299) (lf 6125057697579801018376) (lf 15235375299) (lf 15235375299)) (node (lf 16712081637) (lf 107764488110112) (lf 16712081637) (lf 16712081637))) (node (node (lf 3288473613) (lf 83571943604235) (lf 3288473613) (lf 3288473613)) (node (lf 4228243499) (lf 131955757547606) (lf 4228243499) (lf 4228243499)) (node (lf 15906414733) (lf 6124985642184786214924) (lf 15906414733) (lf 15906414733)) (node (lf 17248952559) (lf 7305793452179133595690) (lf 17248952559) (lf 17248952559))) (node (node (lf 7896026205551422750854) (lf 12886040640) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 9002857884217955877012) (lf 1103496267847827476) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 14564384967) (lf 7305604288900155785236) (lf 14564384967) (lf 14564384967)) (lf 2105535)) (node (node (lf 10625612834976808763408) (lf 8265105198911463276568) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 846779546229620890) (lf 1103500669518282826) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 6510288929) (lf 6272631657866327261206) (lf 6510288929) (lf 6510288929)) (lf 3211553))) (node (node (node (lf 9740205143286557491204) (lf 3359063) (lf 9740205143286557491204) (lf 9740205143286557491204)) (node (lf 58827831877675) (lf 12482838586) (lf 58827831877675) (lf 58827831877675)) (node (lf 98530627489893313900199942) (lf 7674593206973476683784) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 131407411765419) (lf 972891874627551264) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1543675923) (lf 1080947482513244184) (lf 1543675923) (lf 1543675923)) (node (lf 35737416622125) (lf 136354743648356) (lf 35737416622125) (lf 35737416622125)) (node (lf 16040730831) (lf 7305586270103599759372) (lf 16040730831) (lf 16040730831)) (node (lf 2007267) (lf 8781623053369664536624) (lf 2007267) (lf 2007267))) (node (node (lf 101715094462601) (lf 15435874315) (lf 101715094462601) (lf 101715094462601)) (node (lf 135802102669479) (lf 134703730999328) (lf 135802102669479) (lf 135802102669479)) (node (lf 53332287348761) (lf 7453232284685629177876) (lf 53332287348761) (lf 53332287348761)) (lf 3187075)) (node (node (lf 15235080355) (lf 8633913990591875072044) (lf 15235080355) (lf 15235080355)) (node (lf 35738356211743) (lf 7969624018563054534664) (lf 35738356211743) (lf 35738356211743)) (node (lf 15504023779) (lf 7305703369191469744150) (lf 15504023779) (lf 15504023779)) (lf 3244331))))))
set_option maxRecDepth 524288 in
private def p35899 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x20dc43547d391ae1f4a7e9c2d701be3f4c1549060a073022406f82ad008e026a3fbc01920721fda851c0ff02c60512850c09303a2425284fc44f08e140ae81582889ea302547a84fcd80ae3d7a05cc0b90daa3f3284ed00b048701ac121408780de021a3dcc7b90171426e0808198a133011c3f7c0dd0fdd425e07c84fb01ad425607c84fd01ad424e18c80d6a12309d421c47c591561f12847c42303bd419e04690208f6702e483387b2a11b213c3cd508b917221144218428a1130e841c4506d80e641b27fec4490f6b02e47fe87b4897b112425e4ffb9ff602e2843c2dd1fa542160ba81e090c723644315083812a0ba406b508180ce02e43d988d70f3601f40028fd69ffb236443184b690a702e47fe81468f6f02e43d987b711ae231c3cd885300f6001c23f507981721ecc3db88d7118e1e6c429907908fd133604b84cca0ff01cc17580d6a0fb129c28d4081810240940f250758392022c83a507b8daa147283cc00700f941de1b48fe6a0eb041c1b49020a0e313b4033844920e141ce033907189421202837c791013541b632284948f7b1ef405c506b81721ecc46b879b00f941a60338169028d12f633584bca0cf235c436851ca0cb1e7c43850638f6602e27e6cfcd06213f5e7eb8242917b236c45e86faa0c3026c81ed03d0fed41660339058a0bf1e7c409505d81c6416e0338080a0b3010403c5057807a026a82ac16901c60b5c7f3505380ce3fca1fec3fd03bd401e21183109fcf019c80388890fee090400980051fcd401e03387a30f9e401a7fdcffb048d3fa605c8fe903c941463e587d68f07006405c87830f0120064448800a09f01c40ea856302b1212e463884aa09b04348164859906e21623c8c7910171412e3da80b88f130ef405c87890331412681d8428a08f40940ef50458f3e1eaa142c3bd0509410e04682849057236c41550418f961f8281fc801207b22243d7503b919a20f23c6c78d10ed40e6444878a910b236c44248cd919e23323ddc7bb017140de19883509f6f02ac1684829884a3edc414425984b20e2281acfbb069d40ce29386eca0630cc41a7502f89fe035a816c07103a60dec0ab502b81721e0c3fe47fb91ae1fea814c1d701ad409e0f7863104911fce46387f2a04b1f843cfc8c70f3d405e0359016a04705a40ef502180d202e47fe814ca03f2374414501d88a213a204fc089055a027a80dc34f20333eec39e5017807e01e27dfcfbf0e791ea646c87a89f9f3f3c186501589a61bb27eec6fb1fba223a804c08d00d607bc80482870fe2404e46c87fc9ff73fec3f94ff780d640223f7c1c1017202743c8c7b311ae1e9a3c6c0b90f221ef23bfc7ef0fee1dfc3c6879b10ae3fda808c7b701713fde7fb807ca01f02e424087b7201b231c429500b8fee222442b500983de090a803c07900060512802c09b0616400e3d4881191b22042800c09709f2035a7ffcffd01713fe67fc80b88f97231c3e54ffd8f963fee46387b69ff31ee47be8144902f1e3440b4ff7800e12023e3c8d70f8d3fd6034804101c605a47f9c0791f9702e47e5879a8fb322ac3ec4ff19f0a0c2a7f1cfe30fdd3fbe46b87ee8fab23643ea484f91ae213a3c4c7d50f0723643da400b83361f543ec87830f121ed443380b9001612da7f6c7dd03c13fae05c8fe99f961f723e6c7cd11561fd27f3c14500f23f963e38fe391ae1e6a7f0c7df1fbf23643e04fdd91ba22ea7eac0951fa93f6e048809303713dce04b8f729fb31e343fb48a391b6228a7ebc7f701721e343dd4fd585e60a7a0d5c09303553f4e0f78240835704540d54fd186163f3e05c8fcd901e3f2e46b87b2916b09b421f47958f2a22d27d8c09303551afe3b586bf0ecd07fe7d8882883fb07f40ff87109f930fb47cf4fc782aa0e327e2c0a509d13f0e38d873a9f533ea44144fc18e7e3efe1a88fbb9196206e46d881a90ff1c5c7dd4793919a1e4c41e84248f3321fc3cc88c90e7d3ef61f887529f770cdc1ae4fb983ee00e27dbc79910710ec61f3812f07613ed6213836f1f6720e4411c8dd10450ec6389833907620d727d8c8dd10313ebe19783509f5b05041b74a238b6e288a45fc8bf0df53eae29586ec8fa31c9c3b347978f2e1f427d4c8dd11913e9e46e887e9f4b0f6c1ee834505392076467881c9f4700cc01a86109f43080c17a829c9f3f02940dc4f9d828215527cdc6ff1ea53e66179829a9f2f0bc414e4f958a76211e2348019108e235c3be4f938d2213242704f919a860ab47794f8f87b60f7c04a81f505e60a727c6c1f505760a6a7c5c5710ad2047a7c4c0970a02115c2664f878e2e0e9c1f4835a9f0b1fbc46b880e9f070f941ef4f818ede0fac3a94f7f90aa3df645587cc9ef712447bcc63b0c861c427bbc3e306720d6a0fcc0c9019e00e20fbc1f703f21c427bac0750a02123a7b9c50309993dc628580d69edf13b428f4f6d8e261c9c3a24f6b89fa14ba7b4c51b109e235c4364f678bd61d4a7b2c4fb1ec701d422784909ec313ec2974f5f80de03dc0434f5d89f6123a7adc237044a00e27acc71f0b161cfa7abc3f30ea53d563808f5387da1d4a7a8c2f5053d3d3e0fd829a9e9b1cf430c8f4b9196224646d88909e931c742c2873e9e8f2bd42be8ade9e8b1c7c39f4f438e7e1bcc1a74f41860e1b7279fc33307ee0efa79ec1fb05e2095a79dc307055d) (ReplayFast.packedGroup 6 0xfa43a9518d87d20d728c5c1a7231313242da51878c021a0a8c2c7152159460e2318616a303181430180388ce3023c0468670a2ff0f943a9517d8d86035a8bdd03b084d45e618382b0a2ef2034159517585261a128b9c29307b145c619883c4a2df07d414e516d811e02348b2516b919a22928b4c76307b5459e27e852d01ad45962fa867290af01ac42b900d1fb2458e808800f0485458604784f510c1457e227848ea03b4074266515d8f522142698c0e701b60394698508d8902423403e515b8c0e1a0a8acd08d00f5455e8aa8ef909523bba8aac49d09463bca8a9d15318ae036c689515381c603745fd51518d3e139a8a7c6e3065543e604d90f903c1453621181c5208d452e1d0815ea293072c1b48144a28f055c0af856303214516227857121d943d634790f48fef1fdc1215143815606e2854c04100f9193630790a88c8f191c3268710a2830bb4195445988b61164388513f90b211fa89ec08d05be1e2289dc3f106b540ae04682df077a40aa89ccfe304851bee37d83bea26f13ec24851358306413a899c1eb20b23f8c1205131866e0d6a897c07103a6035a896c4310ea544ae01e84a72253401c03d512783aa055a892c6910d11448e34691218d721a1a88fc0db223b00f403c511b8b4a067288cc76f0ecd445e0eb841ea22b1a5c889c76b0ea544463a185a2a21f0bb40eb9094a21b1a5c3a9510b83ae3dc2831c1ed050e418c10c51098c0e1a22883c5e30a354416221847ea2071aec06b51018c4e124287fc159006a123a87ec1e121f7027487cc7a90fbd3dc617d8f70a1ef141c2b88494a1eb180434450f38f861eaa878d0650a3543be311909ea1db141c24750eb8fa6066a837c2ab20dd43a63e18124a0d303a40229068a1cf401c03c50e586620efa871c363083d41a61549068a1c311c434d84e4a1bf0d3c40d883b084943762f181e0a1b71ba43738752a1b312ac2f1905b21af1e843f181e0a1ab12ac82d504183c241040a346fb90621bea869c03304713fb64308feca0a3051c828819aa1a3158c0ae50cf824a43363e28786a1971a24300860f047143262278496a18f039415488aaa18b07bc7f787fb04820a241b183bb083d430e0fb8238a1831e7c03e50bf8a123d8a85ec7170e260ee285dc87b103142e62218480a16f074c85ac10d02ad0b2e022809a858f0b2c3a882c6a1671a443a950a38066045c1ae8238910f188c23848819102221a84bc3bb0842107a83ec79f00f141d634982cca0e73f9403c506f808e07b4834c28710021ebc04d445388aa114c3884f6d8ed23db2831c7eb0ffd415e16b905581be011c1568fd69ff73fec0ac502786b2402602f8134a00f1e74802c7a901393fee39b8388871f1fcc1204387870e1c241c74ff5a0161202005c08f0015020603380809faf02248024fd381123f4a7cac08920dd3dee0358fd691bb01ac7fd48db8a723e5246cc0751ef51dfe036877e91af070c7fa4285811a0a12467c0e720f9231e16c9006897b023c25e48c585c641d2461c06d204d23060e190a2917f01d484b48bb838641a245bc1c320a922b627790729157022482b48a785ba402203ec06700f901e6033807880ff019c03f407b80ce01ea0ccc08b033109060358240814302240504287811a0a1a0cdc08b03350676045819c890701b4241448180da120204dc089013512e604784b888ff01b423f448780da121a242c06d090909160358244849301ac124424780d6091a0a6c0690299051e0348146829301a40a4414b80d2052a0a2c069028912de04784b68977023c25d409d81120272144c08d0511227646788be9127233c44e4827919e209a446c8cf1125201e46d88068f0b231c3c247eb918e1faa3e1c8c70f85218646b90628efb235c3be484591ae2182421c845108520c6422883090432114410480d908a2032445c88d11152206446888090bf223442f48a1916e229a44fc8b7113d217645b885c912b22dc44a487b91ba21ea44cc8dd114120de46e88988a7b20dc29e4877906e21da426c8371099222644488ac8b7322ac2dc4879915621e2441c8ab11051f8e45587e28f1f23643c7478191b21e02424c8d910911fa646c87e88df7231437d488791861bea43ec8c10df521ee45d86fa8b73221c2dc453d90fa14f243cc87b0a791e3e43c853c80331e3c00c478b8f1600623c3c78700311e163c280188f031e0400c477d8efa0062823c0e300ce411a843c06b210d426e0e0909aa0db13ec8364fa1812a3e827cbc0951f2d3e6604a8f989f1b02547c64f5d80ea3d727b0c0f71ec10d7e38b835e84af01cc12b42a3812a0a8a14dc09505350a7604a829c853f025414f4f4f812a3d3a150c0950541124603a849082af01c40ab415d80e205720afc07102bd056e038815a82b301c40ac46258e2a18921aec71706b90d8638b836086b71c5c1ad47458e261d12249c0750925125603a8494891f01d4247504d82f641327bbc7171eed3dd622b8f749e7b01cc79e50b189ba1d4a857c76d0ea5405e074810102de00fc80b87c18f3a23643e08124a15b1a6c3a950ab821a04d2823d04700f1426e045909a8103178c2558080a153183401c50a7903e202e45b880aa14b039480b483587de1a7c164481185b203a4211830a8ffb20443fe449780ea125a21ec889106910d621e874b086941860e58fe690d7)) (q (ReplayFast.packedGroup 6 0x1e6c11f8860931f263c967c3b71ed9437e19790dea57342ec1a748fda5720edc47e52c1a33e46b279cc07500de33543188cc69e4701d40388e251e6a0da43188f230eca3ce247ed2c1259e4ae406780bd00ea01cc038806f04ea09c432e86650a5e263c6688e251da23cd47528e7f1dfa05a44aa82d711be23f423d88d6931f4b4c47b497580e601c40378c811be605a47294973a5aa25d44c7858912e525d62bf858312e94b5647d88f50af623e2969c9790b1225b2968c84908d14b3e1da92b8a59b01c496392cd02da05d46e852cda58e01c4965ce0b02d23992963d2c700e201bc964ccab02d630aa6a9cd532592303c038806f02c630aa964c0711aa64b1e0378c4e9acb009c00d83f10269354e6b2816902de354a6b2cd6502ca3742962c2490f9a05328fcd1f903351b9e06780bd0dcd4b0e86d852ea3630fcc8d852c18e864ae24aac97511ea07744aa52bf82d205bc6ac52bd80e601c420a833f07214aee47e88f508fa23e28ced19d06b54ae6015801b0cca198c23880cf017a14bc03a806f1e1e32a4784849d12d94ade3318470a4a3033c05e9250a56b1e8442a84a1256711fc003807aa5630b5c42b52af85ae3dea3bfc77f04853ed60e381c91f693ece7d98426a55b0f941ed52ab839a4aa62b2818102b14a9e0f592a585ca090a951c51b2183430443852a180a203bc043529f909621920fcc1f909214a762848490a537393c2508e50a53302fc2e6815ea52f04040cd52958e621d9a949c2db01be40428eec5af1f6140fe20391dc90d312e4358888910d10a161de82a9050a06640018013207d0a163ed87d910021eb414280050135323e1f38752988f02340458c8f07aa311a81fc2d5207d4a460e3810702994a3e22f8710a51b0b74124528b83960532828c1c7020e058c828528980be1892943c1dd250b45ec3a0528387e64a060dc81bd021e3ec293fc5c30e3a2b7a93ed01d09c949ee1cd8438a4f305641c851b387c246ca93bc77724eb149c2f7527380e2056401680d6a4e3232c4488616a4df0f843a9526d8e560e8c3a2526b8bea185a1cbc397237949a63a887490875499e26484e6a4cb1a8c2fc866c859b0fcc34f80ab0599442604b80952211498e63a8eb5093a3ada930cea91d7219ac75f525f911a22ca92ec5f524b718648cfd19f112d496640e834ea4af024404a869d04660b3a89cd13900f9438604b80910062007487084e28d7f1cb435f525587ea1d9a929c2ad1a514946370852ea49b032405d8097012200c400e924d08e2138c927c4e70dcf1b9c297524d819202ec04b80910d36197c48e52358b2248d2890c68d2241492e465881b206d48ee34b923aa4931c7c7a65247912a207a922c8cb0e79490e0488093037549061f68fdaa47f13d491ec6b511121eea91dc0970122149c272523984fe19ba7d6c7251f59251e1f78946a1970fac0488095219548ce34c82cca31f22844175121812e025489050cb86360b324d5c5f50c31251e11382ce904b20ac41249418e2e463a48ec52f09c924164a3802d018a055c09b80910126250448e89ab1db248e44824ed9818a031c0488093083e3a461f681b8920b241469ac3ed087126ae048809312d31d440dc4905920a24d638b8fbc920b24141f98fda920b24d44af871f0666024404a809307ee3b6469a836f104a209c0da881b107a048421283510552241248ec02d018a055c4a09233128e057c0638fdb0ea21d2c1f983ed07e2107c48e49418122024c0bd81b4923b025c048801d012a48d44a08969123a0fdc76c8d3504fe0aac4d590cb1d2148e63a581b8a46f024404981b4a46b1ca43a252338122024c0be81b4a4631ae4376522f8402080c388522d8e961d1c1a2871104060f7a915c08d05aa1eea914c06b03d61df2913c4f5089218c424352258c621212911c10710a5488606f80e917d5085e0f58216a43f05b40a5521d8cd20a7290dcf0b094e3c5a90cc5090929485e17482b7242b07d414d52139e961cf2908d1e901ae024c1ef520fa2d619ba906c6d924171e544685209a2f63d12903d15908fd4816678816d19ad480e4358018a4030b5c16d8d82a07f0aa481f51ff8956129c70c4d1f85aa0b5c68f503f813640fc82151fd8ca2095a8fdc66b097147e63ec91f78f5a02728fac1c7020e06628f9c0e10daa472e02391caa3e30bb420f51efa0e6051a8f6ceb11da6039427a8852a3d7013409251e9812a0bcc06b51e79f1247963488684a3c7133c67651e181ca01e23e0c4a90f8201ea8efc11b07a647762e68fb0a3b7046c7d851d98f021e728ebc0790f3a1ea445551d5807e01e2429c06910a5474e0318038a3a3182439a8710a39f11142218ef48ffb0b5418587fd2085473616a81ed054e0a1a8e5c2ad2393026c801d0030619471e36a8310a38b073408a815ea387157c8e0c5070929468e28091a2a37f356c2af8d549fff070c7ff814aa37b0cdc1f8835ca377073c1ea82f3083d46e61ea8f98a36f1cac1cc8744a36b207441e51b3880a0cfc1ec51b1815606f28d7c43f221e17ba8d6c5f30c3146ae41b888ea35304bc1ae51a7844e0d6a886c7750ea51dc63898771221946963468752a347115c24851a18ee21d4a8cfc821069d46763868624a3370ce41ef5199811202348bc519786720d7a8cac3a906c1464e05581a7037546463bb8752a31f) (ReplayFast.packedGroup 6 0x9d40a588bb043236541b48107054a0a9c6d38d612372363248bc02b00361c542388b5a90d3033c05e852f24a21b9c48b886911570f9c86d486980e635ec6d8863105ca13dc36980cd005222ac6d5844910d219a433582a31b1122ae0398d7b0dd6363c0728db105ca033401484d321b633a41f9829b1b120aa47fb903d1155245e37586d3099e136c86d83e7122e0fcc69b491780e635dc66f83f300e6360c6bf80cd00520a6c3438d75055219ac48b4d3780e2019469b8d5d1b2e35bc6dd8cf301ca0b5c0b481c3011e13cc69cc03d1fe534de038806f00ca13dc69c91531ad2355c6c98ced02d2070c044803d1a6d34e631882e509ee033403880650052023c22488690cd219ac14e8d5119c236146b1803d01b605a40e18d3780f21e7c949451786e6033c06680bd00ea01cc01485171b3e366c5ab8d790a5e12743698d99099e49446ce90db1b4613cc22482e50c6221a4334866b1b0e0a8c1f2829c9a3323d4973451791ea01c428b81610b12168c965451786e623d406780bd00ea01cc038806f00ca145c0c7890111be161c7888e0b1d7a3c5c732849d038614bc0718f0b0da61b842678f1b1e2a0b94318923e8a2f145c47fc8f50b31238e7878561893a3c2228bc37300e601c40158027003600a42a58517093a238c5e08ebb1c12398c78485610ab6038c0e18471110e184c30f8e950e22010482c81eb0f361e743e387e91176052c10d810706c60da41a58e3506920f4c78148e3893a033c05e852f0dce238c47f48878056006c44348ff819e02f4297849d0a9600ac00d923d019e02f4297807300e2019475a8e051cbe494437580e303863c34773807909ee0b94318879f20224ac4008848691c700f402088e3177634dc37481b30ea5238e015801b08e2136c3118d188a2f152c03a80711e1e381c73080e30a2e38cc08388bb1efa1e8403c803d008634e426d8f068a2f06bc06780bd0a5e01d45de90da86e723d403a807300e201bc0158027003600a428b88e306e62ef46528eb71c0e12ac9698f110b46166423881610a9615842ad8e610c26187c31181c30e223a4c020905903d61e6c3ce87c70fd222ec0a5821b020e0d8c1b4834b1c660d241e98f0091e709c46b8437386e623d447988ff0b324bb24aac5b109aa06d247fc8f306e64b8425588e311ea01d403885a11c3e36dc0b288f691e74b8425588e300ea23cc0c385e11cf523ce090837325c212ac471851511ea01d42d08bd9259a240447f895511f21dac38e87410ea6232c464835710363e9c47983510df2154a1b9d2e1095623d41b98d5f20a24b326c5c1691cdd357e1b9816125c212ac47188f500ea01c46af81650b46387a6afc8e325c20dcc255816111ea01d42d18db68a1f01d40388dd702ca359a1b9c54b25c2129c471850f0a2e145403a80710056006c71e88f706e611c46af437386e6152c253807500e2357e6d48e15007e03fc6af8e6e86e712ac2a5807500e601c497683731bde393c6be803f01fe357e83988ba86e7188c30f87150c2601d403880270052357c8df8dd71bca00fc2b0855b03d64164388879b0f3a1e8c3e987e9102e086c1a58d8b1c1e0dcc1a483bb07a6426c6e24d8b80ea01c446382751bfd357e38a86130a9601d47168d5f054a362c03a879b0f3a1f1c3f481470006004c07f82191ae1357e03a8d5f0f36362e82c91d51ae1357e03a806500521f1c0a3814b001a03fc083836910c2357c6d282dd2372362a716c0cb00ea072c0e381c31cd238b42b0855b23be1c42976c07100de062a975c4c90d0538f697084a70956238c28785171c7a23da974c36905c63ffa71ec54b00ea00ac00d81871e5639ec238807100ea387c0e180731d9600a430986231d46010482c81eb0f361e743e387e91176052c10c800d020e0da415288d71c7a3c8416e91b91dc54b9e2c38988a5cb152c2cc52e380e601d40378c7b05ca0b8c664876519614b8603a88e300de178462a52df8d3e02ac27448e38a2a238c4c152d98cce09d41388627192e31a4911c1eb255d41460c385a29ffb023c7fe48e38932128428785170a2a23d403792d9194601bc24c8071094230bc24f8cbf0b4616640b081870a9615846298da9038603fc0a387c90f9e218c44488e30b4a414462085b11976330622484b691c701bc0388c2f038601cc63c80cb004e488c6208fb1257a238c657876519820b9431886b4a447022c4629223195e0b943b28cc0a5bb071c91152db8196009c6478fb0a5b300ac00d923d8cc211c279cc07300de32040328cd51e720b9491e48e380ca0da417188e31ffd4b5648d892d0422268295bc5f30c2d43ce9258740994f0da47fc4bf5813a43cc09248fd80de02240478bf509aa329a47ac8fd11ea1d0c4b6807500de00ac00d92d5194a4adc96952d580de00ac00d84a109324b5296bd2d31949423600b800521194b5695b8ca292ab1a5c4aa4da980ea4b5425084a71b514b5603a806f182a12646094d5380e201bc6a94139827a04e43c152d38942129c78352cf8f36213c23f515da2ba0272310c02b00361884238498f8d3a1d4a47ad2cf131e23f447a807500de00ac00d86650cc625549668cc7093211c465f52cd80ea01c42508e1f02d239ea4aac8fb0a2a23fa47ad2cf131e01c40378027003623d496683b5075e25546ed8c5b02ca04d46b6423fa0b2))) (q (q (ReplayFast.packedGroup 6 0x11c4434c69b125918ce0158027003605843198471026a1c5434d85e91f7918ce03a80710c6612846c58e148c67179c70b81691ce518be1f989128a9f232c40d8fae8213042403a806f182a153c6da80e71b5201c46aa85171ace070c0b488870c5a35c22a7c06f00ea042460a80711aaa112c2f38db7031605b447b444b8a2e25e2084c109093a112c2a7891710d1153e2508d9f1aa209d469b8d948897042424e84a30942145c038844b0a9e35646d68d6b01c6070c95f88871ae618b686b90588a9f01c403785e71b5e356c6b6818b02d2153c95d461b89b606f22a7c02b00361964238444b8a96245c03885bb089635646d68dbd110e18842f48d7325b635ac6b080e3257e041c82c844d9fca22ea225c9170bd6179c6d7862109b607c696d81b4821301bc607810903e223d42c88c1b093e126c30d8c190a9e304a0f8c51700de04240f8862f133623ac0b0854b00e6302c0388c0300ca18b460c84ef093e301c0e180eb25d2112c226462f80e201bc2c9818a8c5b05842a5806f11e6301a0f8c06f181e07c424f849b1832304c30d854f11f616344cd454f80de2c5c03285bb0bd6133c4438621180e305c60484db25b6023c2798be5213230120f8c5c300de168c60d410980de23bc08488f512e6168460d410980de01cc60580711806303c60381c312fa306c2f38c191b5213bc24c80eb0e86042423e854f0aa207c430d862d0112023c5f284d5182d186e037807318160b5c13a8c0c83e301bc60d8c0f0e8601cc60581eb03e607c4604888f1192188c30d873b134118b60e18f7a83e307cc0f8887a821301bc0398c0b00e2300c03288e9132e112c31782e306d24044810900d002a042408584870c6618b466a462f80de11363178c1c889718c41729011201a121c00a844d089640841b5836719ab1cec608c87b119125f60b5854d11f123be0378c0700de01cc605807100ea00ac00d818b11fe179c60c8da908e2187c4778c1d0c6225f44d4c72d0ca923be03780710316179c60c8da90056006c23880eb09de0584477847d0cb225f2477c06f00e6302c0388c0300ca23a4974862f8eca304228bc06f0bb60dcc28b88f511de18bc60d85a3180e16640b0806f1832176c2a588f380e201bc60181c3019e02f42978073181601d460a80650dd649446068c1d240203a427b863110aa121c008801510a5215642a900d1efa404400681468c5f23bc2ed88f50a2e01d4037862f194a414466348ef8bb63462317c8f525ce145c31788ef11e623d42d1806f004e409c63748f391de23d428b806f0b4632aa477c3730a2e033c05e807300de23cc6548c750a5e49444778cac91e7061c317851700de09c4637462f819e02f428b862f0a5e23d437588f320a2081c039806f04f524b6013801b126a04d2479c0cf017a145c317852f24a223d4973807300de335464088ef8c62196c4be44b38e8212cc42fc85f11a518be1b988f500de18bc9738cd08c5f01bc1b98d571951145e47a851711e6414431746ab81161fba317c8f30a2e0dcc355849d094618bc3a088cb11a62354448881b1116210c2f285b704e224b447792510dd626a46af8b9506a6436c1ab89229abf038c039807100ca01046af8ec51da637cc4ba84cf05b6070c03c8ecf22c21e6a6afc21b1c32389c26784f70c62388c9538449096e357643187f0843707ac16b804101c605a445b807906ce1e6c3ce83511fde1fa410d92b7048526a603980711d623bcc77f8e031d1e133c27b82e51df6023c46b48ef81c601cc0388e251da23a940b481c3008207ac03c90470f363fbc4778425134b0b8c83b492d81c6033c05e807300e214bc7128ed11d4a05a402081eb00f21e6c7f788ef04ea3bf2477c0731da201c471282d7116e3c8c121462f8d56128c28b8373019e02f4039862f0a5e3b441388ea5008207ac13a8efd01ca0b5c477807922661e6c7918fef048523be0388e2502d239fa317c6ab09461274479851706e623d4015801b0cb62694317923d1e624944799462f89ee1a8447a88ef09461274039847d0c6218a43178ba11da23b1437386e90dd6133c3a98eb11d9e0d5c16d892d135225d448049a980e63ac407280711be601940b08e5303863ffc8f6832f021642ec1a846ab91ea4b9c28b8d5d06e623d406780bd00ea01cc79a8ecb0a5e49443758f371df20b946af89a504e219847518e7b008201d40398ecb11de039417280711c3e03340658169038622dc46b890120ee01e41b186ab07660eb4790879b1352431496a841f05263b8a6afc07500e63b2c79a86eb1df203940388e1f17b20334065874111a2234c42e888b095a17940218169038622dc83b836321b6411c790842107ce107a6aec37311ea033c05e807525ce3cd432d852e9aaf23d48284b5b8ef249ba479c51706e623d406780bd00ea2d6c6da852f24a236e497388f300ea36d43758d9101ca2624020807300ea35f417280711aaa36d4032874111a6222c2f28169038641643cd879d22c21ea46d9809d09a633aa479c07511e52d6e28b837316b535461388d729a6f01cc6c082d701ca07ac0388d591ad64afc0e1905920ee1e6c6d38fef0eca090c3188dbe96b7128c24e891710d236f46d680731b0201c46ac88f50056006c01485a30b3211c444381610a9635ac3098d7301c6070c020905903d61e6c3ce87c70fd2) (ReplayFast.packedGroup 6 0x13cc46b8d1c8cf30b5c07284a300e2019401e809b0f561e7c3f98079259605a41388e4703d623e409e824085831274251885b0eda0b0433c485b86ce2f42160c4a3093a0334039807100ca00a43a984d91c323b148aa84d101ca0b5c73a8f2f03861a7c34884dd09e60a746a182c11dc119e6251849d09422f8479886210ea5086e22582b90eda086c2f744ad85ba3fda10dc42d057201c403a86791c3e39ec0b480e30a2e086c795804300f201c403a8e1f1cf6070c0b480e321ad086e15c807100ea19e470f842d1cf601cc7658f110a1a118c13884ad1d46216c448881b04ea086c77c46798896042415c842d0eda01d4038806f095223f4783818f0cf123f622582b924ee10b4254844b05721db428b807511fa39bc493827522ad249e03a80711c2a070c0b480e3179a01cc76088b706c60da478e8927084210ac0f287530fc213743cf911d1a81249e03a80731d820b5c5e680cd01960194014841f0eca3cb41f3875309a21a7c34884dd1e4e0a746a084f51dbe0b0601e82c091fb112c216876d06ce09c426c84db0ea623f41f683f31216245e4ad8307130524464d6830712cd241e072807500e63a0c691804112070ab48eb48fd80ea01c413a8dff1cae34bc746816d01c600f48039058918b072c83b442d8572112c21685eb8eda17ba216c2b900e201bc216818f258e23da218c49b193110b62258109057201d4039807100de01942168271118a17ac6638c371902316c6378cbf0386013c13a8c9f01d210c47b388f903662ffa47cc2d703d60ab47ca809b08f61eac434c7f3048510c6039806f19020b5c03a8cc7019a019401484d10d3e1a4426e8ccd053a2ffc27984308bd7145c084844b057210b446282710bd6033403a807100de00a44818c3118aa31ac65c816b009e09d464c88fd0ea61a7c34884dd053a2fe443488f1075a23e247ec06f00ea09d464c80e900e230c40e181b307ce2fe447e90f8920701c4037849b185e314c634854d038609d464b80e912063d9c1f9806f120e0ab40d98bf6920f170c488490380de01cc63c82d718d20334032802909a21a7c34884dd19760a745fb84f310d2011c7ca48c580ea01bc5998b2d09362caa218c8691f2910b61b384d909b6133c2258109057217ac28b807500e601c40378271085a49bc4818f67085610c40d78c95193231cc64f8c4d1852326c5f98c3d0a9a13cc06e88c49207108417e890307d60b42481c8fd00de4884066807500e20194014829b11c2240c483892718d6308c6378c4918da070c48b84f31fd5249e0238fd6922f05ac0e181e4920f01cc03782d705aa31c2481c06f244201d4039807100ca2fe45f58bfb17ce347c0e184f31fa123f6066806f00520a9414d886917da0a9c5f8442d86ce13642258f6707ce10b247cc903076e0e8448d89070e3e18ce80c8fae885b0d9c26c844b05723d9c0668275005209c426d852700de170c1f9829b121610b4037863310d201d4038806f17fe2fe42a68be691df00ac00d847090d30aa41568c608c6726544b08307122110b65f98c63055632121b3c02b00361c5423842b98896179c15c42c185523e5215cc109089618cc1b380cd017a01cc038806f0bd221a424c82c102c2061c63a8c2b164e328c62786210ea606bc61f810711de0b9416e82e305ae32b46438ca119260ae4216914e91df12640378ca311fa01cc63a888718ca07ac07580711856070c277885308fa3dea160c06f0056006c47c82c111de328a47cc07300de00ac00d88ef18f119e6310892c858301c4037892d0c4230bc62981c301d61d0c277806f05823224046869b0d2e4b62160c0cd00de00a4160829d0d1a1a3c33c92d9011e32ea160c69d0d320b0496c808917ed21a622581090c6601bc4348ca891c7069c19f83da90d31d0c0c3862b8b86167a1b3c63300ea01bc66283670c6601bc03a8ca50e8604240c3854b0b3d0dae39892bc86cf18cc0378075194a1d0c4c488690c6601bc03a8ca50e86112c62a80eb0212061c0398c7b00e230c42bc806511c60d8c1b5836706d21cec65888cb11a2206c42e84b10b8623a447c92e30eca1d8c66484f10c5622f4223891706b231ac02781eb0271245e49383b9206e101c4a4462b80ea01cc2f8862b0caa264a471c06f00ea315407580711862070c4718cb100de01d40388c310196009c2e192e30eca1d8c474893719924af42788fb12042041c62148e380de01d462a80eb0bd201cc63d807118620334065802700520fd42e18937252a1cc495e89491f62310c46283bd09da322c661867f054521a6037863300ea0424652818708961d0c2dd859e8c67112c08485170c66127425384630bce01d403880270036238c70e8187026a39e41ac80e302d2070c3168ea08c67112c084851700ea01cc03880650056006c31985e70bd221a40718917030e25f423886210e2a1d4c0d789a11e1e382471a8ebb0116041c4438e95008207ac82c879b0f8e1df423a88ba9343038c03a80710942381c0e188870c5a3a4a48bc44b021217a42f380750056006c48b88ef12fb4b4c78449178212112c28b85e70bd221a431980e300ea01c4013801b1aca04d438b83590ea618844be84a11c2a245c74d497d81c601c470b8e9d122f070c316486980ea00ac00d88f3122e11c40c38868922f398c2508e6091e739bc2508e7291df)) (q (ReplayFast.packedGroup 6 0x316a609c7070e1e0e42607c1090242354c607423d808a022407f81c3134203743d587a70f961e14430823d0289303e0378109024201c40c488f6981b40ec3a0496781b6439a4b2c03f200924b615681eb05ae415404f84210f561fac3f9821704820d2c1b183b891fb0f9c8cb48c585ae039446242c5860e10a2161c075058a398416182751cad143e0e589a48587042416282c300ea01c46eb80ff0242143c0398e4f214a1e747ef803f024919e61f381b6858b0424161803f00ea01cc03880e302de0b144b28679016a070c6f78e1d1bfe129c1b990a51c2a1e743d087a50fd21f8c43b81e700e201d40398def0056006c44384711bca184c0f5851f060e086233cc2c3021205bc071803f00ea01cc03886791e1e3b2470e8ef701fe42943cd88fd0f8e176c45d854b12ce24b479a4679858604240b780e3007e0dcc33c49658586038c084803f00ea01c44b2837304ea241c70343738bb60dca605c1c3208d2596162807504ea3c3a496c9650b35241e0e188fc91573ec43ccc5b109c9154e38e87990aa50f3606680cb079a107a373c1c312590b161618109019e02f403a807300e20b140e181c11bde371445582c10b7e06c4373852e91570b140e1807100ea2dac084812111563d9c26e81bc915701c403a8b6b0867033c05e92c2858b0b0c0848433058a22ac483899298132684602d0452149264e09081bc920f033c05e852f02de01d4038806509b6134c86d871316d62f345ea84a9011e2f642cc86eb0dc2152c5d88bdb09ea0ae2455c0cf017a14bc03a8073173a436a162c0cf017a10cc29782c3021205bc03a8073058a1bac3738eb71d5e09c448346e78dd61b4c0b780e3007e0334065807500e2019403c879b0f3a1e8c3e387d30f52205c4d08cff1a5e230446382d706220d8c69f8421083e0f341dd909b1a0d0b1606780bd086614bc37382c3021205bc071803f003600a426d84d300f21e6c3d087a30fc6205c0ef88ab058a0fc4330823891571bac36980e3007e01d403980650dc222ac4c98ec71d9a0b6c8b049938e9e1d2c07180cd00520b5c18682a5191e06c414d8992915701d477a808f1155264e210816f01c601d421182d7061a264c80b8e2e93270b5c06680cb00ea0a9c89990e31db922ae03a807300e23abc6ff8eef1d1a03fc8e7922888670b0c084816f01c600fc219885fa0fa1f82219c5db058604240b780e303c10b0e03a806f0212033405e8071165a329461880ff10be264c6638c5502c6070c0a387cb0fc222ac6028cc5181203740748bf9193224fc26e84330586149c1954c098bb601bc03a80711862070c0b181e0980b176c037807500e230c40e180ff02c6051c3e587e101d60782455c06f00ea01c4618810910be31540e180ff02c6051c3e587e10f9222ac66280eb06e60782455c0cf017a14bc3d4806f00ea01c46188c5501fe01cc63d8b2d0242033403280292362268c5fc84db09a632e4661804d088a26b464588ab053526b604681ef0f01268e02289a181ba02724c9c06f00ea01c461881670af204844be4983a5ce25e242fc06f00ea04240388c3110be058c62a485f93061db442f4983821201bc03a8ca510be176c62a8983198a03ac4c98b2d0ea6188465c8109009a01bc03a8983198a03ac0388c310386217c2ed80ff132b078487487e0932701bc03a80711862070c07f807318f60334065806503c21f843ef87cb0faa23048a48363196210ac20f83bb079a426c6214983821201bc03a80711862217c62a81630242179c4bec18b11ed25d6022897381ba2fd24b2c3b70b31217e0378075194a25941db806f00ea259c9728cc689631cec42f84b092cf15ec2c088f5133525962a5807500de25cc2cd8cc692c301d40378c5318b2126462a4949893231fa4a1cc970932327249fc5ed216124de038806f185e126461a492d81c623f2493c369116d23f60b4867891df1e6c03c48e191a21d0242dc2751de11e361b188dc8c5b01cc0378c7f01d6312a219c4332259145e3c6851e889707ac120442d84fe3cfa160c0cb004e0f9c7d842b981ca0b5c43088530f36000c03c421b97ae129c5e6410988960ae4216821b0942128c08482c104ea3c5a160c49d0946216c3b680cd017a0b0426c87530dd60fcc1f6832a86af18c495342c184ea3c2a084c44b05721db42f7844b057210b410d82c10946127406680cb00e601c40848e751e163864762915501c605a40e188b705ae41dc1b18f1f0856107c3b283cd07963ccc71d8ee109ee18c4045828583de3dea084c10908960ae4216821b09460b0403883571bb6382c70180e304e237a402083f307ce01c40d98d0300e637cc16b80cd0196019401481af053637246fd81c11fa60a141b18e1307da107a1abc2b9085a086c251851706ae3bb472d827101c605a40e1862d1d1d0d5e15c842d0436128c28b807301ca0d5c75e8e5312ea09c40e1862d1d0919e686b807886af10b410d84a30572133c1ab84db054a23f433c808f1a910d5e15c842d0436133c2258527021206cc470835711dd247e10883531223491c30e4357885a086c25182b90212033c06680cb00e201bc014861f1aca063c1ab83ed07ce0a6c89286590cc60e843688911083e247c49f89a306d218c4792491f860e247c4a1896524963f0a470c8e111fb0b5c25184cf0cf234ec68b8d4904e2) (q (ReplayFast.packedGroup 6 0x1bc62c847504ea327223ac1c300de332c279808f00e631fc0b080ff00ca03a416b89431206152c60c88fe8857305c215423d8f561ea43e58479028e02dc23a823c88570af426a88df099e0f24161806f0056006c215808917fa0dcc475859308e223a423e865911d910ae15e84d5099e0f2460782c302120484037842b18b231345f584ef01da1ba40e38c3b0b620b040de46e9808a01bc0398c4b05ae01947ca82ad12c910ae15e84d5099e0f240b0810901fe0b0c039806f00ca070c2158bfd17de2fcc075837305ae187e48181e08857070c1e48161021203fc161807300de019402280dd134643f43d4837308f231fc16b8c9c857b0f2446f8c0f02c2042407f82c300e601bc0328c170c3e1ba415e842b0386179c269890718f2325c5fb82d701d2268c3d48478920f134c0e180ff00de0194221804d11ea241c05b80af09ee11e43d489a124a23002483c4d3038601cc037893f17de2fcc16b80e9120d24fe0e1807300de019406e823d120e31cc16d9251190510ae2f3806f163a10ac92884d318ba13dc49f88e58b620b02215c4d1019e02f447292c2857b0b0c46f83c90c3e1ba460b8c0f02c2042407f807300de019415e842b09e611244a48c7918a6325c65782d7038603a4653494981fe01cc0378065009a25246258c5122921f243c081eb12cb09c46244949809a03fc039806f00ca252464a8c7322921f243c081eb04e2318a4a4c1c3009a03fc039806f00ca03a44a48c770e86108c16c89431206152c0f285db0b31252607481c301fe01bc03282d720223fe43c2836903d609c4633442b80e601bc0328c5718fa326c65981c301d20b5c2118369120607947fc85db09ee494466742bd8586237c1e4861f0dd2305c0b0810901fe0334039806f00ca00a42158c5718fa32ec64d81c30886013407482d708f21f543d48781135a07ac6468c6d057a46e414d8c45077647d215ec2a5057a026c5fd48c187963e32215cc0f019a032c460842b12ca25225f4c07300de01944318781097219a45f48c1503de07b462f4c1580e601bc63881eb18c12fa60668029057e0a724b2c74f0e961d446474943838603a442948c18586237c1e4861f0dd2305c0b088c1021124fe03780731896313461d922105ae1d0c0e38906918303fc2f380cf017a01bc297893f0386250c46080e9164a436a4a1c07300de436c59082d7164924fe0378b1d21b523062798c1510a51ba64a188c1011e033c05e806f09a613745978753127e1ba429749439182023c04480cf017a01bc58a8bfb21b6134429788e58bda1d4a460c08b01120234066806f005223045f48bf1079e0fcc14d48c18116023c03781b109a6311223cc7c908f2412a30fc2c3079201bc60b8943181e0424460861f05ae2584074896102c20ecc0e180ff00ca239448181de918301bc1e48c170586250c4b08423118213dc2778cd30eca32d2460c06f0792305c161894311be303c4b084230842187c16b80e903860584084896509320dcc65781e1038603fc03780650fc2240c3e5808d011623046448c4118570d8c8dd496592c2108c30f82d701d21d0c0e1816101fe01bc0328cb512ca240c0f085db120d259621080cd019601bc62389498742107a483c0ff25ca214a481c7e10fba1f2c430847988f2051a30fc07300de252463c43c991be303c0b082c3021212741e489070c3e136c48182751ca9240e03984db1c9a2dec06780bd00ca039485282d70f36179c297925109a6436c73b8e71036245840e38e2a8c3f241c084803f181e0584039861f1a1609c406d8e3f04ea240c724461f981e09d448383c9181e0b0c0848c2b0c3e036c0728d0c8c3f133c0b08965007e03fc0328d0d0c3e09c47204965807e03fc852879b12ca344c138808f089248a46844965a14a25943ce4c2b920e0b0c24e8109007e303c0b080ff00ca343c06d861f04e2390a60ac8f525c9241e1e4810902c2237c60785e718290f26161810911be303c0b083c9182a241a60ec1c301c603fc85282d70f361e7c3e38fef117611f423c9162982b1d0c071803f01fe01e43cd87c725ca22ea30fc0890c3d241e24e84a1007e03fc03a807300ca23cc72889071a2a022406d82711c8a187e0f5861f20b211d48ec4907920e09c4722490780e6394401f806503d6135413a8e7d1cb2023c22491d92149187e0f5808901b641643cd87c71fde48a40a384770166090a1e4c5db09420f2413a803f0dce39621e4c3b302c2164c13880e5007e01e43cd8fef0f8e03fc039861f06ce0f2230fc4a1093a3b0c7398e9d05ae30521e4c0ff01ca00fc03c879b0f8e3fbc2ed807500e600ac00d862108e2187c1e4890725350f2607284a105ae45242f48753183a0f241b188b72266391260ec4a11cd63a6460ac8bb03d611f412143c9819a032c0158027083e16fc3b183c912fb152438848df8212237c0b2897c91bf042460a88de930723d44c14c1582ce25f6090807100de25f247dc1210369237e08480ff058601bc60a8c5b0386237c277847909e633440a38ccd0f92133c3d48cbf009a26842698bfe91bf30540378109024201c40c588df18b6303c60e806f02120484038818b19a20dcc2f588fa983b070c039806f1902033c05e806504ea327c16b80e90f721f8c60c852f24a21b4c79c4c198bb6078260bc275181d3056037810902c6) (ReplayFast.packedGroup 6 0x384c49683a3079904e63a581bc80cb01c40378c37093e126c61a8c2f09b2136c13a8be71852260c038806f186e2c640908f6703163084138817118460ab41f988f0803701c403780cb0586006c0cc80651842127415e80cf017a4b0c25080711bb101960cc801b00e2032c60782c3021201cc11e803f093a12840b782bd00ca10cc6f88d0104ea26846028e0080cb127415e80cf017a4b0c24e82bd02de038c250807100e6019409c8df109be135413a87531c42380404784f305ae42943cd8861038a1d7c708423d821208f40cc8992847b01bc06580711632303c161801b033208f461a813904ea30a41b984df01561d4c489876b13320c1c3b78962847b01bc0388b190865066600d80cb181e0b0c08480cf017a01cc038806f00ca0664231849d009a24dc6128c21071e14bc13a92510da630a461c80e905ae13dc318823d0362134c60f8c33038248fa11ec06f00e201cc612827518520b5c610838f0ea201945f384e70fde239460f4199981e006c038806f01960b0c08480cd00e60194014823d184a30841c78c2f06ae30d426d84cf17ce30cc02284f3089226843d387d3108a12dc25c85a50cd20b0460f810103821fbc0cc82dd07760a8c613435780de032c0388073184a303c161810909de03ac1388c23009607ac13a8c2905ae0d5c1e48be686af0dcc156862e847b01c4090803f09420d5c1388de71bb24afc07190590f361e743d4823d1fde01c40398df103d60b5c1218477013e34040d88dc7011604049144357807e01c406780bd00e614bc369836709b60d5c6e68cf504ea09c406d8dcf1b960ab416b9003013d0d5e26d827504e24944215816f01c600fc039807100f21e6c3ce8fef0f52268467c83571a0910ae0b7803f00e601c467b8ddd181237821b3c0cf017a14bc3698071019a01cc6ea8ded01c605bc13a92511bfa386c16b90a50c621e6c3d18fef102e3fdc95388c71bee378c4608e0c857b01c41b38b688037179c06582c30272188406582bd058604e41b3807100de30d4607810904ea30a40398c2504e2308c0f5876d0ea6012c07682d709de00ac00d83c917ce0ab4238809f0c260f3e3d587eb04310f261c7807100de01940d88c1f09aa04046198c21089207043c1438f819a01c40378029011a02240458c2717ce307c15f83cf05350af616180cb027201c4607810902420334039802b003600a401f84a11be2376495f80e308e2221c3098de703d641643cd879d108a1ea43f489a104323404152827509aa380471082a709e6112425c921d1bf108f613a8e00827301c449b849d0942385a065c2c300ea04e411e849d019623cc60782c3047a12742508139019601cc761810902ca019460e885a8197032c46f8c0f2222179c46f423d8196237c60791110bce042409c823d02c6258211ec0cb11be303c88880cb11be303c11e8743120108f606588df0e7218aa09cc0cb11be15e4607810908c604e43a1823d02c62404259823d01c6042401f88df181e1d0c0658163038603fc2cf854b23dd08f6607813901960b0c08488f700e601bc03281651896316426d827517d631340229221057907c602290fc8273237c60787430196042409c816306e603ac0e180ff0b3e152c82041398196237c607911103e20b0c06588df181e0424250806f0272012c4b2413980de12845f584d518ae112404784df00e6312c1b3874304ea313416b80ed09de03fc032823d0c46167c624854b03d611e43c081390fe2090211ec08f00de01cc6258275189a0b5c07685db047a1b4c3bb851f0ea621bc1388be8847b01bc0398c4b00ca199c3138271047a31220f8c0cb11be04240f88c0e857b25940f582d7013e23e43d5813d071d07c604c83670c4244443a1859f0bd204842dd81f08197042416188df181e0f2421582bd019611d404c850d0c42139223ac2c30212303c46f83c9057a10ac065850d00e601bc23a862d18fa0dcc047855104ea31ca2a8c06f00e6312c0b0861f05b20b6c63b8765190511d608482c3181e237c1e482bd0856032c0b080ff00de019423a8c5708f2023c224888704ea11f46248c4d009607ac16b87f688eb0af446f847502120b0c60783c90856032c286862109ca176c1b3816100de1544474808f011631142f481b10ea523a6075861f838603fc032861e8aa30b0c08480ff11be15e40b08c0f07920af421580cb09de11d42c9859711d2154407581c30bb60b5c17282dd11d61f940f048eb858603ac2ed84ef021221dc28f88eb02421b644588807056246c448d48eba41a1cea474c0eb0386176c03288e9132e23fc0a344758586042460788df07920af421580cb09de05842bc80ff00ca11d42a5859508f2070c0758373028e23ac4cd88ff8f964ba442987e105ae0794476c7930e8111e627780ff00de019462b808f0892221c13a8c49189a012c0f580ed05ae006442988590396489c628876518b911d647f88de847b07ac3fb40cb82c201cc0378065019611d463f823d18b111d6065816104ea011407f807300de11d44b98c4a88eb011404c806f00ca08f46268c572442179c47a85990a964014428922724a2317211ec045011203fc0e180dd047a2682065c16101fe033c065807300de019423a84db17f62fac5f7808f09e611240e1827517e603a416b894308f2152c43184b70dd3179c2d285d888eb))))) (q (q (q (ReplayFast.packedGroup 6 0xc401a86030c4a09c41398def031e47140af80d11f4937be01a841902be063a61fcd9d0d360f9c6588def012202a43848759187e0f626f7c69b196237bc04880a91b4a37626fbc9c90af72b842bd8ace990716dc4e840cf819e320c29784e09be3181410f8624987f30fc06682951bb137be1f3870b0e1e152431281a31f1d37b62fc86a30cdd379e066829c9bcb09c40c44de387b60f7404a8dc69bbb024c04a83dc9393162c2be8587139137661f38dc700722b460d18d8093bf0f9c6cc81a31bb127364e685850b1a2b424e6c9cd0b02277a6ecc3e71b3236bc0cf81589bab030c2ec4dc9860e0ac26c6c3e71b19371e1a283470071363619f84150e6236341ec4dc58e7e294e38f871d14a536ce1ee83db012a1c246d94dbf880e10e26dec5151e8132c665884e69b7703cc2974db9860e10926dac2e9053936ce3b784071f4a0f746d8c2f50ecd29b638e871f14d930ee0d383e71b3a13143ab875f245a30ec7d24daf867e10543988d83072136b63a487669b5703542ec4da987b225843884da78e2a1a548894da58e2a0d1430287109b4709b43124d0d8e6a34326cfc509091d367638a869b191d361e395833f07ce0f641ed81fb033e068c6c342b187ce202441e842507ea0f640de827d01320ac2689c40523661cdc6894d9b9f3e035a6ccc33f082a0f6a6cbc33f082a0f62539cd0114e5365635086d89b272bcc6c8c5b715d1363e1838cb38422437a1a9ccb306a536360fd90889b171bcc8cf4d89900e232a6c3c39111e60e940ac4d858c161c426c1c1fb07b136061ef83db05e60a726bfcf4b0e7535f639987109af70e846694d7781d2488a61fcc3f053935d652f85b714c135ce50685b7141d35c62998a0a9adf1e4c39e4d6b8b6e2a9a6b4d21324d532866508aa69acf2bb42db8af69acb2b942db8aee987f181461f4d6380c611c266ac32f19a9334e12a8cd29ac31ca43884d5f8e560e7c1c44d5788fa16046ab873e9ab320dc4644d5791a2227c31a4d558422354e2f98d518e363d326a4c32f0e4621ea6a1c8cb10360d3c37b8f4c9a6f08444d58897112a20844688f429a470c9421b4d1f8e6a0e3268cc211199333247a24d15865e40d439f4d1383f60e6c4794d0f864e424a686c2552111342e6828a189a131c6c39e4d0584223406197834e99ff11749474cf98e021d4a67ac3e1067e10141ed4cd38e6a23ca667c2fd059133361fa8424999713e428286ec99930cbc81a4cc38e5e1c4265dc4f90a5d32d61c3818104f530f61f58c3c99673eec3a04cb1899a13e42744caf87d6310a47cc0df11f1329e1fb920898fb03440698c7c994b00d40118134994316dc5544c9d8a1a1fda641c02b1905326e38987730ea532662a08038992b412439d4c8d913222ba643c71f0e79320e06784cc98ff117c266409f8bf21c6c04f45ff8e5a17fc32a4c7d854600dc2664c6d98da28f263bd0350e8131ce465874098e322c436b4c6d8b6e28fa633c57d0b0e2b02606cc0d0851319601c834718bf150c3884c5da36a10a23d9c0ed0f65315e90d8caa98a71c4c8d04c478dfa1d4a622c029019a0a8a621c713221907fe8b881ff2061310623e8634987f07d43124c3d86360b4261dc0cd007130e603184e8986b20841a8454f8a9e3d12619c46f046a1892618c46f09d125b600d896c985f0c741684c2781ce4a8a612c58b250d307e06e90f8983b07548a34c19839244f260bc0e721b130560e4902a8103039c0404c11821a428a607c0df1fad07c606e81f09813039c95a4c0583a240fa600c0ed238d2ff6071908497f7075c8ef4bef85aa41a223cc09108f10b0634982c0842f010410b4be989ee48925f3c0e1013926b61f391929343038489548c781d2231a25ec4f30979230e17088c293370fc48d44999822a4aaa4cbc0e52441260e17c91fc91d71dbc47548e9867223a24b9c68f230d12ce0e884b291830bcc460496587de495a4b1c77324690e5e097839692c319f47d047d18ed21f424a4c2f11e9d24fe02d8238926f196c248492d9226253a48dc6310c41244e045808d22e1241e28582f501ad240e283855f22bd24061fa926891ff084415948fb91f62454347891891f71a74349899c91ef233439e48a9a2da08448bb88a891e70cfc1c448f1880e1d9a475c40b252923a61f183d88f6f1edc0008011240d2396397911891bf007c01a8470910f2184008847e90b705a44d247f78dba482c3a047ef86720f8c1ed477f8886120a317c2a7102118b628282f50cfe1b42310d08d0efd187e438907a8aff07bc946455187be0adc7c743c9807a0f22259c11d23b911e603780ef1ee111de3e6814a88eb07ac17182408867182c01c442b889e3d721e6c63f253907ee0fd8f968793036c8eb438f839e0f54179837b022a057c81f841e86e7045481643678d221834263868286af00fc8f042c3955215f455942c185260b2215ec3ed047b1dbc21c41998afe161457b410980ae021a065c71b0be649c439e409f98221cf2032c6312549006e039807102120b0c60780cb00360194251803f093a12846f98e191c4a136c13a8d031c06036c0cc92511c4e18c41388de9013e40f4953419980e2006c03980cb058604246078065094637cc03784a11c4a127470c82751c06136c68180db09b22dbc01f81211ece062c6ed827102de45346f483ed11f6) (ReplayFast.packedGroup 6 0x3d34103835f024205dc1b48e529b0f277c3af83b107ea35ac6c1cdef190635d42c581dd24111d7e1f381a70672360401483df0fde10642e88f9f23d10ec61d880cf15de1d7c1d88af2916b0cfc6c188f28ebf1d7c1d887131b0e283c51f8e4114c11d7e1f388b50ee20ec45078aa915ea0c1c724875f1355392644b8891108622c4722c4251c461b62721c211065e4ae2568c3e700662b42719c211065e14cc638c7252176340262ece3b0bb12b4e05481bc956f069c1f384c51082371a55ac1a71c6522d63ba83e706720eac45a835a94b747140ad8033068e360252ac05f21a5288e1838c3a8ebf081c3af4a07896a31c24f1c5b71419272e01b80330a9125e62fa866e911726ac4068896908304b405481ba87631c4c06783e70ed2323c34b83b11b66101c0d3819f0fa2296c3508d8d1bfa38b46ff85150dae22c46b985e5912208444d58d908ab70ed421c43b18ed21c4c647869714aa37f406787131b0e156c1d88a551b1a38b46b58d7304220c1c2db8ac30a2a281c36e455b8ed21c4c64786971b0e033c2ad897914aa37f44e58a23060e16dc56989e30a2a16240ee84291082222c2f249cb8b6e272c6b94a739a02491c4d549cb84220c1c4e585151e82281e4588891103626ac53949cb9396281c0ee8c5c94ab1da43898c8f07ce069c6cd870f140716d426b81b892f3156c3898d87019e25e450185b71569280e2db8ab714aa280c720c32f1c7b084492e49799c7a156a4bbd08b0db923d61838f41111b38bc2124679911a26aa2adc9771b1a19e40cf80930ed21c4c64786970e4e033c1f383391c1a25e41d7835b06ba1d141038273035a09b42cd855b0baa23d438880d70be203ec2868dfd1c8218647164e41912222c47a08d729c7f36543e8497986721da43898c8f0d2e033c1f3897898e31434271497995462aac5588aaf0a2a17d41d7835b040e197430c8aad11221a8c638467987ce25e433c4977834e25dc7194e3d87ce0d2c0d3867892ef0ce41f381a712ed38ee28587d09b3717441f389cd1b020f7c1ed802905e610646cd4e3387ce19e633c83470bfd19e61f386791b0138b62db8ae49c33140c2ec4e0d882e1f4417a88e894b7101c19c83ab11d238ac0fa835a940f296c6828a0698cf36041ef803318cd37e622c849698cf00dc2a4922e92f30f9c19c89779f1e1d7e1d78f768eaf0ce41d58e188bff06dc0dc80590269033e70680cf034e36743af87ee844b1c7463340cf9b260f9c6ce8769019e0ce44e6876f1b4e380438a85ff0b6e2bb45758977141a2a9c3ab89790afa162c2c38ad5044a38ca4bcc307158614543fb45ff87ce36743b480cf06722bdc2ff8e2d06be04bc4e9858d158917fe6ce8769019e25e43b78aa9141e0f9c19c89cd1c021d5c6d38af5060e2bdc34d8e2d06be189423687410fee234446a850d0f2a210c36c84250d421a8c1fa8af10fde37e40d685ff1f12139271ac589159d38ce1af812f138d38be3ca883e9c5b36743b4822d019d089666182251bb138ae20388e9053a035417a88e50bb1389e39687669c471a841fa87d0998715046614e218672266e1d6899a9c3b15043884e1b896a118c2704e199f1e0d6a70bc9d11876385657583071419384602e81ba9c1f0c1c36c4679804200cc33c4d8787ce0cfc20a8daf1b2e1f446c389610ad6330a41bc837115d383633180ce9b67101c6d94e079f8204840db4e05832606da6f8c1551b5d379e38487669b930ecc0c84c3b83ba10a23abc6050c06376237cc3071add033e3ab85cd18da1d5c2e68d670eae033c2e683e71b3230ec34d8da7123a38044b686590e2a372429886f91bce330a6e4c3e7019e36644b687570b9a30ec700869b1b4e24746ce876f1b920cb46f3cdc71c0e36962368624819f069c63683e71b4e069c6f38d9d0eae1a6c48e8e01019e11b43b7872f12da37646e38da50a6219646b38dc99c0a1cf446588cd103635cc6ba832f06a204846f88af51b922aa26f3cd9d0eae1a6c1f38da7123a069c70080cf08da379c3978715067e36bc2b587109c13483c39e4df18b6e364404f8ae69bcf0f9c38686051bce1d7c1ec40cf834e380434d83e71b4e24743ab8715019e37c46ec86030a821894661832d067e19646b38e07840e381480d8c6c9c0b1c7c38d8a6498631a6c0548c309c031a6c01180a908de32c26ffc5b7158530ee38686051b010d1661d8aa8804b0f9c1ed83dd004a0d146f34679826a19e26fdca3f0b0e28e261dc58715451d5e6ce869b07ce1d5c0d3875f07b60f74387870d068e02542da8c3b015211bc94481ba937f18c495747579b3a1a6c1f389bf08da11bc6d3891d12da1d5a48ec091012e02ec064891c9b1b16dc51e4c678bf21a8c6ab47579bb21d5c6fd4025812600946f1457b9b1a319c2bd4dfd8b6e2baa6fdc0330a9236926fcc07303f637de6e383d8852b00a4102829501ad27266c689c913ba06645704def8b6e2bb26f3cde71bb1363656b8af70b022b1261fc6dd15e92736049802f1b0126fe6ce876f07ce369c34d8599019e30fc6c680350046180c4ef813502b618941dc825d04da09cc4df8def1bee382c75e8cab1dda368478282e306d205940729060937f277c01a815b0b3237bc4df89cd15ed26fe7058ebd19563684782836902ca26fa6f7c75f1b39033e05e80ce9b1b0f9c34d8d8d187e)) (q (ReplayFast.packedGroup 6 0x117c38c872d0e76234c46888c9040e1e547d3835f025e22bc18386d90d46299456d8ae70f26275a457caa7154a294453687938a663e7222fc3651b5200943b6871715a20f9c4e68c6700561c4466a83f5082e22bc18387931262117c2e384cd1aa231cc532846301951e4e3c98f44915f1c5c01587111b522a944ad871d08be35a42e384cd08c631ca161c365004a28344fb871f1e8a0b0c4648fa70b8627dc6b88f9d14150d9601285c319650d1e1b28347004a170c45748e187ce069c50148af867e0ce401285bf149221f65708a19161229ac4708aec8ab7007409a9242868f00942e183470e0600943b9875f07ce0cfc19c8757080e156a3abcaaf160e28545228a67060e08446b590df103e0fd43ca8e3e868f00943b983e7068e21f43ab83d30ab521f638180250ee61d7c19f8339065a361c2fa88af141a35c450b8a0b13ee1c9443e889f0cba28145098c418d463102457c5f5107337646dc8a47147628dc51883070a661c9443d8839115e39126f7c5f5158238cc52c4dd98bea28f46dcc21124b5238629988e09b0f16fc012436595c60d9263fcf911d3d2b8e2e180249313140c80e48b9875610e23abc0250ee60f9c64d8757037217fc26e85970bdd16f61f389cd004a069c6c08f9f005216f406b43659b5200943b683e7139a36cc1b288b3880e2b8c21d43659166344c50c8b09156617d445c86fd0e321cc4396879714d62c141b28b0a91732c242fa8ab3131228646d48d83004a1db456883e7139a361c524871718ce00ac3cb8cd50e222c2c1fa84170b8e0c1c2128c7f107631cc44891829167360c5764365860e1a8c36c88b1116622e445e8893108618dc1b284249b67360c0128ad107ce2734389872718ce00ac4b6845d87ce00943b687130e4e335420b845d0e2123862fa88e09b633f748d64da987ce366e20c819f07b518468b386109b23149c2e380d7014a49f26c5c4170d861d9a6c3cae11432262458489df0bea238453549df804a1db41f389cd13be36bc6cb8415252a0bd445a8c3f0c23060c2f7445d833e1c4c6c183e7139a009422f8d510c220084238845c9ad734145334ae387b20ba414e80290b8e2b8a6a8c025033e0f9c3058dd90152171c63f81bd00c231ca691c4071a2b0e9c21c4d138a662b8222fc45308be31ca66acda90ecd32ce1cb89de88bb3dcc639402b833e1db41f387070a9200ac229845d18e6320e20b8db107b131ce61f84e3014a31c62e380d6987f14a429180d6984b17e43374ae38646035a55bcd8b0c312ad63998711086718242194a7395a20f9c1ec83db03f6067c93c45e58bca186252dc39b0ef2348a503c57d141527461838f410bc210a2470c211065e31c2420c4150e6222d21d8c21d045600e2161c99b1361033e2a091d0804b00940678aef004a033c1f382c31b66069c71642c38586009406783e71556284471681a70b9a366456c8a630e3a15f47a288d510860ec4520832f1c0d0ec638b87ef0f2e0fd46dc8afc858700941d880cf15fd05de379925c804b238401282c315e6283c2fa8177108228fc689821124922982420c3e7080e36cc0cf85cd108105de1618af30bea283c47083e7155205dc51f821113a229cc5308d9704fa222c57a86bf1aa22bc2445c88b1e7527465078a3f042210545398a6082ef0b0c5548a0f11c2009439783e70e2e0ce44e887ef11d209f43cb8af5060e281c0bb8a60940f2bcc2fa871f1e9a35a439e820708c6232c468835f11461e540d68673140e30fa4e8c71715520fd420a8a610e3e1e5c37c8af491c30b0c1d88af68cf3081c33c45e5912a2382161c0250b9a0f9c52d82c31ae616dc6c68d91042229cc52f8df113a2162c2f28c72858700942e683e706722ad46d98407033e0b0a55ac71714b600942e6872f07ce16dc6b98aa70f2e385455a8ab702ee297a55bcaa71c2a0ce438f873d11aa233442182b1025e385a55ac5b7154e0ce41fa8415184a35d44e8871f025e1cf446682b0833306643a04a6d9336271252dc0250b9a0ec46f74177872a22d2012c3e7004a36cc0d3817714b60ec45798af7141e2b5c5718a610bea29b42998ab51c8628fa4f1c71f19a905de01283e71b66069c55a817713c6363252dc40707ce1cc44ef839d1169278e52d89e31b21296e2db8ad493c71c742be8a5b13c52ad601283e71b66067c0d3840710830ce4161c8e91c5607d47c3417787ce36cc1d88c82804b05dc01283b115e62bdc5078a3f05862b5a012c177076235ac0128841156a16dc6c68d731aea2b54108871f0afa345255ac76b07ce10543988d990ece067c48bc6c10bb121063b5875f0e06360a012c3b102ee35ac01285b71b1a36446b98ad5058708442fa871d1e9900961d8817705860f9c0d38d991b061c3c2da8097098a2ad44208ab7004a248c49883f51216245c6594d83834e366a6b5c3e714322c245248211190636645398a6a9907069c6f743dd9b3229ac86f8d0107ea207c1ee880b04fa0aba161cab3154a28dc5008aaf05861c7452dc21111a71cec0cccf4b135505de0bb871703321e5c57a419982ee283c5548339060e266c56b83b107ce16744ef89d314b629840cc81411c1609d470147978ed61d7e34b8c8e82ef0ce44cd875f06720ec41f389df1b0e23a40fd8d6b1aea360c641859d1bde1c7c2c58f5903ba364446985f50f2e) (q (ReplayFast.packedGroup 6 0x13bc6134ef38ed64a52778c33307ee0db2777c3e522e53b9e3499174981313bc6044c0185b63002763c1631d8d36fe3b78dbe9b171dac6c54edd815645424efc3f113bd30ce34f8c3288f3075c23c42c187ca0b02703c69124cd0b2e06e82ca8e8b0f8c70343a58e561dcc1d28744847f01ac11f48f980da23e276ac16721d13b4e047923e9da301a47fc4ecf83823ed242ac06910a93b3631892272016091a764c6311fea0192763c1c31bdd3b0e253804300f53abe3fa87a11d4301e400282429d3b05a460484a11efa22ec00a8003240d3a6604592dc80ab01547dc4e959c860092749c321062a035a747c69f07e6326a746c3ed08753a2e2cf8bc29d0f04848d84e8380a6021a73fc3ef234d1b3e39686cf0ecd39e63b68e789cfb0fbc3a94e798e4e1d162cb87449cef1a5c3764e758d3e3d5a739d17b0e791b06360917c9ce3103c20680d69b7f0f846df4e6f9596161c5794e6b8d0a252432a4e698122025c2734e638126025c2da4e618716096c1c84e5f829e0e3272cc605043e093410249cf939e1634560464f8c9e1c4272bc3ed037939566dc8a6a9c9f06f40dc810f2011393603081348377069409381ba9c3b0d0c7d84de38072068c6f14d838e6e387211bc2371b0539162fc9238855f09fc1574e4387ce4642720c2a7084938fe15390e49c6b024c04a83de9c673b549298e869c5b3ec40dc4d6d812e35b2696c3f1034604ac0dd4d1d9a3a3b5c69982ab1d1d347668e82a7055a34b268ecd1d05523a2a715c2e905de1a1270bc27f077d38560e6815897cf01245f34e0786720d726f8c1cd022a055a6edc1cf1f6135b622880389ab7348c5424c1b9bb635b460d81691ab537be07f81469bb7316c61b816f1bb5316e0b1816518b537661c6838903a605626dcca610b0e29626c1c3f11b0536ce0d681909b5f141c2484d919ff60e1a6c3cd1315d9360e7ad8c7302560d726b5c8990cdd354607f81c310a534de60e81889a47161c53f4cd5871a333608c871098bf1cdc62f4cb3825600e2639c33b067a00e260bc341182d319e1bb8710982f0d0c01c4c15938e162c56242b980d60ae2574c175182d2b564ee8e3515ed2b460d081b69217242c5594a738e6e3f1a536c0ab09c9280e65583c91a75277e0978360868b0d1455947b780da1eda4e6c1a10b69262608881130e21256e08e871092630d0c1c4492383de3052490c0d701464a0a014c029004a1dec1f3840702ef424421d402b8bea08440bb8f4c80530ac42bc8029005524462c289da92172a942c289c480530f9c19f89cd004a1db46cb8415252a36a417a802880570ac42bc802524ee00aa196c98909c900ae015832d056123864dd858d1471236e502858d136122d6565858d13b11d5e2c689ce865b1d5c01285c30659156e016855a865b20e443e85bf065a22d42c08a3b1c82297245acdef147122ce5058585136122be56e858513b11d5e01285c30ead21f65058581140920e6565858115b91d5e19c87570b0216344cd89ce8eaf2b042c2899b138d1176551858115490cb656a8581158500ae0158a19005600943b682b10af21c9c2e18745140a282c2c183b7136100ae457802b06590f762bc85ee865b00941f38a4915662c2c108830707ba069c2e1887c805722bc3ab88af0bea00942e1896d00560cb42df883880571c9c38983e71b0600ac22e8c66915f00942e180250e2e0f9c3b6875306720ac42bc85ef09ba06f40978db30f2f2b844ee8583159d19b6138835e8057360c56883e7139a0094383802b18cd1846488834e8a77449c2bb445f84fa117a29cc2ad0791117e25a8672805300a43b68c3f0bdd0dae2278492868f17d433642b1856214e422f834706d6184222fc02505621dec22f87030ebe0094158877b07ce117c38187530e120cb4387834711c217d43bd85c3080e10ec3b382fd0d421d0446588d10f2a1b6493f88bd15d614cc56f402980520a7229cc0250ef60f9c202927a88bf009415892410ef60f9c6d488b286d70ac4012877b07ce348a158c34705620ce419f836b0c210ec60a08e0a86d70ac41a3832d0e060ce419f836b0bea00942df8797076228344f689f713c6170c6b843b1876238f42fa8a47124a248451883070e3e3d144698d690fee232c46888d50426082c45e8795108614e429d88db0db210943c085110a321a9c1ff904a876328f468c8a5e86d728dc5008d1914a10ac6158836b068e0ec422f8611948a285468c8a6688bf360c1588347076200942fa845f12150dae6d480250eee0f9c4e68daf0e6210541b58d8b0b8622d43088a7288bf0d1c1f389cd0562360c6d483b10bea0094457877712461d7c34b86fd1b1636421d8c0250eee1c5c3af42b185620d1c1d88b07142e34dc52343b19b060ac41a383b108be291450a821118ee1bdc2f2445f804a17d422f890b941a27b42e1890b1b5235c44f189f70e62277a22fc5f5060e117c457c2110bc9117e01285c3004a1db451d871d0e76234446a879510861b6435086a314861cb4666876687630d1c1588a37155e34dc50043658e3a35ba158c3471b060ac2161c3b106b50ac61618b07155e28545748307142a2abc012836514ce1c7c7a288c9119a3e9c15885c3025e2b743c989d8858700942e183650586009422f927f15d629a456f8f450a6623244cd8fa71f3a276a22fc36507ce) (ReplayFast.packedGroup 6 0x23c222878b01fa03fc080803916ce2dc414a81aa814701fc05182791775028e03f815302c21c5438187130e2e2b045678a39158e2adc1068615069a09e4333826704ee189c5cc8a731756296416b871f04861cf43f887f51196220c45e858f0b6e0414223878e80ff058458d81531dea3da44c980a303e601fc3d088830f363fbc42783a10e2a1d3c389874d0e2e199c132827104ea189c5bf8357159e28e45518ac712de29642c7871f065e176c39e8ab72116232c46488d5041a1854502882b1146208c42182c9199e09f469182c11cde25e445e92a7020a0db21abc627179a2e6c5c6863f22223ffa0f9c4a909562f3a051cb1b1ed2264c0a981610e2a1c4c88680a30952199c322863f04e209d43138b9b17a62e345d792a71fc60d5a051c1611636054c77a807f0f42220c3cd8fef221a13ec7b487150e9e1c4c3a686670c8a18fc13882750c4e07cc5cb8acd1546163c18385db014507ce38a87132222090c12381f303d62b3c9248ac6a2230b9416b8bb6a21b2c6c7b4899302a63bd40b087150e2639cc03f879b109e3fbc333826504e209d43138b7f173a2e3c5d8910783d6437e16b824296ff1dfc2428483173602dc00b82429327264c5bf4c598f3a309e3d489a293271d3c26d899296ff05848868c590956437c26a8c2716fd31660b081531dea118c88691070f3a1ea45eb84a304e209d45c98bb318b240e45a5510d82421d3c871805d0379441e03f80790956128c06d8bd7179a136c5a44f69824215e40c84b1ba13a3da45938b2b163e054c38a87130cce189c77a81610742099413a8b21164a01ac16b81eb04861fc43fa87f90f52220c42c9107221a12945988b1b20722c5258dc4d3165e023c222878101fe040458c8b1b0ae24712886c7150e26199c31f8b35164a1d3c3a68717159a2b045678a39158e163c36a848d2116176c59880a3940a028c297510796562cb4739877e9ed3427458f81530e2a1c4c3338627164e099413a8b21164a0b5c0f582430fe21fe43d4885920722c5402e8f69213e2cb284ec271164d3da67b4849b093e2cac26d8b309ed31c543bf8483165611042384ef58e2a1c4c01d8005007e0114026804b16562c5458f8667213e135412e826d0c4e136c5968b2f16422c9459884f305ae127c84e848498b32dfc26a8c27164a2cc45978b2d18b2178c2778f69053d309e01f807f0f36213c77a829f17ae178c2768c269deb2f545ee85e31de92dfe5be8b1d007e01fc3cd884f053e13545bf50df8e9e264a86ec0e122ba0a7a6f7c1cb1bdd3b0e0738ec29ce739cc5e68bbb094609e45954e73893612a45de82791659054e0a985790e8e49d20a9c5790242054c48249378e3e39ca482c18b04f206320a9c7130af6175486e85790e2615ec482815321be035c389857b02a6048437e87030e9e1d1c64185cd035606da482c6fd0e0200c406489370aee055448250dd82421d3c86e50f98b0e2bba874c057213d438e38a909e920b1c0c3a78904a1bf1bf4380807100ea15da86ec0a50379241671a8904817303b405c50d98e6a0e4286bc33121a709fc1e250c58d26181c3424e098bf21a8c70450bb8c0e1b143424e0582423812667c3f71e7e109413e8cce8147028c1684e49860e3922858c27f111542962af8f74a1470fc489850998ede2502669c41519a542461839090a1270c1c39e88d111aa1e5442190918db21094846c6a124a9422e1088ab6a10b039482c507d8d8a23aa62cc0e501d203b462c505588460b6482a5025a04a41624cac0ff0386265283dc44509724a7c23546e38dc618b2839c4f11e8541ae3f887a9207141a61ca9130a0c30b8c123491b89ee246a82fc54d1d8d414606d807ca093071407587bca08b142c368504185ea0a8a81fc4fb092940f679f83f710513b260f784f71d913bee77d86dc879f011c15683cf207140ee020807aa06b078c3f188149e5b4b240ba81691c1530a6614817502d2380a614d0351851308e61181751e5940d60b58c9e984731bc0b58c22a057041c0a3485fa45e0a6a0f3c85f03cd40a69178f98a04b417c1854dc3838a370a80dc03d00f5405e19983c0a01307540ae40b985b602e23fec1ed054e1ff21a4c037006a0d24229500582c63392801c6271fff07ac121484d909a1ec27fdc3f30d26326a7fcc7730bdd3fde07590dc9c2b045470a4ff580a604d27f5c15d02b602fc7efc01f010d3f5e2808457092d3f4e42b84811f8f00447e0c0171ef53ef624f91069e671a3c7994fbb80d201ac1b84fb5a54209ea1b6c7c706e20db403485350ef91e163e587850a6a37ba0bdc17b1f4b04340ad4d4383a6057255bcd430dde2ada6a1cd430e793e86276851c9f3b018c11c4f9798e600e4094835c86db0db41b881cb028d3e464d8858b141d3e364598a189ee31a446214f5b8dae497c30b46bb99961aec3414f598a5640a27abc3e91ead21fe1c9887e9eaf0e4c8984f4f852e0a2c0124f4381da41ea79cc56f0ad248ba79bc06720d50a7e279844908fd080e14f829b04061a0a3e0c03f0f813cce30086849e5f1ae43424f2d82d237a2782cebd06d23c12793c0e500f93c961fc84249dcf181c7734f238e12069c1f391688aab03fc29b85549e43069c1f383da9e3f0cc41e04f1d8cd21b42784c0e303be409403d4f07840e46b277dd20b0e793bde198887a9deb)))) (q (q (ReplayFast.packedGroup 6 0x46d616d91b4a3ab416466e51d384be33928e8c509092d473e0e9815ea38f01048cf51bf85b20b9c6718cf301f213fc83f51b584c2338a8b3c26319c94556671915184ea3392861c3bd0339408667986d509e203b431382d301aa152c8618cd700d2072c0098cdf05e2338491588890d69004e0e5806906d2454480890210fe6004c1245151801a003c9624f858daa03b416982f705e6337c670916719ba12b47c29172a187122c860503b85a60bac1768cdf19ce07bc1b482490f9a4a423d9c6d50f651b1e67984f709ea33ac67686c70c0e4792363c5cd1f11033666b81c719b2189c2a581ef19e240ec67382ed19c60bec679873301aa03340638b370aee122c363915119da19ac8aa8cdd03ee00e408d88d8a0770b4c06081cb06d209243fa8f7d0296487c0b0808717c91b1e313827d019a031c59b86690d8e181c86291551e661c4466e8c7321853ffe3138cf105a6015c0318be519ba481407384ab20761e6c7f791b519c20bc47ff8cdea36b337431391b504a6337a666c117199946d60f682dd0485367e07c8cef09da13bc2788ced19d633cc22b85711b3d46ce0b081692353055c66b509785aa0a9c81290972085469e0ba905aa3430a8c3498f80a33f339412d8cdc84df09bc66e5023a44e408c8cdd15319d9465e0098242a0c301bc07a80d68c5b071416c8860831718b437186e101f505460a8818b206b060c6724151830240d40a88ceea06b05547f1418b83220df40c58cde9fc713bc27684f119d633b4679863f1fad062e5f2815502c20d8c05784eb19e22cdc0c8838106ee0dec673815119de13bc2558ceb20b637e43cd862720c105460aa814f02a23f8c07b818a9fc705540a8807102c20d8c6788b37206a2f940c8837d07020ddc66f8fe319d611647ae50619fde41827f1c0af016e13ac25184f309ee33b4679809701ae0bd467081ef04823f8c82d519388ae3d728c3cce506fa337a8c1c45323a545fe672837d19ad45f60ea8158a2f706046785177854e33828bac0e700f945ce153830c91830df467246af9bf233aa2a8c37919c90ade1e880c311820bcc15b8551065619a436486d30d5e33ca142c08d050944666708763a37633622d7c063166e06fc0e281c30382339c66b8cd909fa179c2b18071012604542ec91c50ec616bc1c181f7223145a612388dd1fde00044775167a2b2452a8b1c63109ee40343f9848122bb005c032515981da0b94250891aa2ab0a9c4535153899e33a28a8c5b11f11453e16b806b1ef61eec9118fcf03d207bc4448cdd054a338435888c123723e6433483d11b01452e5f2826f84de33928a4c88910e944e6000800f227141de66b920520ed451e1c78ce4a25b338c16d80ed0942246c66f912d227b096c672512d99c6128427780ed19ba010403e87a510ee3d0a895c26519c93d7e0e9912702ba055c2b1801f19e2127c2518cef1ebe2f92893cce51d9305fc0c18be5094633c21c7ccdb037e07040e28cd919ce37c48e2816102fe060c2a5857117ca33c467584a3071e40343cf92b2871f0e3c6708df10ffe3b2466f82f704b6097c1d98cdd19c6107c0f682a70776410a764d1c50ae20e3c6708ceb1be205fc5f2818319e2128c2a581611d9244763b28cf29d933b245f4800722b144662298038a2270194675510d84f23392860c571091d40d60bf8ce4a04718c422184f7090d20464088423038a40d2798c0ed09e21b5428f4cd18ed6035c36084fd0dd932fe6688cbf09423cc2668c499093a334256acad5182b30546f0c58d0b0e274a6e8c58b15dd15be2b4856f03f9313e7328c4f02da37426a7c16d02e605d46a74cfd81c6408a67bccf705560a9c67e4cf799ee0aa46f050ab9f22286280cc0e721823e823f6c183164d1f163e287eca0173e84335886f10c612e27eec0e709561484832807a9f6f01748714fa988a211c27c1c85310aa005423f4f6981ee3a0a77acdff1589361601b84709aff0184855418b8322452c0c54d6b860e40f26a4cf451f523cfa4a3c091012a251a691c69f22fd2016157827f1ad6201267ac091012a48ca631c5331a912fce34d891c97e30254049833f1f052fb65f88c6317da0a9c5f94c6385520aac6314c858ef22502630c8592091311604a809307c6466a5f8cbf118c20ab46424c35a34644dc2724b7f844e277a58dc72d1b09273e9358d69112e1bcc61a4993859e0b44622908292df35fc935429587e60a52441c095012e43d23c7c3ef044e0b2230ac7150dfe1bf4389866704c219522e2c4a1171d163e26186828b131954333436d81ce03945d943578e3e4064680434d8dee0d3a160c1a719e90a56749843a80ff0a5438982c100fe0a5438989dd0b0e271a160c5890b162b3a14ac07f0e260a544e98af70b1a305214ac07f0b861c4c4e78ae082a73f7430b40a384224b02042c261086d01fe03f83b30e9e1d1c0428277087d02162bc81211b9101fe03f8083010a438c38a847108a209e422081530e26199c139826704ee189c5c48b9917562ef45df81eb05ae13cc121900b090d021603f82790e26054c03f80850106028c38a866704e6099c13b8b89052a1c543a7874d0e2e2b6451d82111f6e282a14ac04b0c4e01bc37f87030e9a2eec24d84a5177a2f045cc8bab091a122c7b0806b03d60b5c2e28e6904861fc47ec87a920722d0c2698bbf0b76) (ReplayFast.packedGroup 6 0x14120414980d6335c07e854b0abe48140a447d9a27223723e6c06b19ae03f401a87d905d60bb41748cdf19ce338424784910a96189c94587cd0afd1f660358cd70aa203f401a8027005a481c59b80d720c203645f28cdb02d2070c768808b19b2046c08e88d88f73335c399c1c319b51ade8e98cde8c9f13b46798ced0ca2260c327463d84ae125c1b1854b2521094e3eb87f303de04661b4824080d704640358cf305ea33841778ce305f6339c672811519b20ef48f6827119ba1ff40a7c42319b501ae08c806b19c60ba41758ce119be053c3f882530c4e12b2129c14f0fe204640358ce305d6337c1748ce103de444c08c80d5006a12420a7c11519b204640358ce305da339c1748ce1077a0bac66f81ef029e03542a880fd006a404c3ea8289033a19a433585a5099a33b2035c06b19be44345f28067022a336408c82f719ce0bc467091ed01fa094c8b38c1884df47b4318922304dd05fe8408f370c4e010c90d406b806a01ac27884f719de33ac2b88f5c80d747b48f0814f00d6045466c808b0aa2404408c80d5006a481c8608ceb0c62458c46e84a306c633946788ec921a1053e08a873319b1046666d87f519e6317c08a8cd9038205fc08c8ced0fea33cc0168027240e053c06b80d90c7a337c035808b0aa203f401a80330f721eec3ec8889050a1adc6708669223505fe0bf8ceb029e00d4880417f8fea33cc0168027240e053c06b80d902fe339c31e8cdf022a33642a8863109ee205208cc7f519e600b40139207029e035c06c817f19ce18f466f811519b2154427a811919d618c440accdb0382205208cc14f0232045c01a8b3712463de424b4923822a045c7c54815811623747e983631ebd1fd60bf867d8eca339a323c37b19c914062838cea829f053c8868be501ca45520a7c4eb02fe339c2a8814f19ca0dec1c7414f89d618f466f806b022a33640458551003e1eec8088fd9201a142c679814f0a0213e46758cef0c62457427580c3090222b424f8be522f6021a0a7c11519b2022c2a884eb0c7a337c035850b19e6404480680c302fe339c00f8ced0a0e13f46758cef0c621124838848117ca3d7c0a7808682ff05fc28587f50fb205fc7e0811519b20fd431e8cdf0232045c0198b37102a189c3238ceb124619f467049238392154407e803503de0ef414284ad033a13cc3f885a519da404c2668669051119f6329867d236920560168027240e035c3fa87d902fe3f0408a8cd903920fd431e8cdf0232045c07e8035006620544918ced225a194c7b98ce10b4a430a491c03502fe3f0408a8cd9039218f466f8117023200b4013920701ae20543fa87d907ea03f401989230ca633841de85ab0339248e0358b370cd21d84388867d124544b603586690cfe248e4918ce0902b2cdc40a8ceb09de33bc89684f319d944b629591c6902b15c48e847f582fe3f0408a8cd9039218f466f806b0116046408b8551166e1ee43fa84ef09da33ac67685710c8e3f5a3fac035022e04640bf811519b2072404585510c7a337c0358fc10f7200b4013920709d620543fa83f500662cdc677909519b6338c21183110da644b467584f319da471c31384ad19c219fc32951c78da219ee33d91b58ec21c42896cb370c8e4a727e0c027005a481c06c921d01ae13fc677417f804e00b4903817f0f1b036490e80d709fa33ba0bfccf3022a33640e4863d19be01ac0458551225a459c808900d02fe152c2b88ceb0c623f04243417fa2ce00d42498ceb19ca18f466f863100d6045466c808b0aa20724808879f201a1e34804816102fe3b249098be48f1b18f466f8631022a3364045855103921e328b3c117022a13dc27a8ceb19da3e2c7eb512d8e5a189c679811519b207241fa863d19be046408b855100662cdc38886070ca633841428c5f822e045401a84f109ee33bc6758f8b1eb9194e15192ad053918f6460863c8c97099c62f8be48c7b046408b8033166e095c31e8ceb0c96194c388463d966e046408b803304ae1924679863d22ce2f9427e8cef18bf0984896463da3ae00b4013920701ae036459b8119022e00cc12b864919e613dc036811519b2022c2a8863d0e66471c7f947338382336a31ecb37240e05840ae87330c7a1c422a8c2d3236a33cc01992390aa2190412b4551a472474c67182d90aa1260e01a80331306194433d834318bd46d68da923898bf317c8e8523f87aa336291ec69122b5193e19386d08c931924327523999be0b8c91acce705ca44728eac50b19e546fe27884f709ea33bc6758ced012e22fa419ccdb03860d8c06c80bb19c6481c03b816901f633941bc8ce7237e108c20188330f3e096c8ea523389e20b9c8084fbd89de3ef2917c63f238540be177902ea45b038c0ba807a90ab215423f52298eee17ba913cfd90afd48968528cf0a443008c043521f8a96123a90ec0e723c1486e7b18ce8a42701ec0038480a20b1264882520f84f24012903d1e1240e075c6735207a40e075466b5207a40e482e0b48cdaa40f44ac66f836905c6336c07189272266481a904c26d19b9481e66e826d19c54806372852e9fcb3f9482d51fd99b605a466b51f5a45e0a8a88dc2a3099a0eec88d485b90b6336a8f7d1a319d947b607291e08aa31544673477f8efe33a28f0d10d17c947762b2859ea3b313dc27a8ceb214a33b28ebd16717c9)) (q (ReplayFast.packedGroup 6 0x336c5f28ce3005a13ac90380d700d6337c3b2883319ce108c5f28169015e02dc89e8cdd0c82409479e917680d7249c33e402d85f20bec66f892719cd009e59b8035023e33ac0a48cd90236047401384eb09ee13cc6798ced0b6219ec2664027829233640358cd70aa203f4013802d240e09bc056814d19e6067428580d704c633bc85080f719b6338c5f281691285098e056814d19e60674188826f023e33ac0358cd70aa203f466d81c31d3a214c9078be4829b047c675826319be18c4056831104de01ac66b85510e66053a056c26f04c6337c08f8ceb00d6335c2a880ad05d633cc318801319ce0bb41798ce319c23e142568cef0ff2216481140ad81aa09bc1318cdf023e33ac0358cd701fa02b490e91ed19de338c7af82ef05d205346798ce10f9e18c491342eb84de098c66f806b19ae154407e82fb05ea339c67081cb06d2419a137c26319be047c675806b19ae481c2a5854d19e209bc90e91ed062233bc67180d50bce3d7c17782e90bb233cc67086310afe357425e426f80d6335c399826319be047c675826f19ce0bac17682f305f6338c6708cf3011a07bc4df42eb8a0a06741758cf28a0b01ac66b850502820d8c1378ce7023e33ac034855120221e7c284826319be052466c806b19ae01a42a88033050a3dec67081eb07aa46e48dd8cdd242e0a942108fd119c5142623e905b23c114161378ce70a0a4472137c11f19d601ac66b826319be01a42a8836904de1414679819d20221e7c3f9850908fa11d43fa914b19b914262a8826311ba337a282c26319be047c67585510c622374175c11f19d6098c66f86310d42052466c8035011a023c4bf8ce119da140c2d884cd0d0226a2137c26319be052466c811f19d600d406a826f011a023c6708ced05ea16c42668cf30d0218c44d4897e84df098c66f806b19ae01a42a890110fe609bc67982f5210e3382137c11f19d61544318824684c709bc1788ce105f233cc046855105d6338c8f6806b19ae01a417b8ce703961ef443584bd10c21f743dd843d20221f2c06a80fd240e336c211850510a622ec802826317c914160e5854b0bb2176c0f28141080512f60a48cd9023e33ac2d285b1097a33b2137c26f023e33ac282864b19e51416035826f0a1a052466c811d0236009c0168033240e2cdc324850b04ae035c3b287310716097c13180fa84df0c440a48cd9023e33ac0358cd700d21544013802d240e33bc27e8cdb01ae070c07b8be502d209bc2a5854d19e2179c2ec85a50b623ff4676426f823e33ac0358cd70aa203f442987b7011e12748cd4253a256337a0cec14919b200d4019808d011e33840ce8cec835318c40a7419d8a0a19fc15181a90999053e42b8fc7090d05260a4826f19e644ac66f806b19ae071c045811f19d6154407e8027005a481c1778fc1029e035c83080f917ca336c677816909de3b441b4867c829f09bc8ea414980d6335c8958cdf02920da40a7414999c605240a7cce704de44720a4c14923da44ac66f806b19ae071c04580690aa206743dd843d029e100a0cec11f19d601ac66b8027005a481c27584ef01ae33bc07b8be5124e336a0a4d1ed04de33cc8958cdf00d6335c0e3811f19d6154407e803501aa0bec17a8ce719c20ef41298149033a13cc2d28ced0d961332137d12b19be01ac66b81c7023e33ac2a8863109ee09bc2a18ce323da14241b48fd319cd150e13780d5023e33ac8958cdf0c6201ac66b81c701fa481c17482ed19c2339c81d83bd06d2152c2a688c30a1233c43f8921d0faa33bc374819c84df0c4408f8ceb09ee44ac66f863100d6335c0e3808b00d215443dd87bd1fb22164284854319c609bc0328be5002e001424381411fe5150e0358cd72256337c672811f19d613dc0e38551011601a43dd8fd90c6209a49538cdc8a13047c67584f700d6335c0e38551011644ac66f863111b90c46013802d240e1e3215bc4fd0bce17620a4c06b19ae022c0e380fd0aa201a43c4411f98be193c0358cd70e6600d40168027003e01ac66b814906d2339c2a88c5f0c4e1f347e98363240e33941888ce3085e107c6e388bf19de4874034828519c246ec66c811f0116150c7bd87bb03d6222466e82b7091d0c460358cd7221a2f9462f86270aa203f401a91ed0622142466d81691d5e3df47c543118aa247b43e68c5f0c4e0a14670806b19ae05241b48ce71fa60d8c679863b229e0c4404584210ec518ee62f86430c7633cc0a48363006a007c013802d0066481c59b86d519de3d742a18c65083e46848144311a3da453c188800f10d2204a7e9c2ed05e6338c67091ed05091f368f0806b19ae482c05780b509d6317c313806b19ae154407e8035091e152c3e681469f17487c0a34f7999ce47a46704f5f80d6335c013802d240e443c07c8ce720fe0da466f4c5f806a36ba4c1c6d52239248e7f281468493482c5f241498a0e478401a848f0abe092467191ed006a1244313848f00d6154490281490f9b3df4757864f8c8a337a124c24919de00d4248848f004e00b490387cd01f240bc84186c6849300d42488627091e01ac2a8921d0abe33c48868be51246052490284ab19c61f3c7be864f1fb21e8466f807b000a0922491c035091e157c678806b02923df490284ab0f4220568f6905a8c9f00b49038b370f9a0bac83f88bf237e193c67747f580fa) (q (ReplayFast.packedGroup 6 0xa1491590110c4e22243cf801319d2113c8d1929d19da33cc33586d50d65004e02184a722e90036006801b19d613ec03a910d17ca45548958cdf23da481c08f814d23d2338405786271eca33a4021801310ca1e7c3f98079027a421a009c01b19d613ec0578627092211040098ced19e6481c03a811f029a47a4670866b005e12e2057c01319da33cc00d8ceb09f6481c03a811f029a47a4670866b2256337c0f7802f22aa0b5c01384ad0fe2404c4318289077612ec2d28195015d047e0098ced011e006c67584fb005e01d48aa912b19be0b5c8f69207023e0a141ba8f78823f45548958cdf05ae47b40098ced011e44345f28067005e006c67584fb02fe189c7b2903f023e33a467880430aca47f47f94375805e45548958cdf05ae44345f291ed00ce009c9038f7b11ba00141b183691fe60de466b414d86ea339a009c01b19d6468c313814d19ce006c6758f75005e45548f6912b19be0b5c2a580130621053e013920702c2055c1bb8ce4829b006c67584fb00ea44345f291552256337c90391e919c2468c31384cf095a33a47f780430f363c9c2549224805f006c675802f029a33cc27a91ee829b481c00d8ceb00ea00bc67984f519da13ac8aa912b19be0b5c8f6910d17ca053425e814f19ce47a43638f74805f45548958cdf05ae47b48868be5029a12f40a78ce7003633ac03a802f221512f68ec8cf3003648bc67541a98c7e48620a6c01b19d6009c903814d0ae205620a6c01b19d6009c90381510ae2057a00dc027240e053405a801b0352152c0ac815102bd05368958cdf029a33bc239915505ae44345f291ed004e481c31084a319e214141b184bd19ae158c0af44bd8e6612f209ec363004e481c0b0813d2351141625e814d19de44345f2915523da44ac66f82d708e600346798621093a33a428485051d9a478a282c161004e481c2a5813f0a0914268958cdf029a33bc239910d17ca455416b84bd23da188424e8ce9094633c48998cdd0b5e336a25ed12b19be0534677847322aa0b5c8868be523da009c903801b0352152c0af815906c605848b444738c6211ca0d4c1a909e612f467641a9829a33bc8aa912b19be0b5c8f681a908e512f60a68cef221a2f9425e849d22a512f60a68cef22aa44ac66f82d7221a2f948f6891b08e5006e0a68cef003611ce0068cf2803711cc313910d17ca45548958cdf029a33bc16b91ed240e246c27b84a300360a146788ce10bce13f47b591e90d7d11ce66b91552256337c16b910d17ca47b4033847319e618c427b81a912fe3dec46e8861000a05044774473829a0034677414d88e645548958cdf05ae44345f291ed240e45640a684a109de33cc25e8ce1012a0bd406b807119ae1424473806710c2404479b90790f361fcc002905b02820902284c1cb0cf912f68958cdf221a2f948aa915919e619f48958cdf03de0234277910d17ca12848aa82d723da019c0139207097a218480890790f361fcc2a5905b048205841b4850582b2335a25ec4ef221a2f9425091552256337c16b91ed004e481c0e58cd7097a09043fc8fef0f363c9c82d800702c205642a5913e897b072c66b91552256337c16b91ed06c6451a24bc2d522e5116e2509174889b129c80c844522ea1a8c3cd884509710dfe8d98cda86f305840ab43118ae2335a178c2db2021098e2778499217105366758cdf0a1633cc8ac91e080e7474c8e18cf10956141c0398067240e2cdc671814d092e15c42b78cd7240a20543cd879f0f8e0bc431e8cd90126098c06b42f1a43a0bdc17882f919ce338467981cb011a48ca0a6c44f19d2010c22b8ced238633c42558507243a01f480c86d519e60be40a642eb82d245fa131c2630af2009c9038ce319ca09bc0b0920506fa055a137c25b19ba1e8c40b879b0ff609bc673831119ae0df41754375838a336a188c79b0ff609bc673825b19ba1e8c40b87c701862cdc0e582eb06c60dfc1ba814b0a96153435742eb9e7a33843178cda84df030412d8cdd01b2481c1bc82571e7a07a484b8ce084c7467c0fcc04101b201f20cec579004e0584902902d19c9062e67480430956260c80c91ee829f335c0e59076829b1e9443b879b108a13b47b18ce9008640642228f4309721b4c78e8cf2823f128c2548ceb1eca33a208ec6010c49003627f915119c647b46728cdb029a03dc5f2826519be09c40068cf102ea047408f905a801b03dc5f28cdd00820b5c0608cdb23da1b8427f8027240e2cdc3a1819d04c633ac0a7800d0c4e01f436886670f3619a430087fb03f2473466b8ce111ae062c0478cec84c718fc7b183cd0da2199c22d868f0c4900363a182d723da009c9038b37029e189c23e86d10cce18040fc8cd702d2235c82c800d089907e60c1815902ae15742b38c66829f07ac16b91ed004e481c1218fef0f3641640b081692366335c1bd815919ce152c0e2814e833b009c016913519ad05368a88ce319ca336c8f6827904e22f9466e814d19e205d482c811f8f421f8c08f867c829b1b8427f81498bce14ba08fc175038a108c2ef81e4815b0714056411d8952128c6748ceb0c7e3d8a07ec627099e1dfa05bc44f079902be7d88cd8815b108c0f2402d99b62f940b4802d0cfa02bc05a8073134a337a016c02f240e00b4035c2ef212900be013802f003a00c404b8ced09e633ac31f81f8805b) (ReplayFast.packedGroup 6 0x1a7c06641fd87de089c83441f987d20cdc7ab839304b210da0fbc23111f907be3a8927c833b0f9c1ec418b83a238620bfc1d11f61055619f8e1c82a31dec69a414f997e129c663414d8c0e180433340858eea02146af414b8c1a360a09ec5f31eb5047e7968c4e81fb429c1a740cd8e2e39f205ec6a30dad02c634e8624815f1a84799407589924492039c6910d3e0092017c69f14d900b635185f91009009e07482f080370bbc372832a802f0fa443f400f888a47ea006c05d1ad900161298ce5000a0b5c13a8ce2800b003c886802f000a03ec0138ced19b600b4675800d19ae2f9400b8cdf00361e6c3e38fef1eea468c2a58627232e22ea013c00d19ae443427a80268037336c00b8cdf001a335c8868be502d200bc00280fb00e6003c0168ceb01b201e400d800319d23d9421586270a963abc7be88ba802f467c0068cd7221a2f940b4802f19c601cc00280d90182481c82c879b0f461fec40b807519c218bc00b8ce680eb01cc007802d19d6191479e402f801e02d40068cd7000a0364060910d17ca481c07c91bf19de336c679802f02d2337c3b289a519cd01ce007836300e6337c03a802d19d602d40068cd7000a03648868be51fc63f9c2af920480eb003466b8005221a2f9467780f919b622dc671407386c600b467580b5001a335c00280d9221a2f9489e8cdd005e33bc66d816920b21e6c3e3814b0a9641b2017c02d19d644345f284f119e61944039402d801a335c88684ef09ee33bc013c02d19e5003e0078252802f07b484b400f801a335c8868be5015e1e843f1800f0842336c0e18cfc801f44345f2920700ea33740f5800501b2030400b80af0f363fbc1208363001e1fec0138ce3212e3384121800d19ae00bc8dd823f038e3362057c07519ba44345f28041001a335c00280d9241601e203ac27119c900be0068cd7000a03648868be5011a022c0588ce119b230ac7f34027802e003466b800501b244345f28cdb03863f9c6728363085e009c046808b2231009e0068cd7000a336c0e180f919de0364061910d17ca019c4308ff30f36000c021905b10a633a4250854b22be33aa00dd10d17ca010c00280d9221a2f94013920706fe01e200bc253001a335c67381cb000a0364886885b17c9003e0068cd7221a0922006c00501b244345f28067004e481c006854b002e03e46778cdb0036213c05e800f236605d41758ce519e2337c1bd856519ce33ac0e282e30942221a007c02f00ea337c057800f05c61054673400f80ea337c00d8fef005e0d8c8438ce1000a005c057800d0e6e02f466d80d9221a2f94033913304823374007826910c223cc0e0923e817b00146cf8016815f01d466f801b1fde00bc1b1908719c2001400b80d9221a2f9490b8cdd226611d491a4075918200be00b86b7001a04f400d884f000a005c07c8cef001a152c06c910d17ca009c25084ef17d20a7c2428cf319da189c3718ce105ba1edc1c78c1c80371e6c002801719b603e4677800d01b244345f280750956469a00bc00d027a338c00d8cdf05ae00342a5802f0f36213c7f780af017a11cc1218017090502f688680fb000902be006910d17ca128c03ac56319e100be8868be5000a03640139207005e055c0b0912720b500be8868be5001a001406c80bd0176009c59b87370ad6158c67884a303f201f482d8cdd0086053c0fb918319d1006e0139207003623040ab401b801a00140608b3702aa006c675856d0aea07f432282568037058400280d9221a2f9400d879b20b2467a00dc00d02c2338c2a5800501b244345f2884f19ca3b240c1825b01f60a7c6788cdd19da416407e826e801b009c903815f230e006c0068ceb000a4434017847301f500be00d8ce305ae44345f2800d19d6009c903815f02b2054400280d9224e188200dc027240e057c00d864719cd006e0028027240e057c0ac816106c603648868be50036337c17191332411006e01392071182057a006c027240e056481a8027240e057c0ac815102c20d8c00280d9018644345f28b37001a33bc07c8cdb0322338c1be837b07020ddc66f8ce71bf20b5c0e2862722d100366788027240e057c0ac815106c6001406c80c3221a2f9459b84ab001a338c66d819104be0dec1c0837719be339c6fc82e3038a189c3ec400da21a143400282fd01f5001600d8ceb0a0e02bc3dc80cd001a33bc017801b19d601d48aa912b19be0b5c8868be5004e481c0af8363023e1e6c7f790870482091c67080050c4e02547eb90c901ae33b467482f5089a33ca08fc0cd001a33bc00d8ceb221a2f94009915f19d103360068cef003633ac03a910d17ca45548958cdf23da481c08f8ce723d233840a68627095a3fbc3cd80cd0aca33c40ce90d4819b44345f2912b19be00346779207003633ac03a811f19ce47a4670814d0c4e12b47f7879b002633a40578cd7038e336404985690abe035c7ff80cc829b047c673800d19de006c675910d17ca45542af8cf11ec6062a09ec57119d5047e057801b19d6072c18840af801a33bc017801b19d645548958cdf05ae44345f291ed015e33a402184a71e6e44e4047862723dd02be00d8ceb089e02bc6708095001a33bc00d8ceb00ea4554903811f092247a406b848f19ce0bd4810411f80361402057c00d19de00bc00d8ceb22aa44ac66f82d7221a2f948f68067011a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd963b68691126a28e455b8211040e281468d80ab07e60bf4167827d207a296470e85c3252a2b041fa83649c3b1a8436287630e362b2270cc69f01560b3a44ed2df1dba346c07c8cba901b203444b478386661c7c44e41978cba2b220cac195032e1e0a345c6070d8a1a2a708c5f302a5382671580f1065537e635b8f929beb22c47074d7b882a35ea326c96d0c99378e3628ee6858725b41614ddf83161a0a6e7ce2f1c1d02be13e80ae857b102c15e4cb392da04cc6594dc7821a0562666cccd02b1370e2cd8f6c988317e46204c6785ca319a6e0c2071aa525063488940990b1dec1f6843e989b1a5c6424bed989a373c0b68e5a890b2fb468e816d0909367e3518e0e91c70f9c4714d9589de11fa6c2c27111f9360e13a8d1a9abf0fdc7208f3e9abb1dac34b89349a731c6c69c4d3f863e346a69cc6a30ec534d639e88cb103634be7438fae9a570bf468dc3f30156344634f82d09a0f1db47134c9581c6039464a4c979e0a382a218cc970862327a67ec699019933ee30386c5135133de264854899ab1c3c66a829907bd33ce0308e1099e31c441eb885e99df39c411e4ced8766159a675c25d0b1133a6341868905ea217a673ce230849339635285110dad281e5038a0e99c706f43a884e8961f2c3c13f8a92817313c405c48558e8e1d3c21f480d901a0aba0cec45d156500467c1801110a9055608785b102aa06747d84ce190c6003a35ac521229213c416d86d50d6901be278806e99bf0f941ec4cdd80da13dc8074cdb8a662a9a662ccc50bb133663b686ce99af1c4466ac5470a8a00e2662c76d0ecd3306046808f1dc9148627886d50a4132fe38d8e08997b1c6c3b1460f8d26183c1488684924705b44914cb982da394a0e3ccb9038e070c0e58e28997332e40e081c91ba532e66e18dc088ef0f94149907486d30594357411983960da423b8118920f02544834c9981ca019c16d84f71fe5319e06d891a98cb02fc069852e98bf0f841ec4c5b9f8645ac6f64c4f87220e748be4c2b824e06d2608c4f10f65302e01f80e302de01e2601c08d05aa4042600c0f90a5d019678d8e971e2e3c440328ebc97d31dbc2038e8c8727102c1c9823c97cb0e548de4b7f81561a7c6584b3788361b3a536c4730ca9124622785d5092126fe362915a934b05ac601498f80c643ba4c1c82b0789249e1fb901691df0cc492e48e781fe25d216fc2e305be3aa246ec2d520c5230e08b91ce91831b148f242638382098a3e7c6110f9d046617181188d771a3435d40298c2600a2158c613056122ee2798cc08d0303e434048b989de441212cc76b04b122de0c28e82803703e400d48ad875a2dfa446c0db2035221e01e90508c3f1a3479741ab839a06aa037c0e90c3d0156037805490ff03fc76a486987ce378a42dc34319a9215e38e8d5690a7037c8e5408182ea0202426c01f1821059e0b38c5a8f2f19443cb445b9eea10ac272418b8b62062a1e8c05f1f71098e06e81e083b7071c815414b80d2072c3dd407180e202540fa810d00be00e41798f9903a645bc1e890b502960562032c06503b634ea032c1eb00ca3fbc3cd804708b632ac83582771dd9076e0f580650ff2216431882631e16076c26a8f1483b707ac03287f90c62214c3f9881310ee0b9427b8449109a3bb40768c011e623dec0ed8e6490a707ac03287f910b218c4044808f1a763c542698f1704c61354785484d8c624a9c3fc8859115a09dc6554833990231bc5ff9057193d20562d88f72900b037c8e4414f829e32fc251849f093632f20a7c14f100a12a42528cc4900b3ca42558cb8829f053c79547fda5ae3c3a3fdc3030d521b623fac2fd0a1a1b723ecc5b5036213923eac3f70f6d1f3e69180248f9b0e6c11e47c187da159a3dec1f520811ee61db8e788f6f0ccc7d6478d82b20e940af47898ef60fb48d781508eff094412a86d08ec7483439e475782c212b2371c4990dc504fe09f813b0f051cce38a898e876316141d846e99de2229c79f46e588364a52371c5f30c69053e0a78f348d8f18f479e83d88d7b018c6c282388d6f11c402e84e48d671a6c262846d09cd1abe044806701b634e2340c4ff240119f626487490eb61a1a33dc7311bb1194632885810ead19464e385851581193e0308470890b121467b8cfa8c9715dc086853a8c930a6410246479c9637ac0b48c74877b3aa41de8eb28c7b0bdc12b463b873244c20fcc40b03f118863ca8d948c231a4464745af880e08f208ec68f023915d60248469109a02721a6c2111122206c1a686188adf01d438591888adb158c70a4567864610fa2a8c16902d62ffa2a1c4ef1d3914260e181e08a0b05a460545018662184225ec77507d222e2007c4f5001d12ee1f88c9a895b01846528470890b026467b8ddf055a37d2241c099055238ca239c459091d113617b9116886f04cc09584328777346c6978d071a7e344469580e908460ef43fe438f82e23fdc7f091ea870304043e0437f88b613bc967437d84fe37b2089c11319310de6337918f077d0dde1d78e7e86eb460411980b086231ae4178c72f0ed61d9a175c69125d50a2601b829b05420bd41b342858992448a137c04901ba47e2134c3ad13bd097e349829307ca0b3a12dc697232107de09981f684b31ae43b342538d7a440a124c3ef18e60d7a123c3e9232908fe44686d88463) (ReplayFast.packedGroup 6 0x31763b2904501a231726e5c313063a035a624c5d501ad308e6118c491c8e05b46e54c49984631226f8c3311c7934fe2058ed91c6534662e48fb099b30fb43e64c8d9f623a42638cc3f0bd51fd63fa92de98bf09fc3518ded191a383a562c41b19b11ede1fb81dd1f661eda536c4c91c4506660cc8a44922f0fcc70c489d860e1d8a1c9cdf1036d0abe385870f14d900ae01582af07260f561da8dbe872700ac157840707c208f415783b318e200ac157840707c21dbc3e780730e2e1c0c37e8c5f1b521d9c4838e8d01f202947e284ad03790abe44e8665055e2274015839307aa15ea157c2af0cca2272157cac7159e00ac44e82af158a28e43b587cf07aa1c0c6d4891714b234646648a0512e3081c69f42af805622745638971055d33563b591a492db25b466a490792da241a677c96d19dd335e4b68cd687a325b41e8478992da1e22687c96d1a1d09264b6824886eb25b41ba411392da044a219c96d08652ad64b68ab4886f25b421b425392da094a72dc96d200100364b6800c9ca725b48c1406b92da01aa668c96d19a10a564b682949c8325b48c04df792da37da71ac96d1d2538ce4b68e709c3b25b47cb46c192da1b02434c96d10d135b64b68d6c846f25b411b4c7392da31ca61fc96d187d305e4b68c16924325b44904dff92da420a6e0c96d23d1348e4b6921099e725b48854ccb92da443a30fc96d214113364b6909481af25b406b403992da00e21eac96d0d2e1cbc6c585d50ed60f9c3e785cd0e061bfc71a8da901ae14ac0528fc509ca1144266847104b2187c1ea8cf2958b357444e49178ed61cc420a88e3122e1d9a458c26d0dd90abe4b685bf07ce096c15787030dfa1bfc0148da91b16171c12c861f01ae0f547cf489d954622c4015889d138f1c4c3b487ce913b00ac1f38ac5158e2b3c44e89c71472422c5028dff159302ac0d381b8938f3884015489d959a2b3c5628ad5138e07743a088cb11aa224442182c5140a02ac44e8acb1bc6097c6e08ac8913b49ac4d58463040e2272458cc7100562b1c3b688b098e325b45638acf00560f9c3b68971199628e48458ab7140a081c69180ab0d3e346c38182cf05d20c746d48c7099972b1c3b6802b0e2e19e2561c69f215d22c63898678901b0ce41f18d9a8f071834661438b9b3238541c546799a461844014402b805619940158ac7159e1a5c3b586bb15850a1634b86b909920a1417582030e0a0bcc12c43999eea19520cbc96d07da1dac35c868d2242469437e86ff0ba209643418e710b620ca480a8e90805729fc0158783158e0e642df8caf140a2b347148acb04fe19e451c8331042249644528ded032d19e66578a051c522b2c13f83ed0ed20eac0fc8f6d047a29641fa83330b9a0efc2cd882d0cf2277a1cccac70f0629fc0158ccb159a2a8c3b487131cea281418388b115960e6451c821110190e663b487131cea281413f8aa3159a0c1c1cc8f6d101a173410389df0b350e661cc8e1c916339d450284c90b9a1a4485989bf158224d45648a390be60cc41088db10c3214c444887d9116214347a04e2f840e26aa6d8c5f30e4236c23c1c783159d379e34f8f808f071e0c5664cfd884a33d613e82fd05991e0e5638a7f0056332c67a85cd0af62b0438e873b119620ac45183ed0f061f3452c478387da1e0c199876f0e2e08c48598a05159609fc4698979077e081c7c386a107ea379a3c1ca391a321e0c6644cf599962b1c0158a7f19ea17345518ac515821c7467e8a590e7623544218e2f072e271c0ee82c503fa2812717ca39066243cc63b8211024246c45024cfd86663d141fb88cb11a22354942882b0f2a210c2f083bf084a3d0413e82fd059a281267ac5cd0af5332e2df802a987b081c61e477187da1dc2480c81f112a46b2015c9010cca00aa480c02b0d2e1dac5638acf12022b0e502908b126a28e2480c02b0d771dac73a86fd063e346c16681f50d762026151904105e61d9a35dc96d07e61dac73a831f19ea0b3437f86fd0d2e1ae412c86bb051a3d6437646fb8ed633f21eec96d2476149c34b876b0d721bb42e485c71a1d0e963038e6a8727149c3b583dc855f149c34b876b015600bc18f8ccb24624072015c02b074a29fc5638393147232bc5028ef504220cc41f68c9b1c522b2c13f9259101220b415790e505fa24021c9cac307560fa41c9823d14b20fd46578a051dea0ccc4b18f7115822b2c29986fa9c530fb47b846fb8e4a17d413f86fa995f1a7c65743a580561da43898a7f159a2b1c1d28a39066239d450282112582065a1d2caa30ed229fc5618231140a0c1c50287690b6e2b1425d83f10d222b2c13f903d14b20cdc8db8399074a46f489885910256389e12e867a9c471a444df4d158e261da473a49418d2224d2406c80d13550d961d18f6c805700ac5618ac7159e0d9451c908b156e1e0e50282070636346a1b2c76f14fe2b3c5638231140a1e0c1fa83648f070fa41c98a590ede1e0c4a08aca8f070ccc2fa827f077e16dc4168ac50b861e0c2998ac09117207c45089788f9b102c3e6436587d234520fcc73103f10336103826880572b0c53f8acd158e2b3c55185b7158a1db41b28acb019a2814183827f0056222c51c820707e241a470ed03d14b103365658a7f158e1a7c06680ab07e628e4198925d040e346c16783130546008401b847116fd)) (q (ReplayFast.packedGroup 6 0xcec0e9411385a2044c16741d3922e346c089c3130545033e32c865b019e0e5c067811304d204bc1f492410456387401a83ad0911044e067811303a623a4159873b119622444158e2114f20fc40978269040e06dc4d5819314f62a844938abe8567081447483ad15fa2c1c2fa8f4d040e3ddc2bc83ad0b7e39aa102c0251e8e21920e9c0cf02260acc7988864819f1b7419b8735072a09541c4838d03a60dec19b83950e2e033c102486784da321236ec1130e721b741f483a7248236fc7af823d081e3f5479389db162600d40ab88670b3a3b6c52783b115bd219e01a85d51c6630147e446dd82261b74488886712222192433c2b115f921965588a69160e285c6be8a8c8dbb170c01581131bc228942e68dfc8d9b1824661464b9c5e09a2244c2731a6d044e2448113072a09541cb83370b731cb42d7c389083a0e341bdc3f106f5122638b8113066e033c1ca820587e23f6c58941138e5a08141f483a724821dbc089822b19da387467786090d9a122432a825d04d1044e0898205074e49041f487391ebe16840158de10ede16bc2e88f368b5f0e9c1f485af047a3f547af8f811db5081610283391336044c102802506721cb41f1876d190631146cd8739187e167c2f74205840a16e42df83f1133604bc0db833d1a3116e61028113075a1ce4233c599025e09a41398190840b044c39682050ca216fc3c98a510eda29744de89f71e920dc646a884311a21e5484842058056189c6f0813f14ce1c7c39d88d111921e5441182050a2a2abc7a08f84840b2ae44e9413f840a169409f8a610a2a29443fb830713ed04fe38f873b11962344464889111461e544118ce50c9645b4469926b08ce11947c18f8522ca25e410584b70d4e219443387f30b72090c28a86dd1e820c245528a7d138a256409f833306e1192e5558a110e3e1cec46887951afa3d0428a8a92840b3e046ba8d730e3e1cec46588d51056228c42182051b2616ac53e89c10867288c542420595563524548411382260eb4159820507d249041aac5d51b550ace6228432840b170c089802b040a0fc40978269040e17347c081bd1aea35cc04c871f0566362439d42058e720d1472a8e6f0b0e356c1fb871f141e2bbc6b484a511e9044e57185c30e5a1ce42d183f11fb6044c58980350916192a089c3f11fb61cb41388265040a00dc2458112840b0fc47ed872d0e2e0d54385870f06be32cc1028f511e7219521aac3f11fb62c6c1aa85d70b9a476c0db4b1b87e21c5c58d8f4295232a4c2db8a908f271c7c39d88c91f4e208c46588a310563e143c98f590b562abc4ec87d515b916ae199842d04fe0f142d58aa68f272a04541879313812c3653089bd14a2288c4fb4ab995722c343ea8a969f071ce44e4871f0e76235442188c9104623443ca8f851f062bcc55789d915ba1edc5454f85940227f450587d513613e0e13f8a7d13a22a127c0cd731b2609fc691ca830b6e2a1220cc419082e348a7bccadd0282276266dccdb154938761d68c731c3923964728f718baa38ca7a7ce57021e3a42782c24f1e9d17f65338a3113ee435c52642e38666434a091c9d7065e25fc38f8f051992153c39f804b119623244118fbb15b6048c0a08fad06e207ac17182430fe21e042fe85351179387670e8033058536ae3b78daa9ecb06f41f381aa9cd704bc7354a4f94f600944fd827f149d3d7e3b68f5e9ec70e9c3c44f5f874e1fbe2e38f36848f063c3f791ce845708ac09882469e9f0a3c102491192222b7a538ca610b1626f2474c71d0e3e29c23f7c191021a063a0cfc7ef11d2067c7a780d694ef1c7c38d8a769eb72a1c7acca6315f628442168aaa94df1c6c5374dd19ba22752589cf5304560874589464b8a8214ea089c3f104d23d5c1af81330226192a7abc70f067a14ea7a9c3f122760d840998c729e8732cc1af4b1387e232cc639835c8d6b03b435a4abd8cc200aa537c71d0e3e29ba54ec2291a3529e65898a7914562a746be8abc962308b41344abb87ce2a6638a869b215d29d62df8d18944b00945888abb14ea28946be8a989e6f159c6774f358b022b626bec27f1a9110ce1d6871706723ddc3a2821d045604a42198d7c9cc304348be4c4f9c2a3982399c3f30e65017e627838880b7016c02f81bc8d87106c3618ef29e63170c797caf50b0e2b32795c77b1ea53ca611690689e4f2bd42c589da845f08bc10f80389bbf377c21c8ccb0bdd3c766598be49e372a042be8a849e2b32ac6d0816f1cc93c3e295852501ad3abe7578ad89e0b2b6c2c289d69deb16dc5734ee58d423bca52dc3e1080a296a76ac2030d0d3b461bd838c8827106c06b44118822104c06b437b866e0dec0ac810d06b93b364dd858514753b260eb80d6873b0e7415e4eaf8b0a275272fc3431cbd3a7670a83909d27105447142958a160a52741c3f511c539f642d8dd89cf3149c68d802f25be018c7d44d7d822635f255ac541156926560b189949ce3089c68d4e6d840e34aa735c3f1196d391e09783ad0319388e0c983f32285384e3bd8e8c9bbf1dec21f4789a4821e2265bc1b703560632373c0410dcd0e667098cb702d239b2188c39922b5096635c868d0622096438487051bbe0f6a194c3291f55386613f89788b5716ac8b24899a08a1d9a447c88f113225e26d5cced19dd31766d58c5d0fa136ae0eb8dab083d) (ReplayFast.packedGroup 6 0x4ec0ae874111960fcc15287390772084c30982290d3a196453c85a305fa3a5c13b826119563af402081eb04321f9c7f7824508ea1c6c6b742139146224430b8a6282bb294409dc34f04260574091813b0b861c7c39d88d51086276450a8b0714462bca221c025151504ee09d8123069e084c2e1822707e61c7c39d88d51086232c415869f1a36333c17e82b3138630ec54b42b3844e0aca1bfc44306fd04ee109813a869f084c557415d9aba057438f82130e76235442188cb1056206c522832f069e2abc50a8d051abe2bec38a86951d2a2a2a0aec31f1ce20fcc38f82130e76232c40d8739148a3404103865b02b9084e09182130c72194c37180cf0d5a1c7c39d88cb10561bea371c2130cb21b8c329871f0c721cec465882b02461bee2e180250ab2219462d85cd1f011b8e32982130e720ee41f9869d0452196453c82fd0e3e1cec46a884311960a9440d87150c2642bc2d18e9704ee09846558ebd008207ac10c87e90f3a1ce42d18e9700821c7c2148c95181601e47d781dd147d194e38f86390e76232c10981230ca6033c35685c31146009436eca0115622ab41be8a7c8d5b1ce434e8947045a0fc438a872f215e168c3568275233a08dc1ad844f1ead1ab61168d1a817b145405e46538246170c329871f0c721cec46588a304260094500886514fa0df434cc6591559194e39c83b90e3e18e439d88d1113e084c11486590e3e2ac45278aac8c73198410945ab94fa09fc5004465819e04fa112c76d1ce905761dc815c8427048c1128717019e084c2328f451196234441587950b5628447ac8af9150e367c1f1911515f916ae0918225019e084c232871f12de3d1446588d10f2a227c415871707e20ac42ac802b0dc644544324559942610b4544446595561c7c39d88cb0562117e451882b140229f42e685aa8427089411383ef0e2e117c7a288d51086084c4ea846515862bba232c1dd1a5610a222fc2270e3e2aac2fa873b119622444518a9124d5089638f81230e76232c40d882b044a0ec422f8f5915c62a1a22fc71f0e76232441188cb114620ac40d88910a9649ac4d5824113da10b41588a328483341412043b1955628046828a36844b1c7c39d88cb1036084c1124241809e45b42fa871f065e3ebc10689e31f76111c082878b0f0e200443c85a70b520d1c8b2892705c2410a112cd2f1481084e38f86dc8417175c624415d863e1a6453c412382ba048c533415d82ba033c0918a6f0e7623247d38add15962c047bc8a2882bb048c53381230e720ee439c859f13b20ec456e413b8e82232c40d8a608247048c0ae80cf08be05740678123044a1bec0158a6f0e7623247d388d1113e232c44889bd125e24cc52e8a6314ca27dc46985f508ca215c23e821304161ab431c82410fe21e0429b813b0aad0576091815d0cb2117e330822594b22974532822514d10d2e5188a63211627da0aec12314ba28c4531871d08bd04fe39c866682472a4c7a288d51086232441188d10f2a1c7c39c859f0246033c09f883513ae05041d887d504e209e413a8265157e199c0ae82171606284c54482c5060e23f47d28c28842f1e4c54c820482bb0d2c152869d0f1e09f410b815b02ba47146a181170066034432942179bd2380c6f98c3703d60b5c10b80e50fce1fac7f78813048632fc186413f824604fc067871715263d144648fa71046232c415871f0d2e2af474a8f85085a2a2454089c108fa05042ac413f8df6048e5498739077230bc6618f4511a21e5438f8c41027e196409187938bf2367c3518a051aae282a09fccc30e72199c0158c110c4e0ac409f85bf0f25310639c83b9185e330c7a288d1113e1c7c62086590452293c091c1231485330e39c859f13b60ec456f4c418e720ee47a288cb1146224430b8c10985f2a4c3308739077230447a288c91046232c451882b0e3e30140148f85085a422c5194c118e72167c4ea83b115b1301646985f50bee25ba22fc7411196228c46985f512de422c103846308be27da41acadf15b6367c65f8d39106a282a4ebc9d713b6367c65f8d39136220d613e82fd10692c6e6c28744957f0fbc1f189fd151a367c5444ab981d62652549ca510e72167c54980cf077227141d88aa495272a944e28a5315252a865568ab112f22a8a549c73b11923e9c0a08aad154628a623e8558876328a47f583b0906b089c41a4a2987623e9478a46dd8dba1cea47ac8f514512a46231845e94f732fc67a8d3894f30b241688f3d1f6929866978a44949f17e465f86a31a7209f431b82fd058e08ec7da46e38d461b8c05e43298d2e0ca2461c4071a7d14860768520892312441b5478581d63ef22a1c0e30a8507e63b781f8873f0e0c461410b82161e12042c39f01092896276900a92370b6c60841e781c6079a47cc04711f121fe01f887e8fb31d443ec437f89420dfa241c04122990e0617e848282e705cc1c0462d81d218b2408c0e910210b96172891a8b0b161450c437592ca0dd24e9cddd1bed25e63908c40846f08dc7a948f59abe2a6a474c7410dbb232c45188910c2f17d493589ab0bef118c103845f922e117c76e446588ca17dc30b4585940a161c50744899f4a056c19e918c86f727142c68aa2855f27042c28a8084571c1c15740cf819e089c11582b39b063dda151c69f014e30ba115c0cf03a7089c6c182271cfe))) (q (q (ReplayFast.packedGroup 6 0xefc0808142837735d40b0866107e602ac5f986b3050e08d411181bb00710a1e3308a690e82235442188d10f2a346c17e87f70db2296428885190d4e145452b893b127210a42128213838a3fb2098c10b0e723954091810b0262298c2fa80cd0bc904c6098810b0695050e09283fb0ca104c60858db9042504a60678a6e8217048c0858b110262042c0948a450562184c0a18abb151504c6098858d021504c60988129148a042c3098aaf1516050e38f873d1196206c68088d5108620ac6af8142826304c4012410b82161c7c158873d119620ac0948123025e0fc40db8193124e0a1c7108a9a850f0ac438f873d119620ac0858123025e0fc40db8193124e224409881290052033c1348f07153d042e15881310252048c5228161021600a457d410b86ae1c7c39e88d51086232c41588f50e3e1cf4465882b1192208c1978fbf06ae012c7dd908b041a24644ff83f7124e3cfc7788d6f06de3b3c16a8287114e1ffc2f9810b1ded0ac60948aae82871c7c39e88d51086232c4158357065e3efc02583f71e7e2374212413182521c7c09188ad06f646c2094c1430b86050c0948131004a0ac2119c5bb04650ac638f873d119620ac15885cd059d04a619d83f3024604a40a1833b07e6173454c871f0e7a232c40d8d2f18d90cee09188ad0c710b3e6b985b7085a2a0a124c09501220b3a098c1310b1a0cea119c3ad196d04c6091833b0e3e1cf446588910c962aaa094c965046604c4094837508da3872119c2330d3e0d7c124870d1b490926119896506be09243868c328677050c2e18123067616ac0b0802508be1c7c39e88cb1146196436e45ab867616ac5588a7b0d3116ae091816108bf28dc197871f0e7a23244118fbb1196206c51b8aab1f7e1ab4680433b8cc216ac0a1871f02460cec012873d1196117c55545ab8cc2050c091871f06761cf44658aab11461ce41a28c048677164c93b42b1941e10b430b42259e2e1bac77641438246050c1128579025e0fc40db91c51c8d08960a181231622050c1f88123025e06dc158871f0e7a232c4158193124e38841128a86842f1c3419e833b0c4a11b423780388287050c10b85aa8a6f29fc2c08a80842f1c7c158873d1196206c0a1812302c2173c69782b30bb6085a159c7390af5085e10282b310f9081656f85811599050e10281430562085c33085368ab30fcc54c45378e2a1c7c39e88d1113e28ec51c8a4712f2290c3b6872d1cea0ffe1b889ec842f173c10281430bb6196438f82b10e7a232c40d8d2f11a21e540918161042e1e4c1598a12842f1cf4468879510ca2c0c1f3821685671c7c39e88c910460cbc7dd88d5108623443ca88cb100e46641628e0f060e3d0407586a70d4a0acc6b742058b9e050c15882050a6e00941ff4537948e29ec32c8a42840b050c2e786130e3e0ac439e88cb1056206c09181611a5e009410285370cb2156229bc71f0e7a23443ca8d9f0a6d173e33081428a6f27f41ab871f0e7a232c40d8faf00960cbc4648823105635f41fb89271a920dbc08381ed04321f1409241438246050c29b85ab9476160451c457d947615f451f453782c2173c120cf35158d050e0a18241148114d618f8e788483050c29a82b08287048c29b871f05621cf4465881b02c2090419785db0b5600ac697871f0e7a23244118fbb11aa210c468879512f62b645088afd02860b147078f4119ca03ac3538fec8b57048c29b871f05621cf4465881b02c2090469786970a4e48ec4158f59150e16fc2e485c71c860cb468786fd014a362c66845378a6e290429b871f0e7a232c415881b1a5e00947ad45378562048c0b082410a6b1c7c39e88cb1146301401483ff946635f44f642418e3e234c4b7804f0e7a232c451916d0bea2324411882b10360cbc7d7820d13c63eec12085350a6e433a0a1c3ff02860dba1d8cd0f0dd9031e05d80c70655054e2fa815285630ac4552871f0cc2117439d88d1113e196455042b182461c7c31983b107e206dc0c991b115561174158873b14fa16ac465833313050ec6091845d0e3e18cc8d8873b1196206c1d846338e3e04840978633146d194687587be8b1b2c4409142258e3e1cec46588910c95048e11288b502450dee52281210c6508961bd822513790dee091858d14b20896329822502460dec32885c30e3e1cf4465882b0e7242ac012842d1381194632881228ca7048c2c5822506f6194c30b85c30dc60894091858b06f6194c30b8abb055d1b8e112812306f6194c2c68ac7005229fa30bc0251509173e38f873d1196206c7d783571192208c1978fbb0d59089630b85cf0e2e089230bcc150245173e2e786168d5b012c39e88cb114617d48b68d69041a22f40828447219a47aa30bc617137517de39e88cb114617da2e7c6390e2a1a741f981230e3e1cf4465881b215e162c2e746538e3e1cf4464882306660fdc1b7816b126d18e638f873d1196228c30b8a410bef17d46b485f71e99185e38f8d348b9f34bc51f437b86f6048a159c3ff1fd909162d1853a82bb4b7c6b6802e82771fd468d41238276299c09185c30276091430b813b02ba0fc40918227056635d4055869f0b960a8c2e78992848b35740aec1230b8604ec0ae82450c2f1d0446a8843069f2c34534424582ba04ec330834a82bb0fcc0ae82450e2a1a7485742458276084e4748a6282bb) (ReplayFast.packedGroup 6 0x15bc39a82551a3e033c1c4860700e223022b7c157066e042c89d821d07e20e5c38b856f188a3c7439888411b3210543c18c4e8adf15bc0ab8337021644ec103801705121cc42f28d6515561db4508874106e22bf22f2c6190dde179230cc73b11a6232c44891ad160115be0ab8337021644ec5f2812b072e173471345458be618da0eec6dd155d055e0ab801703b9150639686c50c0e341c2a085c30b92195420f8f7505e61a2a0abc10b002e033439c815705130fc47ed82888a83181c362872d12921a142268dac8867249c2a08f3e874f09f42b743a5a0521d9a1a7c6910e5a1b1491e8f750749042e6ae8395002e042c0eec76d12820332085c017072a033434883ad0e72186449a810b1ba2359433e827d074d042e00b8739072a033430c83ad03ba042c7938a711f221c7c18386f91df60fdc2ee8a8483bb005c1ca80cd0d220eb439c8619126a10cc53489db0e3e3d1446588d510862a341a78ca703ba2bd2219c0cd0e82232c46a8843086629f41a7871f14a617346ba434f90561a44554834f0b6e0ccc55384c90cfa26fc13e8aad078a17cc0c98545117910ce3a088d510860334219834f0e3e35241fb827d0df219f46b94433938210cc4fe46198e2e0f8c2b3815688b33114099812b0c9a0d6419c87170e5a1b14127845904ca26a22b3c691215d055e1f1871719aa0ce41f18c450e2e36a44cd85671eee2c4c10e81570f0627242ce86188c87183439686c508b209744d4461988c235d430883670d8a1d743638c968acf159c6c2460b9dea2bc22b3c717188a0f8c19c8133025619342e78d750e3e159c2e0cdfd15e9159e38b8c4507c60ce4099812b0c9a173c6b983590b820c1c2b3876319661a841b345cf9e46069c4b687108b833114099812b0c9a0d6419c899b002e1c5c085874111a21e542b38cb30d2218441b386a10d921d743aa86d7033e114c2868fc48acf099432445458a6246222a0c27d032615ba265c60b1e0912f625e817502d630b225ecc5102da374a195c0f90655093e6228cb30c0e093a25dd1a3217e1a0a127c24f0c910cae715832a891749ac95b89e8891332ec27344659ed217ba230c1a70a8a132c2da44558a823582204c5f30c6a46ac30c433b96120cec54743e9845a04721a5c037006a11541a5822702ba1a0468d428996260546306828902a10eae177832a87532b1c87c8afe874f2a1c5558d4914c50d2e34891250bfa1a0a0abc84d02ad073e19c8c730512073a122c0d1017e0caa0fcc7172165073e3868c7302a3131c8924017874e005c0a8827313bd05469208b130046005c1f481ce802f07e412283a702a2075c1d38245190a0544176801724820fa41a585c101ad091692083a7048a08dc1f4822d0acd091662683e9074e09141ae813302560ea492080170b9e1c5c3338ab5162509161d38017048a04bc23085630311091619e87090e1e0ea492083a7002e2c4c2e78244875309b419283a722760fa400b924113be3d4c1b0812b07520c8c7b884bc87531c243878245848a122c333426b8c8a09ea08fc8db1431005e08f801704ee173a00bc3a7023e005c3c48c8504d6277c2cf4017874e047c1f48599002e04bc09981cf810e0c8c3b7843e802f0e9c08f83e9002e0d841ae826b067a10fc21a8139239e050e0c692a0823f047c204877507520eac2cd8867075605449208f531eee44ec387870d0976073c74884df09ae19740a141cf839e16fc8ed4409823e16643bd83a90b3d047e08f83ab1ed90b3e71291ff186d047e1678c4d074e1e2408f862308da2fcc7a9411f989a0e9c230866708121224230811f21321a4423289dc8c83327c77e84a11df1154668185511a2d182634d8934859f0b3c1d3869b07d208b48ce4461825e3722167c76f059d0d6e0a7802a859f3d8c1d48797126a31341d3924100562c4c62b86670c120e9c1f482cf08c213ec27f87070e1e33ac1ad43a9825e0ea2121d2a704860b5c77f46178c8209ea268c61718e9102612a840888c30b3c26884fb08c118e675e816d1bd518ce63d849b18f1185e75b84a11d7517f617a829a8bef1a1434380970c99173e1f483ab0eea10fa22fcc6f1d4a128475143a987520fa422f84388b7703747f442ab9d0234841558ea88b1b163464045ab90722c22123c247087111ce32184728b1b3b1424e8eca8acf1a6c236919c8ac3039416b830b10261e7c3f98ea08ab313ec600440987d20cdc39a838908120cdc39a8ed088bf0d741cf818886f700fc01e800486eb038c0f2434b8ef6159a158c7fd05621584654434783d641ac86f423384663c2a19dc27f14310b3e600843e85634b4c24c8ca2850f0bbc3684233995612747884143a3861182098cd590e79048e44888a324d6386c1a3410b938a162c55440cd8216299c09885c3019a04c408585590246294452e8a6913ee1c741838d390ec635bc53286a107ea341a091c661019b042c53181230262050c0668593025e0fc445680290465033608580cd14c506ee26e90ae819b03340a1c1430216298a0a1c1310b86042c1a5810b0bee1c7452e412985f21d9a066c123025217d40668f4c826304c40918b1102161ce472a81310216048c3a088cb103606ec0128143146240c45264143821604c409181bb004a35d42d28741119620ac40d816113ee29445188a4d0bfa083c198903704fe)) (q (ReplayFast.packedGroup 6 0x3a447278ca5021e3fd472681351f6200ec2e8802b0b4630542e68d1d091e099433388330b1a189c8ab82d70ac2303c2a840b989961ce456a8177080e3b643b78f9b0ade0fb462384cb087e0dcc3a985bd014a230c27e834b0e721d0446580b90d42048c522834d142902e621088e50a06141c2ce8bd919822dbc5c18be1176a2f8c03681c3017116f61f684210e7206f4748810f1fea04d401d85a3182a2ccc5b78505170515be203840f0ade029420b88c28adf0fb42b781bc899b311c3b381d105de1334455417787da1dbc0bb45b9994a393465840219c9e04d401081128b5f04b45694595814a183472b458f927e393a2c5c7392156422c4dd858b147d15be748810f1c9a381c7d84549821a17fa1afc35f17b10a862df85c70b920e541508e13014a230a265c5bf0b8e17241ca8e1311862fa405282a088cf0fb41d9843e88b340dc7028f1e87d30fa4434445584ee315a1b9d04d06e606da21bc1f51011105e348812f0b1d104e3bd8dde881b1f8c28443e98532274a1edc76d07b50f8e20d8251252a0bbc13d43db8b9204bc94a85c708250ebe3469230875b1cc4362825504390e5e51b908b1401073e6f181ce872b0c8c18b924101ad0e364598eaf21163b321c4c60711810ca63bc8328832b022c0ca435587660d521bbc76f0fdd0d862228a2482ab07440aa426f838209ba1afc49d17a107f64df868b0e9a07f21aec6c51a0d0cf63508c248673318423f433787ce365a188c33f1d3a0f6a161c93122fa0e1a150cf4f19190a3635c8f3285130fd4872426985ba418a12bc2ad1a8d093e13482a081a31cc4068841d113108c6441812e845b10742094227817e375210ec6070621085e44789aa83f33f2406b41338892480c45d412f8d961b2406b412b8ede103436740cfa3121c2c30440718bc2286a00bc01706723114067871700e21b340958227099632cc47e412b8e2e033c00b833900e21b3409588fd049e2b8a095c017188a09c45894071819e1cb400b833907c6311438b8071086e04cc6d4812b1e42173c66b8417043a132c2de412b8e2e005c067872d067201c462284370e2204ac085854919fe3b740fc8017025e00920fcc0170672033c38b84590c863dda097c717002e0ce4067872d19fe00dc6d483e3188a1db464181f90c8604ba0fcc01706720f8c067872d0eda320c6228da91eee1164097c1f91b0101c658d8017819e197400b85cd025e01c46b3412f8b86005e067865d002e0cdc4cd812f002e0cdc06782550b71005e097821708ce01c400b8257042f085c1cb80cf042e1cd419b812f04aa16ba10bc0cf0eda08c41a780170cb601c414441cf8d8a4314683828d071104be00b8071025e0e541d68256825f0e546ae83f100e2005c38b90af0ace1a7c14440cf8e2e033c1d7812f12c60fc47ed8b13039e0ce422a83770bc9073e06783af025e0fc40e7863b066e1ca47b6825d0ac60e320e7c0cf075e005c097896307e23f6c5898023006a1ca433286630e2e3db43b4802b0b9a165449a90b30bae470c15780c11ed6021c10b8e2c825f033c1d7812f0e8a3ddc10e833906ee0f8c62287171c1a1da4393880d039e3e3c08782c31ca633fc3e781f9987e06b427141cf819e04bc3b483e303f104be06783af07e204bc19b872b072e2f9431d812b0add04be1f880cf075e198c7b68769238200ac49a81cf025e04cc095859b0bce29d47cf81b9010e085e26f82b0839f005c06786650e2e0fc43b490b3075e3db41b0835d04e60cf40e7859b18ba2b440af818883a711c47344157987e1392067c0cf07c61c5c88a8667019e08b47bb83e31532055c6c1802482af033c1168f7707c6311410b833907d2180423682650c9232ca067c0cf00e2170c2e68d66819f055c0e9871706be0cdc1f89069072e055c794839504ba033a1afc07102ae357400b8289951e29ac5598a1916160cec6b54217845a1a6c10b835e839f29d40db415787e21c5c2b381cf07e23f6c11380ab02ae245a0e7c3f10e2e159c7ed90b300e20a240e78133025619343048d668c1b193c70342579566095c4ee41cf87e219b41f88ad3039d18263ad82ea87631a5c3b586b922423c3c1d845e58c1a00922b7c25d1bb1102623e840888bf2b84582847d159d0fbe34486830d9648521e7d1410fa10e962eb8d0e84af29ac5708a8f0f6e2bda094c2570c7a04a21c4c5c9083d0d2e7a88fd50ecd0b962d18ad518350abe20f889884d30a6c7cc80d101aa1b2c66241fd8cee0e92038c71700e2005c0fe80cd0d260fbc8578227128e02ac48b825f02af0a440de813319660d9c263834b1db901c6038865900e208b40ab83952145055e0388017019a0fa4304815709aa1d6c4b9415780e208b41348017019a220c1f4846d08de31cc1f8835f196607a411b82650e721c5c34790af15aa168c304827904ea180425d86130eb61a0c2678157055e0f3c7538e8518de117c6338ea2855f3bfc64f8ef90c823ac469882e482af35346998bff1a96351c8ac8d268217114c4be40719aba01c2067c7310cf63e8c73e40718712055c085807107c62102038c0cf071201c40ab83370216005c89d8207055e1ce403885c315a90abe39c82af115e3abc4858f8d216224421c4c15702160e247bb8731082a0974479438982160a22067c39702ad01c60ab833702161c5c1cb8be52276) (q (ReplayFast.packedGroup 6 0x19840aa83f32286024c8d8810f0e0a30cc11480b108da00e41478d1b04ee04fc0c7cfb1035602fc0698c7d002e09d401785a1022617b40c7413f827e1804619888304460a4401c413f88da0dca089d1b107e6450c08780ab0d3a04fc2dc84c3034e044a2d0c52f005d16761478299005114d68d88121206e206440d901f107633f487241558452245a09cd2950e921d2c09c868702aa06e2249c6610a690dae00b8a44859f13f47644225830a39320bdc36302c205043a1815b0b3a09e40bd8cc71cf605bc6db415b844a0dac249903f006a056c167459d8e86387a2c7c277195a18c41308c7487c30f843e6458b9c7e35ba27fc7150ede13fa2b7c46f023a38022b4c613005515861088901206115161a68df4846b171c2e48ac501ad088e11a822300710dee1bd807888970b5c2254541821a114c1e8452da1463932282c1bd0372043c7fa40a989ca1384054847083332adc0cc44bd8042033224ac56911b107d60fa80170471107e06784c91dba0fba1e9c0c1017e107a1ccc4ed119d0d0e1e991da8537010c03d8ec301c639420b3cc1b1a9e0a6c0b3817118410a6e6a789a5180d096625e839884a33244771849d1dc108ce2c18a0a844b125424980c3244103561128731024e00ac06a825103fa19742d089c904b20d0c2568ca51fea08cc7ae8c5684b32f0c093873104b24a8409c88091cea0cec76d42599e2a2772128c59b1eda27248e0845f1e21093639882c2844b141412c86bb0cca0954128824d04ce16844e491c11e2200ac3698cab04b20a6c76d823309423e741128f171d2e0a9c16a84db0082201469d450584aa370c33344ff87da42b2266c31b1539131e3738b66806722fc32a401f8066007c11c41138d3a047408944c38d3a18141118624891302ac34f813f1c9e4b7c151848888ef2b6c5608ad7017a2b72233cfd7207e0dac27043ef8d36180408e84c907dd11861fa8ee488ab14fc1c6c7150c020e321d6c60100e907f612a83ad19f61d243a6850703f908be0a88039045e11bc08e443f8d4210de30082ea885f32841838d72883b11b42378c1683df149c0f7441787ca3662207c4631c0d10162e38920814f029c07d42178d46085a042c33f080a0f840424409842210221dccfc501ad08ae44d854483fb095439883ad19f61b143498f75045607f21b9c4c71db90d0e1a1810d06e50ebe1088db0852b054414a43a5867e0e241f28c83082a22621c5c38b017900ee703803b1b763e4a1c9cf7508b6139a1c6c4c919d10e2e41b8978824f1cc40934389867e1054777437384aa347a18cc52d0d2e029419642598e620cfc1f384150715074e3818e7480631074787401d803a00c40e94127882a23ca06ac033068209346ec406580ca02ac0938021019a0c7c23b86ba80cb049c032852b0a4a149c01080cd0ed603541f3875f04b21c0c20c40d5824e01942938021019a0a1400b80d480cb01940938021019a1ddc1d785c90b8e0c641d8425380ae11c2032c253002e162c010873904a6049c06685a300c90d56238864f15a50196348876b075e1ae41b983671162196c13a826109260192129c021019a005c348861304a60f9c0a8838908e202a41aa42539fb616bc0938021019a005c3488613071211c40a88367098e1b7c2728679014a1c0c6cd8252871300840668f9301a90dce3b583af0baa44841d2435589ca132406a412d815230e2093c127025904fe05583f32362013c0dc412d825a005c09f88db211623821a5c0dd21f90a461488916825b0d2c093c127004203340e7812c8697008439c8017027e0ee41aa8bc3019a049c1a586910a820d6e1f390ae86ab1ce4093813f0c550d2e309866685bb1a442728683224a0294483429589921a446fc424788c2054209fc021019a049c09686912212170c1a789bf07120f9c12384c7053216bc01c412d8c2604fa093c017024e008414a80cd0e72184c1f98fdb0156199c7278691137e130c39686c51a3609846e585d70439049e01080cd0d221ce4309891d052a0fcc05586670d8a183c1b381bd024e04b401c42958c26008439c80cd0d22035426489bf0ccd033e34883e7019e33e48c540cf834e033a06acd73211631b2010c017004100ee34880d5098600ec76a42478346049c0db403b8d22130c27f84e080430fb43b7803b0d3e379c8658c470e06048c01081778d3e432c1f6876f188e379c38181231f3602ac8d88e91021e05dc266843a82ef376c3b282ea82471dbc2038da9052a1d9a05cc2cd086e346a010c3ed0ede1a7c05591b11d22043c010831b08cd013e0878e4c807705dc207876f09960fb4309803b085e0e5402785d5017209dc12340b98e721662027c123081e0e5421783ed08421ce405c82dd09be13741a585ff0066163c2ea859d071a3c2c71b8e6508aa3a5c13b81c11e5a013c7848caa86971ce40d685d50b3a0e346d08f0b1cca382c02682770a0a32aa16ec407081e0fb40de8e91021e17447d84123881e0e542758323085e101c76c876f07da10843a98f9b188e2de420b834b04c209dc1368ba517322c9c5c4808d05ba010446b8b670172058482381c116e20d548e240b9a16e0e4a01dc1770ede132c1f68613087e119c05c803b014a137c26e88c30e72184c2ea859d0a0e09e41ad403b880e1a447ea869707da1dbc233843f06e6103c2108739037a) (ReplayFast.packedGroup 6 0x5dc06740b9819e006406881770171034600c80cf099a01c46b380211ac902e6067869f0032379c3b790cb0e061bf42e885d3024638d405c40cf80e2006450c80cf004213fc50840cf80320e6c15e801880e300643ba807124820ed43e083ed1ae602f62e88cee80e332bc00cc07100320fcc05e8d671566033c5358017149200ec5648a8e819f01c405e8019002e26340688d66817b02f40388019019e02ac00b812d026e25c455b81531b1904de4b88ab71bf504b606780ab025a04dc1038ab71bf6054e3a08f4b042904de0678065025a346c17e813715620d143a087f71196143444892df005e118c264926b155d04de68d82fd02a604dc5238f2f041a23b47418a8c825b328463685c1156e39b40c740bd80e20064067812d00ca2acc53580bd1ace0fcc564412d80e22bdc0388019025a055c554412d819e0cfc0968017033209f414983f31d2617046c98cbf15e235ec244412d867e2fc434f815d03320a2c14784171b520c7c0d18f0f025a346a0ccc3f3122e0f7c10381a7156e31b20aecbf1015634b40fb819902ba08842ce8916833314942958411033d055e0388019019e055c0cc4219802e28ca0ccc94d1a460fcc35d8017151a28d455b82071a360bf40cc8dcb0342450a0cccd230b96130478d8c9d005d055e0388019019e005c0ab8c6d156e081c099415780e200643988017019e055c73185d30ba208a410c82071aa6292c536819904a717342be42198ba2174c731821884532adc10382199b96346a0abc0710032033c387853f147e14d41068ab707ea272410381572111085630e840f0331083674390f2819f02c457f8aab1aca08340668a63019e2a1c00b803b148108360588aff155635941068d1b05fa0ea447683f511c646c4543812121e6005c520420d81622bfc6b28207002e29041d480b106a631dc0908331135a2a1a0c7c13702a717842ee8c0c826f1fdc2ef897681a329240688a8f026e04ce7438132826f0cc410390311032174c2e8901f1b960b3413e8e23078904ce81b8819203e0cc41f9891704fa0f140c9914281a33a4c6b340bd951e00ec050c017149100ee1fb8534803301c450c8a011ae6092c4fe85850e82232c41580d100e235cc1258a1914020064508801713da27f4198858518ee081c32c8a130e82234444f88cb114620ac46490f300961a6c38a85a50e62198450b8bf300761894237841d19ae07a472c821904fa1f9c1df83c50fa60fec94b403b8e3635cc12589fd0b4a17c4300887b142a041465f92650d46242414181330c69006650c801713da35cc12589fd0662184c0328731026e285c01d8a1314da28542c2874111962344448881b10561e5493580190e921d44507802b0a2a1b5c350876707ea116200cc01713da28640328363156e08541068d73049627f419881370076284c12a8a6d142a17d405e80190b0a1d0446588bd0e3a1734505401988c635cc26284c1096a092c4fe83311432169437884470e7a3efc507890d1212232c08288a300321df43c088470ce614f43d387bf0fe2161c2bf854b014204942cc848f0b1a349c0b092a0817b35cc12589fd066204dc01d8a1314da28542e68a070e82232c448926b08c6139c27080a50ba214ba01dca17156e083410a8d73049627f41988d090e3617cc06588d111923efc43d8463088e1e540828a0f121a242442380bd0076285209bc0651ae6092c34b82850ba21b0c50a865b1426027c065853108c6398c2e98f0f077103464fb8433019901c6332818f1a2a280432e8a1301a227dc09b876900e104de391801713da092c4fe83f70662091c219882d10562074413883b1f5e0dbc213812102c604dc4d883b70cc60624129803a80e334540388663142101c668a8a15031e092c32e866501a21c9c2e98071055d04a61d583ce80e3063c68a824b13fa199450b801713da197406889f70e4e03047b585cd2382184c01581290662284c96082070d461c8c3898071076e166c13c814f08c60d24327895502a60d5429887d880e319740c791c11a2a280433280d113ee092c4fe83f714261c4c1148e5d1e023c0c23e80708453005c8f882fb04f608a402b834908e10346509824b13fa005c4f68331142e0e8c3b485cd1eda198c2cd8a112582081c06880838496091c264803b08c611c404183e30d2202a4286813d0d423b52068c24b13fa005c4f683311426285c3b4866314224b0410382150be600ac1d1924d0b9a470450a80d104461a8c1fa841b06f20a041488193078220b441788930f2a25e423b42918ba21b4406b8e391e26399c052806d08f61aac69e4287834a151c8c4424b819e0092114cf1904523c4a094c24b025104b6096815c849b12cc0dc422989323c32111c3a30e561da43b3865d1eda38ec3bf82870b9a32d4126418f9a2a35ca0abc2611a35055668d87bd059904ce0478132827f37044838cc4822705941e440b18e2a39d40aa822923620fcc8a1810f027e024c05587150162088c23686b31dba33fc1eb8c7d23b502c633091b107e6450c087813f0126346c0898e011c8202c4236827700720a3c0c741139a360ba41f99143012646c40878229027e02ac34e82a50e2a069c0d091f50a7e16cc13b815704ea005c33181130b3215ec0b08a0284530fcc8a1809302aa08a468d82e9052206841b984c11b950dce30f802e8523))))) (q (q (q (ReplayFast.packedGroup 6 0xc1c6ba805f017a29ac06680650992298c4b986590d4232f404140bd817a197404140bd801635d400c82a50496293419880a30cc6298a054c00b00be2942041c00b14c901d6005866114c601943328a6a80e7017c556402d80be2aba005c00b005a198c01680730cb22c12039cd67017a0064152824b00be2acc016866116162fcc1838073107e10941fa807518be2c2203ac6610d361cc420f8455050e01d420e8949211245f41c840739ace02f402f8ab3003222843ca837d1c1e10fc584402d803201cc041802d1ace2bfc2b080bc805b199438987690f9e189c02f8019054a02545558d65150e2bf42e68307005a081c10783a31eda4704926859b02c20354417883f084a0fd41fc83fb0fa2088c2e9869102a2132409780a901b203dc07c8c931dd23bac279891320a503565438d6500be2aac00c82a511421e541be8f4115f6143414a402d8032017c5558307206200b440f881b15f6202c3ca883b1e760ad4707842504fa026435083f50271025638987690f9e017c00c8211235a225c410903114fa39245464083802e28fc520807118da02843b480730c4e006415286650746173452380d50056470451d8307071611f45228ee904da020a039c073012a19740504095802e290a039c01900e6084404a860b160a1c4c3b480d1066240c4280881f08c6202c0918e3d1601048e8598e07013206c41d388fe81a30064152860b04962a2204ac019054a025406880250496105436287d11acd034632e8a8e812b00641988e3d0cba359c5368b0880e7025457f400b80e6034432d80190016422c3308af881a301cc00c82a50246092c142800b2116005c02f871b0e7a232c40d882b02562aac543903101a211842c5412b8cc201ca091c0190016422c3308d6480e70064005908b00e61cf43a0871b056617340958d6480e70064005908b00be0a94465881b1056048c3348025026e16940a6807314fa09fc096414d8b4a00641528669004a1ce45468331206240dc13f90d7077e04840c981c902020fd42e885cd03363cbc2cc87d70fe611d40a68f510efe3aaa0a6d2950e9606da039c019054a19a401288d5108623443ca800b21161cc46cf807313a209fc5878659152904de02f8019054a35942e0842f1a7204ae32c860a8247235442188d10f2a232c40380190016422c398805f054a048c6508d650b82364c38a8bf3085e0dc47078f410c0210943a586a10a1a0fd48f28367186209f41f48c1722f21c4404c824c8247232c41580190016422c39882a50b4a092c091812d00e62a3457e8b070256439434d8bf3050e17341f7838d12920fd420e8c130ba642240ac412d91a21e54465882b1036017c53e8ab1206e45c487281c90202066c3ed843d08060b9c16c86d882470064152824b11a21e5446588a31036422c02f827d0256048c53e8aab20620a9c32c86d90d4210dc0ee412b95fa0eb4583412384fa0064183818f06e219f4579400b802e1cc400c82a518da01c4125800b148a0a142e68a470afa1d041b8807304fa19f2005c01700320a94636824b146601c4398827f0016291c03982530e8101ce46588d106e2201c3ca87490e9645e47a080990a1a1e640dc400b802e01cc46588d51146002a039c0170e7a1c6c32d8a42801720c44218019054a31b41258a3304fe1694038807307ea109421383bf07860bfc0e086f7066a19bc33984f5060a002a039c019054a31b41258a3304fe1afc779833d148501c651b805f80be01c400c82a5049601cc27f8017024604ac2e8812d248200845438a6315f61c7c199827f248a1744095882b078a174c0c981f8825b1dbc1f685d3081623ac1ce855b01ae3f240528e8d034a16c472b806b1c9a138a02fc07100320a94125807307da13fc3b78123025a1c04383870f0a7e151c88a81370042102c475805f05f2226209bc019150e2bec57e827f197e2be2096c07300e2006466c8021150e298c53b8afb06661cf413f88cb1056228c1e281930b6a12d433985f915f1048e3b784ff048e1a4426485951f363d543418689139a241a068c0190e361cf446588a31c8a006457d8d551489033e00b8a3080e701cc05083b519b2033c3b88e2900e6005c5228a4714620ccc06880cf003209fc1df882f114201cc6f6865d148503463ba83ed07ea10e2067c07300e20064152824b043102f600c82a504962a3a039c4ff00e62bfc1da807100320a941258a871c522bec13f83ed017a0a2411e40bd803201c4152824b150e1dc457e8e29105e228457d827f1bda025632e8af880e70fb4038807318860064152824b151e02546f88b08812b02f40388019054a01cc123859500e20fb46218075012a05341754075829a01d204ac071012a174c09740bd87da01c40398c4300320a941258a8f1be2065c58440738032084403882a500e6092c3488a8f11de2c2205cc019054a110a039c74900e20fb41da87c1249a02f2038c019054a005c63680710d221a5c34d80731b263e042e08d65042202e46b3865d042e182a05cd08b003101c600b8c6d003201c46b380b90c1619648458d648173005c63680711ace00646aa84ff1ac901c61f68c428033005c03880b91ace006406784cd1aca02ac34f8c6d187a2ada05cc0b9019e006416080d1002e0e74475815501561a7c1f68321062a450c72781a106e613044c940d18032) (ReplayFast.packedGroup 6 0x20475e40078abe053475b400180be3aec02d8d2101523ad400084ed026d000603a8ebd000e31d4725805f1d76178c01a80d9000243c491640018002152c0548eb51c96001c63a805f1d7602ec5cc8003007e01046bc8e81015a3adc2a18deb0ae615ac2a040ad8002152c725800718ea01d475e803501b215c46f581c31245000603a8ebd000e31d402d8d211c9605d402f8ebb0bc603c47568067006a036405a8eb709de02b475f82db0daa14847ee886d000200fc4308d79038206b471840ad80ea3af40038c751c9605d401a905d00be3aec02d8d2100ea3af40038c751c9605d42f180f11d5a03643d087e30eca02b475940b581523ad4061915e815301d475e800718ea016c6908e4b02ea017c75d85e301e23ab401a829b0f421e943f188770a423afc06880b506ea108c054405b80b6392a09cc4ed1d71016e0038c75007a01d475e8035245a1e743d4805a800f03bc690805f1d7604e475a80071d6e01d475e8e4b0bc603d4756803501b22f9c3d687b10fc621dc28d9073016a3afc7fb816b035215c46f54139800e3adc0618b99089e1254247400780be3aec2778e4b01de348403a8ebd006a02fc3c2887110de40343d489a31af20354003847f0a9615346f581791b8d0356077805b1a4101d606a8eb7027234840a8805f1d7603d4756803502ae3afc839886f0f5201d20abc06d00be3aec27780a91c9603d475680890c5a1e9c03a41558ad211aa05cc0b91d7d054609c8d2118ea00d406c8151110d054e2a588b882a300f480340199a4231d402f8ebb09de00d406c801910e2146c02f85e11d7504e601a80ef18ea392c038905d00be3aec06a8eb709de00d406c879b0f4a21dc09c851c829b152c2b185431bd504e606a8e4b01e23ab402f8ebb1d6e13bc03680350daa3afc09680a8826f135475c412d87ea108c316843512ad04ae0138eb302471d9475f40719c9601c463a40d581862e642af84732381006601e8077006a017c75d80bf01762e64806879f111a48b40b0864702de006475e8d79021a371c2a587370aba22e46ca8eb508820f4429640d1806a017c75d80d90a3501a60348dea806b017c75d80351d7a12ac63a80f51d5a127c75b84a51d6a02dc75f82db09e2392c2f180ef1a42022436a80d9228a37ac03481c30a2d00d6068922f1d7e017c75d84f101a2036406180bf120642942af8eb51d72123c253808f006a31d407a80ef2552392c7568d211bd601d416d806903861e42068c05f1d7603642688eb701ea03bc03684ef1d5a3484725808900ea1ea405c8ebf05b6033e82580bd8382070c7188deb030215b205cc0f51d5a01b402f8ebb09de392c0778d21011201d43d3862d01531d947594075a07209cc740405f81e603dc6908c7500ea017a050c4a909463ad404ac0b71d6d01d607b807398ea392c05f816102ea191c0b78ebd1af2158c6e3407182c2191c0b785631cc235e202fd11f0f3a1ea407b8c7501e6348401e805b81b2027200cce4b18ea191c0b790b51af1002e00c807100161994016c017148d002e005836300be016c06680a0803301c4005836300be016c066801901522c1a00cc02d00ea01cc038801900b6002c1b1805f019a10b4416881d1a0a025457e402d80ea002c039833300be016c00c802d1c7a2aaa054c665161102563328afe80eb1984038800b06c6017c02d80cd0cc62c2a039c07100320a9402d802500160d8c02f80cd151a2a3c039865f150d01ce0058019054a016c0128071151a1a5c1b1805f019a2a3c62983f114660cbc71e80b880e30064152805b004a01c410c801900be0a9402d802500e2002c1b180cd151e198c005832f00320a9402d802500e202e471e8a8680e3002c1b1805f00b6033400c833300e201d40168ab304fe01cc1df83f50fa21a8404a8aab1116341204ac05f00160d8c02d80cd00ea020e3318ab280e7006402d8075005a09fc02f800b06c603345598071105a20bc40e88a11a0a37b4555865700e501d6038801900b6002c1b1805f019a0c1c1fb903d1b1e09fc57d8663161101c603a801700e101d6005805b00320c1c81e827f06d5016e0418663012a016c2e68019054a092c142800b0af602a45858075151d02a604a808300b60064152824b099243d413e84370d420a14005871f1a92227454640958106016c00c82a50d22092c26484370d42017c14285cd00160d8c5588663156615ec6e288d10f2a1b5c28684e50ba60294118408380b629b4348800b06c6017c00c8083012a0ccc03a8073155601940518ab300e21da449a409580b629b400c82a504960a14348800b06c603445438065151e1da404a89351465020e00c82a500b6092c142869100160d8c02f8a8d15622bf42198065105a2c2c40e87691a0a24d4523405b8d22002c1b1805f0032328402d8d2307ee020c6b280651ace1da449a8c6d1b1e19942e040838016017c650805b1a460fdc00c82a501060a3479985c10d4210bc6e784248107016c691805f1942002c00c827d0105016e02f800b06c6271c6b380651aca02a402d8f328153017c00c82a507ce002c1b189c71ace01946b28da70b8210bc38f86a10ec5016e14c8d9d0c02220c38a83e706ce016c1f4803923761d644c481b680b7016c2b74083a07a0c1c33085c080eb0c1c1fb88290865002e00580cf003202a4005807514d2)) (q (ReplayFast.packedGroup 6 0x3ae2039c18121fd016676190650731014e75d8e4b01d6000c6bc8eb5009a265200cc0432459000e029800b0bd6003400c8eb500a63aec0018d211c9606b471881c10016176c07581e10fc21e7c7618c75000222da029c0031a4206cc0058b99037500660018d2109b6000c6908e4b035a38c40e0800b0bb6003475d80eb03c21f843cf8053003231d4268905c80333aec0298eb709de392c00585db001a03ac00080751d7a127c00c40538006348402c844f1b5e196484f403589aa04e428d40038016026404a8eb5000631d472580731c62024c08780811d76014c01a84d109561d242278ebd0c9e08dc726859308b502060398e31035e025475a800b173213647b340739c96000c63a803d01b6002c2ed800d21f6098a01ac5ef12061342001ce4b00063aec00580951d6a02a400080751d7a02642ed800d0bde1d2c0dc80731d6e127c27780198032001c6f54019838614242a680810fb9000e00580951d6a02a42ed800d006a37ac72585090fc21f2c0018eb7089e01cc03880188007025475a80351bd6003400585db0152392c28487df0f521f843e581c3000201d475e854d028e000c04e4095812a02a606e8e4a812b002c04a8deb009202a204ac0951d7a04340be904e812b02e46f58095000e31d204ac049001a12a404a40a98bb6003405440b9809247dc00585db001a1f8c05ac5091c9502a672590fb0a11025644680db200d020642787c708fe00540a3405381d6003401e9128800f04340298179000d01d60c2810880e7018484f844f0d3606b432c8c3480e3152c8764069a5a21e7202fc5391d5901562228468806b05e47e6401983b638c2006ce4b003237ac0b081631af2003463a80530002021a00cc00d18ea058400080191af205c475e8fdf209d00660068c7502c2043400b8ff4801b01dc0ba80711d79001e00b81348003003402f8019000203bc4b48fc480030064718800d1d6a00040038e4b00b600d402f8ebb01b231d4039829b008626843cd87a11e1234843e987e301e2078475685db0846089c75985a5073e066c0838dea8033003475a805f1d76006463a8073134202946904019801a3ad400080071c96016c3868709006a017c75d80d9017e2e6407a80ef1d5a34840248be7012a1eb43d787b10fc6205c43b90731d7e1d94759842305b2078c0ef830f02c2144c66680691f29003600080071c96016c01a805f1d7603640068c7501ea03bc7568d210112006475e89031d6e01b427780751af206d4022809501361e9c09688611d660b6c09140198032003463a8001000e392c02d805f1d763fdc3f288770102015422787851d6d020602f8ebb0032392c000800700b63fdc3ef87a9001a035463a405b838a070c759839f1bd501560778d2100021c2438780bb1732011c0228e811af2044402a40199c96001c000870d0e1202fc5cc816102d633346f5400d9c96001c02f8ebb018602a46f5800d1d7a00648af8eb6803315342a1400d9c9602a46f581c300ee01cc033800100be3aec06c89031d6e13bc00c80f11d5a016c3cf8c031d520804040808f01163ae4718811b0019020603b8e4b12063adc00c80f11d5a019c0548deb0386017c75d84ef00e6016c3cf812b00ee392c4818eb7003203c4756805f1d7613bc03980670c5a1e6c04040a980ee01cc0338e4b000e000401a805f1d76036405f839f022e45f40af8eb3068202a46bc8191007e240c03d8eb70f3613bc00c80f1001a3ab4056ceb9011e18b2054c001000e045c1cf8eb322fa392c0be8ebd038a017c5748eba812b000438687090e1e03045cc82a5055202b2003c05f1d76152c0038eb5012a02d463a8ec30f361e8442787c70fc622e475b855f0ae23af46f580a91d66072c72585e317f902d604a80071d6a017c75d80d901de02d46908e4b1d6e157c2b88ebd1bd6178c05c840d0f5902e602f8be71d75025604a8e4b016a3adc2af85711d7a05ac6f540b5800e3ad40778d210092017c75d854b117221443d480d4812b152c0038eb500be3aec63a80951d6e010c1bf40958abe15c431c400780be3aec00384f109de025475f40ad99e23aa2040cc7500b700d482e40078a96000402f8ebb017e001c0568ebd0abe158c75b8deb010202d463a8c091efa016a05ac0811d6e00d406c80f51d5a392c0e1801105b602e2040c00100e2020472540ad800e02d463a80ad02ea392a05ac57900021c24387803500be3aec07a8ead1c96178c05a8577089e36bc31387650d6a3afa05ac0ef1a4203d475680570a960004384870f006a017c75d80bb17320e0c08b85710a763adc0bc8d79008a437475c84511ada01541008381058e17ac50440ad800e152c000805f1d7602fc63a8e4b015a37ac1c181170ae23adc60487e31fee07047189299068502b6725803501523df43d0905c8153152c00081db17f638c202dc1db23be38c2003ce4b1d66152c000803501b207140038c7501ea015c756843505b2016c75e855f0ac63adc6f580110103058c6bc8075802e0444112405b800e31d407a8ead08460b640e2805b1a4202242a58001006a017c75d80bf0176178c03a816102e205ac6bc8deb0ae242d475b8c1700da110419c40758112254c2dd4007838a016c690803500be3aec01e80071d7a178c91687a10fc62ff202dc05f1d7603bc0788c751d5a392c21181c5000e) (q (ReplayFast.packedGroup 6 0x13f42f3852f0da600e493180bd0dd61b847568ebf01d20b6c82587bb10c61ea440b84b9134619a49308d2121b60afc46380251faa3aca01cc4fd0bce000429780111d72009c75b844909e6000c6bc84db1a42268c3d38845097200e40688108807300445cc86eb0dc2436c02f926100c6188c15d81f4805f000c6bc800d012e00bc63a803f01c601ec3ce87a90072136c0564039801a000c6bc802f18ea00fc071807b0f4a21dc3cd87d30f8e004475c80271d6e13cc036808f1d76005469080391bd603fc0e1814510c201d40e881d71c623acc200909a8073025c00a8d2100ba024475d80531582009c75b80111d7213cc224800d000635e40178c75007e038c03d879b109e120439087a510ee01b42bc808f00022e640ea80750382016c0e28e311d6604548e28cf3070a3afc2298629007207a43be8103020a22042aa40758122004475c84f30892213c240806d011e000443082d301ae142c75f86a90a3900be029809d00ea027400a8d211d7603ac04b80bd00a6004475c80271d6e13cc036808f005e38c40e880a90a163afc06a82db0f6502a604880eb00223ae422484f300da023c00085d901ae169416987b4805f0004084818109be064c75d807700223ae422484f300da023c001802f036e0f9c05a8ebf0152337416982e104063aa205ac0031af237ac07f8001173211e47598c191d521d8417a89070bfa217c2e989ca8153004475c806d011e3afc2c7891b1d5902760008097021206040088eb909b602ec690409780223ae40138eb7089213cc75a809d090202a405a809701c603a475686810b1d025e05a84fd00223ae40138eb709e611240298eb5012e1f7c3e4879d000635e4026806d011e0034000807b18ea02f482582d3019e37ac07f814501b6024416783fd1d65036e00080b509fa0044054924e819f07540c09272816b004475c80271d6e13cc2248eb5012e21bc3ce809d090201b4047800d1d760a6c0758fa118ea033c3698627000635e402680111d720b4c3548ebf0a161b44334802b0c2641ea054ceb500223ae40138eb709e6000c6bc800d0bb6179c75d80eb00b2146c63a886f10e61ea43f189a31a424a840c085091bd502760088eb9004e3adc2248851012f21240018d79009a0552029c0271d6e004475c80031af2152c2b1829f013a37aa013c001004e157c02991c30cba01462af8598804f141c2f3852f0cb6470a008c0111a42392c00a80b5004d00460088eb7214a009a008c0031c96004471881c10116140c2698ebb00a2025c006800125be06dc1f380a905a6035c0eb8eb305ce0b7c75f867f1ea102a6277806d01d617847f640118a06134c75d80511d6a12642778e4b01d6135c0138097001a00045cc81d101ae0b4c0d887530bd2062c2a585631bd6070c008409d9efe3b1a028c4d501b63482013c0a91a42135475a8e4b000635e475e80511c62040400691eb0f8607041c78ebb004e075404e405181c23aec75e80a91a42135475a80031af201340288deb1c96178c55c405183a216c428180a91a42025c0018001022a06ac0288c1d1b660cfc2088d9080a302a46908e4b036216c40d581150a06135475a81d10002025c06b80e11d763af402884d701de205414b83e919e617da077c4a5000635e4026844108ae11a475b884b10e21e12070c0a909a63482054c0031af2003404c8e4b015238c407088e71bd503862d88f648153392c00a8ebd013a075401387c30151009e3f0802681b7133c00a40d584ee3ab2059ce81055a02cc75640d1830202ea059c0031af20114006827712ce31d200ac0db04e6036c74080031af203540808e31012603fc6f580151d760384022800d000209dc0848ead03020ab481c8ebd1c961ebc2f18c1f20aa205c0598eb3061a33cc06840db98ea000c6bc8ebb01c2011400690e681ab3aec07080031af201140068bf481a31b5475f40159d76000c6bc8045001a3ad44d08be718ea1eac80687c3002a129475e80d10249005675d8eb5001a000c00a8d7881a3000c6bc80ff020237ac7188181133238540a98eb6802b2f9c3d587c301c247ac00a8574817f196c8d1405f98ea3a04006805e8177000c6bc800d1bd6070c05c854b134607c43d385db108a16dc45d8eb71ec2196c81f40b9800635e47638c270f9102d626784d3016a3ad469087ab0f5a1f2c3f180bb017238c205dc0031af2003408082630b6e09ba05cc0031af207442d882b70a96158c7638dea8153000c6bc8101001a47ac05440b5800635e426980ad93463482013c0011cb613e40018d790fae426c0138ead1bfe0bb41de4027800635e408081c10fae066c2d280011cb602b475f800d012a3acc17980271d6e115c7c491e70c0e44da013c1c1011601b427b8026815b003417782fb1d5a0254759409d800635e404e8c7501c605cc054c4cf1d6902760018579031a37ac6bc8101001a3f3475a91eb0f7e1f1c82f81db1d6e152c8c9409581d2423a040c00d20aa108c69081e509aa02b43ee40759d7609dc13980531d6e01d42ed80010eca3acc04085c9120d020675680ed1d0213bc0368ea903da0a9c28d808d05b221bc43a886d2026205c430904307f60c2a03acead1d763afc36a8acd0eee39da029c053089e43b2039c00d03aa02d46f540538b9217ac75a85db1d76003428380531bd601cc63a8059214a) (ReplayFast.packedGroup 6 0x253a05cc8a3011a37b405c40bd930202cc010869112f61c54795800a817733644ae40b98cb225fa05ac017124902ce4c5800b0e261dcc73a801701660f9c492808b011a24344a281ff0422198c4bd40b399361dcc492890d0d2246144c0897b0112023445440af802e28da056c5a315aa2f0a054c697206502864dd9037138102765ab8752810f0ed4043409b88e201746884097a06e3ebc4fa409582c2050423e858302b6387c7d28db68127163431984a909463b02043c789001501ee00585bf00f620e4005857924ee081412080b110fa2a643b684ff07ce17bc22e85370a1a0c1c62f8efb0e3a196456d407b8e7216ac309801700f6021c2c0802a810f28ec8458a0a80f712f4398800b0b921db400b8e7500f6118c6b4871d147601fc4e7407b8eda074c05583f30d3e2dfc76e8019097e04fc03d928281031b0406b876705da1bb203dc41919bd000e0018dcc80eb455c2184073806e0d9c6da40718e3e23da037ce8f136101a60b082e480c707ac121405f8ed21c9c1d2405b825e3cca02ccf3b015e383a02ace19211a385a029c3e10041013623e817a808b180c312403582fa35fa018c7530e060f62017c5270015009e34a871516b500969508504804716fc00540198a523f1200ac6c30ed61a5c37680312529004638d81310c6d003601b8023047100263ea88250859000e65c8c4a8003392c0088eb9000635e40128ebd001213cc27a8eb71d7e00040068c75007e48b43cd87c7002a3ad48a2844f1bd601c47634015804a004475c800909e63adc27a8ebf00023af40018d79001a31d401f922d0f3a212402a400d804a004475c800909e63adc27a8ebf001a15c40d4400d800635e40068deb031a03fc95089751a41000675e80030002028463a81a9079a15c4011818d010d00260128ebd00123afc00c80a118ea00bc75d8015004e3482017c0091d7e009475e8019014231d4029802f1d6607140088eb9011e000c00080351d6a3f340c681d5228a241c75b8ea905be01b43dd881704e609dc740862f1d5900d60048ebf004a3af400c80a118ea00bc24d8eb700b206a4690854b0ae202e46f5401980123afc0178eb3038a009475e80111d72023c0018d790002011463a803f01c648b401a879d0f420b7c3d487e3120e006403981d11a42178c7188ebb02e6136c75a4045805e3acc029896b008a0b6406a404580123afc0178eb3004a3af40e280111d72023c43087dd001a3fb404a8ff70bb63ab43408eba803307140018d79001a0054165809503be0a947568421003500260178eb3038a009475e80111d72023c0018d79001a1a8417380091d6a0064690804501ba0054026803518ea3f340c691451d6e01b42248cdd22c2163c3ee80951d5900d60338034809b000c6bc80191a4203740048eb5005e3acc17381c5004a3af40088eb9011e013463a80670946404475b887f228a37aa026c0191a42000c6bc80dd00123ad40178eb305ce071401280111d72023c0008057010e06348a28eb700da412c3d4827301660b2a00cc0091d6a009475e801900b631d4013804c80b712ac0264019805e3acc17381c5004a3af40088eb9011e000c6bc801918ea019c01f80e3006b3f2c916401980123ad40178eb305ce009475e800300323adc0368035009b136c75d403580223ae404780eb0bc600d48244019a28a050a004c02f1d660b9c0e280251d7a004475c808f000635e4006801918ea0134004806d1d6e25d402c8d20809b004475c808f004a3af40178eb3038a0b9c00c8c75000635e4026849b1d6e016469080dd184e412a02cceb3004a3af400192a104ee241475684350ae243dc211865d033901360088eb9011e009475e802f1d660714173801918ea0134029c0e901a901360088eb9011e07141738445000635e40269011109611a200cc0670952038c7e58018805f009475e80111d72000c6bc80531d6a0134222802f18ea12a40348018805f000c6bc800d000200bc75f847919e634840498975020238c2017c00300a6075c000802f09fa370402c9237199501660088eb91d5219ac75a8ead04e63a048e6880310d6003a029c02f00a631d40eb800109fa3704754827304ee3a04756812303da004475c80031af219ac5f784db1a41014e0eb8001005e13f46e08ea9004a3af40088eb9011e000c6bc800d01c6014c25180a11d6e3afc215914505c2152c6a88dea80a7038c0018d79007e075c000802f09fa370475480251d7a48b43ce87a909b6348404d90c7055609b4756402f804a3af40088eb9000635e40068ebb002a03ac2f18d21005e31d401f8059095648b475a87a5006b21dc01a402f84ee009400a8d211d7603ac75e85e3004e00bc75b8001012233cc75f80111d723ab436a806f159a4034332829f0a9648a42bd402f800202446798ebf03ae004475c850700a6035c6e082d305da3aa475685210daa21d41b088891d6a1ac42279100804f3af400184a5093e4a8475a8eb7228a0632012c0111d72023c0018d79001a009c75b806d09e600bc0128ebb002a134407584991a4202f475a92a104ee09cc0c08ead1d0237ac07f805b1d6611e475f82db0daa250c23e8ed280b703ac0088eb9011e020428a803880a70044000847903ae37049304039918e18b44074025805e004475c80271d6e1124279806d011e000c6bc80011732)))) (q (q (ReplayFast.packedGroup 6 0x12c40b2855680971cf446488231196206c08289ed10fa27f47d78d491de2012c13441058e7a235442188c91f4e23443ca88cb1056357c1628f410a6e28cc5418a8114fe14642a7820f0a6611f44ca855681ff29945448d5f142501664f68059148d02c605880eb80161db437e8e750e4e1cb40758b05001616fc576873114d61cbc570801714922bfc2f98c631032342a075c7310e5e0194120800b0e62026c03286fd019a159c00b8a4114c6045c38c873f1992232c46a882b108603ac1f38a8681d70fdc6af8535142102be61591db12b5028e07f80ea8137132c00540839ac6026a02fc76f0ece0ca471940158dd61b8400a4011802e004402f8aaa802328dc0878ab1010602bc559807b11a21e54465881b01460414231813b0022081c8188a7c820b028c0558083015e2acc03d88cb1056224430e926b040e2abc48b825f04fa29f471191708023043c5588083015e2acc03d88d10f2a232c44880a300222ab496f813b0a1a081c36b89ab022102be008865d1559028e0088aad0cba017c5558a011566422c057405f8d3200460878ab100be280405186a100222aac3518aaf1e66180434780830e621c544af8105023a10dc20e871100161db42e18c8f1396093a051c11515661c6c04181151566005c51b873100222aac38a895f014617c437b85f9155e1a3c0588a01020a3efc312800b024210743b683db0e22029430884b30369045600886631555028e5518857005a2a9202fc01101622aaa008c08306c6043c55885f3002e28dc02f8ab300f6354c84588d10f2a028c00886d90dae03b422582d71fe1028e00b8a37021e2ac4041805f1566422c500807b11921c6c2f986a3155e0e2453e8ef7001616fc2e18cda80bf005c51b8083021e2ac402f86a10d461f44557841514fa0cc40518a011ff6002a02fc017146e043c31380830236017c20a8a01022a028c1a6823b0de608aa08dc017146e29f419880a31a2a280208ac76901061cc404183a324da0e1c49881d50ac61e34005408394a2020c55581171566002c3b987130cf229f41998115155a005c68a8a3701462802041c083022f019455580b1015e033439c80651556043c5288aa31562045455687230c02045c3b186a100160bac2e18aa5033a336c23e8552822f03340328aab021e29445518ab1022a2ab41ab8207023a280410487230e7a232c40d8faf00960cbc4688795105623244ac830106120ab415381170a22002c3b685bf154e367453e83c50b5206542fd8ef6822f180434884bb0dae1a844b98f3309aa133c79e8d250c62351208ac65d156619640328aaa82231a847738aae821f002c2498661021e1994559410f802e0e5c555404d8a960132086c2551a1a385486c407b8e8200b403d810d021e0d7420a81fc821f1cf4016871b0e3a2b6a086c741005a0aca084c429084a0ad40e2834a820f34045264105854a1cc430088830e2a087c138825d024e216c11740398dfe1c542c44023804600e2081c0231fd904060118c9881fb008c6bb40f58046052a078c0230c5903be011922281d7008c4a140e980460ae2071c023202103860118f7a81b7008c7e740d58046235a045c08b178503466148bec819f171c09f40218cca0082061c5e7001502f63908408810b1d0c158402195d6008468a8017147a02f450640219a2a2a9c3098017147a2834010865d010a2b9c2b08a828043005c51e802107aa2a0a05ec307069a151441d8ce681770f943b68731082a0e2418892950b8e1dfa05cc0c10186248205ac0fd1e7502ce1f38c9a811f008c1838dbd1e820b143fd88ed01d61444109408d85520ab4744408b80fe2d5a044c7470e9e10ec85e40538c7e199a027d02706b22952018cc5918150086572802115da0ed4198865d15ce028c506803106360fac96082070d3e29e2018c0870b2e002a013c75109be25a402781bc804702cc01188cb0e7a1c6c4bf8659004e02cc01188cb0e7a1c7400b802d1322422c4944027921a02cc01188cb00621cf438d897f004e0e2401681fc8063008c46580b3190e24ca011c023004e0224046801700a60a4c05582cd04ea34a2011c023100e0224046803112f5008e48688070046022404691790cc22612018c90d11fe02d2013c031130245b445288cd004d00c6045803112fe009c46588a3100e02cc0118089011a023c8bc8cbf01622462047c661011e02344d385f90ce5022e018897f004e232c451882b002e02cc0118421019a023c046899d011632fc2fc8415133e3b9433a4031804e232c41580b30046108406680170cb226740458415114619c43508d070015009e00580b30e82170c03d40238166008c39e80b30e3625fc011895d004e1d04016907d00f500b62e1800a804f02cc38f893280472574465882b0046009c01688cb002e00c4029408b925a24aa029c82b128a244c4924031816625ec52d8020805b02cc4cf805312a2244c01640278062009c4c240318062005c465882b1226198452340318cc22542011c8cb1056257405980bb004202e401184cd0ede005c15288fb07d626744958913129e101c14980308047228c047808d0ce637b433886f50dee25fc35088851056022c047808d0ede1cb43b383f5080e16b41e38023129502e605980211196228c415808b011a02f46f6867112fe1a8405c893d122a0b8c3b7872d11e2) (ReplayFast.packedGroup 6 0xac0188041008e02c4006801b02c2060c0be826b0c2e00d45de849d178e2ebc5e98b7b038a040201ac74f0c3500c602380b1001a1c5c5c5802b013e2e3c24e8b8d099e136c5c88b3d09e602b45b1803516a200c45ba40ad80362e1c16c87150e2e072c1b486af0eae2d4204fc01b170e0394322826b170a014c5b1850f02d22dd2029c71303064772023c0530162189c006801b005601dc0238b33013b2ed45ec849d17a2136c5a68bc3068e09945d040478056003400d807b164a2ca459682d900da126c59584cf09b62cbc58a84f3008e037c1568f95038a2c7203dc02b00361d3c389874d0952128c5e68bb109b60b445a482ad0792058408f4077963e2e3c2518b9480e7006c59284a9175d01ae5a983470009014e05886fd0e8e18fc3b3404382c2006c0c38183162e2d545a98b59118a2d3a006c27104ba010c5dd8b2700ce006c5d580e50e2a1c5c00082d7131e358c5de84cf00e200345df803d054a13cc1e48f9516f207646074043964e010c3898053005612a45e180598abe179c2cc40538e2a1bfc37e871319d5010e0198b27177a127401540338e2a1c4c029401b80d6006c019874d07263edc7ba8edd003600cc3a68f7507263edc2708f5d0e2a1c5c0068042803709d45de8275005612845e0802b093a09d403b801b00b20f24038cbbb09b62d0a02cc03302c2016200dc26d054a00cc038827700363d747ba842b207e189c0218b1f16562cbc13081a916422cd403992a7164633843f840438066006c215804300661c4c13a86eb0352156403d81610f2e3a2a03dc5db16f203e437e874703ce10848a087668087010c0208b8c803702743a782750dd6185404f801a80e301c413a8bc080e309dc038816100561c54389827504c202e403d8666813f0ddc340409d8e2a1d3400e409b80962772038c0330e2609d413b804b13ba016602c807080d709d40354059964e2de43a787470e9a1c5c02c816f039a152404e407196f21d3c3a3874d164e01640b78dc7013901ae13b8b2680b302bc5b3403384c209dc02c8317013600ac03580c901a61234019827500e101ae02c8395013600ac13b806b00b2031405681610766027c63280bb178102b6062827700b20c8c18b874f0e8e02b42ed826d04ea2e24593843916f244bc26340ad8e2609d405640c780fe2d42035c32500b3026c32d809b0e8e0164063824504c201ac07c803322821b3a035c275178201ac0b0809b005609dc1308275017709b405cc627164e00045c480e7094241645de879b0c7e3fbc9538bc480d709d438985c301590166189831d041609b402c40338dfe1bf403580328137026c058c7150e26199a057cb2702d22de204fc74f0b26104a04dc27700f5001e2a580070aca022a03dc2750e9a2c9c3758bc10056129c2508bbb177a468c7db84e480e32c9c032cbc109422ef202cc74f0e9a0924063402b8056198c567804b8016012c03280eb0e720162032c04b0eda1ccc075809b0e7202c40e7866680b3016402580eb00ca170c05d406581d61db402587330e720fcc7ed85bf0b9202e411a866680b30e841f98fdb0b921db439985bf0cce2cdc66984048097170c04f804b01d6026c00b927f00f602c408b8a8d00ca29a450b8071105a20f46af80588097027c05780650c2601ec04d8117002e02c433480eb0eda16fc2ed808f0e7a016446588c906e20414415882313ee012c37440af80f61c7438f8a5c813f01ec058809f00cb01ec075876d0136023c00b8117015e1c740328a1121262bf2032c07b00c902be5058a3b21162b6204fc7150d1e0d6a03dc08f013e0f9c3b6833f1906105419b876712c21a846cc81930b8601ec4688795119622142e480eb0b7e02bc36b850d019628346b885ad021a12d416e8898819702bc03d876d0136041a057c0ff013e0f9c075876d142e46148458afc813f03ac2df80cb01fe02bc0858a1715d601ec465882b151a2c1c19890d70b52196404f8b02821701ec2df809b0216283404d807b019603fc057810502160cc450a810f0cb2284a087c07b1196228c04f85a724c9042e3b68107811e0dc400841058eda023c4fe837114f902be06587390d361c542e485bf011e180444183db0a52029400c85c30bd610742cf80af0215032e03d80eb0eda026c04780ff0196004457e8371142103fe03d80eb0eda026c00b8a47011e005c1ff8010819701ec46588c90b7e0d344fe8a0d019628542fa85c3141635c438e8ef68197243c1ed86910032170c23181fd0196284a075c08f01fe171c058912101d503fe91d86c30b92171c06b86c30b9216fc1d8831881d71a443b686b90a4e02a42e48327010102c604d80cc811f002c2df80170e4e1cc4396872f0e3203ac330808f160a361c5248ae114d62c2c19780b1161217e445e889b12f22b3a058c00b01d61984393808f161602c450c873114d61c1437e868f1e5600441ad8307151e40f41fb827d084a4794310883e80b31cf446588d1100e206c3ca8058811f005c058809b001603ac3308731022e03343b685bf0bb61cb439787190dfa1cf446588d1100e206c3ca8611011e016602c9031020d023e39e88d51086232c41586690c26081c08e846301fe023c5348a171abe2a32047c73d11aa210c4648fa711a21e54465881b009624bc5268a5d1462297c4fb8a59206e160423e8533011e)) (q (ReplayFast.packedGroup 6 0x8c3708be317be13d401a857116de0b6c5e18271172a03545c14035800a196c8e040238e26014200fc00500361d1c3a686ed245e2f8200ac02b000a1b4c00d8713002a011c00f84a7093a2f5c5d885e70dc216645ed856305b62dac0118b8f10a62d242698bd509ea03545be4023893a09c45de401f8056011c002801b0e2600d45d78bcd0bce039437085990b462f4c2a5856302c20b6c27b8b691d322dcc5b4801b175e00143708bd305b6007c5c680d516f5007e5b480050dc2058429584fd003e2d1c0d68de4803f006c5d78bd305b61c54381874f0e9a1c5c04c83c90d5e139c15281cb0b62007c5e3841902fd005600d87150e261c5c00a8bd91762008c2f384db0b462d240b083c9054a0ab435e8b8e8047006c5d887150e9a00743898bd7004616642d1854b0ac605845b5804117aa13b40218b9d01d2070c5be404384ca2ef2020c00500361d1c3a686ed00561c540204023800a006c3a3874d0dda1c5400e802b00462f54020c45109aa358c07d804119e602b2011cb7d0bb62f5c002801b0e8e1d343768bb101ca1c5400e80670da612d42768f6f0d6e21bc436844110c603c425b84b917921694334831919e5005638a88df0e9a0074033802b000a006c3a384a1002a010c29380a91702013c35b8bdd006e110427980231726014c0b08169209e2db2011c0371702006c5d980050da61c5438b8f9d014e008c6798bca80a72e0400d8bb306da019c00286d3210a008c3cd87a31796211440b8cf305f612e424b80a70cd20a745d3404f9702006c5d9871508a213543278d6301f62d7c5c98cf302de120c5e540438e2a1d3400e802b0942005438985990b46158c0278b6d0056128400d80050e8e1d34376801b06da05840218b9f0a1e1d945e5404f89b6001429584fd0e261c543a6801d11be00ac25080150b321c0c3a786e105e2173420c817f037100565f080050dc22f8c29584fd0dfa1c0c3a787470e26012c02f80150ece1064226865b174218c458240479ce60d7a01fc2ad022500d65e68bcf09422caa018c2d7006a2c82009c01b06da03b45924005800a00aa006c04b161500160098031001a006c38a86fd0e2600145988b2101da0b5c01f8b2b008e09ec58f866703d6189c86f83470ff23f6458a88591f6e13545968039165e13bc24f8449090e2ccc2a5859f0eca060c59480f51631011e002909c807f001484e800d000a2cc424c8b2d0e2a1c4c333863f166a13c431384a51666004c07680311642006c13d8b1f00a6011c0774005802600c4006801b0e2a1c4c1b68005173e00fc5e781f3093a2f845eb86670c4e2f04138805317262db48838fef0f3641640b48b80807f0034002803f17ae128c5f0804f04e22f02027c7150e2600343338627007e2f5c0188b9f00360db40098b93220e0d1c3fc8fef169621643cd84d520b22f740b0844909e6167c2a58486807f1c540068031173e004c3a6844f1f6e358c61a8b4b1726189c1a34005802600c425384a1000a2e6c5ce8fb7131e02dc59f8b8517460b6c8f940058942129c00282711776263c5de4005802612ac253800d0e2a1c4c333800500822e344818b94800b189c25084ab094e006c1b68713220e1fc47f787a90f3641640b0800504362f442af859e800b058438a87130e2e12b481c800516ba2f640b2859f0ac62daa002c1610e2e1c54256874d1f6e0e4c0028b4d0aca059459c40138062003400d87150e262ecc5928b9706da004c3cd8fef0056129c2508baf1762263c05b8667170e4444801401380361c5400990a9110e01f482d8b87168200fc0b08b55175602ac02740138036004c5d787150e9a12ac2508bb51762113c7db864f07262d541bd856502ca2d92023cb1903862c72021c265178100c60588035001a19141328030808317145c9403180ca00aa007c67f03f50036018800d00361c54389802b0186199c3138041164a2ccc58f80431656126c596863f0c8a2cd45909107068e1fc458a8863012203cc2698b2f001e2c8c17982ce80872c7c00d8b250e2a1d3426d801d162a002c81c85230a521eac0eb87f301ae441c17b8b2080831c54389800d0186199c313802b008213ec0218b9509522e348af90e30a96018406340438e2a1c4c00680c30036199c31380410c8a18fc27d80310086011c8af90e31f6e152c030807f00d62d52023c02b0062030c38a8713001a199c31380410c7e191402184a9001601cc5cd91071fde1e6c842804b0b86160c570404389f6019c00d8bb517c62e8407282db00c60d1c3f887f3169a218c07984d31f6e2f7c5e8800f09ea2ea407181bf1b810106015801b00ee01ec04e4031808e00c40068b1f1652006c59280b10c4e2c740e2803516420d1c07e8b1509d603cc0a4403584ca2c9a018c031008e02c4313800d006a02242f387130b46166403481890a9609940218f6b0082006c06c80f300f21e6c3ce87c71fde1ea404f8bad1bde2d9204fd10720722cfa044c12100361bf4381809f0c8a09ac1c880430111027e00d802b013e05840c38617015e12745de40af803602e45d880af179902e600d80b9175a2ddc5db8b6509ee0b9c06a40b980ce42143cd80af178e2dec5e984f701e102be26d90850f3a1ea40209039168a453459d409f8e26027a056c01b17622f245be9055169100d60238713006a027e2f385a2806b) (q (ReplayFast.packedGroup 6 0x12c570402780962922012c04b14d5007e0258a18803b012c54740198096261a00ac04b0052367457f401380962c22003c69b083a368a002c69b08da0112001c3031e4900060008003005616442cb8017000a001c3a88025003a0212003c0050002000c01585910b2e13842748f7525420212002c7270002164400280c1000643842e38597002e1dcc01380b3000e01743318471003e08b437282f907460b0a003c0010b2e005c01380b3000e0014060800321c216fc39384e5065a114436583db002600cc01b40058002000c87085c70b92165c2df8727002e035c0528005004e02cc272832d08a2004c0da803723b612cc300800e8027193c72686010029001605284e319c6006465286911ee5000e2f3800180061ee4020803f1eda3a3c00085c30056199432e83a304ea007401c8005008603cc0234005945e27ec5108005137100062e18041009a007474780870da614a4094802b0f7201047b6807506ca198c32e900904ca011c0378013008200ac04982d70a52013c3dc803f1d1e16fc00b87730b92059c02889971846059c0009281046632943a882510aa232c4334906e80a313740d98020809f1c9c01a4047808201d401f8727006a011a026c01d0071011e023804d009e0a9c74d84a31d3d013e76f84a304a1013602384a9093a09441538ea2808f013402382a71922126c645404d98d20a9c644404380ea010c0268c69055a2fda026c047055a2ffc24d8bf8808f31ac24d8c6e8087010c254849d04ae3a8a021cc7f09463a6c1568d40808309e47b6403f84e23db201cc14f005500d62df85c9019d007632e91c080073db41d183b70005004e5138a1d13f200162c1804c80073db400b86631ff2136c13a82710b8616fc39385290a461dcc2e4813f058e13640109009099e1434015865d092209e43328463000a176c009801d006e048400183f5006a121401c8097103e225444f803f14ce287c04a8a2c807f49ac5158a2712f2287201cca4513de27cc4f886a3027900d64dd89c101420cc440c8035203e247c70b89e4806f06d446f817e80071f4435080170cc63db413a8271058e199413c865d024206bc0e3800300720eec4dd80a11382207c19888950f2a00d4245808d0db6279a001c7d10d423db400b827504e20b1c015827904ca19743328663000626ec01b83311381000e12c8c2301a21214408800311f215442518bea803b17243318687003a04ba01ac9b3136a26dc4d78533006900e612c80d1090a204473d8dd702da315201bc02b13760d4440f87950dae26e44f089e7017a27aa01ac7251c2100ce2e387d103ae1a3c7998dc107a60f2c64d40318b7e0012000c0010cf100be00086108047000412d4021800242ba00fc0010691006e0008e74802b00044c440138002323a007c0010e21001e00080271e550016003800500422b92003c663000b012c5764001802a00ac00f800f000a006c5e28bab05b6004c5e08001177a126c01782730da62e244298070800300140098bc101ee006c5d5800f178a008c00f86fd0e261d3427d827304ce2e240008007207e3dd4247821d0c4e2efc22085ab220e13d433587f1174a218c25b85a500362eac37e8b7901fa06fc09f400780362eac5c4800504ce00040f58161001e1bfc381874f0e261d342a58a73000e2d9c08c88551772075c6e0868505922e9406682a71431004e015801f093e12945de80131775008e00f8579000a1d1c3898ad50f2e152c232808a803f007c011800f00361d1c3a6802f01861bb2017c00f000a1bf4389802e80471d340118903214a179c270402f84ce00e200fc00504f22f0a007c00f002b09e4002400f801e002a009c0050e2a43a2007c02b00362eac0098bc101da003c00287150e26199c13382730c4e18fc0008b89177a0b5c1a381eb09de127c5a180e117864a840c08b7903862d9a009c005001e006c5d587150e2600ac13980330cce2e245de82670c4e00041a380710936179c5e1400f8a4e003c009922f1779004e00d800500562eac5e080ed0da6176c38a874d00da13bc24c8bbb00ae11c45bc84510a3e1394436847901e22ee2007cbc11786004c0078bbc802702dc5dd84a50055003e24f8abc800b0054005800f0056004c25184ab000a149c5eb4015801e00ac009800b000a149c00d87470e9a1bb405b81f280270014017800f0056001400d87470e9a1bb4598849f094a2cb405b8b2a801f0054593801516661c4c01a8b2d0056003c59584991662179c2cc8563163200143708b3509ee006c59282db0b4605842a58187163a028c58b400f802a2ccc38a88df001e2c643f6904e801f1c5400a8b33006a2cb4036801b164a00143a3874d001e136c02e84d50dda2cc42388013213a00c458f8b2f09da006c59280050da6007c01b8b23092e1d9440b80f5165100de01b800505ea1ae414e401f800a1b4c00d874f0e9a0a9415182c901b606fc483400f802a006c59280050da62c540078b3505b6214c84e8b1e801f2c5438a801b164a0014369874f0e9a1b8427284511ac6020c58f885305ae0b54590800f1645005600d8715002a007c01a8bb517a23edc2279145169a193c6b18b6f16c200fc5ca4035800a006c3a3874d0abe008c2f381a90dd9007e00a802b00361c4c253801f006a01645da4035802a001405f80150056129c00f80050a4e) (ReplayFast.packedGroup 4 0xb0002000c01082a10015000e010801d011e000c3a486910d3e1a6c00980150086011c00f4003802e009c0029031103620ec40f885d101600240b083310042003400585db0b861db400c80110036000c00f8307016a0b1415a8109084a09f401c80dd009200f41fd90bb020600fc025802a800b0024047800d004a008c1038033002204cc00f802d04220c1c1d08043000a19640208467007e3ba462f82610026397c3008e090656001c2728cf7001d0036011800c804b0084011800d003a0054008802507ee00ec00f83071ad6363c13e803900863ccc350823e802b005c0134009801200b401440098016132c018876d0036005400e801f0a9600dc026808f0012010c022804700820d3c009400980221db400d80150066152c04d85c90b3e31c406085c9003e008c0068307003a00cc3b6808f006a016c009803900123b5c01282ef0dc900560178014809b152c3cb404586620eba010c0210e9201143488014808b0f9c022402187ce0084005402b895e00aa025c511005500d62e18034808b01140054047842240c440f88191142407c19880548047002c011852724761a5c1ee85bf0ed6023c2e385c903de029404040458d3e0082021c04b15fd01060258b04807f012c22f403980960cea01bc04b1a2500ce025898c8053)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35899 : (runProg 6 (evenMask 217) (s35899,get4 s35899 0) p35899).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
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
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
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
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z401 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z402 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z618 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z707 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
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
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1219 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1474 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1827 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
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
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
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
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2105 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2290 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2293 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2300 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2713 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2755 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2903 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3056 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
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
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3907 := (m.poolC true [21] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4213 := (m.poolC true [21, 41] [2] 0 0 (by decide))
  have Z4214 := (m.poolC true [21, 41] [2] 1 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4226 := (m.poolC true [21, 47] [2] 1 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4273 := (m.poolC true [25, 41] [2] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4329 := (m.poolC true [26, 41] [2] 0 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4341 := (m.poolC true [26, 47] [2] 0 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4429 := (m.poolC true [31, 41] [2] 0 0 (by decide))
  have Z4430 := (m.poolC true [31, 41] [2] 1 0 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4432 := (m.poolC true [31, 41] [4] 0 1 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4473 := (m.poolC true [35, 41] [2] 0 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4475 := (m.poolC true [35, 41] [4] 0 0 (by decide))
  have Z4476 := (m.poolC true [35, 41] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4558 := (m.poolC true [41, 44] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [35, 41, 44] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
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
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 36] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 54] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 12, 33] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 36, 54] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 30, 34] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [9, 15, 36] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [9, 18, 20] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [9, 20, 33] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [9, 20, 34] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [9, 30, 34] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [9, 33, 54] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [9, 34, 36] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [9, 36, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [10, 12, 34] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [10, 18, 33] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [12, 15, 33] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [12, 17, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [12, 27, 54] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [18, 36, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [20, 30, 34] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [23, 34, 36] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h64 h78 h80 h84 h100 h102 h106 h111 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := negOk (f:=f) (i:=42) (fun eq => h42 ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u14 := (R u78 Z652 78)
  have u20 := (R u84 Z970 84)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u47 := (R u111 Z2401 111)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s35899 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3524,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u65 Z854 65),(R (R Z5237 u42 42) u106 106),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1564,Z6730,Z1564,Z1564⟩,⟨(R u121 Z2538 121),Z7243,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R Z166 u20 20),Z3722,(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1038,(R (R Z5542 u42 42) u106 106),Z1038,Z1038⟩,⟨Z1788,Z6814,Z1788,Z1788⟩,⟨Z2764,(R Z7491 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u1 Z392 1),Z4042,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1186,(R (R Z5779 u42 42) u106 106),Z1186,Z1186⟩,⟨(R u71 Z2016 71),Z6912,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2952 121),(R Z7734 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z581,(R (R Z4575 u42 42) u106 106),Z581,Z581⟩,⟨Z1377,(R Z6330 u80 80),Z1377,Z1377⟩,⟨Z2250,Z7102,Z2250,Z2250⟩,Z3319⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3570,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z895,Z5282,Z895,Z895⟩,⟨Z1606,(R Z6749 u80 80),Z1606,Z1606⟩,⟨(R u116 Z2598 116),Z7278,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R (R Z272 u14 14) u38 38),Z3801,(R (R Z272 u14 14) u38 38),(R (R Z272 u14 14) u38 38)⟩,⟨Z1074,Z5581,Z1074,Z1074⟩,⟨Z1825,(R Z6839 u28 28),Z1825,Z1825⟩,⟨Z2825,Z7547,Z2825,Z2825⟩⟩,⟨⟨Z440,(R (R Z4273 u42 42) u106 106),Z440,Z440⟩,⟨Z1222,Z5978,Z1222,Z1222⟩,⟨Z2055,(R Z6961 u28 28),Z2055,Z2055⟩,⟨(R u57 Z3032 57),Z7778,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u78 Z629 78),Z4686,(R u78 Z629 78),(R u78 Z629 78)⟩,⟨(R u84 Z1428 84),Z6434,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2293 u100 100),(R Z7133 u28 28),(R Z2293 u100 100),(R Z2293 u100 100)⟩,Z3355⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3618,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z938 u20 20),(R (R Z5376 u42 42) u106 106),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1659,Z6771,Z1659,Z1659⟩,⟨(R u116 Z2646 116),(R Z7400 u80 80),(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u71 Z321 71),Z3839,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1112,(R (R (R Z5663 u42 42) u100 100) u106 106),Z1112,Z1112⟩,⟨(R u102 Z1899 102),Z6862,(R u102 Z1899 102),(R u102 Z1899 102)⟩,⟨(R u127 Z2859 127),Z7605,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨Z503,Z4364,Z503,Z503⟩,⟨(R u121 Z1276 121),Z6058,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u121 Z2123 121),Z7009,(R u121 Z2123 121),(R u121 Z2123 121)⟩,(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z707 7),(R (R Z4816 u42 42) u106 106),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z6550 u28 28),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u111 Z2432 111),(R Z7173 u80 80),(R u111 Z2432 111),(R u111 Z2432 111)⟩,Z3413⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3661,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u116 (R u84 Z1003 84) 116),(R (R Z5466 u42 42) u106 106),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨Z1706,Z6794,Z1706,Z1706⟩,⟨(R u116 (R u84 Z2705 84) 116),(R (R Z7446 u28 28) u80 80),(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨(R u7 Z338 7),Z3907,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1145 7),(R (R Z5759 u42 42) u106 106),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R (R u102 Z1971 102) u110 110),Z6889,(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,⟨(R u116 Z2910 116),Z7663,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨Z546,Z4434,Z546,Z546⟩,⟨Z1340,Z6154,Z1340,Z1340⟩,⟨(R u111 Z2221 111),Z7063,(R u111 Z2221 111),(R u111 Z2221 111)⟩,(R u127 (R u111 Z3254 111) 127)⟩,⟨⟨(R Z780 u14 14),Z4873,(R Z780 u14 14),(R Z780 u14 14)⟩,⟨(R u126 Z1530 126),Z6674,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R u46 Z2469 46),Z7204,(R u46 Z2469 46),(R u46 Z2469 46)⟩,Z3471⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3530,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z869,(R Z5251 u100 100),Z869,Z869⟩,⟨Z1585,Z6734,Z1585,Z1585⟩,⟨(R u121 Z2547 121),(R Z7252 u28 28),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3756,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z1049,(R (R Z5546 u42 42) u106 106),Z1049,Z1049⟩,⟨Z1803,Z6821,Z1803,Z1803⟩,⟨(R Z2770 u125 125),Z7505,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u1 Z401 1),(R (R Z4213 u42 42) u106 106),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨Z1198,(R (R Z5784 u42 42) u106 106),Z1198,Z1198⟩,⟨(R u71 Z2022 71),(R Z6932 u80 80),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2957 121),(R Z7743 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R Z593 u80 80),(R (R Z4582 u42 42) u106 106),(R Z593 u80 80),(R Z593 u80 80)⟩,⟨Z1389,(R Z6362 u28 28),Z1389,Z1389⟩,⟨Z2260,Z7110,Z2260,Z2260⟩,Z3324⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3589,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u84 Z903 84),Z5299,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z6753,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2625,(R Z7298 u80 80),Z2625,Z2625⟩⟩,⟨⟨(R u102 (R u78 Z291 78) 102),Z3809,(R u102 (R u78 Z291 78) 102),(R u102 (R u78 Z291 78) 102)⟩,⟨Z1079,(R (R Z5610 u42 42) u106 106),Z1079,Z1079⟩,⟨Z1833,(R Z6843 u28 28),Z1833,Z1833⟩,⟨Z2832,(R Z7568 u28 28),Z2832,Z2832⟩⟩,⟨⟨Z469,Z4279,Z469,Z469⟩,⟨Z1228,Z5994,Z1228,Z1228⟩,⟨(R u102 Z2071 102),(R Z6972 u28 28),(R u102 Z2071 102),(R u102 Z2071 102)⟩,⟨(R u121 Z3047 121),Z7798,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨Z644,Z4714,Z644,Z644⟩,⟨Z1432,Z6478,Z1432,Z1432⟩,⟨(R u46 Z2302 46),Z7145,(R u46 Z2302 46),(R u46 Z2302 46)⟩,Z3373⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3633,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z943,(R (R Z5380 u42 42) u106 106),Z943,Z943⟩,⟨(R u1 Z1672 1),(R Z6779 u80 80),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2652,(R Z7412 u80 80),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z326 71),Z3858,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1124,(R (R (R Z5667 u42 42) u100 100) u106 106),Z1124,Z1124⟩,⟨(R u102 Z1905 102),Z6868,(R u102 Z1905 102),(R u102 Z1905 102)⟩,⟨(R u127 Z2865 127),Z7613,(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z517,Z4386,Z517,Z517⟩,⟨Z1282,Z6074,Z1282,Z1282⟩,⟨(R Z2131 u106 106),Z7023,(R Z2131 u106 106),(R Z2131 u106 106)⟩,(R u126 Z3201 126)⟩,⟨⟨(R u7 Z719 7),(R Z4840 u100 100),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1474,Z6574,Z1474,Z1474⟩,⟨(R u127 (R u111 Z2437 111) 127),Z7184,(R u127 (R u111 Z2437 111) 127),(R u127 (R u111 Z2437 111) 127)⟩,Z3424⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3668,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1007 84),(R (R Z5470 u42 42) u106 106),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1734 u38 38) u42 42),Z6798,(R (R Z1734 u38 38) u42 42),(R (R Z1734 u38 38) u42 42)⟩,⟨Z2719,(R Z7454 u80 80),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z342 7),Z3939,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1158 71),(R (R Z5764 u42 42) u106 106),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6893,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,⟨(R u116 Z2921 116),(R Z7690 u28 28),(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩,⟨⟨Z551,Z4464,Z551,Z551⟩,⟨Z1358,Z6202,Z1358,Z1358⟩,⟨(R u111 Z2226 111),(R Z7076 u80 80),(R u111 Z2226 111),(R u111 Z2226 111)⟩,(R u127 (R u126 Z3291 126) 127)⟩,⟨⟨Z811,Z4894,Z811,Z811⟩,⟨(R u126 Z1539 126),Z6715,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨(R u111 Z2486 111),Z7211,(R u111 Z2486 111),(R u111 Z2486 111)⟩,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3546,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z882,(R (R Z5271 u42 42) u106 106),Z882,Z882⟩,⟨Z1590,Z6739,Z1590,Z1590⟩,⟨Z2556,Z7260,Z2556,Z2556⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3776,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨Z1056,Z5560,Z1056,Z1056⟩,⟨(R Z1814 u100 100),Z6825,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7522 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4218,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1207 u20 20),Z5847,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2036,(R Z6939 u80 80),Z2036,Z2036⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7750 u28 28),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R Z598 u80 80),Z4599,(R Z598 u80 80),(R Z598 u80 80)⟩,⟨Z1393,Z6378,Z1393,Z1393⟩,⟨Z2274,Z7121,Z2274,Z2274⟩,Z3328⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3596,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z907,(R (R Z5317 u42 42) u106 106),Z907,Z907⟩,⟨Z1643,Z6757,Z1643,Z1643⟩,⟨Z2632,(R Z7322 u28 28),Z2632,Z2632⟩⟩,⟨⟨(R u7 Z308 7),Z3827,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R (R Z5614 u42 42) u106 106),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R Z1842 u52 52),Z6849,(R Z1842 u52 52),(R Z1842 u52 52)⟩,⟨Z2848,Z7584,Z2848,Z2848⟩⟩,⟨⟨Z480,(R (R Z4330 u42 42) u106 106),Z480,Z480⟩,⟨(R u57 Z1242 57),Z6010,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2083,Z6987,Z2083,Z2083⟩,⟨(R u127 (R u121 Z3057 121) 127),Z7808,(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩,⟨⟨(R u78 Z686 78),(R (R Z4774 u42 42) u106 106),(R u78 Z686 78),(R u78 Z686 78)⟩,⟨Z1436,Z6506,Z1436,Z1436⟩,⟨(R u111 Z2336 111),Z7151,(R u111 Z2336 111),(R u111 Z2336 111)⟩,Z3380⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3644,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z948 84),(R (R Z5433 u42 42) u106 106),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R u65 Z1692 65),(R Z6784 u80 80),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2658,(R Z7418 u80 80),Z2658,Z2658⟩⟩,⟨⟨(R u71 Z330 71),Z3862,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1128,(R Z5673 u100 100),Z1128,Z1128⟩,⟨(R u102 Z1953 102),Z6874,(R u102 Z1953 102),(R u102 Z1953 102)⟩,⟨Z2874,Z7623,Z2874,Z2874⟩⟩,⟨⟨Z525,Z4411,Z525,Z525⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z6114,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨Z2209,Z7041,Z2209,Z2209⟩,(R u126 Z3208 126)⟩,⟨⟨(R u111 (R u71 Z746 71) 111),(R (R Z4860 u42 42) u106 106),(R u111 (R u71 Z746 71) 111),(R u111 (R u71 Z746 71) 111)⟩,⟨Z1484,Z6614,Z1484,Z1484⟩,⟨(R u127 (R u111 Z2441 111) 127),(R (R Z7192 u28 28) u80 80),(R u127 (R u111 Z2441 111) 127),(R u127 (R u111 Z2441 111) 127)⟩,Z3437⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3691,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z5478,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R (R Z1762 u100 100) u106 106),Z6806,(R (R Z1762 u100 100) u106 106),(R (R Z1762 u100 100) u106 106)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7462 u80 80),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z363 71),Z3982,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1167 71),(R (R Z5769 u42 42) u106 106),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1987 7),Z6897,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z2940 57),Z7707,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z559,(R (R (R Z4476 u42 42) u100 100) u106 106),Z559,Z559⟩,⟨(R Z1365 u28 28),(R Z6254 u28 28),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R u111 Z2233 111),Z7088,(R u111 Z2233 111),(R u111 Z2233 111)⟩,(R u126 Z3301 126)⟩,⟨⟨(R u1 Z825 1),Z5203,(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u126 (R u78 Z1545 78) 126),Z6719,(R u126 (R u78 Z1545 78) 126),(R u126 (R u78 Z1545 78) 126)⟩,⟨Z2507,Z7222,Z2507,Z2507⟩,Z3500⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3563,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z887 u20 20),(R (R Z5275 u42 42) u106 106),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1595 127),Z6743,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7268,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z247,Z3784,Z247,Z247⟩,⟨Z1067,Z5569,Z1067,Z1067⟩,⟨Z1819,Z6832,Z1819,Z1819⟩,⟨(R u126 Z2813 126),Z7534,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4239,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u84 Z1215 84),Z5962,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2049,(R Z6949 u28 28),Z2049,Z2049⟩,⟨Z3018,(R Z7762 u28 28),Z3018,Z3018⟩⟩,⟨⟨(R Z620 u14 14),Z4662,(R Z620 u14 14),(R Z620 u14 14)⟩,⟨Z1424,(R Z6410 u28 28),Z1424,Z1424⟩,⟨(R (R Z2289 u100 100) u106 106),(R Z7129 u28 28),(R (R Z2289 u100 100) u106 106),(R (R Z2289 u100 100) u106 106)⟩,Z3341⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3614,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z915,(R (R (R Z5353 u42 42) u100 100) u106 106),Z915,Z915⟩,⟨(R Z1655 u80 80),Z6763,(R Z1655 u80 80),(R Z1655 u80 80)⟩,⟨(R Z2637 u52 52),(R Z7361 u28 28),(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u7 Z317 7),Z3832,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1104,Z5634,Z1104,Z1104⟩,⟨(R Z1894 u38 38),Z6856,(R Z1894 u38 38),(R Z1894 u38 38)⟩,⟨(R u127 Z2853 127),(R Z7591 u28 28),(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨Z496,Z4341,Z496,Z496⟩,⟨(R u121 Z1268 121),Z6034,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨(R u57 Z2100 57),(R Z6994 u28 28),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨Z3071,Z7845,Z3071,Z3071⟩⟩,⟨⟨(R (R (R u78 Z702 78) u80 80) u110 110),Z4781,(R (R (R u78 Z702 78) u80 80) u110 110),(R (R (R u78 Z702 78) u80 80) u110 110)⟩,⟨Z1443,(R Z6534 u28 28),Z1443,Z1443⟩,⟨(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),Z7157,(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46),(R u46 (R (R (R Z2370 u14 14) u38 38) u42 42) 46)⟩,Z3386⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3651,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u84 Z997 84),(R (R (R Z5444 u42 42) u100 100) u106 106),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u65 Z1700 65),(R Z6788 u80 80),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z7439 u80 80),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z334,Z3868,Z334,Z334⟩,⟨(R u7 Z1137 7),(R (R Z5755 u42 42) u106 106),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u102 Z1962 102),Z6885,(R u102 Z1962 102),(R u102 Z1962 102)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z7643 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z541,(R (R Z4429 u42 42) u106 106),Z541,Z541⟩,⟨Z1328,Z6134,Z1328,Z1328⟩,⟨(R Z2214 u47 47),Z7048,(R Z2214 u47 47),(R Z2214 u47 47)⟩,(R u127 Z3244 127)⟩,⟨⟨Z764,(R (R Z4864 u42 42) u106 106),Z764,Z764⟩,⟨(R Z1495 u125 125),Z6638,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u111 Z2449 111),(R Z7197 u80 80),(R u111 Z2449 111),(R u111 Z2449 111)⟩,Z3446⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3699,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z5496,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1770,Z6810,Z1770,Z1770⟩,⟨Z2755,(R Z7469 u80 80),Z2755,Z2755⟩⟩,⟨⟨(R u71 Z370 71),Z4014,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u71 Z1174 71),(R (R Z5774 u42 42) u106 106),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2007 71),Z6904,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2947 57),Z7714,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z574,(R (R Z4562 u42 42) u106 106),Z574,Z574⟩,⟨Z1372,(R (R Z6310 u28 28) u80 80),Z1372,Z1372⟩,⟨Z2242,(R Z7097 u28 28),Z2242,Z2242⟩,(R u126 Z3305 126)⟩,⟨⟨(R u65 Z847 65),Z5216,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1555,Z6724,Z1555,Z1555⟩,⟨(R u57 Z2518 57),Z7233,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3525,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u65 Z856 65),Z5239,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R Z1578 u63 63),Z6731,(R Z1578 u63 63),(R Z1578 u63 63)⟩,⟨(R u121 Z2541 121),Z7244,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u84 Z181 84),Z3729,(R u84 Z181 84),(R u84 Z181 84)⟩,⟨Z1041,(R (R Z5543 u42 42) u106 106),Z1041,Z1041⟩,⟨Z1789,Z6817,Z1789,Z1789⟩,⟨(R Z2766 u125 125),Z7494,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u1 Z395 1),Z4190,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1191,(R (R Z5780 u42 42) u106 106),Z1191,Z1191⟩,⟨(R u111 (R u71 Z2018 71) 111),Z6913,(R u111 (R u71 Z2018 71) 111),(R u111 (R u71 Z2018 71) 111)⟩,⟨(R u121 Z2953 121),(R Z7736 u28 28),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z582,(R (R Z4578 u42 42) u106 106),Z582,Z582⟩,⟨Z1379,(R Z6334 u80 80),Z1379,Z1379⟩,⟨Z2251,Z7106,Z2251,Z2251⟩,Z3320⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3572,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z897,Z5286,Z897,Z897⟩,⟨Z1614,Z6750,Z1614,Z1614⟩,⟨(R u116 Z2602 116),Z7279,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u78 Z287 78),Z3803,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1075,(R (R (R Z5588 u42 42) u100 100) u106 106),Z1075,Z1075⟩,⟨Z1827,(R Z6840 u28 28),Z1827,Z1827⟩,⟨Z2826,Z7548,Z2826,Z2826⟩⟩,⟨⟨Z443,(R (R Z4274 u42 42) u106 106),Z443,Z443⟩,⟨(R u84 Z1225 84),Z5982,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u102 Z2058 102),Z6964,(R u102 Z2058 102),(R u102 Z2058 102)⟩,⟨(R u57 Z3033 57),Z7787,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u78 Z631 78),Z4698,(R u78 Z631 78),(R u78 Z631 78)⟩,⟨(R u84 Z1429 84),Z6446,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R Z2294 u100 100) u106 106),(R Z7136 u28 28),(R (R Z2294 u100 100) u106 106),(R (R Z2294 u100 100) u106 106)⟩,Z3357⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3619,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z940 u20 20),(R (R Z5377 u42 42) u106 106),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u1 Z1663 1),Z6772,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2647 116),(R Z7403 u80 80),(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u71 Z322 71),Z3840,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1116,(R (R (R Z5664 u42 42) u100 100) u106 106),Z1116,Z1116⟩,⟨(R u102 Z1900 102),Z6863,(R u102 Z1900 102),(R u102 Z1900 102)⟩,⟨(R u127 Z2860 127),Z7607,(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨Z512,Z4370,Z512,Z512⟩,⟨(R u121 Z1277 121),(R Z6062 u28 28),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u121 Z2125 121),Z7012,(R u121 Z2125 121),(R u121 Z2125 121)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z710 7),Z4822,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z6554 u28 28),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2433 111) 127),Z7179,(R u127 (R u111 Z2433 111) 127),(R u127 (R u111 Z2433 111) 127)⟩,Z3415⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3663,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u84 Z1004 84),(R (R Z5467 u42 42) u106 106),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1712,Z6795,Z1712,Z1712⟩,⟨(R u116 (R u84 Z2707 84) 116),(R (R Z7448 u28 28) u80 80),(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3915,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1146 7),(R (R Z5761 u42 42) u106 106),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R (R u102 Z1972 102) u110 110),Z6890,(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,⟨(R u116 Z2911 116),Z7669,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩,⟨⟨Z547,Z4442,Z547,Z547⟩,⟨Z1341,Z6178,Z1341,Z1341⟩,⟨(R u111 Z2222 111),(R Z7070 u80 80),(R u111 Z2222 111),(R u111 Z2222 111)⟩,(R u127 (R u111 Z3256 111) 127)⟩,⟨⟨(R Z782 u14 14),Z4877,(R Z782 u14 14),(R Z782 u14 14)⟩,⟨(R u126 Z1533 126),Z6698,(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨Z2472,Z7207,Z2472,Z2472⟩,Z3472⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3531,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z871,(R (R Z5268 u42 42) u106 106),Z871,Z871⟩,⟨(R u127 Z1586 127),Z6735,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R u121 Z2548 121),(R Z7253 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3762,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z1051,(R (R Z5547 u42 42) u106 106),Z1051,Z1051⟩,⟨Z1805,Z6822,Z1805,Z1805⟩,⟨(R Z2771 u125 125),Z7508,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u1 Z402 1),(R (R Z4214 u42 42) u106 106),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1203 u20 20),(R (R Z5786 u42 42) u106 106),(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u111 (R u71 Z2023 71) 111),(R Z6933 u80 80),(R u111 (R u71 Z2023 71) 111),(R u111 (R u71 Z2023 71) 111)⟩,⟨(R u121 Z2961 121),(R Z7744 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R Z594 u80 80),(R (R Z4583 u42 42) u106 106),(R Z594 u80 80),(R Z594 u80 80)⟩,⟨Z1390,Z6366,Z1390,Z1390⟩,⟨Z2261,Z7111,Z2261,Z2261⟩,Z3325⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3591,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u84 Z904 84),Z5300,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1633,(R Z6754 u28 28),Z1633,Z1633⟩,⟨Z2626,(R Z7299 u80 80),Z2626,Z2626⟩⟩,⟨⟨(R u102 (R u78 Z293 78) 102),Z3823,(R u102 (R u78 Z293 78) 102),(R u102 (R u78 Z293 78) 102)⟩,⟨Z1082,(R (R Z5611 u42 42) u106 106),Z1082,Z1082⟩,⟨Z1836,(R Z6844 u28 28),Z1836,Z1836⟩,⟨Z2837,Z7574,Z2837,Z2837⟩⟩,⟨⟨(R u78 Z472 78),Z4291,(R u78 Z472 78),(R u78 Z472 78)⟩,⟨Z1232,Z5998,Z1232,Z1232⟩,⟨(R u102 Z2072 102),Z6975,(R u102 Z2072 102),(R u102 Z2072 102)⟩,⟨(R u121 Z3048 121),Z7799,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨Z651,Z4716,Z651,Z651⟩,⟨Z1433,(R Z6494 u28 28),Z1433,Z1433⟩,⟨(R u46 Z2304 46),Z7146,(R u46 Z2304 46),(R u46 Z2304 46)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3635,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z944 84),Z5398,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨(R u1 Z1674 1),(R Z6780 u80 80),(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2655,(R (R Z7413 u28 28) u80 80),Z2655,Z2655⟩⟩,⟨⟨(R u71 Z327 71),Z3859,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1125,(R (R (R Z5668 u42 42) u100 100) u106 106),Z1125,Z1125⟩,⟨Z1914,Z6869,Z1914,Z1914⟩,⟨(R u127 Z2866 127),Z7614,(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨Z518,Z4391,Z518,Z518⟩,⟨Z1288,Z6082,Z1288,Z1288⟩,⟨Z2189,Z7027,Z2189,Z2189⟩,(R u126 Z3203 126)⟩,⟨⟨(R u7 Z722 7),(R Z4841 u100 100),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1475,Z6582,Z1475,Z1475⟩,⟨(R u111 Z2438 111),(R Z7188 u80 80),(R u111 Z2438 111),(R u111 Z2438 111)⟩,Z3425⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3670,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1008 84),(R (R Z5471 u42 42) u106 106),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R Z1735 u38 38),Z6799,(R Z1735 u38 38),(R Z1735 u38 38)⟩,⟨Z2735,(R Z7456 u80 80),Z2735,Z2735⟩⟩,⟨⟨(R u7 Z343 7),Z3947,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1161 71),(R (R Z5765 u42 42) u106 106),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z1977,Z6894,Z1977,Z1977⟩,⟨(R u116 Z2923 116),(R Z7691 u28 28),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨Z553,(R (R (R Z4473 u42 42) u100 100) u106 106),Z553,Z553⟩,⟨Z1361,Z6206,Z1361,Z1361⟩,⟨(R u111 Z2228 111),(R Z7077 u80 80),(R u111 Z2228 111),(R u111 Z2228 111)⟩,(R u127 (R u126 Z3292 126) 127)⟩,⟨⟨(R u1 Z814 1),Z4895,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u126 Z1541 126),(R Z6716 u80 80),(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u111 Z2488 111),(R Z7217 u28 28),(R u111 Z2488 111),(R u111 Z2488 111)⟩,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3547,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z883,(R (R Z5272 u42 42) u106 106),Z883,Z883⟩,⟨Z1591,Z6740,Z1591,Z1591⟩,⟨Z2560,Z7261,Z2560,Z2560⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3778,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1058,Z5566,Z1058,Z1058⟩,⟨(R Z1815 u100 100),(R Z6829 u28 28),(R Z1815 u100 100),(R Z1815 u100 100)⟩,⟨(R u126 Z2807 126),(R Z7524 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4226,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1209 84),Z5857,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2038,(R Z6940 u80 80),Z2038,Z2038⟩,⟨(R u126 (R u121 Z2992 121) 126),(R Z7753 u28 28),(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z599,Z4602,Z599,Z599⟩,⟨Z1421,Z6382,Z1421,Z1421⟩,⟨Z2275,Z7122,Z2275,Z2275⟩,Z3333⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3609,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z908,(R (R Z5330 u42 42) u106 106),Z908,Z908⟩,⟨Z1650,Z6758,Z1650,Z1650⟩,⟨Z2633,(R Z7355 u28 28),Z2633,Z2633⟩⟩,⟨⟨(R u7 Z314 7),Z3828,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R Z5615 u42 42) u106 106),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R Z1844 u52 52),Z6850,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨(R Z2849 u63 63),(R Z7588 u28 28),(R Z2849 u63 63),(R Z2849 u63 63)⟩⟩,⟨⟨(R u78 Z483 78),(R (R Z4331 u42 42) u106 106),(R u78 Z483 78),(R u78 Z483 78)⟩,⟨(R u57 Z1248 57),Z6014,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u57 Z2095 57),Z6988,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u121 Z3058 121),Z7814,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u78 Z695 78),Z4775,(R u78 Z695 78),(R u78 Z695 78)⟩,⟨(R u84 Z1437 84),Z6514,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2339,Z7152,Z2339,Z2339⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3645,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u84 Z950 84),Z5434,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R u65 Z1694 65),(R Z6785 u80 80),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2659,(R Z7419 u80 80),Z2659,Z2659⟩⟩,⟨⟨(R u71 Z331 71),Z3863,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1129,(R Z5681 u100 100),Z1129,Z1129⟩,⟨(R u102 Z1954 102),Z6877,(R u102 Z1954 102),(R u102 Z1954 102)⟩,⟨Z2878,Z7629,Z2878,Z2878⟩⟩,⟨⟨Z526,(R Z4421 u100 100),Z526,Z526⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),Z6118,(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R Z2210 u47 47),(R Z7043 u28 28),(R Z2210 u47 47),(R Z2210 u47 47)⟩,(R u126 (R (R Z3210 u110 110) u125 125) 126)⟩,⟨⟨(R u71 Z748 71),(R (R Z4861 u42 42) u106 106),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1485,Z6626,Z1485,Z1485⟩,⟨(R u127 (R u111 Z2443 111) 127),(R Z7193 u80 80),(R u127 (R u111 Z2443 111) 127),(R u127 (R u111 Z2443 111) 127)⟩,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3692,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z5484,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1765,Z6807,Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7463 u80 80),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z364 71),Z3986,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1169 71),(R (R Z5770 u42 42) u106 106),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1990 7),Z6900,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z2941 57),Z7708,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z561,(R Z4478 u100 100),Z561,Z561⟩,⟨Z1368,Z6262,Z1368,Z1368⟩,⟨(R u111 Z2234 111),Z7090,(R u111 Z2234 111),(R u111 Z2234 111)⟩,(R u126 Z3302 126)⟩,⟨⟨(R u1 Z827 1),Z5205,(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u126 (R u78 Z1546 78) 126),Z6720,(R u126 (R u78 Z1546 78) 126),(R u126 (R u78 Z1546 78) 126)⟩,⟨(R u57 Z2509 57),Z7223,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3564,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R Z888 u20 20),Z5278,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1597 127),Z6744,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7271,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩⟩,⟨⟨(R Z268 u14 14),Z3786,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1070,Z5573,Z1070,Z1070⟩,⟨Z1820,Z6833,Z1820,Z1820⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7539,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4246,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),Z5966,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R Z2052 u38 38),Z6952,(R Z2052 u38 38),(R Z2052 u38 38)⟩,⟨(R u57 Z3020 57),(R Z7765 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R Z621 u14 14),Z4666,(R Z621 u14 14),(R Z621 u14 14)⟩,⟨(R u84 Z1425 84),Z6418,(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R (R Z2290 u100 100) u106 106),(R Z7130 u28 28),(R (R Z2290 u100 100) u106 106),(R (R Z2290 u100 100) u106 106)⟩,Z3351⟩⟩,⟨⟨⟨Z35,Z3615,Z35,Z35⟩,⟨Z917,(R (R Z5373 u42 42) u106 106),Z917,Z917⟩,⟨(R Z1656 u80 80),(R Z6764 u80 80),(R Z1656 u80 80),(R Z1656 u80 80)⟩,⟨(R u116 Z2642 116),Z7373,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u71 Z318 71),Z3833,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1107,Z5635,Z1107,Z1107⟩,⟨(R Z1895 u38 38),Z6857,(R Z1895 u38 38),(R Z1895 u38 38)⟩,⟨Z2854,(R Z7592 u28 28),Z2854,Z2854⟩⟩,⟨⟨Z497,Z4343,Z497,Z497⟩,⟨(R u121 Z1270 121),(R Z6042 u80 80),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u57 Z2102 57),(R Z6997 u28 28),(R u57 Z2102 57),(R u57 Z2102 57)⟩,(R (R (R Z3092 u52 52) u58 58) u64 64)⟩,⟨⟨(R (R u78 Z703 78) u110 110),(R (R Z4789 u42 42) u106 106),(R (R u78 Z703 78) u110 110),(R (R u78 Z703 78) u110 110)⟩,⟨Z1447,(R Z6538 u28 28),Z1447,Z1447⟩,⟨(R u111 Z2428 111),Z7162,(R u111 Z2428 111),(R u111 Z2428 111)⟩,Z3388⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3653,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u84 Z998 84),(R Z5446 u100 100),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u65 Z1701 65),(R Z6789 u80 80),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z7440 u80 80),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨(R u7 Z335 7),Z3875,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1139 7),(R (R Z5756 u42 42) u106 106),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u102 Z1963 102),(R Z6886 u80 80),(R u102 Z1963 102),(R u102 Z1963 102)⟩,⟨(R (R Z2903 u52 52) u64 64),(R Z7648 u28 28),(R (R Z2903 u52 52) u64 64),(R (R Z2903 u52 52) u64 64)⟩⟩,⟨⟨Z543,(R (R Z4430 u42 42) u106 106),Z543,Z543⟩,⟨Z1336,Z6138,Z1336,Z1336⟩,⟨(R u111 Z2216 111),Z7049,(R u111 Z2216 111),(R u111 Z2216 111)⟩,(R u127 (R u111 Z3245 111) 127)⟩,⟨⟨Z768,(R (R Z4865 u42 42) u106 106),Z768,Z768⟩,⟨(R Z1496 u125 125),Z6650,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨Z2454,(R Z7198 u80 80),Z2454,Z2454⟩,Z3447⟩⟩,⟨⟨⟨Z163,Z3703,Z163,Z163⟩,⟨(R u84 Z1017 84),Z5503,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1771,Z6811,Z1771,Z1771⟩,⟨Z2757,(R Z7470 u80 80),Z2757,Z2757⟩⟩,⟨⟨(R Z386 u80 80),Z4022,(R Z386 u80 80),(R Z386 u80 80)⟩,⟨(R u71 Z1175 71),(R (R Z5775 u42 42) u106 106),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2010 71),Z6905,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7719,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z575,(R (R Z4567 u42 42) u106 106),Z575,Z575⟩,⟨Z1373,(R Z6318 u80 80),Z1373,Z1373⟩,⟨Z2247,Z7099,Z2247,Z2247⟩,(R u126 Z3306 126)⟩,⟨⟨(R u65 Z849 65),Z5219,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1556,Z6725,Z1556,Z1556⟩,⟨(R u57 Z2521 57),Z7234,(R u57 Z2521 57),(R u57 Z2521 57)⟩,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3527,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z859,(R (R (R Z5248 u42 42) u100 100) u106 106),Z859,Z859⟩,⟨Z1580,Z6732,Z1580,Z1580⟩,⟨(R u121 Z2542 121),(R Z7249 u28 28),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u84 Z184 84),Z3735,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z1044,(R (R Z5544 u42 42) u106 106),Z1044,Z1044⟩,⟨Z1790,Z6818,Z1790,Z1790⟩,⟨(R Z2767 u125 125),Z7497,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u1 Z396 1),Z4192,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1196,(R (R Z5781 u42 42) u106 106),Z1196,Z1196⟩,⟨(R u71 Z2019 71),Z6916,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2955 121),(R Z7737 u28 28),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z587,(R (R Z4579 u42 42) u106 106),Z587,Z587⟩,⟨Z1386,Z6350,Z1386,Z1386⟩,⟨Z2252,Z7107,Z2252,Z2252⟩,Z3321⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3574,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z899,Z5295,Z899,Z899⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z6751,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2611,Z7283,Z2611,Z2611⟩⟩,⟨⟨(R u102 (R u78 Z288 78) 102),Z3805,(R u102 (R u78 Z288 78) 102),(R u102 (R u78 Z288 78) 102)⟩,⟨Z1076,(R (R Z5608 u42 42) u106 106),Z1076,Z1076⟩,⟨Z1829,(R Z6841 u28 28),Z1829,Z1829⟩,⟨Z2828,Z7557,Z2828,Z2828⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),(R (R Z4275 u42 42) u106 106),(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u84 Z1226 84),Z5986,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u102 Z2059 102),Z6966,(R u102 Z2059 102),(R u102 Z2059 102)⟩,⟨(R u57 Z3034 57),Z7793,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u78 Z632 78),Z4702,(R u78 Z632 78),(R u78 Z632 78)⟩,⟨Z1430,(R Z6454 u28 28),Z1430,Z1430⟩,⟨Z2295,Z7138,Z2295,Z2295⟩,Z3359⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3620,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z941 u20 20),(R (R Z5378 u42 42) u106 106),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨(R u1 Z1666 1),Z6773,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 Z2649 116),(R Z7406 u80 80),(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u71 Z324 71),Z3841,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1119,(R (R (R Z5665 u42 42) u100 100) u106 106),Z1119,Z1119⟩,⟨(R u102 Z1902 102),Z6864,(R u102 Z1902 102),(R u102 Z1902 102)⟩,⟨(R u127 Z2862 127),Z7608,(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨Z514,(R (R Z4383 u42 42) u106 106),Z514,Z514⟩,⟨(R u121 Z1279 121),Z6066,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R u121 Z2126 121),Z7017,(R u121 Z2126 121),(R u121 Z2126 121)⟩,Z3120⟩,⟨⟨(R u7 Z713 7),(R (R Z4828 u42 42) u106 106),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z6566 u28 28),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u111 Z2434 111),Z7181,(R u111 Z2434 111),(R u111 Z2434 111)⟩,Z3417⟩⟩,⟨⟨⟨Z88,Z3665,Z88,Z88⟩,⟨(R u116 (R u84 Z1005 84) 116),(R (R Z5468 u42 42) u106 106),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1715,(R Z6796 u28 28),Z1715,Z1715⟩,⟨(R u116 (R u84 Z2710 84) 116),(R (R Z7449 u28 28) u80 80),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3923,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1148 7),(R (R Z5762 u42 42) u106 106),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6891 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,⟨Z2914,Z7674,Z2914,Z2914⟩⟩,⟨⟨Z548,Z4450,Z548,Z548⟩,⟨Z1352,Z6190,Z1352,Z1352⟩,⟨Z2224,(R (R Z7072 u28 28) u80 80),Z2224,Z2224⟩,(R u127 (R u111 Z3257 111) 127)⟩,⟨⟨Z783,Z4890,Z783,Z783⟩,⟨(R u126 Z1535 126),Z6713,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2479 u47 47) u64 64),Z7208,(R (R Z2479 u47 47) u64 64),(R (R Z2479 u47 47) u64 64)⟩,Z3475⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3534,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z873,(R (R Z5269 u42 42) u106 106),Z873,Z873⟩,⟨(R u127 Z1588 127),Z6737,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R u121 Z2550 121),Z7257,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3763,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z1053,(R (R Z5548 u42 42) u106 106),Z1053,Z1053⟩,⟨Z1808,Z6823,Z1808,Z1808⟩,⟨(R u126 Z2800 126),Z7515,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u65 Z415 65),(R (R Z4215 u42 42) u106 106),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1205 u20 20),Z5798,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2030,(R Z6935 u80 80),Z2030,Z2030⟩,⟨(R u121 Z2962 121),(R Z7747 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R Z595 u80 80),(R (R Z4584 u42 42) u106 106),(R Z595 u80 80),(R Z595 u80 80)⟩,⟨Z1391,Z6370,Z1391,Z1391⟩,⟨Z2262,Z7113,Z2262,Z2262⟩,Z3326⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3593,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u84 Z905 84),Z5303,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1634,Z6755,Z1634,Z1634⟩,⟨Z2629,(R Z7300 u80 80),Z2629,Z2629⟩⟩,⟨⟨(R u7 Z304 7),Z3824,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1088,(R (R Z5612 u42 42) u106 106),Z1088,Z1088⟩,⟨(R Z1839 u52 52),(R Z6847 u28 28),(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨Z2838,(R Z7578 u28 28),Z2838,Z2838⟩⟩,⟨⟨(R u78 Z477 78),Z4306,(R u78 Z477 78),(R u78 Z477 78)⟩,⟨Z1235,Z6002,Z1235,Z1235⟩,⟨Z2076,Z6978,Z2076,Z2076⟩,⟨(R u127 (R u121 Z3055 121) 127),Z7802,(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩,⟨⟨(R u78 Z683 78),Z4722,(R u78 Z683 78),(R u78 Z683 78)⟩,⟨(R u84 Z1434 84),Z6498,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R (R Z2321 u47 47) u61 61),Z7147,(R (R Z2321 u47 47) u61 61),(R (R Z2321 u47 47) u61 61)⟩,Z3376⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3641,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z945 84),(R (R Z5421 u42 42) u106 106),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨(R u1 Z1675 1),(R Z6782 u80 80),(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2656,(R Z7415 u80 80),Z2656,Z2656⟩⟩,⟨⟨(R u71 Z328 71),Z3860,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1126,(R (R (R Z5669 u42 42) u100 100) u106 106),Z1126,Z1126⟩,⟨Z1923,Z6870,Z1923,Z1923⟩,⟨(R u127 Z2868 127),Z7617,(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨Z519,Z4396,Z519,Z519⟩,⟨Z1296,Z6086,Z1296,Z1296⟩,⟨Z2198,Z7033,Z2198,Z2198⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z742 71),(R Z4842 u100 100),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1476,Z6602,Z1476,Z1476⟩,⟨(R u127 (R u111 Z2439 111) 127),(R Z7189 u80 80),(R u127 (R u111 Z2439 111) 127),(R u127 (R u111 Z2439 111) 127)⟩,Z3427⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3689,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z5474,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u102 Z1744 102),Z6800,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7457 u80 80),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z344 7),Z3955,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1163 71),(R (R Z5766 u42 42) u106 106),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1981 7),Z6895,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2928,(R Z7693 u28 28),Z2928,Z2928⟩⟩,⟨⟨Z555,(R (R (R Z4474 u42 42) u100 100) u106 106),Z555,Z555⟩,⟨(R Z1363 u28 28),Z6214,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2230,(R Z7078 u80 80),Z2230,Z2230⟩,(R u127 (R u126 Z3293 126) 127)⟩,⟨⟨(R u1 Z817 1),(R (R Z5198 u42 42) u106 106),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u126 (R u78 Z1542 78) 126),Z6717,(R u126 (R u78 Z1542 78) 126),(R u126 (R u78 Z1542 78) 126)⟩,⟨Z2497,Z7219,Z2497,Z2497⟩,Z3493⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3548,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z884,(R (R Z5273 u42 42) u106 106),Z884,Z884⟩,⟨(R u127 Z1592 127),Z6741,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨Z2570,Z7265,Z2570,Z2570⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3780,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1060,Z5567,Z1060,Z1060⟩,⟨(R Z1816 u100 100),Z6830,(R Z1816 u100 100),(R Z1816 u100 100)⟩,⟨(R u126 Z2809 126),(R Z7526 u28 28),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u65 Z424 65),Z4231,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1210,Z5954,Z1210,Z1210⟩,⟨Z2047,(R Z6941 u80 80),Z2047,Z2047⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7755 u28 28),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨Z615,Z4610,Z615,Z615⟩,⟨(R u84 Z1422 84),Z6386,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2278,Z7123,Z2278,Z2278⟩,Z3335⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3611,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z909,Z5333,Z909,Z909⟩,⟨(R Z1653 u80 80),Z6759,(R Z1653 u80 80),(R Z1653 u80 80)⟩,⟨(R Z2634 u52 52),(R Z7357 u28 28),(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u7 Z315 7),Z3829,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5626,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1871,Z6851,Z1871,Z1871⟩,⟨(R Z2850 u63 63),(R Z7589 u28 28),(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R Z490 u106 106),(R (R Z4332 u42 42) u106 106),(R Z490 u106 106),(R Z490 u106 106)⟩,⟨(R u57 Z1254 57),Z6026,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨(R u57 Z2097 57),(R Z6992 u28 28),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u121 Z3059 121),Z7823,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R (R u78 Z700 78) u80 80) u110 110),Z4778,(R (R (R u78 Z700 78) u80 80) u110 110),(R (R (R u78 Z700 78) u80 80) u110 110)⟩,⟨(R u84 Z1438 84),Z6518,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z7153,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3384⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3647,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z952 84),Z5435,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R u65 Z1695 65),(R Z6786 u80 80),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z7436 u80 80),Z2665,Z2665⟩⟩,⟨⟨(R u71 Z332 71),Z3864,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1132 7),(R (R Z5753 u42 42) u106 106),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u102 Z1957 102),Z6880,(R u102 Z1957 102),(R u102 Z1957 102)⟩,⟨Z2888,(R Z7633 u28 28),Z2888,Z2888⟩⟩,⟨⟨Z529,(R Z4422 u100 100),Z529,Z529⟩,⟨Z1317,Z6126,Z1317,Z1317⟩,⟨(R Z2212 u47 47),Z7046,(R Z2212 u47 47),(R Z2212 u47 47)⟩,(R u127 Z3242 127)⟩,⟨⟨(R u111 (R u71 Z749 71) 111),(R (R Z4862 u42 42) u106 106),(R u111 (R u71 Z749 71) 111),(R u111 (R u71 Z749 71) 111)⟩,⟨Z1487,Z6630,Z1487,Z1487⟩,⟨(R u127 (R u111 Z2444 111) 127),(R Z7194 u80 80),(R u127 (R u111 Z2444 111) 127),(R u127 (R u111 Z2444 111) 127)⟩,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3694,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z5491,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1767,(R Z6808 u28 28),Z1767,Z1767⟩,⟨(R Z2745 u61 61),(R Z7464 u80 80),(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z366 71),(R Z4002 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R (R Z5771 u42 42) u106 106),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u7 Z1993 7),(R Z6902 u80 80),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2945 57),Z7712,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z564,(R Z4486 u100 100),Z564,Z564⟩,⟨Z1369,(R Z6294 u80 80),Z1369,Z1369⟩,⟨Z2235,Z7095,Z2235,Z2235⟩,(R u126 Z3303 126)⟩,⟨⟨(R u65 Z843 65),Z5208,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1553,(R Z6721 u28 28),Z1553,Z1553⟩,⟨(R u57 Z2512 57),Z7227,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3503⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3566,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u84 Z892 84),Z5279,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u127 Z1598 127),Z6747,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7273,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R (R Z269 u14 14) u38 38),Z3787,(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨Z1072,Z5574,Z1072,Z1072⟩,⟨Z1822,Z6834,Z1822,Z1822⟩,⟨(R u126 Z2816 126),Z7541,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u65 Z431 65),Z4248,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),(R Z5970 u80 80),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2053 u38 38),Z6955,(R Z2053 u38 38),(R Z2053 u38 38)⟩,⟨(R u57 Z3021 57),Z7769,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z625,Z4679,Z625,Z625⟩,⟨Z1426,Z6422,Z1426,Z1426⟩,⟨(R Z2291 u106 106),(R Z7131 u28 28),(R Z2291 u106 106),(R Z2291 u106 106)⟩,Z3352⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3616,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z928,(R (R Z5374 u42 42) u106 106),Z928,Z928⟩,⟨(R Z1657 u80 80),Z6768,(R Z1657 u80 80),(R Z1657 u80 80)⟩,⟨(R u116 Z2643 116),Z7379,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨(R u71 Z319 71),Z3835,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1108,Z5640,Z1108,Z1108⟩,⟨Z1897,Z6858,Z1897,Z1897⟩,⟨Z2855,(R Z7593 u28 28),Z2855,Z2855⟩⟩,⟨⟨Z499,Z4347,Z499,Z499⟩,⟨(R u121 Z1271 121),Z6046,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2105 u42 42),(R Z7000 u28 28),(R Z2105 u42 42),(R Z2105 u42 42)⟩,(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R (R u78 Z704 78) u80 80) u110 110),(R (R Z4803 u42 42) u106 106),(R (R (R u78 Z704 78) u80 80) u110 110),(R (R (R u78 Z704 78) u80 80) u110 110)⟩,⟨Z1461,(R Z6542 u28 28),Z1461,Z1461⟩,⟨(R u111 Z2429 111),Z7163,(R u111 Z2429 111),(R u111 Z2429 111)⟩,Z3390⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3656,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u116 (R u84 Z1000 84) 116),(R (R Z5464 u42 42) u106 106),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u65 Z1703 65),(R Z6792 u80 80),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),(R (R Z7444 u28 28) u80 80),(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨(R u7 Z336 7),Z3881,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1141 7),(R (R Z5757 u42 42) u106 106),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u102 Z1966 102),Z6887,(R u102 Z1966 102),(R u102 Z1966 102)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7653,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z544,(R (R Z4431 u42 42) u106 106),Z544,Z544⟩,⟨Z1337,Z6142,Z1337,Z1337⟩,⟨Z2219,Z7052,Z2219,Z2219⟩,(R u127 Z3246 127)⟩,⟨⟨Z777,(R (R Z4866 u42 42) u106 106),Z777,Z777⟩,⟨(R Z1497 u125 125),Z6654,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 Z2465 46),Z7202,(R u46 Z2465 46),(R u46 Z2465 46)⟩,Z3469⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3706,(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1023,(R (R Z5511 u42 42) u106 106),Z1023,Z1023⟩,⟨Z1773,Z6812,Z1773,Z1773⟩,⟨Z2758,(R Z7474 u80 80),Z2758,Z2758⟩⟩,⟨⟨Z387,Z4030,Z387,Z387⟩,⟨Z1182,(R (R Z5776 u42 42) u106 106),Z1182,Z1182⟩,⟨(R u111 (R u71 Z2012 71) 111),Z6906,(R u111 (R u71 Z2012 71) 111),(R u111 (R u71 Z2012 71) 111)⟩,⟨(R u121 Z2949 121),Z7723,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z576,(R (R Z4570 u42 42) u106 106),Z576,Z576⟩,⟨Z1375,(R Z6322 u80 80),Z1375,Z1375⟩,⟨Z2248,Z7100,Z2248,Z2248⟩,Z3317⟩,⟨⟨(R u65 Z851 65),(R (R Z5225 u42 42) u106 106),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1558,Z6726,Z1558,Z1558⟩,⟨(R u57 Z2524 57),Z7240,(R u57 Z2524 57),(R u57 Z2524 57)⟩,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3528,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z864,(R Z5250 u100 100),Z864,Z864⟩,⟨(R u127 Z1583 127),(R Z6733 u80 80),(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R u121 Z2544 121),(R Z7250 u28 28),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R Z189 u100 100),Z3746,(R Z189 u100 100),(R Z189 u100 100)⟩,⟨Z1046,(R (R Z5545 u42 42) u106 106),Z1046,Z1046⟩,⟨Z1791,(R Z6819 u28 28),Z1791,Z1791⟩,⟨(R Z2769 u125 125),(R Z7502 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u1 Z398 1),Z4194,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1197,(R (R Z5783 u42 42) u106 106),Z1197,Z1197⟩,⟨(R u111 (R u71 Z2021 71) 111),Z6925,(R u111 (R u71 Z2021 71) 111),(R u111 (R u71 Z2021 71) 111)⟩,⟨(R u121 Z2956 121),(R Z7741 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z588,(R (R Z4581 u42 42) u106 106),Z588,Z588⟩,⟨Z1388,Z6358,Z1388,Z1388⟩,⟨Z2259,(R Z7108 u28 28),Z2259,Z2259⟩,Z3323⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3575,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),Z5298,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z6752,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2613,Z7289,Z2613,Z2613⟩⟩,⟨⟨(R u102 Z289 102),Z3806,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨Z1077,(R (R Z5609 u42 42) u106 106),Z1077,Z1077⟩,⟨Z1831,(R Z6842 u28 28),Z1831,Z1831⟩,⟨Z2829,Z7563,Z2829,Z2829⟩⟩,⟨⟨(R u78 Z467 78),Z4278,(R u78 Z467 78),(R u78 Z467 78)⟩,⟨(R u84 Z1227 84),(R Z5990 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u102 Z2070 102),Z6967,(R u102 Z2070 102),(R u102 Z2070 102)⟩,⟨(R u127 (R u121 Z3045 121) 127),Z7797,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩,⟨⟨(R u78 Z635 78),Z4711,(R u78 Z635 78),(R u78 Z635 78)⟩,⟨(R u84 Z1431 84),Z6474,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R u46 Z2300 46),Z7140,(R u46 Z2300 46),(R u46 Z2300 46)⟩,Z3372⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3632,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z942 u20 20),(R (R Z5379 u42 42) u106 106),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u1 Z1668 1),Z6774,(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨Z2651,(R Z7407 u80 80),Z2651,Z2651⟩⟩,⟨⟨(R u71 Z325 71),Z3854,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1123,(R (R (R Z5666 u42 42) u100 100) u106 106),Z1123,Z1123⟩,⟨(R u102 Z1903 102),Z6865,(R u102 Z1903 102),(R u102 Z1903 102)⟩,⟨Z2864,Z7612,Z2864,Z2864⟩⟩,⟨⟨Z515,(R (R Z4384 u42 42) u106 106),Z515,Z515⟩,⟨(R u121 Z1280 121),Z6070,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R u121 Z2128 121),Z7018,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R u126 Z3200 126)⟩,⟨⟨(R u7 Z716 7),(R (R (R Z4839 u42 42) u100 100) u106 106),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1473 u61 61),Z6570,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u127 (R u111 Z2435 111) 127),Z7183,(R u127 (R u111 Z2435 111) 127),(R u127 (R u111 Z2435 111) 127)⟩,Z3422⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3666,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u116 (R u84 Z1006 84) 116),(R (R Z5469 u42 42) u106 106),(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1728,Z6797,Z1728,Z1728⟩,⟨(R u116 (R Z2713 u100 100) 116),(R (R Z7452 u28 28) u80 80),(R u116 (R Z2713 u100 100) 116),(R u116 (R Z2713 u100 100) 116)⟩⟩,⟨⟨(R u7 Z341 7),(R Z3927 u100 100),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1149 7),(R (R Z5763 u42 42) u106 106),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R u102 Z1975 102) u110 110),Z6892,(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,⟨(R u116 Z2916 116),(R Z7689 u28 28),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨Z550,Z4462,Z550,Z550⟩,⟨Z1355,(R Z6194 u28 28),Z1355,Z1355⟩,⟨Z2225,(R Z7075 u80 80),Z2225,Z2225⟩,(R u127 (R Z3259 u125 125) 127)⟩,⟨⟨(R Z784 u14 14),Z4891,(R Z784 u14 14),(R Z784 u14 14)⟩,⟨(R u126 (R u78 Z1536 78) 126),Z6714,(R u126 (R u78 Z1536 78) 126),(R u126 (R u78 Z1536 78) 126)⟩,⟨(R u111 Z2485 111),Z7210,(R u111 Z2485 111),(R u111 Z2485 111)⟩,Z3488⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3545,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z881,(R (R Z5270 u42 42) u106 106),Z881,Z881⟩,⟨(R u127 Z1589 127),(R Z6738 u28 28),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨(R u121 Z2551 121),Z7258,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3775,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z1054,(R (R Z5549 u42 42) u106 106),Z1054,Z1054⟩,⟨(R Z1813 u100 100),Z6824,(R Z1813 u100 100),(R Z1813 u100 100)⟩,⟨(R u126 Z2803 126),Z7518,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u65 Z418 65),(R (R Z4216 u42 42) u106 106),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1206,Z5839,Z1206,Z1206⟩,⟨Z2035,(R Z6938 u80 80),Z2035,Z2035⟩,⟨(R u121 Z2963 121),(R Z7749 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z597 u80 80),Z4594,(R Z597 u80 80),(R Z597 u80 80)⟩,⟨Z1392,Z6374,Z1392,Z1392⟩,⟨(R Z2264 u42 42),Z7120,(R Z2264 u42 42),(R Z2264 u42 42)⟩,Z3327⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3594,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u84 Z906 84),Z5304,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨Z1637,Z6756,Z1637,Z1637⟩,⟨Z2630,Z7313,Z2630,Z2630⟩⟩,⟨⟨(R u7 Z306 7),Z3826,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z5613 u42 42) u106 106),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R Z1841 u52 52),Z6848,(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2847 u63 63),Z7581,(R Z2847 u63 63),(R Z2847 u63 63)⟩⟩,⟨⟨(R u78 Z478 78),(R (R Z4329 u42 42) u106 106),(R u78 Z478 78),(R u78 Z478 78)⟩,⟨(R u57 Z1239 57),Z6006,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2081 u100 100),Z6985,(R Z2081 u100 100),(R Z2081 u100 100)⟩,⟨(R u127 (R u121 Z3056 121) 127),Z7804,(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩,⟨⟨(R u78 Z684 78),Z4769,(R u78 Z684 78),(R u78 Z684 78)⟩,⟨(R u84 Z1435 84),Z6502,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u111 Z2334 111),Z7148,(R u111 Z2334 111),(R u111 Z2334 111)⟩,Z3378⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3642,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z947 84),Z5428,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u65 Z1689 65),(R (R Z6783 u28 28) u80 80),(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2657,(R Z7416 u80 80),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z329 71),Z3861,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1127,(R (R (R Z5670 u42 42) u100 100) u106 106),Z1127,Z1127⟩,⟨(R u102 Z1951 102),Z6873,(R u102 Z1951 102),(R u102 Z1951 102)⟩,⟨(R u127 Z2869 127),Z7619,(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨Z522,Z4399,Z522,Z522⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z6102,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨Z2204,(R Z7038 u80 80),Z2204,Z2204⟩,(R u126 Z3206 126)⟩,⟨⟨(R u71 Z745 71),(R (R Z4859 u42 42) u106 106),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1481,Z6610,Z1481,Z1481⟩,⟨(R u111 Z2440 111),(R Z7191 u80 80),(R u111 Z2440 111),(R u111 Z2440 111)⟩,Z3428⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3690,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1010 84),Z5476,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R u102 Z1757 102),Z6802,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7461 u80 80),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u71 Z361 71),Z3967,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1165 71),(R (R Z5768 u42 42) u106 106),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1984 7),Z6896,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2939 57),Z7705,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z557,(R (R (R Z4475 u42 42) u100 100) u106 106),Z557,Z557⟩,⟨(R Z1364 u28 28),Z6218,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u111 Z2232 111),(R Z7081 u80 80),(R u111 Z2232 111),(R u111 Z2232 111)⟩,(R u127 (R u126 Z3294 126) 127)⟩,⟨⟨(R u1 Z823 1),Z5202,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u126 Z1544 126),Z6718,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R (R Z2506 u80 80) u110 110),Z7220,(R (R Z2506 u80 80) u110 110),(R (R Z2506 u80 80) u110 110)⟩,Z3498⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3550,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z885 u20 20),(R (R Z5274 u42 42) u106 106),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1594 127),Z6742,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7267,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3783,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1064,Z5568,Z1064,Z1064⟩,⟨Z1817,Z6831,Z1817,Z1817⟩,⟨(R u126 (R u102 Z2812 102) 126),(R Z7527 u28 28),(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u65 Z427 65),Z4238,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1213 84),Z5958,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2048,(R Z6942 u80 80),Z2048,Z2048⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7759 u28 28),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨Z618,Z4614,Z618,Z618⟩,⟨Z1423,Z6406,Z1423,Z1423⟩,⟨Z2287,Z7127,Z2287,Z2287⟩,Z3337⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3613,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z910,(R (R Z5342 u42 42) u106 106),Z910,Z910⟩,⟨Z1654,Z6760,Z1654,Z1654⟩,⟨(R Z2635 u52 52),(R Z7358 u28 28),(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u7 Z316 7),Z3830,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1103,Z5628,Z1103,Z1103⟩,⟨(R Z1893 u38 38),Z6852,(R Z1893 u38 38),(R Z1893 u38 38)⟩,⟨(R Z2851 u63 63),(R Z7590 u28 28),(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨Z493,Z4334,Z493,Z493⟩,⟨(R u121 Z1265 121),Z6030,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u57 Z2099 57),(R Z6993 u28 28),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u121 Z3060 121),Z7829,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R (R (R u78 Z701 78) u80 80) u110 110),Z4779,(R (R (R u78 Z701 78) u80 80) u110 110),(R (R (R u78 Z701 78) u80 80) u110 110)⟩,⟨(R u84 Z1440 84),Z6530,(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u62 (R u46 Z2351 46) 62),Z7154,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩,Z3385⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3649,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z969,Z5436,Z969,Z969⟩,⟨(R u65 Z1698 65),(R Z6787 u80 80),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2694 116),(R Z7437 u80 80),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨(R u71 Z333 71),Z3866,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1135 7),(R (R Z5754 u42 42) u106 106),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u102 Z1960 102),Z6884,(R u102 Z1960 102),(R u102 Z1960 102)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7639,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨Z540,(R Z4423 u100 100),Z540,Z540⟩,⟨Z1326,(R Z6130 u28 28),Z1326,Z1326⟩,⟨Z2213,Z7047,Z2213,Z2213⟩,(R u127 (R u111 Z3243 111) 127)⟩,⟨⟨(R u111 (R u71 Z751 71) 111),(R (R Z4863 u42 42) u106 106),(R u111 (R u71 Z751 71) 111),(R u111 (R u71 Z751 71) 111)⟩,⟨Z1490,Z6634,Z1490,Z1490⟩,⟨(R u127 (R u111 Z2446 111) 127),(R Z7195 u80 80),(R u127 (R u111 Z2446 111) 127),(R u127 (R u111 Z2446 111) 127)⟩,Z3445⟩⟩,⟨⟨⟨Z141,Z3696,Z141,Z141⟩,⟨(R u116 (R u84 Z1015 84) 116),Z5494,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1768,Z6809,Z1768,Z1768⟩,⟨Z2749,(R Z7467 u80 80),Z2749,Z2749⟩⟩,⟨⟨(R u71 Z367 71),(R (R Z4010 u42 42) u106 106),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R (R Z5772 u42 42) u106 106),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u7 Z1996 7),Z6903,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2946 57),Z7713,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R Z569 u28 28),(R (R Z4558 u42 42) u106 106),(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1370,(R Z6306 u80 80),Z1370,Z1370⟩,⟨Z2239,Z7096,Z2239,Z2239⟩,(R u126 Z3304 126)⟩,⟨⟨(R u65 Z845 65),(R (R Z5212 u42 42) u106 106),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1554,Z6723,Z1554,Z1554⟩,⟨(R u57 Z2515 57),Z7230,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3505⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3568,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),Z5281,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1600,Z6748,Z1600,Z1600⟩,⟨(R u116 Z2589 116),Z7274,(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R Z270 u38 38),Z3789,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨Z1073,Z5577,Z1073,Z1073⟩,⟨Z1823,Z6835,Z1823,Z1823⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7542,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z436,Z4262,Z436,Z436⟩,⟨(R u84 Z1221 84),Z5974,(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R Z2054 u38 38),Z6959,(R Z2054 u38 38),(R Z2054 u38 38)⟩,⟨(R u57 Z3022 57),Z7772,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u78 Z628 78),Z4683,(R u78 Z628 78),(R u78 Z628 78)⟩,⟨Z1427,Z6430,Z1427,Z1427⟩,⟨(R (R Z2292 u100 100) u106 106),(R Z7132 u28 28),(R (R Z2292 u100 100) u106 106),(R (R Z2292 u100 100) u106 106)⟩,Z3353⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3617,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z935,(R (R Z5375 u42 42) u106 106),Z935,Z935⟩,⟨(R Z1658 u80 80),(R Z6769 u28 28),(R Z1658 u80 80),(R Z1658 u80 80)⟩,⟨(R u116 Z2645 116),(R Z7398 u80 80),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u71 Z320 71),Z3837,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1110,Z5647,Z1110,Z1110⟩,⟨(R u102 Z1898 102),Z6859,(R u102 Z1898 102),(R u102 Z1898 102)⟩,⟨(R u127 Z2856 127),(R Z7596 u28 28),(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨Z500,Z4358,Z500,Z500⟩,⟨(R u121 Z1274 121),Z6050,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u121 Z2121 121),Z7002,(R u121 Z2121 121),(R u121 Z2121 121)⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨Z705,Z4806,Z705,Z705⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z6546 u28 28),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u127 (R u111 Z2430 111) 127),Z7166,(R u127 (R u111 Z2430 111) 127),(R u127 (R u111 Z2430 111) 127)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3658,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u84 Z1001 84),(R (R Z5465 u42 42) u106 106),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u65 Z1704 65),Z6793,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2703 116),(R (R Z7445 u28 28) u80 80),(R u116 Z2703 116),(R u116 Z2703 116)⟩⟩,⟨⟨(R u7 Z337 7),Z3895,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1143 7),(R (R Z5758 u42 42) u106 106),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u102 Z1969 102),Z6888,(R u102 Z1969 102),(R u102 Z1969 102)⟩,⟨(R u116 Z2909 116),Z7660,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩,⟨⟨Z545,(R (R Z4432 u42 42) u106 106),Z545,Z545⟩,⟨Z1339,Z6150,Z1339,Z1339⟩,⟨(R u111 Z2220 111),Z7061,(R u111 Z2220 111),(R u111 Z2220 111)⟩,(R u127 (R u111 Z3247 111) 127)⟩,⟨⟨(R Z779 u14 14),Z4869,(R Z779 u14 14),(R Z779 u14 14)⟩,⟨(R Z1498 u125 125),Z6658,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨(R u46 Z2467 46),Z7203,(R u46 Z2467 46),(R u46 Z2467 46)⟩,Z3470⟩⟩,⟨⟨⟨(R Z165 u20 20),Z3716,(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1032,(R (R (R Z5522 u42 42) u100 100) u106 106),Z1032,Z1032⟩,⟨Z1787,Z6813,Z1787,Z1787⟩,⟨Z2761,(R Z7479 u80 80),Z2761,Z2761⟩⟩,⟨⟨(R u1 Z389 1),Z4038,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1184,(R (R Z5777 u42 42) u106 106),Z1184,Z1184⟩,⟨(R u71 Z2013 71),Z6910,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2951 121),Z7729,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z580,(R (R Z4571 u42 42) u106 106),Z580,Z580⟩,⟨Z1376,(R Z6326 u80 80),Z1376,Z1376⟩,⟨Z2249,Z7101,Z2249,Z2249⟩,Z3318⟩,⟨⟨(R u65 Z853 65),Z5231,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1559,Z6727,Z1559,Z1559⟩,⟨(R u121 Z2535 121),Z7241,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3521⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35899 ok35899)
