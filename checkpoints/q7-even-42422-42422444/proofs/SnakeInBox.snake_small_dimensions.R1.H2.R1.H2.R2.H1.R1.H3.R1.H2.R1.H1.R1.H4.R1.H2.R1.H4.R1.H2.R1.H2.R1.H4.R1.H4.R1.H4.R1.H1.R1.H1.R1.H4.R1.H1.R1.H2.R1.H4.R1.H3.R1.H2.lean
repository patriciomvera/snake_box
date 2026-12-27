import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1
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
private def s27333 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3211631) (lf 90117) (lf 90117)) (node (lf 12953329823) (lf 1035922479141011500) (lf 12953329823) (lf 12953329823)) (node (lf 13624713411) (lf 9372063010803357253738) (lf 13624713411) (lf 13624713411)) (node (lf 1108012517094375590) (lf 936849888703545382) (lf 1108012517094375590) (lf 1108012517094375590))) (node (node (lf 1155211) (lf 1116987274648551468) (lf 1155211) (lf 1155211)) (node (lf 828759099600830600) (lf 1080962874132316212) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 14027415749) (lf 1103512761730449446) (lf 14027415749) (lf 14027415749)) (lf 140203773485231)) (node (node (lf 1204243) (lf 1035953265466703883) (lf 1204243) (lf 1204243)) (node (lf 12953460909) (lf 9371900858127027437632) (lf 12953460909) (lf 12953460909)) (node (lf 1531272257522515988) (lf 7969687068957837836296) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 1121531563521802424)) (node (node (lf 972865490509791368) (lf 1144000075715493916) (lf 972865490509791368) (lf 972865490509791368)) (node (lf 16711622839) (lf 1026943867054456918) (lf 16711622839) (lf 16711622839)) (node (lf 1008928926708908190) (lf 8781316788803793485836) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3195173))) (node (node (node (lf 1204359) (lf 3506553) (lf 1204359) (lf 1204359)) (node (lf 2886000675) (lf 9371954890327439704108) (lf 2886000675) (lf 2886000675)) (node (lf 15369674949) (lf 1103500665089097736) (lf 15369674949) (lf 15369674949)) (node (lf 58830516477995) (lf 8781650074967428808752) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 6346382602072256233604) (lf 1080962874132037643) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 1417261) (lf 8486529193584326639668) (lf 1417261) (lf 1417261)) (node (lf 5436465227) (lf 1103500668712976446) (lf 5436465227) (lf 5436465227)) (lf 132507057660081)) (node (node (lf 46732801122323) (lf 1144046255204073483) (lf 46732801122323) (lf 46732801122323)) (node (lf 11289650596080848748562) (lf 9150593972437638709312) (lf 11289650596080848748562) (lf 11289650596080848748562)) (node (lf 65426780905495) (lf 7305658325498614562824) (lf 65426780905495) (lf 65426780905495)) (lf 140204243140798)) (node (node (lf 8043492070650799079562) (lf 8855473069064303984668) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 12752142506) (lf 1144046255204073558) (lf 12752142506) (lf 12752142506)) (node (lf 123710025113761) (lf 8191327223218675843084) (lf 123710025113761) (lf 123710025113761)) (lf 3522871))) (node (node (node (lf 2483134469) (lf 810733703893778460) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499043) (lf 7084369478396991160372) (lf 99517413499043) (lf 99517413499043)) (node (lf 5973270597) (lf 1103478675661520916) (lf 5973270597) (lf 5973270597)) (node (lf 1071985919098699946) (lf 1071971072872398928) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1302667) (lf 1026926277485690944) (lf 1302667) (lf 1302667)) (node (lf 1433647) (lf 8265006136212335362102) (lf 1433647) (lf 1433647)) (node (lf 16040714443) (lf 5460866824533992112136) (lf 16040714443) (lf 16040714443)) (lf 2023635)) (node (node (lf 117110136348821) (lf 810733700605444124) (lf 117110136348821) (lf 117110136348821)) (node (lf 1098977826827436180) (lf 981901273039814740) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 16711885013) (lf 7231979435594699227144) (lf 16711885013) (lf 16711885013)) (lf 3293449)) (node (node (lf 87971467575436) (lf 8633886968994110799916) (lf 87971467575436) (lf 87971467575436)) (node (lf 11732696719070564040734) (lf 9372026973210245202010) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 15369789635) (lf 7305793441184017317910) (lf 15369789635) (lf 15369789635)) (lf 3211601))) (node (node (node (lf 188423) (lf 810742494416699399) (lf 188423) (lf 188423)) (node (lf 10847144912193109417990) (lf 9150449850652492824628) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 5973352457) (lf 134702523744288) (lf 5973352457) (lf 5973352457)) (lf 69826438324327)) (node (node (lf 3288473609) (lf 136348502523990) (lf 3288473609) (lf 3288473609)) (node (lf 12819226795) (lf 8855446061760190873654) (lf 12819226795) (lf 12819226795)) (node (lf 132506252353681) (lf 7231790284410349322248) (lf 132506252353681) (lf 132506252353681)) (lf 8523800663)) (node (node (lf 12416458903) (lf 8412580074508629049372) (lf 12416458903) (lf 12416458903)) (node (lf 105015642742935) (lf 8855464092651374805076) (lf 105015642742935) (lf 105015642742935)) (node (lf 999919527894007962) (lf 8191327221019652587528) (lf 999919527894007962) (lf 999919527894007962)) (lf 3211543)) (node (node (lf 14966595743) (lf 8486367059599694495788) (lf 14966595743) (lf 14966595743)) (node (lf 1581121) (lf 8855473108646722584676) (lf 1581121) (lf 1581121)) (node (lf 6913024039) (lf 7305766425083811184672) (lf 6913024039) (lf 6913024039)) (lf 3211615)))) (node (node (node (node (lf 286731) (lf 3342703) (lf 286731) (lf 286731)) (node (lf 15100813469) (lf 1144008871808516140) (lf 15100813469) (lf 15100813469)) (node (lf 14161600707) (lf 1103464381204840456) (lf 14161600707) (lf 14161600707)) (node (lf 8121016421) (lf 7674737338654227218470) (lf 8121016421) (lf 8121016421))) (node (node (lf 1155085) (lf 864790093561856052) (lf 1155085) (lf 1155085)) (node (lf 101166882275464) (lf 8412697181293080428596) (lf 101166882275464) (lf 101166882275464)) (node (lf 13624713357) (lf 1103490771766001706) (lf 13624713357) (lf 13624713357)) (lf 9372026984762366017710)) (node (node (lf 1812127763) (lf 1117018060974129252) (lf 1812127763) (lf 1812127763)) (node (lf 132504104607917) (lf 1053947873035206720) (lf 132504104607917) (lf 132504104607917)) (node (lf 119311307530437) (lf 7010483398720960593928) (lf 119311307530437) (lf 119311307530437)) (lf 1999084)) (node (node (lf 972878685320413320) (lf 9150566931048665137180) (lf 972878685320413320) (lf 972878685320413320)) (node (lf 136902151184565) (lf 1117015860944044118) (lf 136902151184565) (lf 136902151184565)) (node (lf 1144036915530023070) (lf 6272586616372495335436) (lf 1144036915530023070) (lf 1144036915530023070)) (lf 3260711))) (node (node (node (lf 1335435) (lf 3416479) (lf 1335435) (lf 1335435)) (node (lf 12013838499) (lf 9150611975841031946284) (lf 12013838499) (lf 12013838499)) (node (lf 1630279) (lf 1103466580496564236) (lf 1630279) (lf 1630279)) (node (lf 1630361895557480490) (lf 891820490707484740) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 253963) (lf 1116991671687872523) (lf 253963) (lf 253963)) (node (lf 24741897609229) (lf 9371972909123995729972) (lf 24741897609229) (lf 24741897609229)) (node (lf 5302214727) (lf 1103500669115629636) (lf 5302214727) (lf 5302214727)) (lf 132507124760752)) (node (node (lf 10537312403) (lf 7822194192156302082076) (lf 10537312403) (lf 10537312403)) (node (lf 12148170899) (lf 9150611986836148224064) (lf 12148170899) (lf 12148170899)) (node (lf 53332287348821) (lf 7305676339897124077576) (lf 53332287348821) (lf 53332287348821)) (lf 3195139)) (node (node (lf 2214830107) (lf 9371999917527620468764) (lf 2214830107) (lf 2214830107)) (node (lf 104465551409306) (lf 8634085152666482901082) (lf 104465551409306) (lf 104465551409306)) (node (lf 123709957996704) (lf 891813891221798932) (lf 123709957996704) (lf 123709957996704)) (lf 3350935))) (node (node (node (lf 4630814725) (lf 85770967367708) (lf 4630814725) (lf 4630814725)) (node (lf 12148056197) (lf 8412535051706494795828) (lf 12148056197) (lf 12148056197)) (node (lf 663623) (lf 1103490770289606676) (lf 663623) (lf 663623)) (node (lf 15906726061) (lf 7674737351848366751806) (lf 15906726061) (lf 15906726061))) (node (node (lf 1433735) (lf 1116998268757737483) (lf 1433735) (lf 1433735)) (node (lf 7449485359) (lf 9150449851752004452406) (lf 7449485359) (lf 7449485359)) (node (lf 1712209) (lf 6124949611188743929864) (lf 1712209) (lf 1712209)) (lf 1728691)) (node (node (lf 47832446984211) (lf 8486313007608072929308) (lf 47832446984211) (lf 47832446984211)) (node (lf 34638307581975) (lf 1080980466318360660) (lf 34638307581975) (lf 34638307581975)) (node (lf 52232909840411) (lf 7453367386077380771848) (lf 52232909840411) (lf 52232909840411)) (lf 3260685)) (node (node (lf 2214846491) (lf 7084369473998944649260) (lf 2214846491) (lf 2214846491)) (node (lf 17114341567) (lf 8855464099248444571744) (lf 17114341567) (lf 17114341567)) (node (lf 15504007331) (lf 7969885235038023893014) (lf 15504007331) (lf 15504007331)) (lf 3424597))) (node (node (node (lf 1237127) (lf 864785690750451723) (lf 1237127) (lf 1237127)) (node (lf 15503646887) (lf 8265096207105371308084) (lf 15503646887) (lf 15503646887)) (node (lf 12175256455500754599946) (lf 1103503965234642976) (lf 12175256455500754599946) (lf 12175256455500754599946)) (lf 110621361578709332299202606)) (node (node (lf 5436219409) (lf 1026940568519524363) (lf 5436219409) (lf 5436219409)) (node (lf 16040583343) (lf 8855464076158700388406) (lf 16040583343) (lf 16040583343)) (node (lf 6107603027) (lf 7969660047360073564168) (lf 6107603027) (lf 6107603027)) (lf 7986667575)) (node (node (lf 14564139159) (lf 9371810766343270563868) (lf 14564139159) (lf 14564139159)) (node (lf 9076653869361651925158) (lf 8855473099850629562452) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 69825498701911) (lf 6051198665889813790732) (lf 69825498701911) (lf 69825498701911)) (lf 3326231)) (node (node (lf 12819095703) (lf 9371810775139363586092) (lf 12819095703) (lf 12819095703)) (node (lf 106115691323553) (lf 9150639028225121796196) (lf 106115691323553) (lf 106115691323553)) (node (lf 61029808365607) (lf 7969876233336327274528) (lf 61029808365607) (lf 61029808365607)) (lf 3408225)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 12953329809) (lf 8855419034664868462636) (lf 12953329809) (lf 12953329809)) (node (lf 8338874188302428700867) (lf 1103475376321282056) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 991335) (lf 936849888971980842) (lf 991335) (lf 991335))) (node (node (lf 9731940485) (lf 98965106901044) (lf 9731940485) (lf 9731940485)) (node (lf 90068884478223274941366282) (lf 9150566944242804670516) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 15906513037) (lf 1103496269726875696) (lf 15906513037) (lf 15906513037)) (lf 9372022478413690945710)) (node (node (lf 14161191059) (lf 1117019160485757030) (lf 14161191059) (lf 14161191059)) (node (lf 16174686353) (lf 8412697187890150195264) (lf 16174686353) (lf 16174686353)) (node (lf 9002984002601856041108) (lf 7674566185375712411656) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1720444884563640382)) (node (node (lf 10404368998033136959498) (lf 8855446047466539712540) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 1581241) (lf 1080989262411497558) (lf 1581241) (lf 1581241)) (node (lf 53332689952801) (lf 828753600296828940) (lf 53332689952801) (lf 53332689952801)) (lf 3195179))) (node (node (node (lf 1597603) (lf 3441023) (lf 1597603) (lf 1597603)) (node (lf 15235113123) (lf 9150620983040286703660) (lf 15235113123) (lf 15235113123)) (node (lf 98531217821735768159698950) (lf 1103478675124649996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411962059) (lf 909835988728627270) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 647199) (lf 100064618528822) (lf 647199) (lf 647199)) (node (lf 95119232770189) (lf 9371981916323250487348) (lf 95119232770189) (lf 95119232770189)) (node (lf 7449731143) (lf 1103500669249847366) (lf 7449731143) (lf 7449731143)) (lf 974899)) (node (node (lf 117110136283283) (lf 8486276978811053899804) (lf 117110136283283) (lf 117110136283283)) (node (lf 1466531) (lf 9150620994035402981440) (lf 1466531) (lf 1466531)) (node (lf 66526963769431) (lf 7305703361494888349704) (lf 66526963769431) (lf 66526963769431)) (lf 3318163)) (node (node (lf 2214830101) (lf 6715425585324827770924) (lf 2214830101) (lf 2214830101)) (node (lf 434221) (lf 8634103167064992415834) (lf 434221) (lf 434221)) (node (lf 6913040483) (lf 7969885233938512265236) (lf 6913040483) (lf 6913040483)) (lf 3260743))) (node (node (node (lf 10000375941) (lf 1035913685262712860) (lf 10000375941) (lf 10000375941)) (node (lf 125906229502117) (lf 7822284277342989189172) (lf 125906229502117) (lf 125906229502117)) (node (lf 581641) (lf 1103490770423824406) (lf 581641) (lf 581641)) (node (lf 1941733) (lf 8191327254005001420868) (lf 1941733) (lf 1941733))) (node (node (lf 1695919) (lf 1035944471588290644) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 1053942375477067830) (lf 4228243495) (lf 4228243495)) (node (lf 6510223377) (lf 7453115184498247565320) (lf 6510223377) (lf 6510223377)) (lf 2007253)) (node (node (lf 84023517546408279781031942) (lf 9371756723147742019612) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11437512784544503480342) (lf 8855419056655101018196) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1558295504352788506) (lf 7674737322161552801800) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3260687)) (node (node (lf 2080595991) (lf 8855256905078282829868) (lf 2080595991) (lf 2080595991)) (node (lf 140200686117039) (lf 9371981940512506298464) (lf 140200686117039) (lf 140200686117039)) (node (lf 6778560549) (lf 7674737332057157451802) (lf 6778560549) (lf 6778560549)) (lf 3408215))) (node (node (node (lf 1188959098322862084) (lf 1026915279751708683) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 11208532105) (lf 8855392017465150701620) (lf 11208532105) (lf 11208532105)) (node (lf 14698537163) (lf 1103490771363348516) (lf 14698537163) (lf 14698537163)) (lf 140203907735783)) (node (node (lf 14026940557) (lf 1117012562409111563) (lf 14026940557) (lf 14026940557)) (node (lf 11216124826914795126800) (lf 954868679890862144) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 7231799291609604079624) (lf 14295916739) (lf 14295916739)) (lf 17114783975)) (node (node (lf 12416360585) (lf 8634031075386093895708) (lf 12416360585) (lf 12416360585)) (node (lf 9076653868811560468630) (lf 9371999948313946046548) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 123710025195727) (lf 828743704692031500) (lf 123710025195727) (lf 123710025195727)) (lf 3277083)) (node (node (lf 1318945) (lf 8412670155297269645356) (lf 1318945) (lf 1318945)) (node (lf 106115624272032) (lf 9372063007504822370404) (lf 106115624272032) (lf 106115624272032)) (node (lf 127008828350631) (lf 936849888569327652) (lf 127008828350631) (lf 127008828350631)) (lf 3391845)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 8265006124671624773776) (lf 8486511174787770613804) (lf 8265006124671624773776) (lf 8265006124671624773776)) (node (lf 55531042021381) (lf 1103489669972656136) (lf 55531042021381) (lf 55531042021381)) (node (lf 991345) (lf 1071957878195994672) (lf 991345) (lf 991345))) (node (node (lf 95118293049477) (lf 1026919680415924276) (lf 95118293049477) (lf 95118293049477)) (node (lf 15772000427) (lf 8634085131775761973300) (lf 15772000427) (lf 15772000427)) (node (lf 129756332376204) (lf 134704134553680) (lf 129756332376204) (lf 129756332376204)) (lf 62129856716849)) (node (node (lf 12013756563) (lf 1117021359509012586) (lf 12013756563) (lf 12013756563)) (node (lf 3691421747) (lf 9371927879724791709760) (lf 3691421747) (lf 3691421747)) (node (lf 52232775720983) (lf 7305649318299359805448) (lf 52232775720983) (lf 52232775720983)) (lf 140204310257855)) (node (node (lf 120407060603027) (lf 8634103132980131954716) (lf 120407060603027) (lf 120407060603027)) (node (lf 12819259563) (lf 1117019159478976598) (lf 12819259563) (lf 12819259563)) (node (lf 1585320401457250336) (lf 7305793435686459179020) (lf 1585320401457250336) (lf 1585320401457250336)) (lf 3244337))) (node (node (node (lf 1409359877) (lf 126452897726475) (lf 1409359877) (lf 1409359877)) (node (lf 10773132750418740527108) (lf 9371999926323713490988) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 126457193447558) (lf 1103496267310956556) (lf 126457193447558) (lf 126457193447558)) (node (lf 1071986469458690250) (lf 1071965575314260038) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 1187975) (lf 1080963975187660854) (lf 1187975) (lf 1187975)) (node (lf 1062946280693907620) (lf 9150666023434607001652) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 14966989007) (lf 1103512764549021776) (lf 14966989007) (lf 14966989007)) (lf 2007267)) (node (node (lf 14295408773) (lf 9371720694350722990108) (lf 14295408773) (lf 14295408773)) (node (lf 99517816152213) (lf 9371999937318829768768) (lf 99517816152213) (lf 99517816152213)) (node (lf 8120901717) (lf 891813890416492552) (lf 8120901717) (lf 8120901717)) (lf 3178761)) (node (node (lf 88521223397517) (lf 8043591158634331406380) (lf 88521223397517) (lf 88521223397517)) (node (lf 69823350956087) (lf 8855473103149164445786) (lf 69823350956087) (lf 69823350956087)) (node (lf 7181492323) (lf 7305631311597431685142) (lf 7181492323) (lf 7181492323)) (lf 3195211))) (node (node (node (lf 13221666949) (lf 1116978478555529244) (lf 13221666949) (lf 13221666949)) (node (lf 30239724199971) (lf 8412580087702768582708) (lf 30239724199971) (lf 30239724199971)) (node (lf 729157) (lf 1103486372645683226) (lf 729157) (lf 729157)) (node (lf 62129856929895) (lf 8191327255104513048646) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 2214731789) (lf 1117009263874179083) (lf 2214731789) (lf 2214731789)) (node (lf 11879702695) (lf 8412697182392592056374) (lf 11879702695) (lf 11879702695)) (node (lf 132506252353743) (lf 5534689829625983565832) (lf 132506252353743) (lf 132506252353743)) (lf 8121147495)) (node (node (lf 10805764245) (lf 7822284264148849655836) (lf 10805764245) (lf 10805764245)) (node (lf 101717107859607) (lf 8855446078252865290324) (lf 101717107859607) (lf 101717107859607)) (node (lf 122060489244874) (lf 7674755336560062316552) (lf 122060489244874) (lf 122060489244874)) (lf 3195157)) (node (node (lf 6375596055) (lf 864785692227010604) (lf 6375596055) (lf 6375596055)) (node (lf 17114325175) (lf 9150666047623862812768) (lf 17114325175) (lf 17114325175)) (node (lf 1099004218327990436) (lf 7305676353091263610912) (lf 1099004218327990436) (lf 1099004218327990436)) (lf 3391835))) (node (node (node (lf 106507) (lf 1053936879865249836) (lf 106507) (lf 106507)) (node (lf 12416589989) (lf 1008905279020646452) (lf 12416589989) (lf 12416589989)) (node (lf 15772377291) (lf 1103489671985922086) (lf 15772377291) (lf 15772377291)) (lf 140203907735727)) (node (node (lf 11879587985) (lf 1080987064931844192) (lf 11879587985) (lf 11879587985)) (node (lf 132503030849709) (lf 8486457142587358347328) (lf 132503030849709) (lf 132503030849709)) (node (lf 981901281160872082) (lf 5903651732698609958920) (lf 981901281160872082) (lf 981901281160872082)) (lf 2039929)) (node (node (lf 14563942537) (lf 981870486714236956) (lf 14563942537) (lf 14563942537)) (node (lf 12953526455) (lf 1026940568519524438) (lf 12953526455) (lf 12953526455)) (node (lf 140202833862815) (lf 7453151215494289850380) (lf 140202833862815) (lf 140202833862815)) (lf 3211553)) (node (node (lf 10625756967207516225552) (lf 9150539918246993887276) (lf 10625756967207516225552) (lf 10625756967207516225552)) (node (lf 4765294659) (lf 9372026979807314968678) (lf 4765294659) (lf 4765294659)) (node (lf 135805189808295) (lf 855785095410728998) (lf 135805189808295) (lf 135805189808295)) (lf 3441003))))) (node (node (node (node (node (lf 155653) (lf 3244399) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 1053936877918928940) (lf 123708011454623) (lf 123708011454623)) (node (lf 14161584323) (lf 9372063014101892137072) (lf 14161584323) (lf 14161584323)) (node (lf 1108016365720617126) (lf 972878685722574886) (lf 1108016365720617126) (lf 1108016365720617126))) (node (node (lf 1269899) (lf 1116987273641295883) (lf 1269899) (lf 1269899)) (node (lf 101166882275492) (lf 1116991671688151092) (lf 101166882275492) (lf 101166882275492)) (node (lf 15906513099) (lf 1103478677137915946) (lf 15906513099) (lf 15906513099)) (lf 140203773452495)) (node (node (lf 1543675923) (lf 1080989263955099748) (lf 1543675923) (lf 1543675923)) (node (lf 11879686289) (lf 981890277923536960) (lf 11879686289) (lf 11879686289)) (node (lf 12544182333624451366932) (lf 6125039683181291503624) (lf 12544182333624451366932) (lf 12544182333624451366932)) (lf 1121531563521802424)) (node (node (lf 972878685320429716) (lf 8265123215508996046876) (lf 972878685320429716) (lf 972878685320429716)) (node (lf 16711622839) (lf 1035951066443415638) (lf 16711622839) (lf 16711622839)) (node (lf 1144037465621479582) (lf 7231799293808627335180) (lf 1144037465621479582) (lf 1144037465621479582)) (lf 3162407))) (node (node (node (lf 1335431) (lf 3539321) (lf 1335431) (lf 1335431)) (node (lf 3422904355) (lf 8486529189186280128556) (lf 3422904355) (lf 3422904355)) (node (lf 14295801989) (lf 1103503963624030216) (lf 14295801989) (lf 14295801989)) (node (lf 1630363545429098570) (lf 891817192172601406) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 253969) (lf 1080962875944468532) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 8634103146174271488052) (lf 26941055131685) (lf 26941055131685)) (node (lf 5436465223) (lf 1103490773510832196) (lf 5436465223) (lf 5436465223)) (lf 132507124990160)) (node (node (lf 46732801187861) (lf 1144050653250650123) (lf 46732801187861) (lf 46732801187861)) (node (lf 12282405043) (lf 8486529200181396406336) (lf 12282405043) (lf 12282405043)) (node (lf 103367511432038939215151174) (lf 7453232278088559411208) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (lf 140203706269886)) (node (node (lf 1286173) (lf 9150620974244193681436) (lf 1286173) (lf 1286173)) (node (lf 12752142490) (lf 1144050653250650198) (lf 12752142490) (lf 12752142490)) (node (lf 123709622460577) (lf 7674566191972782178324) (lf 123709622460577) (lf 123709622460577)) (lf 3162431))) (node (node (node (lf 4630618117) (lf 819740903148535836) (lf 4630618117) (lf 4630618117)) (node (lf 12148121765) (lf 7822239241346715402292) (lf 12148121765) (lf 12148121765)) (node (lf 581701) (lf 134702523645972) (lf 581701) (lf 581701)) (node (lf 16175177963) (lf 999917876880851032) (lf 16175177963) (lf 16175177963))) (node (node (lf 1433739) (lf 1035933476472012864) (lf 1433739) (lf 1433739)) (node (lf 3288719403) (lf 8412580088802280210486) (lf 3288719403) (lf 3288719403)) (node (lf 14966972615) (lf 5534653800828964536328) (lf 14966972615) (lf 14966972615)) (lf 2023603)) (node (node (lf 117110136283269) (lf 8043591149838238384156) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098979476296204436) (lf 1008922871206690900) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 16711950553) (lf 7305766411889671651336) (lf 16711950553) (lf 16711950553)) (lf 3178765)) (node (node (lf 86321998758028) (lf 8855247897879028072492) (lf 86321998758028) (lf 86321998758028)) (node (lf 12953575607) (lf 9372063002007264231514) (lf 12953575607) (lf 12953575607)) (node (lf 15369789603) (lf 7674728322658879438870) (lf 15369789603) (lf 15369789603)) (lf 3342673))) (node (node (node (lf 319495) (lf 810742499986800684) (lf 319495) (lf 319495)) (node (lf 88859811120685952352403462) (lf 9371810779537410097204) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 663561) (lf 1103489671583268896) (lf 663561) (lf 663561)) (lf 110621361578709332567834670)) (node (node (lf 5435957257) (lf 136347495612427) (lf 5435957257) (lf 5435957257)) (node (lf 16040452267) (lf 9150593966940080570422) (lf 16040452267) (lf 16040452267)) (node (lf 1080987069898670224) (lf 7305577260705321746440) (lf 1080987069898670224) (lf 1080987069898670224)) (lf 8523800631)) (node (node (lf 14563942551) (lf 8633941003393546321948) (lf 14563942551) (lf 14563942551)) (node (lf 135802505322663) (lf 9150611997831264501844) (lf 135802505322663) (lf 135802505322663)) (node (lf 1826911) (lf 5534689831825006821388) (lf 1826911) (lf 1826911)) (lf 3227927)) (node (node (lf 10671579287) (lf 8633941012189639344172) (lf 10671579287) (lf 10671579287)) (node (lf 35738356162593) (lf 9150621013826612281444) (lf 35738356162593) (lf 35738356162593)) (node (lf 7449927751) (lf 8191210140623480274976) (lf 7449927751) (lf 7449927751)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3375473) (lf 548875) (lf 548875)) (node (lf 106113677893777) (lf 8265123224305089069100) (lf 106113677893777) (lf 106113677893777)) (node (lf 15235342531) (lf 1103469878763061256) (lf 15235342531) (lf 15235342531)) (node (lf 843877) (lf 7969885243834116915238) (lf 843877) (lf 843877))) (node (node (lf 80999653353768227677749252) (lf 864790088797028363) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 101166882259080) (lf 8486484157588052852788) (lf 101166882259080) (lf 101166882259080)) (node (lf 15906463885) (lf 1103500667370799146) (lf 15906463885) (lf 15906463885)) (lf 8855513644349823500462)) (node (node (lf 10134659219) (lf 1053968763756265483) (lf 10134659219) (lf 10134659219)) (node (lf 132503030833297) (lf 1080969471202082880) (lf 132503030833297) (lf 132503030833297)) (node (lf 119311307415701) (lf 7231844327605877866504) (lf 119311307415701) (lf 119311307415701)) (lf 2089087)) (node (node (lf 1269787) (lf 9371927859933582409756) (lf 1269787) (lf 1269787)) (node (lf 1515701) (lf 1144037459110920278) (lf 1515701) (lf 1515701)) (node (lf 1843297) (lf 7305604284502109274124) (lf 1843297) (lf 1843297)) (lf 3309863))) (node (node (node (lf 1597579) (lf 3359103) (lf 1597579) (lf 1597579)) (node (lf 15235063971) (lf 9371972904725949218860) (lf 15235063971) (lf 15235063971)) (node (lf 5839052867) (lf 1103469879031496716) (lf 5839052867) (lf 5839052867)) (node (lf 131407546245323) (lf 936856486981271620) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 385035) (lf 1116991672963498036) (lf 385035) (lf 385035)) (node (lf 26941055082509) (lf 8634112153373526245428) (lf 26941055082509) (lf 26941055082509)) (node (lf 6375989323) (lf 1103503967650562116) (lf 6375989323) (lf 6375989323)) (lf 132506990543024)) (node (node (lf 12147925139) (lf 774704903586414620) (lf 12147925139) (lf 12147925139)) (node (lf 1499315) (lf 9371972915721065496640) (lf 1499315) (lf 1499315)) (node (lf 5973401685) (lf 7453250292487068925960) (lf 5973401685) (lf 5973401685)) (lf 3227907)) (node (node (lf 15944730714125) (lf 9150666010240467468316) (lf 15944730714125) (lf 15944730714125)) (node (lf 532533) (lf 8855446081551400173658) (lf 532533) (lf 532533)) (node (lf 1013431976446263456) (lf 936849887495585812) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3547567))) (node (node (node (lf 9463472261) (lf 1008892087498440732) (lf 9463472261) (lf 9463472261)) (node (lf 15369412773) (lf 8633895980591412068404) (lf 15369412773) (lf 15369412773)) (node (lf 5436399625) (lf 1103500665894404116) (lf 5436399625) (lf 5436399625)) (node (lf 16175177957) (lf 7969885257028256448574) (lf 16175177957) (lf 16175177957))) (node (node (lf 1695879) (lf 1116998270033264704) (lf 1695879) (lf 1695879)) (node (lf 3154468903) (lf 8412670160794827784246) (lf 3154468903) (lf 3154468903)) (node (lf 6510223439) (lf 6493884492663606050824) (lf 6510223439) (lf 6510223439)) (lf 1108019663920054450)) (node (node (lf 10256632915856606773254) (lf 8633886960198017777692) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 11437260579116744491030) (lf 1117009263874195540) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1558297154224275530) (lf 7674728314962298044424) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3162383)) (node (node (lf 2214846487) (lf 8264961094718503436332) (lf 2214846487) (lf 2214846487)) (node (lf 106115691372719) (lf 9150612004428334268512) (lf 106115691372719) (lf 106115691372719)) (node (lf 15772442819) (lf 7305631313796454940698) (lf 15772442819) (lf 15772442819)) (lf 3473749))) (node (node (node (lf 1368199) (lf 954857684640038923) (lf 1368199) (lf 1368199)) (node (lf 8486322024707295297670) (lf 8412670159695316156468) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 12175328513094792527882) (lf 1103475378200330276) (lf 12175328513094792527882) (lf 12175328513094792527882)) (lf 132507192090855)) (node (node (lf 9731940489) (lf 1035947767908483083) (lf 9731940489) (lf 9731940489)) (node (lf 1450033) (lf 8855473083357955145782) (lf 1450033) (lf 1450033)) (node (lf 6107619411) (lf 8191020976244990836744) (lf 6107619411) (lf 6107619411)) (lf 17114800375)) (node (node (lf 10805747849) (lf 954848888681562140) (lf 10805747849) (lf 10805747849)) (node (lf 9076653869361651925142) (lf 9371981933915436531796) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 69825364451415) (lf 6124985642184786214924) (lf 69825364451415) (lf 69825364451415)) (lf 3162395)) (node (node (lf 14966579351) (lf 954857684774584364) (lf 14966579351) (lf 14966579351)) (node (lf 106115288670369) (lf 9371999957110039068772) (lf 106115288670369) (lf 106115288670369)) (node (lf 61029808136231) (lf 8191237162221244547104) (lf 61029808136231) (lf 61029808136231)) (lf 3440993)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 15100813457) (lf 9150566939844758159404) (lf 15100813457) (lf 15100813457)) (node (lf 1613893) (lf 1103478674856214536) (lf 1613893) (lf 1613893)) (node (lf 8121098341) (lf 7674737340853250474026) (lf 8121098341) (lf 8121098341))) (node (node (lf 95118293082253) (lf 1008905281637974068) (lf 95118293082253) (lf 95118293082253)) (node (lf 10994736874783047434250) (lf 9371927873127721943092) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 15906414733) (lf 1103500667773452336) (lf 15906414733) (lf 15906414733)) (lf 1974385)) (node (node (lf 10403111059) (lf 1117019159478976523) (lf 10403111059) (lf 10403111059)) (node (lf 132504104607889) (lf 8634058116775067467840) (lf 132504104607889) (lf 132504104607889)) (node (lf 1098995421161226388) (lf 8191075019440519381000) (lf 1098995421161226388) (lf 1098995421161226388)) (lf 1720444884563509310)) (node (node (lf 10671595675) (lf 9150593952646429409308) (lf 10671595675) (lf 10671595675)) (node (lf 16711688377) (lf 1117018059967332438) (lf 16711688377) (lf 16711688377)) (node (lf 53332287299617) (lf 7453232280287582666764) (lf 53332287299617) (lf 53332287299617)) (lf 3244331))) (node (node (node (lf 7158066364012550996100) (lf 3473791) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8338730055520019054755) (lf 9371981911925203976236) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 127007486173379) (lf 134702523580428) (lf 127007486173379) (lf 127007486173379)) (node (lf 131407411962027) (lf 936857586492899398) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 647215) (lf 1008906381149601846) (lf 647215) (lf 647215)) (node (lf 97318390243469) (lf 8855491096656953032756) (lf 97318390243469) (lf 97318390243469)) (node (lf 7449862223) (lf 1103503967784779846) (lf 7449862223) (lf 7449862223)) (lf 811091)) (node (node (lf 12147990677) (lf 8633850931400998748188) (lf 12147990677) (lf 12147990677)) (node (lf 1466515) (lf 9371981922920320254016) (lf 1466515) (lf 1466515)) (node (lf 8120901719) (lf 7453277314084833198088) (lf 8120901719) (lf 8120901719)) (lf 3514795)) (node (node (lf 1946329101) (lf 7084360466799689891884) (lf 1946329101) (lf 1946329101)) (node (lf 434205) (lf 8855464095949909688410) (lf 434205) (lf 434205)) (node (lf 7181475939) (lf 8191246162823429537812) (lf 7181475939) (lf 7181475939)) (lf 3293511))) (node (node (node (lf 11074117765) (lf 1035913683047514123) (lf 11074117765) (lf 11074117765)) (node (lf 125906229436549) (lf 864790090273521716) (lf 125906229436549) (lf 125906229436549)) (node (lf 5973352517) (lf 1103500666028621846) (lf 5973352517) (lf 5973352517)) (node (lf 15906676909) (lf 7969903275824812474438) (lf 15906676909) (lf 15906676909))) (node (node (lf 7600842271574581133446) (lf 1035944469373550603) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 7449468967) (lf 1080963973643943990) (lf 7449468967) (lf 7449468967)) (node (lf 12396716473473078771728) (lf 7674476113383164837896) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 2007221)) (node (node (lf 12282159251) (lf 7084369465202851627036) (lf 12282159251) (lf 12282159251)) (node (lf 101717107957911) (lf 9150566961834990714964) (lf 101717107957911) (lf 101717107957911)) (node (lf 12765570287405265141786) (lf 7969885227341442498568) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3293455)) (node (node (lf 4228112411) (lf 9150404810258172526636) (lf 4228112411) (lf 4228112411)) (node (lf 140200686117023) (lf 8855491120846208843872) (lf 140200686117023) (lf 140200686117023)) (node (lf 1603336999258325028) (lf 7305649331493499338784) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 3424599))) (node (node (node (lf 1122437) (lf 1026915282369413164) (lf 1122437) (lf 1122437)) (node (lf 12416589991) (lf 9150539922645040398388) (lf 12416589991) (lf 12416589991)) (node (lf 15772278987) (lf 1103496268921569316) (lf 15772278987) (lf 15772278987)) (lf 132507192058063)) (node (node (lf 10805715081) (lf 1144034161180262490) (lf 10805715081) (lf 10805715081)) (node (lf 11216124835161333678096) (lf 8043735284817523802176) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 14295916691) (lf 7305586267904576503816) (lf 14295916691) (lf 14295916691)) (lf 17114783927)) (node (node (lf 14563844233) (lf 8855392004271011168284) (lf 14563844233) (lf 14563844233)) (node (lf 106115288719541) (lf 9150666041026793046100) (lf 106115288719541) (lf 106115288719541)) (node (lf 140202833862875) (lf 7010429357724455305228) (lf 140202833862875) (lf 140202833862875)) (lf 3326235)) (node (node (lf 53330676293661) (lf 8486457131592242069548) (lf 53330676293661) (lf 53330676293661)) (node (lf 106115624206496) (lf 9150639029324633423974) (lf 106115624206496) (lf 106115624206496)) (node (lf 135805726941383) (lf 7674737337554715590692) (lf 135805726941383) (lf 135805726941383)) (lf 3424613)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 1335331) (lf 8634085127377715462188) (lf 1335331) (lf 1335331)) (node (lf 14295802051) (lf 1103490769484300296) (lf 14295802051) (lf 14295802051)) (node (lf 1925227) (lf 7305766433879904206896) (lf 1925227) (lf 1925227))) (node (node (lf 10537246853) (lf 1035926879402246196) (lf 10537246853) (lf 10537246853)) (node (lf 11745452195) (lf 8855446060660679245876) (lf 11745452195) (lf 11745452195)) (node (lf 129755929673868) (lf 134704671424600) (lf 129755929673868) (lf 129755929673868)) (lf 7583965233)) (node (node (lf 14161240211) (lf 1117021358502264843) (lf 14161240211) (lf 14161240211)) (node (lf 3557187619) (lf 8412724209487914467392) (lf 3557187619) (lf 3557187619)) (node (lf 48934106488855) (lf 7674584199774221926408) (lf 48934106488855) (lf 48934106488855)) (lf 140203773386943)) (node (node (lf 14698127515) (lf 8855464061865049227292) (lf 14698127515) (lf 14698127515)) (node (lf 12819259547) (lf 1080992560946430038) (lf 12819259547) (lf 12819259547)) (node (lf 1585320401054597152) (lf 7453376395475658784780) (lf 1585320401054597152) (lf 1585320401054597152)) (lf 3309873))) (node (node (node (lf 2483101701) (lf 131950455947275) (lf 2483101701) (lf 2483101701)) (node (lf 11611185315) (lf 9150666019036560490540) (lf 11611185315) (lf 11611185315)) (node (lf 126457663250566) (lf 1103469879568367636) (lf 126457663250566) (lf 126457663250566)) (node (lf 1071986469458690218) (lf 936859785516154954) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1302673) (lf 1116992771199516683) (lf 1302673) (lf 1302673)) (node (lf 1062946280693907596) (lf 9372026952319524274228) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 16040730831) (lf 1103503968992739416) (lf 16040730831) (lf 16040730831)) (lf 2007251)) (node (node (lf 14295670933) (lf 6715425576528734748700) (lf 14295670933) (lf 14295670933)) (node (lf 1098979476296319140) (lf 9150666030031676768320) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 8120967257) (lf 936849886690279432) (lf 8120967257) (lf 8120967257)) (lf 3211529)) (node (node (lf 86322065875085) (lf 8264952087519248678956) (lf 86322065875085) (lf 86322065875085)) (node (lf 11732417495893667069982) (lf 8855491117547673960538) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 7181459491) (lf 828753600967917590) (lf 7181459491) (lf 7181459491)) (lf 3260747))) (node (node (node (lf 13221798021) (lf 1116978477548142603) (lf 13221798021) (lf 13221798021)) (node (lf 56628540137507) (lf 8486367063997741006900) (lf 56628540137507) (lf 56628540137507)) (node (lf 5973254153) (lf 1103490770692259866) (lf 5973254153) (lf 5973254153)) (node (lf 69826572574827) (lf 8781623065464292442182) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 3288473613) (lf 123154362794070) (lf 3288473613) (lf 3288473613)) (node (lf 12819243183) (lf 9150566945342316298294) (lf 12819243183) (lf 12819243183)) (node (lf 16175079633) (lf 5903624711100845686792) (lf 16175079633) (lf 16175079633)) (lf 8121147479)) (node (node (lf 10134659209) (lf 864776896133988380) (lf 10134659209) (lf 10134659209)) (node (lf 135802102669463) (lf 9150593983432754987092) (lf 135802102669463) (lf 135802102669463)) (node (lf 122060489244826) (lf 7969903241739952013320) (lf 122060489244826) (lf 122060489244826)) (lf 3227925)) (node (node (lf 6375858207) (lf 8043645201829859950636) (lf 6375858207) (lf 6375858207)) (node (lf 17114325167) (lf 9372026976508780085344) (lf 17114325167) (lf 17114325167)) (node (lf 9003074083391570215076) (lf 7305703374689027883040) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 3440987))) (node (node (node (lf 221195) (lf 1053936877918584843) (lf 221195) (lf 221195)) (node (lf 11879620745) (lf 1026919677798563892) (lf 11879620745) (lf 11879620745)) (node (lf 120410416439491) (lf 1103490771497566246) (lf 120410416439491) (lf 120410416439491)) (lf 140203773485287)) (node (node (lf 14027071633) (lf 1117015861950873696) (lf 14027071633) (lf 14027071633)) (node (lf 12953460911) (lf 8634031095177303195712) (lf 12953460911) (lf 12953460911)) (node (lf 1744981) (lf 7305604282303086018568) (lf 1744981) (lf 1744981)) (lf 206716307161176)) (node (node (lf 14564139169) (lf 1008892084881113116) (lf 14564139169) (lf 14564139169)) (node (lf 12953526455) (lf 1035947767908483158) (lf 12953526455) (lf 12953526455)) (node (lf 140202699612367) (lf 7674512144379207122956) (lf 140202699612367) (lf 140202699612367)) (lf 3244321)) (node (node (lf 10805829789) (lf 981879282807259180) (lf 10805829789) (lf 10805829789)) (node (lf 5033730115) (lf 9372063008604333998182) (lf 5033730115) (lf 5033730115)) (node (lf 1108016365720846534) (lf 882806693175001126) (lf 1108016365720846534) (lf 1108016365720846534)) (lf 3457387))))) (node (node (node (node (node (lf 286725) (lf 3285391) (lf 286725) (lf 286725)) (node (lf 10805813393) (lf 1080958476085805100) (lf 10805813393) (lf 10805813393)) (node (lf 15235326147) (lf 1103458883646619656) (lf 15235326147) (lf 15235326147)) (node (lf 9076870067985174806694) (lf 999900283486847014) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 1400971) (lf 1144008871808172043) (lf 1400971) (lf 1400971)) (node (lf 96768164659336) (lf 1144013269855027252) (lf 96768164659336) (lf 96768164659336)) (node (lf 14027415693) (lf 134702523826218) (lf 14027415693) (lf 14027415693)) (lf 140203773452463)) (node (node (lf 1812111379) (lf 1080989262411497483) (lf 1812111379) (lf 1812111379)) (node (lf 16174686381) (lf 1026926274868330560) (lf 16174686381) (lf 16174686381)) (node (lf 1531270608053633044) (lf 6272613635771236352008) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 136905573990584)) (node (node (lf 972878684649324680) (lf 8634058096983858167836) (lf 972878684649324680) (lf 972878684649324680)) (node (lf 12953526453) (lf 1053965465221333078) (lf 12953526453) (lf 12953526453)) (node (lf 9371954918371161129118) (lf 7305586270103599759372) (lf 9371954918371161129118) (lf 9371954918371161129118)) (lf 3211559))) (node (node (node (lf 1597575) (lf 3187075) (lf 1597575) (lf 1597575)) (node (lf 11208532131) (lf 8634103141776224976940) (lf 11208532131) (lf 11208532131)) (node (lf 15369543813) (lf 1103512759717183496) (lf 15369543813) (lf 15369543813)) (node (lf 1630363545429098538) (lf 936853188446388286) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 385041) (lf 1116991671687872519) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 8855464075059188760628) (lf 26941055131661) (lf 26941055131661)) (node (lf 6376005711) (lf 1103492972534120516) (lf 6376005711) (lf 6376005711)) (lf 132507124990128)) (node (node (lf 10182836931262867980292) (lf 6641602571436743295004) (lf 10182836931262867980292) (lf 10182836931262867980292)) (node (lf 1482931) (lf 8634103152771341254720) (lf 1482931) (lf 1482931)) (node (lf 103367511432038939215151126) (lf 7674593206973476683784) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 1148553160883421374)) (node (node (lf 18143888236565) (lf 8855491083462813499420) (lf 18143888236565) (lf 18143888236565)) (node (lf 12752076954) (lf 8412724223781565628506) (lf 12752076954) (lf 12752076954)) (node (lf 123709958062288) (lf 8191075026037589147668) (lf 123709958062288) (lf 123709958062288)) (lf 3244351))) (node (node (node (lf 2483200005) (lf 864776899422322716) (lf 2483200005) (lf 2483200005)) (node (lf 11611185285) (lf 819754093999734836) (lf 11611185285) (lf 11611185285)) (node (lf 4765294601) (lf 1103486372243030036) (lf 4765294601) (lf 4765294601)) (node (lf 15906726117) (lf 1071975470918910040) (lf 15906726117) (lf 15906726117))) (node (node (lf 1695883) (lf 1035933474257109003) (lf 1695883) (lf 1695883)) (node (lf 3288719399) (lf 8486367065097252634678) (lf 3288719399) (lf 3288719399)) (node (lf 16040714439) (lf 5682227753418909384712) (lf 16040714439) (lf 16040714439)) (lf 1859795)) (node (node (lf 7822230220957683957892) (lf 8264952078723155656732) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1499191) (lf 1026937269984608340) (lf 1499191) (lf 1499191)) (node (lf 136354476007636) (lf 7674701293364533772296) (lf 136354476007636) (lf 136354476007636)) (lf 3195149)) (node (node (lf 87971467526284) (lf 9150395803058917769260) (lf 87971467526284) (lf 87971467526284)) (node (lf 12953575599) (lf 8486529217773582450784) (lf 12953575599) (lf 12953575599)) (node (lf 15772475619) (lf 8191237156723686408214) (lf 15772475619) (lf 15772475619)) (lf 3375445))) (node (node (node (lf 581639) (lf 810742494416699403) (lf 581639) (lf 581639)) (node (lf 15503515811) (lf 954862082821095476) (lf 15503515811) (lf 15503515811)) (node (lf 729097) (lf 1103490771094913056) (lf 729097) (lf 729097)) (lf 110620845065368920025317422)) (node (node (lf 3288604689) (lf 136348770959446) (lf 3288604689) (lf 3288604689)) (node (lf 12819226791) (lf 9371954895824997842998) (lf 12819226791) (lf 12819226791)) (node (lf 1728595) (lf 7453151213295266594824) (lf 1728595) (lf 1728595)) (lf 7986798679)) (node (node (lf 12416376969) (lf 8855301932278463594524) (lf 12416376969) (lf 12416376969)) (node (lf 135801968320663) (lf 9371972926716181774420) (lf 135801968320663) (lf 135801968320663)) (node (lf 53332690034775) (lf 5682263784414951669772) (lf 53332690034775) (lf 53332690034775)) (lf 3277079)) (node (node (lf 12819095707) (lf 8855301941074556616748) (lf 12819095707) (lf 12819095707)) (node (lf 106115691389105) (lf 9371981942711529554020) (lf 106115691389105) (lf 106115691389105)) (node (lf 7449927719) (lf 7305793446681575456800) (lf 7449927719) (lf 7449927719)) (lf 3342687)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 123705863938193) (lf 8412697176895033917484) (lf 123705863938193) (lf 123705863938193)) (node (lf 14161633475) (lf 1103472077786349576) (lf 14161633475) (lf 14161633475)) (node (lf 8121098343) (lf 7305703380186586021930) (lf 8121098343) (lf 8121098343))) (node (node (lf 9887580933094851559428) (lf 954862086109429812) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 1400875) (lf 8634058110177997701172) (lf 1400875) (lf 1400875)) (node (lf 15906513093) (lf 1103489672657010736) (lf 15906513093) (lf 15906513093)) (lf 9372026984762365821102)) (node (node (lf 10403094675) (lf 1080990363466727526) (lf 10403094675) (lf 10403094675)) (node (lf 12953460881) (lf 1116998268757917760) (lf 12953460881) (lf 12953460881)) (node (lf 1098997070630109380) (lf 7305631303900850290696) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 69826438225983)) (node (node (lf 10404098780955983101962) (lf 8412724189696705167388) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 16711622837) (lf 1035953265466703958) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018385) (lf 8781343810401557757964) (lf 53332690018385) (lf 53332690018385)) (lf 3326247))) (node (node (node (lf 1335443) (lf 3383707) (lf 1335443) (lf 1335443)) (node (lf 11476983971) (lf 8634112148975479734316) (lf 11476983971) (lf 11476983971)) (node (lf 5839118407) (lf 1103472078054785036) (lf 5839118407) (lf 5839118407)) (node (lf 131407546245291) (lf 999906881764573252) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 647179) (lf 1144013270459334708) (lf 647179) (lf 647179)) (node (lf 97318390292645) (lf 8855473082258443518004) (lf 97318390292645) (lf 97318390292645)) (node (lf 7449731147) (lf 1103492972668338246) (lf 7449731147) (lf 7449731147)) (lf 974947)) (node (node (lf 99516339626131) (lf 8264916049926136627228) (lf 99516339626131) (lf 99516339626131)) (node (lf 12282388643) (lf 8634112159970596012096) (lf 12282388643) (lf 12282388643)) (node (lf 66526426882133) (lf 7674611221371986198536) (lf 66526426882133) (lf 66526426882133)) (lf 3260675)) (node (node (lf 1946378261) (lf 9372026939125384740892) (lf 1946378261) (lf 1946378261)) (node (lf 532525) (lf 9150593986731289870426) (lf 532525) (lf 532525)) (node (lf 123709555343520) (lf 7305793440084505690132) (lf 123709555343520) (lf 123709555343520)) (lf 3211591))) (node (node (node (lf 11074084997) (lf 1008892087766876188) (lf 11074084997) (lf 11074084997)) (node (lf 15369281669) (lf 8855256909476329340980) (lf 15369281669) (lf 15369281669)) (node (lf 729159) (lf 134702523662358) (lf 729159) (lf 729159)) (node (lf 1974509) (lf 7969885260326791331908) (lf 1974509) (lf 1974509))) (node (node (lf 1433759) (lf 116557292945492) (lf 1433759) (lf 1433759)) (node (lf 4228243499) (lf 9150539923744552026166) (lf 4228243499) (lf 4228243499)) (node (lf 7583965263) (lf 7231754255613330292744) (lf 7583965263) (lf 7583965263)) (lf 2040053)) (node (node (lf 10256777031044682629126) (lf 8855247889082935050268) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11437512784544503578662) (lf 8265123246295321624660) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 1558297154224275482) (lf 7969876220142187741192) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3211535)) (node (node (lf 4228128799) (lf 8412535047308448284716) (lf 4228128799) (lf 4228128799)) (node (lf 106115691372703) (lf 9371972933313251541088) (lf 106115691372703) (lf 106115691372703)) (node (lf 15772442787) (lf 828753601236353050) (lf 15772442787) (lf 15772442787)) (lf 3490133))) (node (node (node (lf 1630343) (lf 981879282806915079) (lf 1630343) (lf 1630343)) (node (lf 11879637157) (lf 8486457135990288580660) (lf 11879637157) (lf 11879637157)) (node (lf 99740291233317385788735498) (lf 1103478676735262756) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (lf 140203907735787)) (node (node (lf 10805715085) (lf 1053962168632688730) (lf 10805715085) (lf 10805715085)) (node (lf 62126769446957) (lf 9371999931821271629878) (lf 62126769446957) (lf 62126769446957)) (node (lf 5839151171) (lf 8781316786604770230280) (lf 5839151171) (lf 5839151171)) (lf 16712130791)) (node (node (lf 12416458901) (lf 8412670146501176623132) (lf 12416458901) (lf 12416458901)) (node (lf 9076626847213796245654) (lf 8855491114249139077204) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 105784551419033653416149022) (lf 6272559594774731063308) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3195163)) (node (node (lf 14966841503) (lf 8043735273822407524396) (lf 14966841503) (lf 14966841503)) (node (lf 869299194036617376) (lf 9150666049822886068324) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 131407143526599) (lf 7674737335355692335136) (lf 131407143526599) (lf 131407143526599)) (lf 3490145)))) (node (node (node (node (lf 1106053) (lf 3506547) (lf 1106053) (lf 1106053)) (node (lf 15101075617) (lf 9371927868729675431980) (lf 15101075617) (lf 15101075617)) (node (lf 55531042021443) (lf 134702523547656) (lf 55531042021443) (lf 55531042021443)) (node (lf 925797) (lf 891813893100847152) (lf 925797) (lf 925797))) (node (node (lf 10537279629) (lf 1026919680147488820) (lf 10537279629) (lf 10537279629)) (node (lf 11745468587) (lf 8412724202890844700724) (lf 11745468587) (lf 11745468587)) (node (lf 129756332376260) (lf 134703329247300) (lf 129756332376260) (lf 129756332376260)) (lf 7584211025)) (node (node (lf 12013723795) (lf 1144040758250029158) (lf 12013723795) (lf 12013723795)) (node (lf 8855301943827497320592) (lf 8855419045659984740416) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 1098997070629994644) (lf 8781370829800298774536) (lf 1098997070629994644) (lf 1098997070629994644)) (lf 1720444884026638398)) (node (node (lf 120407194837147) (lf 9371954881531346681884) (lf 120407194837147) (lf 120407194837147)) (node (lf 16711688377) (lf 1144039658134208598) (lf 16711688377) (lf 16711688377)) (node (lf 1585320401457315920) (lf 891813890684928012) (lf 1585320401457315920) (lf 1585320401457315920)) (lf 3178801))) (node (node (node (lf 1089541) (lf 3506559) (lf 1089541) (lf 1089541)) (node (lf 1351717) (lf 8855491092258906521644) (lf 1351717) (lf 1351717)) (node (lf 113263053914246) (lf 1103489670241091596) (lf 113263053914246) (lf 113263053914246)) (node (lf 131407411765419) (lf 972886383511928902) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 81605370723245044590002182) (lf 1035927978913873974) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 130304007577765) (lf 9150639001836842729524) (lf 130304007577765) (lf 130304007577765)) (node (lf 14027448523) (lf 1103512763877933126) (lf 14027448523) (lf 14027448523)) (lf 1666396739890462770)) (node (node (lf 14295474325) (lf 8855211860285916020764) (lf 14295474325) (lf 14295474325)) (node (lf 1482805) (lf 8855491103254022799424) (lf 1482805) (lf 1482805)) (node (lf 6510288981) (lf 7674638242969750470664) (lf 6510288981) (lf 6510288981)) (lf 3547567)) (node (node (lf 10477894764999764770828) (lf 7822230229749414133804) (lf 10477894764999764770828) (lf 10477894764999764770828)) (node (lf 368669) (lf 9150612001129799385178) (lf 368669) (lf 368669)) (node (lf 6778806339) (lf 8191291198819703324692) (lf 6778806339) (lf 6778806339)) (lf 3342663))) (node (node (node (lf 13221601413) (lf 1053928083772227612) (lf 13221601413) (lf 13221601413)) (node (lf 8412526040113556504708) (lf 8043645206227906461748) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 663621) (lf 1103469879971020826) (lf 663621) (lf 663621)) (node (lf 1941677) (lf 7969930297422576746566) (lf 1941677) (lf 1941677))) (node (node (lf 1187857) (lf 1053958870097805396) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 1116992771199778870) (lf 7449600047) (lf 7449600047)) (node (lf 15101206735) (lf 7969624018563054534664) (lf 15101206735) (lf 15101206735)) (lf 2023543)) (node (node (lf 12282224791) (lf 8855256896282189807644) (lf 12282224791) (lf 12282224791)) (node (lf 105015777091751) (lf 8412724220483030745172) (lf 105015777091751) (lf 105015777091751)) (node (lf 122610245066907) (lf 8191246156226359771144) (lf 122610245066907) (lf 122610245066907)) (lf 3326223)) (node (node (lf 6375596059) (lf 9371765739143089799212) (lf 6375596059) (lf 6375596059)) (node (lf 12819292335) (lf 9150639026026098540640) (lf 12819292335) (lf 12819292335)) (node (lf 1099008066820260036) (lf 828753601639006240) (lf 1099008066820260036) (lf 1099008066820260036)) (lf 3490135))) (node (node (node (lf 1187977) (lf 1035922479140667403) (lf 1187977) (lf 1187977)) (node (lf 11879637129) (lf 9371900851529957670964) (lf 11879637129) (lf 11879637129)) (node (lf 14698504387) (lf 1103500666968145956) (lf 14698504387) (lf 14698504387)) (lf 132507192058031)) (node (node (lf 11879456905) (lf 1035951068658057312) (lf 11879456905) (lf 11879456905)) (node (lf 11879702701) (lf 8265096213702441074752) (lf 11879702701) (lf 11879702701)) (node (lf 14698569923) (lf 7674521149379438624776) (lf 14698569923) (lf 14698569923)) (lf 16577781943)) (node (node (lf 14564139157) (lf 9150539909450900865052) (lf 14564139157) (lf 14564139157)) (node (lf 12416639157) (lf 9372026969911710318676) (lf 12416639157) (lf 12416639157)) (node (lf 123710025195679) (lf 7231790286609372577804) (lf 123710025195679) (lf 123710025195679)) (lf 3522845)) (node (node (lf 10625612834976808796176) (lf 8634031084182186917932) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 106115221553312) (lf 9371999958209550696550) (lf 106115221553312) (lf 106115221553312)) (node (lf 135805726941351) (lf 828755801064947750) (lf 135805726941351) (lf 135805726941351)) (lf 3457381)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 2617548835) (lf 8855446056262632734764) (lf 2617548835) (lf 2617548835)) (node (lf 15369543875) (lf 1103492968507588616) (lf 15369543875) (lf 15369543875)) (node (lf 61030076801099) (lf 7674737344151785357360) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 11610988677) (lf 1035926877187244043) (lf 11610988677) (lf 11610988677)) (node (lf 15772016811) (lf 9150593965840568942644) (lf 15772016811) (lf 15772016811)) (node (lf 129756332327052) (lf 1103489673596534846) (lf 129756332327052) (lf 129756332327052)) (lf 1657386792661942320)) (node (node (lf 7748434236364146507923) (lf 1117024658043895920) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3691405347) (lf 8486511185782886891584) (lf 3691405347) (lf 3691405347)) (node (lf 47834326425623) (lf 828753600028393480) (lf 47834326425623) (lf 47834326425623)) (lf 140204243271902)) (node (node (lf 14698143899) (lf 9150611967044938924060) (lf 14698143899) (lf 14698143899)) (node (lf 12819194011) (lf 1117021358502264918) (lf 12819194011) (lf 12819194011)) (node (lf 123710025179345) (lf 7674737324360576057356) (lf 123710025179345) (lf 123710025179345)) (lf 3277107))) (node (node (node (lf 4630585349) (lf 774704906874748956) (lf 4630585349) (lf 4630585349)) (node (lf 12148056227) (lf 9372026947921477763116) (lf 12148056227) (lf 12148056227)) (node (lf 1035941177349128326) (lf 1103472078591655956) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 1071986469458493610) (lf 972891881070067792) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1433745) (lf 105562176667712) (lf 1433745) (lf 1433745)) (node (lf 1062944631225090188) (lf 9372062981116543303732) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 13893198023) (lf 1103512765085892696) (lf 13893198023) (lf 13893198023)) (lf 2007219)) (node (node (lf 99516339626117) (lf 7084360458003596869660) (lf 99516339626117) (lf 99516339626117)) (node (lf 1098979476296319124) (lf 9372026958916594040896) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 136904298930389) (lf 972878683709308936) (lf 136904298930389) (lf 136904298930389)) (lf 3227913)) (node (node (lf 88521223348365) (lf 8412526040109193527340) (lf 88521223348365) (lf 88521223348365)) (node (lf 11732696719620923834398) (lf 9150639022727563657306) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 15504023779) (lf 891813891356016662) (lf 15504023779) (lf 15504023779)) (lf 3342667))) (node (node (node (lf 1105927) (lf 1116978478823964700) (lf 1105927) (lf 1105927)) (node (lf 10846928735012479320070) (lf 8633941016587685855284) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 565257) (lf 1103492969715548186) (lf 565257) (lf 565257)) (node (lf 62129856929839) (lf 8191327257303536304202) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 5435957261) (lf 126452897726550) (lf 5435957261) (lf 5435957261)) (node (lf 16040468655) (lf 8412724203990356328502) (lf 16040468655) (lf 16040468655)) (node (lf 15101206673) (lf 6124985639985762959368) (lf 15101206673) (lf 15101206673)) (lf 8121147447)) (node (node (lf 14563860629) (lf 8043645193033766928412) (lf 14563860629) (lf 14563860629)) (node (lf 105015642841255) (lf 8486529211176512684116) (lf 105015642841255) (lf 105015642841255)) (node (lf 122060489179290) (lf 7969930263337716285448) (lf 122060489179290) (lf 122060489179290)) (lf 3277077)) (node (node (lf 10805829787) (lf 8265006130714777223212) (lf 10805829787) (lf 10805829787)) (node (lf 17114325151) (lf 9372063005305799114848) (lf 17114325151) (lf 17114325151)) (node (lf 1099008066820014244) (lf 891813892027105312) (lf 1099008066820014244) (lf 1099008066820014244)) (lf 3473755))) (node (node (node (lf 352267) (lf 1080958476085461003) (lf 352267) (lf 352267)) (node (lf 12416491657) (lf 1035926877187522612) (lf 12416491657) (lf 12416491657)) (node (lf 129207314768067) (lf 1103496269055787046) (lf 129207314768067) (lf 129207314768067)) (lf 131407411994831)) (node (node (lf 14027202705) (lf 1117015860944044043) (lf 14027202705) (lf 14027202705)) (node (lf 16174686383) (lf 8855392024062220468288) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 7453178234893030866952) (lf 48933972254741) (lf 48933972254741)) (lf 136905708437720)) (node (node (lf 14564139145) (lf 1080949679992782876) (lf 14564139145) (lf 14564139145)) (node (lf 136902151184567) (lf 1080983764853276758) (lf 136902151184567) (lf 136902151184567)) (node (lf 140202699612319) (lf 7969660049559096819724) (lf 140202699612319) (lf 140202699612319)) (lf 3277089)) (node (node (lf 106113677910173) (lf 1008900880974135340) (lf 106113677910173) (lf 106113677910173)) (node (lf 5033746499) (lf 9150666053121420951658) (lf 5033746499) (lf 5033746499)) (node (lf 1108016365720846502) (lf 891813892429758502) (lf 1108016365720846502) (lf 1108016365720846502)) (lf 3506539))))) (node (node (node (node (node (lf 155659) (lf 3309935) (lf 155659) (lf 155659)) (node (lf 12953329821) (lf 1116987273641639980) (lf 12953329821) (lf 12953329821)) (node (lf 13624729795) (lf 1103463281693196296) (lf 13624729795) (lf 13624729795)) (node (lf 7584145509) (lf 1071957877524906022) (lf 7584145509) (lf 7584145509))) (node (node (lf 1663115) (lf 819754091852234763) (lf 1663115) (lf 1663115)) (node (lf 101166211170440) (lf 8265123228703135580212) (lf 101166211170440) (lf 101166211170440)) (node (lf 15906463941) (lf 1103489672254357546) (lf 15906463941) (lf 15906463941)) (lf 9372026984762366017742)) (node (node (lf 3422724115) (lf 1080989264223535204) (lf 3422724115) (lf 3422724115)) (node (lf 106114751766673) (lf 1035933474257289280) (lf 106114751766673) (lf 106114751766673)) (node (lf 1531272257522401300) (lf 6493974564656153624584) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 2007277)) (node (node (lf 972878685320429704) (lf 8855419025868775440412) (lf 972878685320429704) (lf 972878685320429704)) (node (lf 12953526453) (lf 1080987063388209238) (lf 12953526453) (lf 12953526453)) (node (lf 1144037465621381278) (lf 6125012663782550487052) (lf 1144037465621381278) (lf 1144037465621381278)) (lf 3227943))) (node (node (node (lf 1204363) (lf 3219847) (lf 1204363) (lf 1204363)) (node (lf 11476967587) (lf 8855464070661142249516) (lf 11476967587) (lf 11476967587)) (node (lf 1026937276495052932) (lf 1103463281961631756) (lf 1026937276495052932) (lf 1026937276495052932)) (node (lf 1630363545428901930) (lf 999903583229689918) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 647185) (lf 1116991672695062580) (lf 647185) (lf 647185)) (node (lf 3020251173) (lf 9150611980239078457396) (lf 3020251173) (lf 3020251173)) (node (lf 7449747535) (lf 1103496271069052996) (lf 7449747535) (lf 7449747535)) (lf 1085498367919390896)) (node (node (lf 10182981046450943836164) (lf 7084324429206577840156) (lf 10182981046450943836164) (lf 10182981046450943836164)) (node (lf 12148170915) (lf 8855464081656258527296) (lf 12148170915) (lf 12148170915)) (node (lf 1777753) (lf 7969741112153366380552) (lf 1777753) (lf 1777753)) (lf 3162371)) (node (node (lf 18143888236557) (lf 9150638988642703196188) (lf 18143888236557) (lf 18143888236557)) (node (lf 11946770586) (lf 8486511200076538052698) (lf 11946770586) (lf 11946770586)) (node (lf 123709958062240) (lf 828753600833699860) (lf 123709958062240) (lf 123709958062240)) (lf 3309887))) (node (node (node (lf 4630683653) (lf 954848891969896476) (lf 4630683653) (lf 4630683653)) (node (lf 15369347237) (lf 8043600170231632674868) (lf 15369347237) (lf 15369347237)) (node (lf 5973352519) (lf 1103489670777962516) (lf 5973352519) (lf 5973352519)) (node (lf 1941739) (lf 1071978769453793374) (lf 1941739) (lf 1941739))) (node (node (lf 1302663) (lf 1116998269764829248) (lf 1302663) (lf 1302663)) (node (lf 4228259887) (lf 8855301946572114755638) (lf 4228259887) (lf 4228259887)) (node (lf 16040845519) (lf 5903588682303826657288) (lf 16040845519) (lf 16040845519)) (lf 1859763)) (node (node (lf 1237015) (lf 8412526031313100505116) (lf 1237015) (lf 1237015)) (node (lf 30239992635415) (lf 1053958868151484500) (lf 30239992635415) (lf 30239992635415)) (node (lf 1794139) (lf 7305793433487435923464) (lf 1794139) (lf 1794139)) (lf 3244301)) (node (node (lf 1302559) (lf 9371756731943835041836) (lf 1302559) (lf 1302559)) (node (lf 12953575583) (lf 8634103170363527299168) (lf 12953575583) (lf 12953575583)) (node (lf 15504007363) (lf 7674737329858134196246) (lf 15504007363) (lf 15504007363)) (lf 3391829))) (node (node (node (lf 1122439) (lf 864785695515344940) (lf 1122439) (lf 1122439)) (node (lf 15503581351) (lf 8043735278220454035508) (lf 15503581351) (lf 15503581351)) (node (lf 1663051) (lf 1103500666699710496) (lf 1663051) (lf 1663051)) (lf 110621361578709332567638062)) (node (node (lf 5436088337) (lf 139647037456470) (lf 5436088337) (lf 5436088337)) (node (lf 16040452263) (lf 8486529194683838267446) (lf 16040452263) (lf 16040452263)) (node (lf 5839167571) (lf 7674512142180183867400) (lf 5839167571) (lf 5839167571)) (lf 7986798647)) (node (node (lf 14563860617) (lf 9150449837458353291292) (lf 14563860617) (lf 14563860617)) (node (lf 7010591510958326464662) (lf 8634112170965712289876) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 69825498701915) (lf 5903624713299868942348) (lf 69825498701915) (lf 69825498701915)) (lf 3293463)) (node (node (lf 14966579355) (lf 9150449846254446313516) (lf 14966579355) (lf 14966579355)) (node (lf 106115691389089) (lf 8855491123045232099428) (lf 106115691389089) (lf 106115691389089)) (node (lf 6912794663) (lf 7674728328156437577760) (lf 6912794663) (lf 6912794663)) (lf 3375457)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 123708011454621) (lf 8634058105779951190060) (lf 123708011454621) (lf 123708011454621)) (node (lf 15235375299) (lf 1103473177297993736) (lf 15235375299) (lf 15235375299)) (node (lf 925799) (lf 891813892698193962) (lf 925799) (lf 925799))) (node (node (lf 9887652990688889487364) (lf 954862082686615563) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 10994466657705893576714) (lf 8855419039062914973748) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 14027366541) (lf 1103490772168654896) (lf 14027366541) (lf 14027366541)) (lf 9372026984762097385646)) (node (node (lf 12013707411) (lf 1080990361923141643) (lf 12013707411) (lf 12013707411)) (node (lf 16174817457) (lf 8265123235300205346880) (lf 16174817457) (lf 16174817457)) (node (lf 1098997070630109332) (lf 7453205256490795139080) (lf 1098997070630109332) (lf 1098997070630109332)) (lf 1720444884563640414)) (node (node (lf 85232590831888008332066826) (lf 8486511165991677591580) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 16711622837) (lf 1053967664244621398) (lf 16711622837) (lf 16711622837)) (node (lf 53332690018337) (lf 7305631306099873546252) (lf 53332690018337) (lf 53332690018337)) (lf 3162411))) (node (node (node (lf 1597587) (lf 3408255) (lf 1597587) (lf 1597587)) (node (lf 12013887651) (lf 8855473077860397006892) (lf 12013887651) (lf 12013887651)) (node (lf 6912925767) (lf 1103475376589717516) (lf 6912925767) (lf 6912925767)) (node (lf 130307900137643) (lf 1071964475802632260) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 385031) (lf 954863185621057590) (lf 385031) (lf 385031)) (node (lf 97318390292621) (lf 9150620987438333214772) (lf 97318390292621) (lf 97318390292621)) (node (lf 6375989319) (lf 1103496271203270726) (lf 6375989319) (lf 6375989319)) (lf 974931)) (node (node (lf 117108525670547) (lf 8412490002516081475612) (lf 117108525670547) (lf 117108525670547)) (node (lf 12282388627) (lf 8855473088855513284672) (lf 12282388627) (lf 12282388627)) (node (lf 6510288983) (lf 7231916385199915925512) (lf 6510288983) (lf 6510288983)) (lf 3293443)) (node (node (lf 18143888187405) (lf 9372062967922403770396) (lf 18143888187405) (lf 18143888187405)) (node (lf 532509) (lf 8486529214475047567450) (lf 532509) (lf 532509)) (node (lf 1859683) (lf 7674737328758622568468) (lf 1859683) (lf 1859683)) (lf 3227975))) (node (node (node (lf 13221568645) (lf 1026906486007955484) (lf 13221568645) (lf 13221568645)) (node (lf 99517413499013) (lf 9150404814656219037748) (lf 99517413499013) (lf 99517413499013)) (node (lf 5973270537) (lf 1103489670912180246) (lf 5973270537) (lf 5973270537)) (node (lf 16175177901) (lf 8191291225207982391364) (lf 16175177901) (lf 16175177901))) (node (node (lf 1695903) (lf 1008922873824018516) (lf 1695903) (lf 1695903)) (node (lf 7449468971) (lf 1026920777310191670) (lf 7449468971) (lf 7449468971)) (node (lf 7584096337) (lf 7305541231908302716936) (lf 7584096337) (lf 7584096337)) (lf 2007269)) (node (node (lf 10256777044239291965446) (lf 9150395794262824747036) (lf 10256777044239291965446) (lf 10256777044239291965446)) (node (lf 11437512784544503578646) (lf 8412697198885266473044) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1558297154224209946) (lf 7453376393276635529224) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3244303)) (node (node (lf 6375612447) (lf 8633895976193365557292) (lf 6375612447) (lf 6375612447)) (node (lf 140200686117047) (lf 8855473106447699329120) (lf 140200686117047) (lf 140200686117047)) (node (lf 1876069) (lf 891813891624452122) (lf 1876069) (lf 1876069)) (lf 3359063))) (node (node (node (lf 1122313) (lf 981879282806915083) (lf 1122313) (lf 1122313)) (node (lf 12416508069) (lf 8634031088580233429044) (lf 12416508069) (lf 12416508069)) (node (lf 13893198019) (lf 1103489671851704356) (lf 13893198019) (lf 13893198019)) (lf 132507192090831)) (node (node (lf 11879456909) (lf 1117012563415990362) (lf 11879456909) (lf 11879456909)) (node (lf 11215908654132681342992) (lf 9150666024534118629430) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698586323) (lf 5903633718300100444168) (lf 14698586323) (lf 14698586323)) (lf 16712130743)) (node (node (lf 14563942549) (lf 8486457122796149047324) (lf 14563942549) (lf 14563942549)) (node (lf 9076653869361651826838) (lf 9150639019429028773972) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 105785658223678075989245982) (lf 6493920523659648335884) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3244315)) (node (node (lf 8191210140627843104918) (lf 8265096202707324796972) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115624272048) (lf 9372026978707803340900) (lf 106115624272048) (lf 106115624272048)) (node (lf 131407143526567) (lf 828753601907441700) (lf 131407143526567) (lf 131407143526567)) (lf 3514795)))) (node (node (node (node (lf 1138821) (lf 3252619) (lf 1138821) (lf 1138821)) (node (lf 123708011454609) (lf 8412724198492798189612) (lf 123708011454609) (lf 123708011454609)) (node (lf 6778691653) (lf 1103486371437723656) (lf 6778691653) (lf 6778691653)) (node (lf 991333) (lf 936849889374634032) (lf 991333) (lf 991333))) (node (node (lf 11611021453) (lf 1026919677798285323) (lf 11611021453) (lf 11611021453)) (node (lf 11611234467) (lf 8486511179185817124916) (lf 11611234467) (lf 11611234467)) (node (lf 114362766885004) (lf 134703463465030) (lf 114362766885004) (lf 114362766885004)) (lf 7584210993)) (node (node (lf 14161207443) (lf 1144040757645852683) (lf 14161207443) (lf 14161207443)) (node (lf 1466419) (lf 9150566950839874437184) (lf 1466419) (lf 1466419)) (node (lf 52232775721031) (lf 7231862342004387381256) (lf 52232775721031) (lf 52232775721031)) (lf 140204310388959)) (node (node (lf 10537361555) (lf 8486529180390187106332) (lf 10537361555) (lf 10537361555)) (node (lf 2039993) (lf 1080990361923141718) (lf 2039993) (lf 2039993)) (node (lf 1585320401457315872) (lf 936849886958714892) (lf 1585320401457315872) (lf 1585320401457315872)) (lf 3211569))) (node (node (node (lf 872488965) (lf 123154362793995) (lf 872488965) (lf 872488965)) (node (lf 55528894341157) (lf 9150638997438796218412) (lf 55528894341157) (lf 55528894341157)) (node (lf 1035941177349128326) (lf 1103490769752735756) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207851638955) (lf 999907981276201030) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1187979) (lf 1035927976698888203) (lf 1187979) (lf 1187979)) (node (lf 130303739076749) (lf 9371999930721760002100) (lf 130303739076749) (lf 130303739076749)) (node (lf 14027448519) (lf 1103500669920936016) (lf 14027448519) (lf 14027448519)) (lf 2023669)) (node (node (lf 12147925125) (lf 9150359765465805717532) (lf 12147925125) (lf 12147925125)) (node (lf 3557187605) (lf 9150639008433912496192) (lf 3557187605) (lf 3557187605)) (node (lf 66526963769429) (lf 882806691161735176) (lf 66526963769429) (lf 66526963769429)) (lf 3383707)) (node (node (lf 88521223397525) (lf 810742496698466348) (lf 88521223397525) (lf 88521223397525)) (node (lf 1564735) (lf 9371972930014716657754) (lf 1564735) (lf 1564735)) (node (lf 6778806307) (lf 7231844335302459260950) (lf 6778806307) (lf 6778806307)) (lf 3162443))) (node (node (node (lf 11074183301) (lf 1080949681536499740) (lf 11074183301) (lf 11074183301)) (node (lf 1368103) (lf 8265006135112823734324) (lf 1368103) (lf 1368103)) (node (lf 5436383241) (lf 1103475377529241626) (lf 5436383241) (lf 5436383241)) (node (lf 1957999) (lf 8781587036667273412678) (lf 1957999) (lf 1957999))) (node (node (lf 1140957193) (lf 1117009264881107028) (lf 1140957193) (lf 1140957193)) (node (lf 11879702699) (lf 1144014369366655030) (lf 11879702699) (lf 11879702699)) (node (lf 16174948559) (lf 8190984947447971807240) (lf 16174948559) (lf 16174948559)) (lf 8523817079)) (node (node (lf 819742003734659206) (lf 9150404801462079504412) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 105015777091735) (lf 8486511196778003169364) (lf 105015777091735) (lf 105015777091735)) (node (lf 122610245001371) (lf 8781541966586139164680) (lf 122610245001371) (lf 122610245001371)) (lf 3178773)) (node (node (lf 4228112407) (lf 7822284272944942678060) (lf 4228112407) (lf 4228112407)) (node (lf 12819292319) (lf 9371999954911015813216) (lf 12819292319) (lf 12819292319)) (node (lf 1099008066820260004) (lf 7305658338692754096160) (lf 1099008066820260004) (lf 1099008066820260004)) (lf 3359067))) (node (node (node (lf 1138699) (lf 1053936877918584839) (lf 1138699) (lf 1138699)) (node (lf 12416508041) (lf 981883680853770292) (lf 12416508041) (lf 12416508041)) (node (lf 15772246211) (lf 134702523793446) (lf 15772246211) (lf 15772246211)) (lf 140203907735759)) (node (node (lf 14026940553) (lf 1035951066443415563) (lf 14026940553) (lf 14026940553)) (node (lf 106114751783085) (lf 8412670166292385923136) (lf 106114751783085) (lf 106114751783085)) (node (lf 14698569875) (lf 7969669054559328321544) (lf 14698569875) (lf 14698569875)) (lf 1144050661371723958)) (node (node (lf 12416458889) (lf 9371900838335818137628) (lf 12416458889) (lf 12416458889)) (node (lf 12416639157) (lf 9372062998708729348180) (lf 12416639157) (lf 12416639157)) (node (lf 140202833862863) (lf 7305577262904345001996) (lf 140202833862863) (lf 140202833862863)) (lf 3178785)) (node (node (lf 10625756950164884652048) (lf 8855392013067104190508) (lf 10625756950164884652048) (lf 10625756950164884652048)) (node (lf 1597507) (lf 9150666050922397696102) (lf 1597507) (lf 1597507)) (node (lf 131407143297191) (lf 828759099599880230) (lf 131407143297191) (lf 131407143297191)) (lf 3391851)))) (node (node (node (node (lf 1138823) (lf 3449251) (lf 1138823) (lf 1138823)) (node (lf 2885984291) (lf 9150593961442522431532) (lf 2885984291) (lf 2885984291)) (node (lf 125908377182403) (lf 1103496267042521096) (lf 125908377182403) (lf 125908377182403)) (node (lf 61030076604459) (lf 7969885249331675054128) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 11611119757) (lf 1053941277911760948) (lf 11611119757) (lf 11611119757)) (node (lf 8633859947400709554314) (lf 9371954894725486215220) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 1695823) (lf 1103490773108179006) (lf 1695823) (lf 1695823)) (lf 132507191877809)) (node (node (lf 1220629) (lf 1117024657037197323) (lf 1220629) (lf 1220629)) (node (lf 3691405331) (lf 8634085138372831739968) (lf 3691405331) (lf 3691405331)) (node (lf 52232641372183) (lf 7231871349203642138632) (lf 52232641372183) (lf 52232641372183)) (lf 140204243271870)) (node (node (lf 14698111123) (lf 9371972895929856196636) (lf 14698111123) (lf 14698111123)) (node (lf 12013887643) (lf 1117024657037197398) (lf 12013887643) (lf 12013887643)) (node (lf 123710025179297) (lf 7969885229540465754124) (lf 123710025179297) (lf 123710025179297)) (lf 3408183))) (node (node (node (lf 1409392645) (lf 774704900767711243) (lf 1409392645) (lf 1409392645)) (node (lf 15369281699) (lf 9372062976718496792620) (lf 15369281699) (lf 15369281699)) (node (lf 5436399685) (lf 1103475377126588436) (lf 5436399685) (lf 5436399685)) (node (lf 1062978719843958954) (lf 999913478834339920) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1695889) (lf 1026926274868150283) (lf 1695889) (lf 1695889)) (node (lf 1062946280693858444) (lf 864791189785149494) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 14966972619) (lf 1103512765488545886) (lf 14966972619) (lf 14966972619)) (lf 2023651)) (node (node (lf 117108525670533) (lf 7822230220953321111580) (lf 117108525670533) (lf 117108525670533)) (node (lf 9002839869819446395028) (lf 9372062987713613070400) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 15101272277) (lf 999900281473581064) (lf 15101272277) (lf 15101272277)) (lf 3260681)) (node (node (lf 87971467575444) (lf 8486313016404165951532) (lf 87971467575444) (lf 87971467575444)) (node (lf 96114251527134608588390430) (lf 9150666044325327929434) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 15772459235) (lf 936849887629803542) (lf 15772459235) (lf 15772459235)) (lf 3178833))) (node (node (node (lf 73735) (lf 1144000076319801372) (lf 73735) (lf 73735)) (node (lf 10847144907794593103878) (lf 8855301945472603127860) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 729169) (lf 1103472079396962336) (lf 729169) (lf 729169)) (node (lf 69826572574823) (lf 8191327260602071187536) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 2214731785) (lf 126450683002891) (lf 2214731785) (lf 2214731785)) (node (lf 11745452199) (lf 8486511180285328752694) (lf 11745452199) (lf 11745452199)) (node (lf 16174948497) (lf 828743704423596040) (lf 16174948497) (lf 16174948497)) (lf 8523800679)) (node (node (lf 10805764233) (lf 8265006121918684200988) (lf 10805764233) (lf 10805764233)) (node (lf 105015642841239) (lf 8634103163766457532500) (lf 105015642841239) (lf 105015642841239)) (node (lf 120410617757850) (lf 8191291192222633558024) (lf 120410617757850) (lf 120410617757850)) (lf 3162391)) (node (node (lf 12819112095) (lf 8412580083304722071596) (lf 12819112095) (lf 12819112095)) (node (lf 9371810785588483047582) (lf 8634112179761805312100) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 1892455) (lf 936849888300892192) (lf 1892455) (lf 1892455)) (lf 3490139))) (node (node (node (lf 614411) (lf 1080958477897957420) (lf 614411) (lf 614411)) (node (lf 12416589961) (lf 1053941275965440052) (lf 12416589961) (lf 12416589961)) (node (lf 8634058124478159274122) (lf 1103500667102363686) (lf 8634058124478159274122) (lf 8634058124478159274122)) (lf 140203773485263)) (node (node (lf 7674638256168252833928) (lf 1035953267681312868) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 132504104607919) (lf 9150539929242110165056) (lf 132504104607919) (lf 132504104607919)) (node (lf 1531272257522516036) (lf 7674539163777948139528) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 136905708437688)) (node (node (lf 828750302433935496) (lf 1116978477548617756) (lf 828750302433935496) (lf 828750302433935496)) (node (lf 1515703) (lf 1117012562409111638) (lf 1515703) (lf 1515703)) (node (lf 1144037465621479630) (lf 8191020978444014092300) (lf 1144037465621479630) (lf 1144037465621479630)) (lf 3326241)) (node (node (lf 123705863954589) (lf 1026915279752052780) (lf 123705863954589) (lf 123705863954589)) (node (lf 13356277955) (lf 9372026982006338224234) (lf 13356277955) (lf 13356277955)) (node (lf 1071983720075411622) (lf 909828290939273254) (lf 1071983720075411622) (lf 1071983720075411622)) (lf 3539307))))))
set_option maxRecDepth 524288 in
private def p27333 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x207c3f9472b902e1caa3adc8170eb51d2e412874a8e4f209439347ab904a1eda3bac7ab0ee91fb63f787ec8fbf1fbc3ef47d58fde1f523e6c7ef0f991fd640687fa8fcb20343fa472d905a1cb23d4c7a910111f8e3d487e48f871ea43e1479d8fc6201a190c80506411df6402877c8e53209c3944781904e1e0235ac8150d691cb640786b486431e7419040138e5a004a395c72b00251ca639480128e4f1c9c00941f581be017c0fa4ee980c63ba27bec1c91ef93aae0428eaa9d4b02147524e898ca23a22381c6cd0e0539ee0368e7a9cff03dc73f4e8181f63a022ebc6cf0bad0cfe369833e86831b4c1a04e7380d639ca135c06b04d50a7e042829e8dfb1b3437e450f8da2143a0abc06902ad028604080a08bab1b3c2ea45dd8d9e17722ecc6cf0bb1176e36785da8a2b1b4428a45118da21442286c6d10a19144e3688512867b1b4c19e43438da60d0a19dc6d306751c0636687008343020c0d0443980da10e221dc06d08753a3e3698e8e9d17101c7454e6380d6398a7c0c2e91e413dfe328870883eb07d40384f7d80f604140d2818c9ef7172c0194f1581c23c523cbc2c701ca0f8c17747918f2e1e427bcc655092910f6036843c9eef1d8c3d24f758b3e07842c34f738c920aea7b8c66d0e451e9e3f187a69edf1b043904f6d8ad227ea3dec7a90f791e2e3a1876b904a1daa397c0130e5e1e2a7b5c10302953da604181e71ec13d9e0178019084d1d46171869084bf018c12f40b58ea202d27b2c06306923be27b1c0fd096e034a7b0c0fd1ebf12e40694f5d85f6034a7adc2fd01a51d76402875c9eb301f478d47ad8eda1eb27abc37f06d13c4e78981f89e830ff47a04ef99df202d2774c2cb1dd13d5607e8f528f73209c3dc4f53810a0b5c069430b8616034a77dc0b51df6053223fc08708fd3d4603582d901a53d260e9807b1e9108e611c83ab05dd3d3e25c85889e9b0d247794f4b898e16227a4c10906923c6a7a3c037011d1e4e39e87929e8b137c06947558eaa02d21e0c70d07813d0e02f814c9e83187c236474b8e9602d2775c30f07e520a6775825e902320a440886b49e7b017c79e4f3f8e7a1e6279ec03b00e13cee06f82c51de53ce602f8ee69e6f0f8c1794ef380be3c143f1878b04ba00340028ef29e0b017c3a087671e093be677c82609e6b1d8c3b74ef7802602d477b87289e67034427147b58f521ed23a6c74d016907d678e81f49e631cf43a34f2f89d615942a64f2d8aca2f32147c07d051d3c4e3b1877a81df020407782b31e253cae10381be8e5f1f8c3974f29905e1f6641487d8903b207c40e47538ea602d2793c7d50fde20d23e3c8290f8d3c9610783f29e471b842b48712905720b44158edc9e4312ec069404b81d6012a3c7c8250f1d3c7e11085eb04c51e1e40b87869e3b1dec39ec8170e793c560318f149e37018405a8efb02a13c66200849c9e2f1e443cb82f09e2b00e40384745904e1d123cac79505e13c4e02980a09e23209c3c84ef99df21e1a784c0631e113c3e0e481a7016a02343a588250e85012e040804b01413c364988949046e265a785c65b145d1d3e3a780b48f5f205c3d74f098442097a783c3fd0a3e10c2782c0710006052a781c08b05de3c063a28797904e1e5a77fc0871dfb12d4069479b8f3602d23b1c8170ec53bee3b18ef9902e1d3a3cdc7511d22052a398c7310f351d7e412875e9dcf01c405a8ee70e711dc640287708f0720943c1476d904e1db277bc8270e993bd63bb81f68ecb1d9440287889de7052c0388ef18ebe209439c4759904e1d62777c7310f153bb641787f790521fda775c78b016a1cc43a94ee9844209723cac0b50f2a3b9e412874a9dcb132424a4ee384963a623d0c6710e3d1cd639a87a09dc31404399c7cd0df61ccc41047378e6e20aa76fc09509393b7636b87129db31b4c76c47378e6e206437d4edb8dca10bc2914ed986460cf276bc0d10b0d1bfe36686fe9dab1b5c37d4229845200ca769c7c90a013b4637187129d9f04cc766c6cd064a0e3c19e4ecb8b2a3b263e388290fd13b1e1028ec29d8b07c4761c135037d3b0629b86fa9d7f1b44192813b0679395e32f842f1cad3af6297842f1cb5204e40986b48f93207c3e44ebb8dd61c7a75cc7c50faf20b43eb4eb78fae20b440c4eb58d6a1f6c40f88129d67148c3e287cf905a1f3a758c3a3074a0cc414f4eaf86260bfc0694ead812a08340e04eab84620b8c14f4ea9841602540e04ea78d721c22752c2df053d202e415882d10153a8e2958ea189ce13fa74fc3a3074e021411382e1053d3a761e483a29d37021c25e840708fd3a66369838506753a5e74b8d5d0892354a74bc45f089a354274ac2f11d271e0c41287948f4720943d1443580da10d2748c8050ec93a3e192833a9d1b03140658032845308a411586ca9d1701b425e84349d13193432a8a269d0f131c0694e8583c21602381c6ed0e053a0e25084d28b33159c2cc47058d9a1c12740c5a10b0712e42714437896e01b41ff84368aff160c067857e9cff12dc2714e7d83c2168425c85849cf712dc21a4e798d761c223f8c8290fe139de35d8e758caa1c22739c5f71cc539c63888e6f903239b6416882a9cd71b0435d83830a861c02734c6dd0df5399e1d783b513c939964b283ad126913ce27884f30065398e11682df04d539862b284eb0a95) (q (ReplayFast.packedGroup 6 0x40ce08f8553122e1b5c27284ef11a6237c2968ee0a063242c313c65b0c4d40be2df8638a0570edc0cd83a3204f1af43845009877223127fdc20f07e11fae80488d30a6e047c3f5811f1ff640244698537204e406c475807f00fa16542b1902b10361f1c3fb85010d6618a4485902d88f21562815c553122e402446990298a6e3b52813c553122e139428088df204b1f1c2b490238fd21652804c1352012214a80fc19b0ab53fee7fd853111bd3fee2a989171ff6407a810c5c30065407e2648553122e1b5c37d881b10321fdc736870f0cae1a544878fd50d4540261d99008a03b159c2a7462b80f601fc27284ef0c55406e03d807f1f9e405e2748ed39da61f6a80ac6490e11400e18783f49ff715a446f4fed90361bea7f5c6cf1efd1fae3f487eb0f8e207428086af0df504fe09f85129fcf170c2e080329fa314dc28084ff023e104c316c1c5093a07c4264859a8aa7154c3ee87f50c5a3fec384890b0d9e3fb2316cfd1121e154c3ee87f50ca224047f4890b1fce18b27e8cfd11fd50c2e17c830a9fd7154c3ee87f51faa3f7c2a987dd0fea3f547f5871e9fc73f7c38e4fd18aa61f743fa8fd08c57154447545538c563f8c47b855320061b0438e86770cf21c8441c807709b616a40ef821301a5400e03d807f202a234c7e788eb202e214c3158fe311ee154c41c80770ab6065480d871d0d6e400a80dc6790cee034c80984e10b51406633c80d2a02f400c36983b3113940563689002a02708340ff80d2a00718ac7f188f70aa61c24801864f11d621d42ad9011876a066c429500f903a39a2806c1410681402e09a850e8aa701ec03f85630ae623ac46f84eb0aa518ae801862b11d5401e125833a8c573f8c47b8573121e18ac7f3871c8c573f8c47b85730c56156423c8471121e1a2c17487211fcf1adc803462b9fc623dc2b986c10e421c74174862b08f211c4345462b9fc623dc2b986c10e421c74174865709ca18ac469807f00fa402c485868b0c4e12ec3fc85a50f92149c27f84131fce1252805c6bb1e3d18ae48786d10c56401e37590071225402609d889ca00f1c2432890058c262402315cfe311ee15cc27785590da21c8438e82e909821a2c3158708a00701ec03f855109d6237a800c8eb1f9e234a7fec2990c753f8e7f1807b00fe3ff448587090da61b4435e86cf113a234c48083b307563fa442988c50ffa3a743ef819b1f9e23aa7ffc175037d3ff67f18ffb9fd61c2436986bd113a0ec443a829907413fae38486d3113a0eac7f54ff9876a0ecc43a889d05323fde19283a09feb0c243534fe39fc63fce326890e9fe3089c14f4fef8c8e19444858fed9fd224027f5c3c9118918b63248875075a0ec4462889d064a0f2438f862d07413fa603f807d1fa53f8e3498fe31fcf19543238875075a0ec4462889d064a0f24390871f07420b8c263868a9fcb20743fc4fe39fbe237c37589130daa1b0c03d8fe3118a3a747f288eb0336214c1da865510e93f962988fdc9fc7237c37589130a621bcc45b86c30d8201fc734881b0fb2398447583af10a63f860cd855b0e320e8a7efc6b70e113f767978fdb8fb63f6640e86fa9faf12e427080d29fa301fc03e86570cda3f427eac07f00fa192c321890112163f4e2d986289fa3189c4854fcf89d215423d7c0630f661ebc777874f0012097a78ccf1908fd3e9607d8fa49f9b078407d8f5e9f9706bc04543bb858e0f8c1dd4fc985ba1a7c25d868a9f8f195424d4fc5817e02f47a185c50d193f0e1f181cd03e93f060eb834902950a46151821f05213efe397825e9ef71a7c27145cd8b9a3dea7dec5470b0117b62f685f30d953eee2ef843a9f731b443844fb785b60c52205c40b08121b2a7dac7ef0fb6152a7d9c6770e393ec62b281f69f5f0ffc73d4fad8c8e18fa7d5c5bf0ba93ea635087089f4f035c01b80709f4b168410c4fa3821206327d0c64d0e113e7e1e380d29f3b0b6c0f68f609d0f07b47434f9b8216055a7c0c1e900d23e027ccc02f08693e5e0fb8f95811a1d143bc4f938806109a7c2c4c71f093a1e1748e869f23130c21d4f8f8eb61d1a7c6c5c50c013e2e321863e9e3b3c740fb4f8987fe3e1e26184349f0b1c6c7a14d9b8bce366a7c1c14d1d22004a7b5c3ff08693d8e36687089d2b0b142f286971d2a097a7a4c14d0ebe1d5a7a3c51f02a13bd63a58ef49e870ba43474f35829a3cd40c7475d8eba004a7a0c71b0b110ade15b87089e77124c3844f37896e10f278bc4c501a50a461618f1705213c7e32387089e1f1c6c17483de9e0f1f5435a436f86de1d0a781c73d00e13be61ff8426880b1e4c0384403880a100c3654e6789ea157a732c7ed0b2920b606d8041055620b21b7c76b03190a4e3c28f1105250d9e1b386c306dd20b603c8f029053018c414482780c63be2412c0d91e1d207e1638f36902f01fc7a0481585a23d22409c0651e3d203e2558f06901b072c7b5480980da3d8a403c1cb1e8520160e58f3a8ff701e47a3407180be01c20c6c07b03190976031825c811f01e4047429180fa0a420c7c07b031d064603d8190811701e4045446b80fe11aa218c0650861098e031826284c3018c130415180c205420a6c0610299053e030814e829701840a5446980fe11a2046c07901190a4e03e829288db01fc23647f39cce39923f7c81f10251f4e40f87d28f6f) (ReplayFast.packedGroup 6 0x13cc28850cf898a10f2866c0bf017a1c6c34843e981f20fa410c859f0309432e2a4819099ff0e7467f43c183b60b541e050c983a204240a850c780c207643a950c581da06e405050c38596098a860c2d9055e08b414f4f3583a204240d28f34a17f1b4c73a50bd842e13742d450bb89ba404c2d450b980d2019c10a8180a16f19c485ac6f10e3942ce37790b187021c02857c3771db142b637983cf0e41243e0ef90308d67159c48786b30d5e188c776870e921f159c48790a8a1570e4c37f50a98ace152a853c655013e0aea852cd1d1bf611146fe50a38a821c023d0c6f10f41428604380830ab9427e37686fe9def0ff477b509d842a0fd284dce6d0e21426635a87cd09fd425e18786aaa12319348484823810202141848822a11b0204041908ca12b12b4849c6690f3a1d4a848c0870102136c24c508f810e020c2b9855ca11b083c0e0508b8d8e0d02844c087010613bc2af50878ac61532411c64f05751cd6042808106020aea1a7c6dd069e1bec39a8822a10b09ec1fa50838ace1532840c20707e141fe10481c0a0fb1fbc418422f845e08c4365507b8d9608c41d350799cc214c42b287d90fd2165a393c063043a1c9a83bc4ad07fa17ac218507582123bea839c07f09561d2a838c2d103b61d3a837c0db01ca331a728c3871bd704dc1a14de99bd216342c98dea9bd339442c88de8a0db1b7c388506b81f241a60ef80d2a0cf121c384506581f207840695063898a10ea592c3ad164941861d68a22a0bf2cf41d68a3ca0bb289c82dc3ad164d416659d83ad147520ae4158818a0af28dc82ac3ad166d414e274854ca0a328fc827c3ad167d411e8238b16a09b27e41d68afe8ba716cc2e9504ba062034c04183a6a0932bec1d689f4a08f0eb450946b19e5215321a8c0fb01da35ea1a5c34b0d620d42822c2a3051d00de01b808ca0831524234503f8ee21d240464fa383a23e8a047c041011d40d678187469f4b035c01b8fa503460232818c08505c2034a808c1030212359277dc0611df51e4e3c9828e9ff30a947f7c221051d3fa62e386f50d953f5605f80bd0e361a32780c09705751e4616182ef0f220a3a047c2ab011e3c041784e6783c6044c0ab4da1897a368248bc5950fd21f1c2218506922718941db828d0741243e3ef88350fba1fd432d862312171ab4387490187860cac1d048f7813e0712462c8c507e923ae2a1870491a708547ea48c59f3a16b245bc4e70a521402429c4e710a5227629485691e46165c43ac7ed1069214e2948f230a021f2441848398a86169a3ffc30107e91fae1c6833c8eeb0e4c382462f82660cf2315c2430675154e09982b587160cf2120c387067906d603c807b0aa6245c3f589130c56214c31787ff0fea1dd441983af076a0ecc4628875113a0e241928e8f067a047c0da81f107e20fd41db83c3056a0c2445b8241121e1b8c485865b0e2118be7f7862b10a61fac48983af076a0ecc12088c510ea22744858389064a3fa419d82511201090631588530fd6244c41c8077075e0ed41d988c510ea22741c48ff9064a0a6419e833b078e0e9c02b8241021a00cc0d085cb08fa18fa315c62b0c5e234c47548df876e0fc2469c7eb1226234c2a188f691a7154c48b85270fd6244c03d807f0ace40743ed87d90f921f4c3f485950a82234c46f84e91d461b8421f85228c5f1fac48986cd0c5e1c2272ec2e107bd18be32a8e5d0fd6244c41c807710ea0eb41d888c5113a0e24096813d03360c9474783a7044e3a7c3178e67006539763f589130d9a397438450098d9a3e82800c6430e113fce263868e9b43101c21e462b9b4240443154fd58b5a169c1fa8f9d07e139ae3668e749b4321d432a8da098b3192c355462b8fd6244c36687090c56234c03f807b18b23f3c4758e5d8caa397262cc62b18b2234a72ed03510e931663ee87f518b2105c81889009b431fac7b1891298b31f6c3e48ea311bd18ae62b88eb0aa6245c03f80790a2a143c31588df0fbe1b842b5883518b21c4c735857f1cba12246d04e6b8d821fac48987010fd6244c2a989171cd60e5480488b698b3154c48b86e10d821fac489852f11ee39ac38088b7072a23141dc871298af13bc28747eb8fd6206c7f947eba07e24043fb87eb1fd2242a3f5c7f720823f543ec807b00fe1fac47b87090d761b4462c90008fd71fdc8208fd50fb21fac2a9891700f601fc80e88eb206a21d462b8708a0870c941d34c5780f601f4369889d0766214c14c819b18ad410681f89010c26243a81fcff310361fdc818d03d0aa6245c03f807d0c961914818890ea07b1b3c384503b864a0d02316c09f0c5940d61d683b1076a231444e8853064a066c19e81bf07ce0e8a819c6570e1d40ae18786a4a037092c1a14ff38aa6245c36b8ff30df540163fa86289fe714cc46f47eb9fe61fac475811f0e121b44469853920353fce7f9890f200a21d4808c3b50762214c099889ca00b194c8024ff38fd623ac03d807f1faa193c3fe88750fbe0ed41d88fcf20691fae3f590111fe51fae81987eb11ee1c2462cc83900ee01ec03c86d3113a0eac1d983b1118a214c43a902b033631642ad8c29078e0f142b8809301a540e63698708a06f0a641d35011a066154c48b86d700fe01f4323890b0cb6189c3fa88330e1e158c2ad86131202194c8088874a06b214c44e814111a5))) (q (q (ReplayFast.packedGroup 6 0x193c3844d4b868e01b40338ced1a96233e4678d529a9733b40368067089a11646a34d3f80da019c6108c1b08823062693cc21089a306a676c48d19b21c22675c6eb0df9336601280150da21b3c21348c3891a1c221a3c13b0c06019c1a388c30b3a05d469f48c38c0604ec1a388c300ce336421f81750a7e305469b8cdb99ca1c2266cc34700ce3e3c30148c3868e336430143478276180c1a388c29223120c3844347888a115c209806d068e167466d434780da0d1a461c13b0c0601b40128015122216740ba853f1186109c672903c9187230c7154ce5804a0054328842699b705d471b49118a7e13440ba8e2c89a3009400a8feb084d04ee30189110276336c428806709a205d466ec4431a6d336e428806d02ea362a1a3c17521b504ee09d8346919f110c6a64347868e214447d88cf0a72019c66d8d61122201b474b80cb0172138c03580671a4e38c42f388f499b711444884cd980da019c0ba8d3892230d1c488813b0992214447d806d00ce233c29c854511a2354a488c34710a223ec09d88cf0a72151442888fb1b2a184447a413b868e180c09a813b1127212c1d9889291a3118c2328e548c07180c036806719c623442318dae91a30d1c301806700da338c6d980cb018e02e42328db10b3a214447d84e30c22383c47a460388a2019c675806919b2337c1a3860319b605ec67484470a36339c2d088da8c07019c675806903e20604301859d11a1180e0338ceb068e032c0638851106e236c2c385810a8a10bc27788f50a26180c468d0e319cd180e385806900ce33640e5806b19ba032c05c805d09c61a4c3388481091e33b46728cc105a6036484a43478196031c05c80670b16096c3018851068e23446738ceb19d2138c2a2858109de144c210806700d633740368ce31c62235e2f388ff122123461a3858b0c0601b403388d11a7205d46a943478b160d1a468c85111ae234248bc4431a95234687e860304b6214406580b900d6019c0ba8d5d1ac2349c27184430bce35347188911122e23fc21088d0a1fb019c3018d3d10a2110c2688d36a06b16f42eb48ff8c22185c47f4f8f82ea34ea412c07b10493cd63dc87849b9f0b447a648d78a7614d446b813b026a229c1d988589b2b032c06380b900da396472a8e0f09c5180e3018d9504b601b4228846502ea32c46e78e548c0711443014e318196031c707d0df0b0d180e12d806d1b5e31246e745ff8c061afc2ff4d9580da36542288da89b2b36540b7825b068e326c71e8dcf91361c221a3c851068d372e23284511c6936560348067030e21440368d8b8a8a142c6abc45d08a238a21f4cfa90511096e428806d00ce112412d8d3908c2230c71a83e91b521346285854487d3096c036844900ce34e42308e35118638dc0348dbd00d637f426584d1099e2144063811f0072040c6ab87390e761d043af87450eb21cc47e08e231b1636546e5817f07d2068c09384fb0a89372e034806d1b7a019c08f806b1bfa02e402e80151c2a0b1417882a101421224718807f0e9607440bf81b91b9d362e033806d1a7200e408f80c700d202343fd81a3035e06ac6ee8dcf073a0fa470782a51c29355e033806d1a7200e4038483ba06a02323d4c1af1f1d199e3338dcb0356363a333c1af034a362a12dc46304b513b636b870e84b7214412d83478a7614bc470425b899e1124033806d1aaa20ec0358d2100d233cc26584d110a2032c063805d1aa605d40bd8ce31a1a040c0e58f350a8a16042c3854709de1c2c28990fd0f361d3c3a68755068e0d243dc87a91a861c6c6ab86670cd216e412d8f0709da1cac234803f1a9e122466750fd80d601b40338d2105a60b446ab871b1a853cd6033806d00d233cc0e5810300d6348406580c71df60b4c16582d11aae34a46a1871b0b0a151c1ce8f3519f520ee033806d18363e8441d50fb8caa027c24e50f9843a435a87bc8510a89437e37890dea1eb0ff423450f38bd619a283ac1d120e93df627484ff0f8a1f5c7be854ca1e322044538237121143be1a4879a998b331466381ab19f133160d781a519893e3e0468f8f024d43b60368067089234e2871c06d00ce112467143818702438a875c06d00d2019c2248cf2a1d301b403384491a1921461cb8850a1cf07c40bf49158c961752473c30907e92376192833c9187112c22b8e28916b1bbc1be86fe90a3214437f88b5089243a2428c39710a122d606580c7116921464288067118634fc42888c300da390c2278e369187032c0638701116b1bac2c348af84c61d940a8489b819602e432684e290a30e5c2a0852721c6427c42888af11692146458909f21c6031c06585870a4e0324874885107be389c44d86e7085e237244dc8c307722452428c0c71162032c2c390e90a82149c37f86c30daa1bb487388dd085e23d446885950fd20fc43e3820702de22dc42887eb0246226a46ec8e711b623742ca87e71cda178c38750e7876e43ac21788e721ce236a875c91521ce23d2874c06d1c6d439e36a90e58e2639967328834a1c71bbc37f50e1833606fa86fc06d00d619c430150d987920fca765cecb09fd22c61cb90dc915f22cc45890d9115d437637586fea1b738cc2228e2a9e0f1b947838edaa1b3139c76d85950f9e1f9a1ddc1cd0775435e1628828a1ab0cac1d150d3843a4346169825e8a230074012802b0062) (ReplayFast.packedGroup 6 0x13340d1806b1bae3c543a08731058a038405c801501420a841d782ee8f27118c22e8ded091e3792266c06d00d6375c78a873b0e8a038401c84631bda133422e8de4899b01b4247808d1b1d03be48680ee84b7162c12d40ef81de1334045813b00da38cc034806d1b8e072c08180df0072352c0388ce70e76162c3ac812709f60e5c2a240ef899a022c09d80df017201b40358069002a068c0d781a5121a38246e38d9d1ba2072c05082a1109603bc1578df31c263cf410e82cb0f25212e034806d1b8e01ac7048e1d10963c547a687391c921e3c1ce8fef1c252436231808a909701b416282d10596386c1ce8e0c89a3096c42544cd899a072c04584d1027520de2ce818089a301a403680df007211746e08071091e1cec6c2874511651336045813b01be00e4266889b09a220dc38448f980723c0a41bc11f00da01a43678cd918a2328c61b81c5020606bc3d48417109d134644d806d091e1c2436886cd1946116c2a28cb0899b022c09d80df00721334781877a899b162c04580df03ee01b409d808b099a06bc268848d08ba3662268c06d186e1c22266c1a5034601b40638021091e13340d084d11946372a268c48500da116c6e586bb196216742ac44cd80da316c6e5408b80da019c09d8069183634e4679810309a2022c68681cb029a1d8c3bd84cd106e354447c80d91c1d23e62c5806700da01a467981cb183607dc0d78e0e906f162c033806d00d233cc0e58103029a1d8c3bd8c1b0172005407381f7034606bc47c8cce899b019c036806919e604ec69c84d1011634340e58103029a1d8c3bd87670e623a443b0890d1aa2039c12d81f7034606bc2668cce84b7164412d44cd81ce019c036806919e6072c081814d0ece1cc4748806b1a4202e402e801501420a8462b8d29123a0abc26784cd1a6220dc16280b498af019c036806919e6072c081814d0ec23c440358d2105963fba486c06700da343406580b91136138c349890d18ae00fc0238ccf091e351a62bc74500ce01b40348cf3020601ac690805d1166333c2478d47090a24746a78d2907f6242248ec0b9002a0284150806b00da019c69082af1a620b1407282f0916706bc459490d8eb21d14033806d00d233cc686810300d6348408f80c900ba005401181a311ee2334667848f090a351c6a7804707f60494484807f00260cd4694821d053e34647d58254921301f41108728919b00fc459c0d90119022e033806d011605ec6a944938c9a175a045c08b09f601b403384fd1a8e3394459408b80ce01b40348527023e031c01088cd0116333c2498cfb034206e40c0449380ce01b408f88cd0116333c60d80b9002a124c47cce750141124e033806d00d233cc08181d1029a1d843ac808b199e068c09380471a8e124c459c06700da22ca045c06700da01a46798103011633ec0e88f491171022e01f806700da01a4679810300d6348406380210342068c09387570eb61d7c3a38fc1029a350c051839d011636bc69448cd8a4e315c46644d180ce01b447c8d5109a2117c6a948b9807e06ac09344d180ce01b42688d390a8605ec033806d1a72134447c891d0b5201ac03680671a4201a467980c71212184430c890d06fe0e442ff88b91e1e337a48ec06700da306c7d04903835e3e5a47cc4d10276047c47c854309b6242430b86191fd6240a484c06d00ce306c48e86151efe242247cc8f919c3019c034818099bb00fc47dc0d90f5123e6033806d00d233cc2d085a31aaa14646a948f58baa1b1428944d180ce01b4268889b1167306c38444d180ce01b469c839700ce01b46a88d3900d233cc2688d5302f6343466e859111f601ac03680671a4201a46798d390192031c30c88f90c2223d41bf839121be0f7c4598cdf8692350a66ec06d00ce032c0638d5510a2096c2c388fb0c3223e430890df11e9134628c852f0a66214447d413b80da019c09d84d119be3374670817519c53386033844319c138a62f382c501ca1ebc218800b0022435a66eccdf09a201b40338cdc922f01b403389171a8e11546a84cdd99ba34e2707cccf1b9712443844daf854a0aa469882791a3133c6034806719e210fc67a49178892245a670c17519c136b603480671b53110c6784cdf88ba337a676c3491009339e78e807099bf01b426884511c5204ec0ba8dac89a3134409d817519da337c228806719b2230c6734ced8892337e0368ced19be36bc036806708c6338a66fc4d102ea04ea268ccd9118604ec036806709a2142c66f8da9089636aa6d8c6db0df535762328dc89a7b0384162874b1df61ce400180709a6f1ce40384ce998421c2209dc06d00ce04ec69b8ce3089a33a269bc13b08a201b42328db0827701b4033813b1aba372c69c8d3d182a11044618d369b9701b46e54d5d80da3574707844f089638f2707ce3508c238ca69fc06d00ce114474b413b9a7e04ea6c5c45d08ca393269fc06d1b16336469f8db388a232c422d8ca29b17158c384816d0b4e226c6a5cd4b08a236ca6a5c06d00ce3a5a301c655062904ee6a5845102750d1e11088288277180c09d83471a9601b47078e3108c2362c7194e3180da362c71a4e0f868e352c0368e0f196211744618e4c9c5b0b2c7844e0f88ca352a6d9c06d11a136560eb8f4c9a970d1c09d86031a9635746c5c16d0b59357603680671a7234f42238d3a9a9b)) (q (ReplayFast.packedGroup 6 0xfa634380d10d110f9e14c82b882770154050408b8bd6434200ac08b002a04ec228806900ce113467b413b80d2019c00a83e7011604ec228817b19dd04ee045845102760054034806707d2330c0d781f107d6047c0e284d119ea226c033806918121c221f4c067002a01a4604808b099a3cec1f444cd80ce01a42478da887d70054045813b07d613342228603007216742d1858b00d21c246e5848d1b6e37146c180df039e240a301c06919b2313a266c3eb00d2019c00a808b18121c242468dac87d701a4033801507d643ac67a43e980d233c4222844b1b85096e27484fe83031cdc38740c7807e240a02ec78504bd0056045813b07ce06041f5860304b611240bd810300ce0174012801507d2109c27d853f0a8213343b4878f1ab2344403f83fd018e02940728d3504f2346c2f38045043a3efa063c1cb07fa12a403f810300ce031c69a82791a36179c022821d0e4e20a43ab82d10596049c6a287411a59031e0e583fd095201fc06580c700ce0174162884b0d42147c3dc88011abd1e3e0bd83e9004a0054213853f0a8213343b481030196031c033805d091e3344663807f09520ff43c781cb19960394162884b0d42147c3dc8cd710033ef4234476980d6019c692848f1991133600a8025084e13ec081806b00ce00fc26688fb1a05133601f80890206032c06380b900ce01744288d111a1e138c25483fd0d2613343b48d0720de22f40ec81d103ae344c67c8d090b0e2334385871b100243cc68a476980da01ac34f85ff11ad133616282d31a0e1a7c68a43e982f601ac033805d0ed20fa469288511a210fa63b48cd9082605ec21084cd007e149c081806b00ce23446818d2301b20fa2468c08900ce01744288d071a1e41bc16284a907fa22f40ec8d130b3a43da466c06700ba24241ce8d04917b0174428803f011201e408180670f361a841a48745121234240468d05073a3312428c03f00f2040c0e580d9117a22ca3b4c17b0206032c063806b00ce01743b4848f19a2331c664807f09520ff40e5878f19960394162884b0d42147c3dc8cd708d21e4e2ce8fbc8f1f3364266cfa909991da60bd810300d6019c6ac8d251a2212a41fe81cb0f1e05343b487b50bce10c23c7c51f0f1e336429f8cda8f1f2144210854484b70604301848107d60f9c0bd813b0206022c035806700ba12243c9878f04b6349468881cb035e036446688bd8e8e1d143b186a1029a02cc215825884b704ec01f83eb03020f9c0bd80dd21d2072c12d89028f1f0fac04580670f1d1e4e03380790f1f112466946678aae0682301c3eb03020f9c0bd813b0206022c035806700ba199c3c787930c0622f40e584850886347c6978ccd058a03940d788cd0e8a1a82461c6d10a8922f603384431a15180e045818107d61e3c3c9866707ce05ec09d810300d6019c02e8603117a12a42218d1f1a1634bc6a082c50396039487748bd80ce110c6a44603811606041f5878f0f26199c1f3817b0276040c035806700ba180c6878d231a9234cc0e583f9008e039416286a10eda2424695839d19fa06947d1484b8396039477d460381160f9c0c083eb0f1e1e4c333817b0276180c0bd83fd0952110c035806700ba347c68582591999180e254810300d6019c301859d1b96308c6058c0f1826076428f80e5058a3bea301c89b00ce180c38447a98da21b342a247938f2601fc033848509223074384479380fe01e40338c0512223342350c7610d421d323c7c3eb122d1d0603381a519fd1a86216814c8ccf0fac1f3808b122e019c30184cd0d3e01ac03685ff0d420e5c182827907161774033844311fe43c468b44cd9cea1332301c4431831133606480b907220c521f4c8b30f5212a41fe87470e861d8c3b587ab01de3df4234418187d604ec0c0808b0a360f9c08f83e9099a42e410488bd075e2122266c8db0a760e5c47043e9823e33820c0c13b023e01a40338181011634fc033808b02760fa444d8ce887d3040c06380670042162c2d08d6103b212bc28f80ef0ed208243f188490ada151c0d08d010356152466a84851ab50f9e03383eb07ce43b469d43e780ce0fac0358c15019602e41f383e909c5096601f80790206072c45980d90e8e1d0c3b1872b0e9609640a543e787ce04ec08f806900ce168c0c243eb88a2022a1f3c13b023e01a4033817e81df076428f814c811701b404580ef1aae022c03680ef192e118c4618e3281df03bc045806d07d61d041f384651c3d0f9e3a0860301de04ec04583e700da199a1f3c78f00da2344425848108ca0384063806d00d6017470584cd1ca60b1478a83e70e721cec3a28fa50f263962425c4651b3d1e4e0ec90728f1f01b40348d5c8e8305ec077460381de022c036817b1b151336070806d00d601a46e48e0b1c960b146ca43eb87d6133438443eb87d6032405c864d0c05199e468848f1b1513360368cd9051f117465140ef811604ec03680ef1bba13346ed828f00da1e4a147c06d0072363c06b828f0cce1d1c046466780da363c06b88f8851f01b46c780d700d236e40358dd70072199c1478de1080b075c6e7428f80da0e746ec828f055209e46e9428f80d601b46eb82210596035c202828e899b04ec036806901de36e4081806b1bae022c78a82c50e721e3c3af8fc11bc213343a08d8f0cce0e747fc8dd88e8304ec04580ef00da) (ReplayFast.packedGroup 6 0x345e32d8661179d345632d866116d1344e2b385691681343632d8661155906b636686eb0e3a130423f840d081e06b20d4cd0d0351344627490a89a1f13fc291843f0b29343626084d71a130c143534d05951a2a6455a8ab709d214dc8548d039d7213fa5c1cfdf1f6525462b58b828b1f2a4c4a88a851a122af21a7c05b084d06a618281a8835b1bac2c741a980d211fc200840f0baa01a47b181ad05620d3c0d4459987b243521a7c467115a341c0f88599069d163e36583990e4106a61588f63115a163c0d485998756343a0d4cd071ec622b4233859908ce0a344568087052a11fc01280d31a0e00bc00e8145118634340d448c387ba33e22ccc94b14ba2a640f9834e8b1f137c35541ad80d211fc7b18599004a22b423382bf090a025c46181ad03e20d3c1d58d1319f90d3e67d8d1114aa298483c8a52835b119c03488ad08fe0094200802f003a05142cc8f63057e12140438295012e034c46181ad07ba0f5c2c7896307560d3c18c83b312a5163e14688450352340c1d78943129e254449d893f03df163c2748e691d6e42a20d6c28d0746435467c81ef062e051c0d6896307560d3e67e8ce9076625744b3896912c213a436b85b31d6a42a20d6cd0b035206b467d83af0b1e24fa0d6c34f0b6618a41d787f9129e403c49d41a994aa24f452b8a631a0a159c0d481ad1b49342e546894b14ba2a645258d0b156d230e2d48709121e230a689c3b312ba259c83c895a9a230ebc4a1894f20f22502681c3af12890d3e5548aa714920ee41a74599860a01a44568d03057e166412383ab1ec6343e1d989670c2e25823f3c7d70fcd166623f839d0316100420788ad051a119c2cc8f630baa3414686c3af129e185c4a34d0b8ace07cc1dc8de29a1307cc83c4d059a0a29422cccd0708fe10042338a6f151a252c52e8a991f9e1f643f485989a0f136c78c459983e6127467c84c90b322ada681c06908fe00bc0d081dd073a062c200840f115a0a3423382b1090a17646818cf90b52258c1d983ab19fa25744b4896116d64072681c28d108a33a468283af1286340c4a34d0594aa2964681cfcf16d716cc80287dc915b0a54043830910be11fc012802f080222b45b58d018e12127435e84df1f3e0e8a5b5c30910be021c04b80d30e120f1c461c6bd074522b61ce81a103ba0fca42fc4d709821a9a034c85f00d1225617090bb20612146428818691230c1c15f485f833639dc2ad48598cb22daa415c82b0df51cce39988b690af048c45b4855882e3a8a034c0691091213e21a8604909339e42ad484780b6127239bc7371e45210e4a683af14bd164e313865b0fea20cc388439f8c26297a0d8ca57127a294c42981b111390dc64a883af14c501a62c9847108ea021c0348841052e067c44a4069873a1c2435b8721073e2244238828d010e119c85e88c300d201ac1b888ad0d9e1b3442383b310aa213c42f885710b2212442185b30c4e1b5c273831919ff1fbc3fc48ad89b608542d448a78cbe41b244fc1dd01a522462388475051a021c233819f073a0a5c38486b70e42224444ac8c30066137404b85a9093a03e467f48918d9e1b3444a889f114e223445685b30dae2244314852d11a133fe02d82be99fb0ecc1d5895e99f725141d78a5699f33f7c3904bc58c222f1267bc3ab163d33d612385da99e716cc31487f90f6e33c620b85d299df091c15f4ce999d20ecc1d5895899d324fc1d78a50908b252c1d78a5c908321144204ce78e461c84378878e99c31f3445b4cdf8602336a634c6eb0e412aae55b8ab3155629fc2678e569127077410c45938b2611c423a8087033e0a5c00a88c30066224c07e8245057d224e24e805b06060afa2c9c47108ea021c2448485013a025c2c9889311870a540ce80d28b27230c670458d99be16342c98c6899cb07c41db83f299c3021c0cf82970066211e42383b31119230e157819f028a230a422c3b307562112461c70919c2230a4b1c3ab0766258a671c2e30d1933861ce8cdb87220fba461c6cd033a0864461858f19be32da2c7c5270b1e16342c98de909fa36922c7ccdb1c9e163c6f34cdf98ce164465d4cdb89fa36d42c78da2908321041d78888818f03640634cd980c641c21f3c64907cd22e608288b89213018c4844cd788a2362a359c65b0d6533560ea90ca9073082441c4cd385b641aa668c03f1f95207e072881e902f12a440b4813859e204a407c065101d13460f384d08ccf079c33348b3807e22ca667c395214533361dc8ed0999707b47874cc9870a406a406c06110191fee06b87fa998f19148174cc5826642ba319c6331d55330e0cd855c98b7066c62bc55b0d920e9a5f1c4c711b70b8c069487190e2236a434c3ab076221a248ec6c30741245e10785a88d0f066c343490d8d863a72438c651121a19541d88870921b185432a864d10fb0ec443e490386560da247fc3970e0923ee7ed8e6091f30e4c86e48db91b6193445048db8c2a194444b48d78dda42aa468cfe50df523363638600917b16fc32285d691370c941d148519f360622400c2a30f2d1e3e26082e30c6a1a2a3b4c22121851d5e02b81448e830ecc1da89c48e4f1854307861917c51a861d382ad1d3d1a2610e82d104b91a1e277855a8c071724019422d845a3a92268c4bf0aae16121c7c38f0dfd133632385cb08ee18e21f5c22504d5)))) (q (q (q (ReplayFast.packedGroup 6 0x152c14a828d08ce06b43148505135e189c1d58fd3164d258e1d58b2a91ab0eac59e462987562c5430a8b10835b0a541468467035a235428286290b660eac59448ef911a0a5404f828d035233bc477491989d2027c47b81c1023e062c2808eb91f9d23be7b1846711de141431485b317da189c5f848ef9ec62ed430a8bbe911b152c477891912c6152c4778919052a027c065808708ce299c4198b1919ee08240e0888d0b512c6665f895294cf152c477899f12330a540d489190c322db248cc09f19de24624ccc09f19dd246604f80cb148e119c48c899914cd2c4e04381c1111a16aa316c297013e18b4065c0250195299e5e3861317a5266665f8bff0c262faa48ccbb10c262eea477c54b11de266448c8f6316dd246614a89191ec623b24a9c3ab16712466274809f08ce3d8c48c8c01148e254c5ea49999ec62ef2477c1ad035223b61d58b3688df01a404b854b052a027c1468467207a34944cc846f11e623b44778a6716262c641d58af696330a342d9862907561ff43ef8b191a022bd258cce6115e12c4e36b809f08ce14e45454b0f89b61692545c4e91a5d299e53383ab1601299e2338505135f0eac31485b3165523be4798f6311de26bc1d58afe935f266423385051fa63d8c23389af1a022f2a4d7c4e912a7159c68887db0fb21f243f48535151523be1d58b3e91db0a544798999207a23b4477895307562bca4a9c6d712a60a3423383ab161e2c44468c5370b66234431448f393320c244d7885f004a11fa477c8f3135e0eac58c48ed9ec623bc4d788d587562c5a237c069012e0a544cc809f1a4a152c476846f11aa26bc4b1446f933240f404f8e9b08ce13a45338d0709b611bc87d85a50826149c27f84270f8a01643eb81c303163f3a533c4e9013e119c5338b130dae14e46974b13813e2f5c29b8d291cd22bb437d86d91a622fd2533c4e91ec6119c5ea8c010ace42a43ed87d90f921fa45338a8b8b2e14040f8811f11ed299e2948b9c91db0a544cc854b11da26bc4cfc3ab1625223625a84dd133d152e81e854a8c5b34ac87d84b508fe103c67a454b852a0a34233854b111a299c7b1862d151614146794a8b8c5216cc5548627154918b65448a910c262a3a282c4e9013e021c23387f90ffa1f243ef8fcf0316070c08f8505082643ec25a847f004a18b253cc6e307721c42533caa315663d8c3098ab4948f021c10790bd038216a40c98efc911b152c419cfe3052a027c04384c108fe009420090fb0c5a0e74673462d838203ec0fd80d28a970a5404f8e9b051a119c7b18d250c5a26642a58a6b14ce29d44468a730b6626bc3148a510ffa1fd43ef8833148e34045344a478ace407476e8ccd03160edc86a8a428a9734047b1809f08ce291c2748843151632fc54a85b30c521ff43ef854b0ad629e2545caa9153e16cc31487f90ffa1f246824843954e2af44218a9c948f3d8c2338a8915222a1c2d985370c521fe440e8e690c12291c5458d3184d217fa4ccc09f010e130423f8025080243ec26f80d30e12064c35e81c103be0e8a316caa3151a29bc4cc862c9a4b33e45c188c3073a3494102c205038134be37d881b0f8e1f642808fcf023e062c0e140cb819611fa696c40f08fd34ae043841d084a00cc0cb8129038534a640d88210f8e34163f68fd09a03136c3514cbf89d234443ed87d90f921fa47e84b358fbe20d4387462d88ce3d8c316895389b63422316cab5156e2a6468285371a22254c20987d9023e1fa431649af813e021c1848ff510be120426f8d01133f064c0694999813e119c260868d1ec6341c20b8d0493131bc43024097a07a025a4bcc56912f125264a483af14b5250e59a8942930f14dc2b38d1109d21f6c3ec87c90fd213fc4b8c4550b2925b61dc8a4a92ab10042ea41a98792339a04bcf6303520a540348467012e26944aa496587660eac4b3495b929e0ebc5304955851a1c2435e895b12e225544b283b312ea184c4b6496592ca0ecc29c89870c4e1b5c46849878c26267a4b2c3b3131226bc32d8cbf0ad625fa4aac99912aa0ecc4b94955851a0ecc4d689651336261c36b85b309d218a43fc87fd0fde1f7c18c8fcf12aa062c5b5c3c321a92696260868c93330ecc4d5497192e226945b583b30c2626625b5c3b3134d26965ff8bbb134a2ff436b84e91dc214b45cd495b92b62dac679ca7114e6184c5354b6b96d633cc6948d2b0c4e196c36b87fd0fea1f7c4198fcf1a461c42695c613155134a63098a8899e72a4455e84e90c4e1ff43ef854b0ad62a0a5b5ca8f15762a9427485b30c521ff43ef854b0ad62a024adcab51546184c55949539a2213a429b8ed290872dac688409790861c2467386b707ba1c74260847f1a4a100426e80970939210e67383c919d2210c6948ce707b20f242338cf30e3a1b541d983ab12a6256c4ae89610632139c2d986b50fbe398467e4cf3908634a467383dd07920a3423384c108fe34942008097093a03f415f823507660eac67989609087339c1e488430c2a18645534d2999ce0f244224d2588fe00948184d23876e062c1d14afb8a6a405c688496387562bea422c963108933be1808cee9a431b7c32f870e9a3f05e41fa4b6796ce2db259ac3af14a92cb659a865f165925961d5896496cf197c5b349a5934a048c5b64d1b87660eac4b44d19872a0fc24b8c3b312e1) (ReplayFast.packedGroup 6 0x23b204ec4db08ce1b5c04e809f0b4a149c5454985951a261448b899e92a72adc4d4891712a52c4e421837119f2119c6928d291a122c4c6878bd4962734fc36b8d110ace14dc3ef87d9106a1fa43878b130b2934266848d289a7f0ec450d4d29941e0ec45464d25956e0ec451c4d0f930e342e1d88a369a132ad44c38a9890873d8c421499987563492421cd0910860dc426d85a913322256065808708fe3c6400e80ed0e12431405086bd074e0e8c0ff88949a13210c1b884db1a12130478c809f013901a6034809d013e43ec15e8401069d210e81e884299e720d465f4a579a1e295a65fc6610dbe1c3a421c96506e2119c67c8d0b1a52210c65f8d3f1a8213a46a183b119e5350e2d987dd0fbe1fd47e983b1051a24044e983190dc61ad26a0c3b1142534fe1d88a28997f119c30b8cbe9a6b0c64698c8111fd933ee1d88a0a997f251c4c383b1142d251e1d88a0c923309a448c48439a52119c4a38aa715222a7442185b309d234442b3828d0fb61f7c4808835149e3b4437183b719f61fba4a3c6170dae119c4a38a89152a34442b38cbf0fbe121441a90330d4534a66948d311a670ec451f4d318c2e34aa697c3b1144134ae1d88a2a9a532aa430b8abc9a1733e41b884671a0a34a46854d258762279a685cd0b1a4a29844c38a569a5334a41d583b113ba261c4f34d2987560ec44ed4d259a1e261c68dc3ad1389343e1d689ba9a1729541d689b89a0b3414683c3ab076227a2682c9c7075a298a479d0a7052a23ca67ec09d00d2429a67dc317074133e604e8069060a429a57dc467141e2bec50d4cf780620a7a4b2c3b312c933d60c583a499e7284c6888a1e95fb1adc35c85fa92cb2bf40d1809d12c92bf630b8afc99df0c5c1d34afd834602741da903d13790dc63268370927f26d41da893e94cf0eb453049b3875a2962446c3c903610df6195890107861bbc1be822d06d120762b4870e8b1f0ed44a34371903a0dc4533858f111a26cc4924a6795fa2072499c3190dce1cb240ec933103a0dc42c78a6699d317742eb8425204124ce1d98932978f0c3c1f7493386e22074499495d8fda1f543e686e109ce15a4687481da07a20744ae83710b1e2f1a62bc9e7076229825e3cbc707623d8c49b4bc79ec6253a493c3b1156920f61d58946903b25741b88bc7103a163c497481d978e25742388371010e315c40e84db0b52163c1d8883d124e080c75786aa903b315c5e3895d06e2163c238808708ce0ec441e89270e121aec35e855b033a3abc40e828d07420f147a286aa99cf0ec44ef4c5787562f1a5fac3ad14b92f1e4ae86170b1e251a5dec3ad1379081604a820497770c3c353495d86e20ecc4ae4b5189b616a24aec95d0c2e25925a7c6570d492cf655e8661155d2cde1888f5a96331bac38e493d8762249a492c925075a24f257ec37107662bf2589c4c90cae1a8a57ec88d11a9299e4a1893e949327d41d88a6e948f0ec449b49b387620eac49346a98bfe09b435449af896a266626086a292db16e4330862292cb3d8c3a0495d876a26f246ac3af11a925561d889f492870ec4494493b87560ec44eb4933876a26d2497c3b11265207648e8fd307621fe449c892d103a40a248ec3b1125d246637a890291df0ec44f148d5876a26ca468c40f12a922361e48cf890930f64379872090830c143554833979614a45c947fd86563fa2359c96d156d18b636483a28b1f066c424437180d2316c04ed03d0139086612382b883df1b0c1d341b1923a1c8204ec069013a032c04381b109b616a438482190d7a0e8431686b2836301a404e82b719d201a4419809d11863d8c15b846703de06c210cc1dd03be0e920f7c3ab108233f20d8c09d1066033c23f802f003a051420088c31ec601a415b846704320edc0ef81e507ae0e9c35e87fd19f606c42c7895b12860ebc0f7893a8433230c067847f08023d8c15b846707420e9418b86bd065608643fe8d0b19f622342d9895b12860dc436b84e91d6a3442446ca89154e2aa40f78a48906701a44199027074d20ce04e81a1005e11fc26b84c1106521061d98d1b12ce261c4ae4833860a1aa20d8c1b114c50ade18482b90576217c15b847f0d7a00bc1d383a103ca06823fec4851f520aea359c30b0d660ba4353409d810e01a423a847118ae1ff40ce819f10820c2c15c82bb013a08ec01947fd86120aec24286aa8d670c2c78080d28c5b130468446298dda18122a5c96512b5141623f84b5093911be06783de8433077410c81a1017e00bc23f44238ad22de209fc423027d06b636b8fd8812f1f648114069812e01a42a5846f035a18a428286190c4f0eac57e45058c5206b4446854b052a0a34419903d013e032c23386b30a0a3f4c316862712c518b62338fd311aa18b436b8a8b0a4e082458946b38d660eac3098b108d670eac58a4629835a223414a809f01960a3423381a9148e18a467788d10ffa23bc359861316a923be3098b648ffb0a345b08b591fa61ff43ef8e61169123465a88613169d18a604f80cb148e266404f84670c5214147e9862d0c4e2f3429b8207123118b65e48cbf17dd18a6314862d0dae189c3fc881d0c263b045d2462d8c262eda314cbc117662eac36b88d0835b22342a58295013e032c0d6862907563d8c57f462988ce06a47b18a4716ee2dcc5a986b316b506b631688ef111a)) (q (ReplayFast.packedGroup 6 0xeac4db4bbd9d4a0eac5de4ea599ce2962751c3ab137108be4b283a7005a08ba74bc40b087908be01884f9045d39c61928e9f071a3a3a706c3250712383272ac6e509ce426259fce55167d39761d68e57947e214c5034e5590a62c32729ce710df5393e36d8fdc9c9b104c7724e4b87923fdc14f80d105c638d2724c193098e160271ac5810e4538c61ba833c9c3f0c942a948c7870e18ba440c8c7075a220270ec325071a401a70dc5670dae14dc7ec87db106236e476e818b076e226a709ca1f075a2c82707c3ad162d383674f833a9c130eb45074b398ad61f5c2a64b1f963e0eb450d4af396720eb451c49ed95e60eb44f64253827a094c1a04b0396060eb44fd4df38fb61f2412d4ded8726400a6f4c3970dfd379e1d38e5d074533ce3ef8cf29bcb05ec7ff4de38cb22f426f0c0bf0b0d376632d86e30e1d35261e48d489baf062c4214dd3863a1d763ae81249ba3082c18683f299df0a346774dc98c9640d26e3c3c91b85371632585dc9b870e44840418d831a1dc40094dc18cee16026dcc4e9210536de12685dc9b6b26644da4daf927636b64928a509b530ec44f7434d86321b741a6401f87460e9400f8331019136966d28a9d0a6a29ca6d2c53b0a7229a26cfcf231da22b526c5c0c11515356e25c84710929007e041801f1ab536166c585350a763612119c02304660a6c0694d8b9b3e14e46c54da3840e06fc7338182819303246ab4d9f968614cc5ad4d9d8762354a6ccc083005225926cac8631b1f0eb44444d8b8a562e226c2c52f1695360e29d852f150529de548853114ed352e37583c91a463aec26385810182352a04bcf2f0aca025a3f3c6dd0db629122a7c5950fce153a6b0c9b7075a294a6afcd5f152615945424d5f8ad2159c53b40c981920a7a6aec9c3075a297a6adc3a3074a02146a84d59810602141d24d579aa200cc6aac19712c9354e5098f2f140d3546198833300652afe37d86dd0db62afa6a4c3a5074602143618d48921b24346914d4f87920fc2282c5050935352e0f38a8a9a930f2475883a51a8f0b8c38f4d458b02350e263871e9a530e8431986ca9a470f243904d118762287a687c5410ee933d62b280971cc1244e2dc8661122641b2357c6af076e18942a6828d19e9342610583f299fb0ec450846fd8ad22c0a284c6c10a121bf267cc3c306f6240a667c6010bfa2bee2628434951703340f68eb093bb0eac4f2462381963c8c3118b9692ab0ec41d589dc8aa3062c2a8488d8dde0cac1d0822d15151ab637087108c47196c31186ad0e21121e4ad8cf9090d21e608f884383e206fa243c4871a7e25541d888ef10f2210c0cd8c5b08e2156c75486c907460f1c8184843876228e44778467111a28dc7b18afb0916047c421484f8dda066c62d847508e2156c1168ce30d8a213a446c3b113ea283c4c38a38890f333c243888d1ec6342a667c88d199e14342a08d0a999f1b041d888ef199e28da67cc1a911dd33de2918b838fa61f6a589c3b116252c0630c861717cd22364ad8b01170506a60d4888c95db1b5c36e8aec97070ec4512861314692c4e30c8a34960319447dc4af9836e0682028c051014123be1d588ee956f0eac59144238ace108a545c383120527ce1dc8f22936b346c53049b395b62c5c1dc8bc2935f1bd42e486ca935315ac2b38b88933f2aa40658aa0930b08b41d0496d936626f24b2c3a707460b8414f495b80d2254e3268fb8926315ac5c0492f8d8e0e82479c741129d23461d889308c0b170c11f85d686e31b446a642b79a463b72034c64d1ec601a2065c66112da3bb4836409d8c961a8a034c37100d2027432588d108fe0c3c42f409d80d202741b88953056e25241b8864d056e032c0438605098211fc018895b125e137c81388f292b70f141719027074124be32690968c0b0dc432682b7013a032c74d8087115a12d426f847f0e1200c420786bd0d6e23cc1e283a1045a181449748f381a60a7c1e383a0915b19345dd42b78c9a23cc45682b691e70c2432688f292a70274539894b8c2e29aa4a4c3b113f124be1d889f10c1227ca44ac64f1fe901a604e806912922bfc46a809d216e2be43048af680d3235449784db013a22544a4864d076201a44eb494987562252497c09d112a0dc449743a986560ea2497c46707562bcc5808aff15ea1b5c57888fb8a6223ea44ac09d14a22254492c3ad136922563278cf88db32fd44e0409d86e21b6426d809d0c9a24bc2d48925112924f62738b7e8db31b6446ac64b20791b663268f630db1230e49e88d48db31b641b8809d125e252c4a480cb08fe00c420089530cf20a7c461893d87560ecc49e491d87662472461c64d0e1206c435e88c32096137c76f494b8c9a26ba36cc371013a24bc36c894987921c8c0d884c10cf233dc23f46d986e2027436c892f0c9a42dc0658087129611fc018840112ca19e414f81b107ba034c26f8edf12b618244a44965813a254e3268fe292970274492c64d1705235646a8924925f19341b880cb010e33f44618b8306151b6685b8467152a2a9c5448aa10a6e1b6447d8a7a84b3018c12c409d8c9a0272476c3ab13b521161d88a229087081c0e2409d9ec625944218b13013a136c4768845122e24ba422c4db108a08242d448ed9296270448b8bf4813b0dc44b288431626136c4a9898509b6027455a89a7122e) (ReplayFast.packedGroup 6 0x1f9c2d983ad136226dc73484e714990e7e1028e1f00d2266468d4205947a28cc52285371c3e3fac1cf8849040a23bc2d983b113b2272436d84e70632204440d8abe840b14dc44487e714a6295447d84670c9a29bc0c5820494df159404b8e4d1be508167d086bd0c9a0e9c1d1896507ba006c01882052062135c213849494af0f64379837f06f928f65228e1f147a0e7e1cf83b10c262792526c81b10220c5c50d4a459c3e01a462b484987b21bcc2cc88490e3e064c6e04a3d9f421af450d4a339c3e36ba50dc19b1da5267e1d68a06930b14dc37d881b0f8e22dc28084e91605242e37483190d69237e68480d287132e0c2a642a7833613bc769855f027e2a2a034c985054e01a47f58a1712aa0a9c0348feb174a242c19283891c1a2e046a5833d03162f340db88df128d26160348feb054e242c50b819b1c1a25561d88a949207285c1d68b1a854f01a41538a1b12060ec454c4903854e01a41928903071238345c2833d0316066c0db8ba91a960fc45eb83b7128d240e1538069163d18a61d88a9a86fb0cac4c28902854f18a44858d4b06fa01a48048ecf12aa16cc4b8899f076227f44e582a71439267e54d88d70c0e2a5a4b8ccfb150d255651083b1153d251e37084eb0ad61ac4389490b80d23b3c3734715805a3552153c6e109d615ac15346e792aa295a314c19b0b6601a4373837d1a9238348048f0f09ca1b143648ea91b320e8c1d38965076e0f1c1e2828d045a008c06984711986158c26384c30c52242c38a878f15ca2e2c54f82ed0ff1242e68b8de317b51b9e373806912a91b9e0cd80691ce2295a176c3190dd21fba153c31914dd01a6034837d11623fac1538ecf090e0bb437384230fe20e5410383f1076e1c4c41787c70fb2242c1d88a2513fe27342758319102216e446b8a22921729ec797818b037e047c09a88b714d51fc64a38a888dcf01a44588f0f0d8242aa243ca2b07622aa2153c6e71d9e22c4034837d054e34942b38395040e0fc41db8a4d105e1f6424383b11406273c37084eb063220442d888d71459121e53f8f2f03163b0c51e42a7a012121c3738ecf116215fc034890b0ace0e5410383f1076e1fc415383b114e90a9e30a89c3054e235c51947f1872a081c1f883b70ace16cc1be87f10762185450289d1148a1b84275831920f91fc61ca820707e20edc2b3837d133e1c4c41788350fe21fb42e987050a4e25c253ac8d707d2188c7234a6fa0fa3762485cecf1162402430a890a949b3c8c7688ad0948b3c8c7688ad28dcf121c7678615201233f4547448780d222c40cd8f0f09ca1b1436484ef1b320e9c1d1896500460f1c1db822d051a066c706837d1d52402481884711986158c74384c30c521b9c5198a3d0762280c4e78487145a1b8418c882f0b62204251eca7f14de21e644e887910a528ce38a865b0cc2343449dc3b1145d1c563c78eed0e291b9e48586e71a49242e55d83b114791b9e2d9890b076228cc4ea86e70cb20c6467f878e9217181c558484f9216189237ec3ad144d1abe67389bc8503159c2d9865b0e2a1abc38740698502062c80480691d9e213c37e893b13c70eac6ae493b9d9e0eb44878ea312763a9237ec6fd13b73b8452f46fd8dfa29344ec89db148a278a526c6fd14820ec46b086d9148b1b84797865b166929061d88a5492771b8479787df106a3334791870f076e196c44689ce8d67159c2b48b7c85030a047678eaa85db1b843718ace850301a480486cd050222c4034857f109e0bb480486b3076e0e8c18b83ab0dfa0ec44e489d913ca276c4f186e314891ace45880690afe213c176900907561aca487c5671ed91ace77088ef0dfa16cc32d8715105e20c43fb878f051a0e9c18b83b1139227644ed86e309d61fba176c6cd05da0cac3778383214608ba176cecf1abe402449d83b707460e9418b8331053e0b5c1718a410d66243c1dc82ec9483267c52a8a5d1482297c5298a458b663764275907c92773b3c6af90090db224ec1d6890e933f1b843718a44921f16cc4dc89b1138626dc371890f199924ee2d98a551482297c52986e31da2243e32d84eb105e1fdc4088cef0f1d213e767884e85030cac3778383111a0e9c74f822f07aa08b409a8ec7062a0db40df815f0501229e1928bbc8dfb159c37e42ed949a196c1768e20909f22c4682478f8b661892311c6611e15121e7918a05114e2802065d07b12c901a60cd88b11fd63c3c36086c909de13d44b283a7003608b421380691b16161c6f38d5b07063c241b6816302ba06fa034c19b11623c3c364896509de3b3c10283a3076e0e9c146802309ca3fac2ae846700d2213c238878f09c6243c0df811f090e24ec3118535019524ee0cd855d023e119c7e987f90f9224ec29a8500927724ec53a4623933e032c28087cb0f8a1fd473686231a0d032e5b280cb16b9121e745848715553c2636486c1216207ea545c4751aa129d653a8a6f019629b20fdc19b1b32379c0fd8a8b1e113c3e0cd855f203e11c46c585869e131574781c48b03813c061d58b269dcb14d420b825a9dc30ec44f24edf875a27c2769ced31b3225941d383a300460b841ee820501a53b4e2bd84710ab92e0e5c185249d8312fc2c04ebb96220eb45064eb9960a0eb44ff4eb780da3c5a75ac3db1d760b8c7fb4df39be6414a755cfeb1779339e1d58ce69d4b))) (q (q (ReplayFast.packedGroup 6 0x27343874a998762299a4e5c5b3076227f450589cb09d6212429381350722368a301ca6705da01a468845c78b8e180a4b8ca6705da34fc4b880691b0925c6559814914ce0bb455d8da90dae1bec19a83b112e22a644fe4abb840a299c1768d2e9567081454f8f0f0d7613940a482ed03362dac2d98a671092184c7d08ae094cf299c1768553153e081c309823115352aae0cd83a2953f0bb42a986e6953313a42b582b68483050412044f389e62a2e20d851294cf0bb40348a6715391496793852494cf052415ac14105690bb630b82ec93ef08c44fb4a558462281251fc23113a1283615b86fa93932834275884907562722506c3ab13b10ade40d88190fb239b415b854c93ab081c30982311565267e36d899e938f1d7454049b18fda1bea4cfc9131d39249e14687f70f1d1fb640c88211cda1fb476e8597076e07c4775491383163f72487c5311ac120ae36b882a91db26dc4d885651cd21d74410818b0fda3b142cb48a58c263e84547484386f22f1a418c6d70762243c4fd861314221bec1878819104239b43f68f2319ca165a3fac4e7109106b679181ad10611f76298853713d51c6652088ec85db1c642a380690aa61f7417686d912022dac116818b19f21bd43fa8567108622943ef8d9c914b20d41d88a37197e28c2421c567156a2a0c5578cf31e5d0bb638c814900d2154c421891303160bb42b38a83128e0edc1d0828d1149244e2b383a3074e0edc1468d9f106222941d88a3713a6281c2d984eb124d229655a8a4f0b6628344a98ab890871f7438c80690aa6210c452818b05db0e242a384eb05d922966e38abc90873a743facd3315791f76034855313321ede03489b48e33052403485530d0e295c509468783360e8c36884ef0d0e3c3c38c80ca8ebb14c47274625933e2c321bec23d049200ca18fc6d703360e8c74f83b70682047c37d881b10321f1c7368501063e3b72140c9c71092275211ac2351d3105260348feb029228a4140832514dd0a067f58069029228a41408b29118e29ba140c3ad145105260348149143e1edc45241498f6e01a43ae820514aa052451f89c5146e16cc1be86c90d7a0cac4e98f0f142613a449387db0ff220c41408fa114750df60348a37147e189450984e90ace210c0c58db90fb61f743ef87f5106a244c518892713a60f0c1bd86f506f9249e18c86e30fdd210e5b583a313a60edc18c86e320fa3b42312c06903360e8c1db8a3f1cae281c08f8843113905263ae87b7040a052419586bd062e1b240348a67076201a455a8a4f0b661b8c7878a9109d21fbc3ed87f910620a047d08ab884630e44801414994aa1d743db8069040a08c4493806914ce16cc0a48901045a0ec45b5818b12020a345488db90fba1fd43128b3d0dea33e20a4c06914ce0ec403481a3149e2a44545818b02912a2e2b383a3076e3b4441787c71dc908c653389270b660ec40cd83a7045a259474f8d9903362dac52783a704620a341d183c71d5208cc238855f19861aec2b18fa1141a2ae2533c3b11579295603487b714ce2952543c20514eb1b247874a6780d21edc4cc8a668f6f0e7c03487b71c251276326849c8f6f0e7c66287b686eb0dd474747b7864a1d74102806914ea1edc51f8a1313ce274c1dc8a8703163a7c54447b780d208143ae87b7075a2b223dbd05514ea0c94545889b0316413c1d68b171b721f6c3db8133068208d46784a8b94ea0c941db8a8b1d3e062c8278e0f150f159c6dc8f291da129d6192819b11363a7c1db8341023e397459f475d80d227e4519839f0eb9283632d8dd9139b3bb431249039d3e3a623aec06920990c7e2b184e5203d08167f58205063e285c4aa83250d5f231c7f58902863f29d41028feb063e35240c5819b03261abc3ae8a990a6e2a1c50689cd0dba3f744ff4a998db20c7a543c537150e2b647278ace950f1b743f88fdd130b0ec453d475d8a6e0f241928ff71c96089c747834106e6047c3ae87cd10421bec36d86dd159d1d7628088b709d22de2357cfeb040a27c43578733876229aa357c39f063f29d41028feb150e1ccc3578feb130a14dc4e68e6910361f1c3ec831f141a1d744ff431f864a066c74f831f13fd1cce53a8feb040a2a1c39983ad07622962399c3ad1fd62614192853715861b743998b111fb21f6c5458e9f03163cbc5824a8b864a2a2609983408e670c9429b819b1d3e2c141a0811f0e652a1e76f8af6930b0f64379898494eb08140348feb10c328a44308a6f87622a9a430c325118e3fac0348a29075a2ca23aec325116e3cbc08f818b1d3e0d0218fc341023e22da18ec537137227044328861136213a42d986dd1cd2206c3e3881104b6140418e831f082a10643ae4a41875a290252bc3b1152129564cc89c4949b19c485b86a51f3a1a8a522c7ab0e8528f609e8249068128ce1d88a72930b0dd41be42059b8e081247dca1f114b0ec454e4889876229a2424c6dd1a690e261d88a0685db0bb42d98d0a85db0ec46a982ed13a505265418a911152229455a8a4f0a6a139c2b28f2f0b661ba46f983890fb6105420c81490f921fbc6e988b68db30f24379837b06f90bb617687da873f0c9446342059c3e1b9c10283ab1c3e28cc102839f14ae1f9c36c8537075a26e44d889b71cd215944c2881b1042047c3ec87ed1e5e375c2cb46d9875614dc36c819b0b32) (ReplayFast.packedGroup 6 0x64c1d082d7053e008c0a4c121122e15dc15340958dd62662012ca1b00d21c546cc8095037226641d880250756219a012c06920121b346cc8715143608bc01286cb032608141ed83b113ba096c0a483ab0c0e27820dcca1b00d21c546cc81b9050208ac04ac20f1a920f2469183f303260e8438f8577045a0b5c319829f004600c41138233024213e423f8095040a1c1c24c42818d6e1bac3788fa1155e181c55c422b837226d450d80690e2a36643669009045e064c01282050d960f6c11588631386096c0a48607137d08ae03486cd1b321c5450d822f004a08141ed86cb2012363c6ae819300d21b3450d8d9904b605241d6860714b505260348193024217246ab809b045615dc8098d2d038a01640a4422b8e3a16a43419012837301a40dc820f07920e141f841b9845606e2120c4e909d62d2a115c6f10dd61b4c7d0822b1476181c518422b875a090459d41b980d21b4c50d87151b3208bc01281b9110201a43698d990e2a286c1178025040a0f6c51e86cb0326096c6ab822b1511096e201840f029109063038b30837300540dc42059a521c7a0dcc6d30d96064c50d8d9900d23ad43f581210da604f40db85a90aee34b47c98148804b064c36084f9004a100c2068149031b0f6c6a383a08293048424b81b9012a16a42bb80d28243137426a80d280d304847f58069142e05241928954829304840348feb142e255409086af00d304840348feb02922fa40c68531171d06367f58121029228940c681211fd605241028a25064a090459242059fd601a4090814917d208145f58b5f144a096c7f58069024205245f4820517d62d7c512818d064a0c7a12dcbb11c3606361d88aa282933fac12d82b7064a1b0c18b86c90292048436c8281139606343f8848705da1b5c21186fb09d6206c40c87d90fee204473685371cc10a060908feb056e1b2412d86d902921b0c4e58325090e108c18e87f1062e0a0417684e70dae1bec4c3881b10321fdc4088e6d0a6f188430e884e856f14dc7f582b704b61a1c0a481210b6a14c417645b58fe20bb436d899f0aca13ac506848685db26144ff42b782423fac1768149040a0c7429b848708461fc415b86d714d629ec2738a0c856f1b5c1d886fb13e227fc27382b68a6f231c12d42ed9fd604840a4831d040a066c1d183b705da121c36b853707621cdc4ff453794d621e453d42ed8336240c12dc1211fd6229c12d42818e6627c212dc1211fd62ef412d8280856b05047184281850205240908feb056a2ef41768ebb075a27c470d8a2a856b3fac09082b51779096e343814902423fac0a083411d3e062c12d431d8a7214c45a242ed95ee2cac70d8b10856b0a040a481211fd63ae415a853113e20c7c51542b582423fac75c83ad0a622bdc18f8b2a85030a047f58121114d0a067f5812119ce04847f5896d056a081212dcebb0eba3ae20a4cfeb024201a443041218292096c090414982920486034812105da0c9447d425b82420bb435e83b11f42184c50e414982420bb419286bd1376184c7d0862882430bb4364812102920636293900a82930bb41408149031a096c195831d15da23bc1d88a0f1472159c37d87ed16250c7617682810292096c36189cb11dd096e364819b1e1e3524477418d82920a040348d0a8293048414082ed064a01a455a89c102920eb452e8325151a0cac52586dd14fe04d41038913037d05261768a7505020bb419289c10d8605241d689cb14b905264e0819b1a922fd2090c28105da0c940a481210a6e2922090c2ed06560524140820515da068c301831d0762283c51c887b10ee27d44e784e90ace212437d85b50b6e206c40c87c70fb239b412d85011b723b7420c81210319180e176814905020c944e083ad13aa29720c6c1d303190c7654382ec854f0c3406942818c060bb419583250d861b2415386d913960c7438c83b10f6e14ec2d982810c261f744a989d08fbb159c36b88490df613ac3f68a048503282427582808f6f27ec50a853110611c6618e82ed054e180c2d9832b07621f743098207147e29543fa89f6863b0bb419286c9054e1b6436189cb1abe0c7419586030fce16cc18b80690e32360c3f7861313621edc4e347ef8fce240454247199abe1f9c53b8a930c2626c454746e9840e08c218ec2ed0d920a9c36c860306560c9435e83170b6622943098fa10fce271c5388a81031613a410381bf0d6a047c67042a7863a0a9c30185b305da0cac1928718863b0bb4192832b0c060a9c18e86e90fce16cc18b8a41121e35842758d308e331c641d8853b13911ba64dc89b70a6223b218ec31d054e180c2d982ed06560c9438c83b10fba272218ec205054e180c2d982ed06560c9418b81a30a7636b4682831d0fce29041d684e914a6257435a42a785da2a1c3648f0f0dd242241d883ab10ce0a9a374c2ed0d923c3c1768325150e42246ca82a68c0705242d982ed06560c5c36480690c061b644b889d3140e284c37484eb0fde1f6c3db8d5292e301a41768317064a0cac2d981490c061b2436c83b112e1272e1e48d491a46392438f4971949e2a0c3748a91120313ac3f787db1e5e1ede0c581351e551b660cd8d491e1d180e034899905da0c943db42ed85da299c69f86030b660bb44b88a9f0d0e299c4e589010db20a341168cf90daa1bd454c89fd1416288450c856b0cc2)) (q (ReplayFast.packedGroup 6 0xc1c6a447b78de21a1438f478f8a861c023c5c15706520cf23aec5790b511cee07d8f208e6f1c7c171818d074a04640d04733842e1b62287c53f0a1d1cb633b90188e331b6438f872107e20fbc38ac2dd20c91b661e983d101a51ac610b83f28d5f15cc2d441f383e6165a343c093112118ce05e80bf0d1918a606680cf0d19189604080870935188e04180870abd188666b88ce82a7054c1b6411d8d821b0c08e44258c9610946db461d8dea09a466746038b82107c2ea45f58756232a2e4c76d0e7516de2fa86ca8b6b05d40b982888a9b1bd43004419935210645d641fb8a7207ea29ec083010a0e9a284c0870a1114de0f683a28a6b1b0466745158b0e1572284c4010065140e081814c844702ec11144f98a3e41d2120c241127a2d4a0cac1950ab513be16c85fc89d311242318d3889cb175c363833a825b175c36385c10b860d04096803289c30c9c194803289bb287c29a89f8892302f405f8690890f1b5c72941818dae060220dc0631a7910662b48b7e85db344c17643d78332157a1cdc5350a5e2992198c13306850bb65a1856b16990ade37b86ca82232c5c2b38b20821f043c08886ca856b024c0e04205848e0af20ffc6cf202903261e28f9e8047024c18382ba803f007c29380c900d2083c2d382ed0b5a135426e84db03fe01a4846820f0792008c1f986c30d8e3d4438f82dd0d16202430041ff8b12066c10281c10d7a372a064c01f0a4e01a406484db041216b2064c617003e149c06481ff216636d20ffc1ff01920cac15a41ff803e032466281ff056e0cc429683b10c262a02198c6130a662d220ffc01f019233146da852721650326064801f0a4e01a419886d10e1204d410481ff0a290cc615b8539075a07ea190c3ab14c90ade29c853313d508ce29c8533168d07ee2998af0820f14e42998b408193387c6da80c900d2041c41c820905da0ada083c0691ec608cc0fd40c99c3e36d400f852719d500967f88ff6803f01a4012801f0a7e01a43688709041e16b42d3848d09220bb428681c10d9213bc08383c901910c7e30486131559007e30b801e854f066c2af401f8736007c6da4107854e0c8200fc3d7003e009436880691ec6041c36483310666143c286813f0836419c2468e8d0b4a16b417681b70537157c2c4410787ae42cc08341ff891a16b2083c069004a3d8c1eb86d1003e041c190819b0326162426a85ad036e143c2848514820f01a46f38d8b03fe041a00fc3d700d200943688709090e0324364850f0a1a04fc20d848d003e06dc2d640c980d236640dc83a1063e0a6c171871f0d82143409f841b01910c7e18f841886430c840db85a6890f00941eb84870d92402a243c3dd07b601a46cc80150833048420ac5a50b5a15dc809440f87fe10e2206c4d909c2412a1ebc39b004a01a429e8db487ab182c5fb439b804a0c940a083410e2a366451e8015047a13cc1be43218a2a12342d24149841e0c72011c069041e0f241f98d4903260e8416b829f004642340a4431f80460a7a18ec3852005009630b8024851b0f643d042818da63e82117c9e313b508ae1be833a820f08bc0e04025804a1af47d08025020e08aa117c709092216a2115c32b064a1b0c35e83170d9201a418e820f0e120c7c4a4822b0502342c034820f0b660a341178d4104821cb435a87c50fbe140408f81c5037e12440c59087122d0a060cd8f030abd08ae034822b1a92348c2b1818b1a820904140431f8c2a2ae218ec3251b69096e3c58fa2820f01a4083820f04b60e6c68c42338d92066c2af848b20fd041e35e8fa1064a08cc08383ab0c2a270a119c3b10c2a3572115c573203d041e30a89e4804b009403481070456083c102823309b616a41768589098e01a426d88ac85db064c6c54233845608cc51b83b1118e2ad2119c22b051a0bb41198615173d08ce37088c70466196c51d83b115710bb61028a13118e295a146c615180508ae82b822b0c9a40e46da422ba0a208ac82390590cb61894370823284574134034819b07460e9c14682e1045615d40ff901f198606fc2728467023e3f4c3fc87c9082e140a117c6e10dc62b52083c069020e151c117820f04b6064c15bc8390a860a9e2c484d50b59096e034820f1ec6070424885430b5908be083825b2012412411786d50dda2bcc153861514690a9e27482b7082e062c27f83a3075a1f141db8b2d213508be82484e90a8e1b34117818b15e60adc1538a02856f13a420b84ff075a1f1459c8b08854f15ac140c4171a06153212dd009020e185412d86d50dda417c1408a050c4608ca140c3ad0c162cba12dd009020e18542a386cd045e062c82f825b140a27944a383b7077222344e8425b875a0ec41c78a5e846715ac119870f031620bc49383a684671b842b584eb0d621c3a083d009020e081485586ed0c2a182c5dc4223817e1622102c19b07460f141e3822a820f4024102825b068a22341db83d507ae08ac1198e090b660eb4436886f142a27ec508865b0dc2139c388882f0f8e1fdc40884ff0a021e3c1d58419082a041c11183210025096e8048f6303f608cc1d5900904660eb476789b88467185458a42059ec6081444683d507ae27b4115cd9900d2066c4b28ead0046034c2388571198508160fd89ec83730f740c983a2812b15dc391402580d236640dc8025012a083c6a483c907e6) (ReplayFast.packedGroup 6 0x34da502c44b140928466be8a0f82fa35c2506c4811ae9219e25484a31af235ec043886694171a5c2f28795141301f403d8d6d12cb0e746b24795858a018c41487530f2a086c110879d054235b4332839d0c360e644b24a059982280e13e8d7093fb3a2c6bb40f383c2130c03680c513fa3f340698d7b01e627fe2318cc093fb17dc6b582c50bbe0b8c33a8d6d00fa08844148e811af627ee25089f79d1635e24facf4d1ac527c61378d7093db35c40b28169198227ae2278d7c93cb128c2588d7b1b023a1c38d84df1f89278e4f181611acd278e0e48e671ac927860b28d70937f031434a86971af635bc16d880887f317ac1fc84b10861255610f9044920f193c18289be91830fac14548ab8bee418a0a2c0590289228e0e88e910ee21df40a68fb1031d22666288cb118922554470487f90fe17942f38cb490ff32042f18c7a90e701544c3485f8892118c60d45858cd6217a28ac3a703ca0e82060c5850182034a1b7c10906dd07be0188426818b031446a81ef0c2e145242ec30f051514564e688990a2a0eac4604515939a22640628823076221ca062c0c50a2908161348288818b2174102887f139a0ec4062485d8c3207ba28ac1ef0c2e186448340c583de186445140c1818a030404380830a291ab604380810932189426484131d9517d618286a48a7b39b435641ef939a07bc45585f503de22ac29e80810106081c0e0453d876621720f7c1ef1162030c0608085010614f41ef83a493bb16e4275893283df021404181ef2155276e2548ef6840b194c04080850409233636188cc93ab1c140b986ff0d861faa29ec32b0a79274e3dc846893a3069c0fb49cf84d218043638368939b021404190428f5b203c3d68cd493971bb46f449c98ca233a24e3cda11e6e12622b8c6510ba911c623885710ab12706329903c937f090c15c49b98ae216a23fdcf310ff518362258c7088e711cc31c431f863e2a843068aa4936b1b3c36986170c222a824d8c5571d0926a60cd8b6a912b225403448df85ee237a4cfc20f0b4d21364268994933b0b1412f49998b6224ca4c9c6cf0d9a1b4c553812313390c861908af08463085411849918d7a14f2419c6cd0da2361226ec6d30d9a1b446d286cf09ba08dc4198b62931f013c77c49878d9e1b4477c49858d9e1b343688b630c2a2dca4b8c3ab155d25b61d58ac891cb19e435248e1823e1b3436886d312da2a0c5a5812312fe1b3447086cf1726239429386b90d6e1b446c282090c1618542d385ad037e2e645cf81e71fae099c33a85fc92db14e436786d10c2e2d124afc7150d45255628d8519196524360f081dd1219251e1e483ee905b091c32985d68e2b131c38a453783ce14da389c3e3058e20b2177c2ef1e79149637085250e2524f627386e11e4615a42948524925b3a842738eb28f03192414c83a507421b1c08c86670c7d08e63c287870f021e6411c49278ca2177239dc08505c61cea48bc1af034a361a489ce230bce37e2487c2d104c124261f4868b098e1c82481c4b7087524061bc826905051b6636c8720835706ac62a81af185106ae0d581a5185523ee3468f8d0d1d23be084814c83eb0f840fa42ef9e7e0bba476c07d00f63622467c76d0ef11e4610f82a30f210176165805c9197072c789814a918f002c008c0111051229e325902a8c77191431d405d92120172452c4790abd156e2b9855a911b03247fb8f5307dd220617383ea90f319cc2fe41ad8a6206b23f0c4e1006604ac19e436b86ee1bcc1918879079e0dac0ac83f08adb15b40c7876d0fc121364af884d110222344528993114e231c4c848a787260c3c4538dec918f263c32888c6914f1c140bc828a914b22344c7884d114a18344c848a58c9618244c6488d909a257c446864b114d22364af884d1322235c44686511319223630989929103257c440898d111a181c4c8864f125a233c304899311962292467c38511492206329888091970c7437f87050d8605bc19e485f8b8a17f2337c85f0cde18e21f6c201079a0fb2426c84d12bd22b61878cda9103092c452892c909b21344408991115a264c3068613131e40d44c648ad91ae0e4c37f898f0d7e175c46348818e16213444088a7931a182c446c617131e235c4c94881861e372435586a50bae12ec2df869105ce0e44141484d910224b4446898f114e264442689930c1222b2426c30f125a213445648a7911a263c440892d114e231e303898c911b2204496888d115b2634453c24b114b0ec44a24891874a0fcc0ee873a911b235c4464881860222044c6884d111b185c4c9484d909a005446b8393131e0fbc1fa81df0c0e264435586a505d21cea440c301048e0ae443d89930bae16f4308898e90f7235c1c988b51cc60a0a43cc3731db121de1d186bd074a021438486470caa3ac214ec29d052a01a2436c1dd010603ec77e401387f60124009486781ee019c0f68f5e90c704140e4818e90c307647a3484f8c6a338a31dc5bf0c752126336863a907317143f7462d833618b2418c6c30d823f820d4c64d0351206627385228ff30e440c347f78cda331a3fac64f06121a923f8c7ef053224ba3f7c6491ff91cbe10e872f0d111e3e04f8fc68ddf036466843838dde0e0c3c7479b80c21e6a3f6c1cb0a051f9e3c4873f00e2001412f430780f641d217bc30705ee034a3eec3c907e6))))) (q (q (q (ReplayFast.packedGroup 6 0x646a882cb05820404016814f022e13dc08d8d6308fe35946bc82d30bbe17dc6bb83a30f5a3d046bf42d384d6166434842cb814a0b04080802f00320084013802d029e35ac16982d1058a0b2c6c08d731ade35b43448d7b0f12034c07a8cc11aa20e746b2846d053e1a841858d691faa1a2c6bf85ed09ee11fc6bc8f3d0b9233522f6cc270bda112c6bb446d9ad60b2c6b682d11ae60e743c482d31b02053c2368d7f05371c6c14d84f70b1111b66b582cb1ada0b4c6c086351af2186c1688d73073a35940598101005e152466a87730f7a11b41fe8afb1aed1e266b582d31b0213046bc84c51aee0ff42638d7f00421a246bd82cb1ada0b146b782d11ae602cc05780ab020200bc00c80271aa20e746b2854919aa1dbc3b987bd08da186c3508d69043a1cac01d8a3919811a261698d81029e12ec527443d83b6278c1ab8d72877f0b4c28f85eb14ed0d5625384b1095a35ec6bb8d79010e2022077c70b1ace072c1a280d5016e35bc0a7806f01fe35c41aa8d7315060f8c1df87a50e7a09bc547400f943a359c26280ef0bbe10f41ff800e81df0b14072821d04be3bbc0778d7f094a431c265c07f13ed03be7c4800f88aa35d2005cd6b043a35dc04587890f1a3bbc74887b50016003c6bf85170a3e28d2007c1eb1af628442238d76801712c416985eb00c628746b384310016003c0778d7f03d635ec07184470ea628f46be40ef81de358c0b3844d1af9101e16e8f2083d7286c20384b901ee07ac6be859d09c6193417586a4880f019c25c80f7029e03140f58d7d0b3a138c396858683d707ac2268d7683d73e1c20383ff03d6125a183c9e11ac507ae7c383ff1aea101c0f584591af907ae2ce8e7f0c9a126a0f0ceef0ed1053e0e38a931ad6053c6bd80e3156a330450e8d6703c235fc0f581ed03ce358c6b98d6520220b441a4807b0f36132c40a41e1829e35ec55a8cc1143a359c2c884a501c62a4c6b58063038e07846b181e903c635cc6b282d100f602d43be8a1883c3053c6bd84a503c235dc067830703ca35cc7dd8688860f2ad46608a931ad60c1c1628a1a860f35940a78d7b094a2ad466080e3060e146450848cb88ae2a2240ac815119528660fc881587c6286a344ca931ad6053c6bd80e30d12071c1688f648d1307846bb80cf00fe35e4203843481c7038c0738aba83c3053c6bd81e1089633020f0c1e11ac6059c0a78a751af507860a78d7b09462a4c6b581c703c2359c07386890a3e35fc0f681e71ae6359480882d1069201ec3cd4689829e35ec0f08d6701ce128c40a8d7303ca35941838a931ad60b146b7814f1af6112c3444815829e35ec0f08d670946039c5498d6b05a2179c00641e1829e35ec2518a931ad628740ee81e103be33046b28d7f1ae6038c28f8814829f053c6b78ab50d132864660414f956a33045498d6b019e02ec54f84e30b16053c55f8d731ae209f40b28d691ac60d243444abf83da35c450e8a0f82fa169a0a7ca1d1ace03945498d6b058a071c06780bb0f121df450781f91afa0f8c6b88d7302ca07b46b18d7f0a32053a54fc693152635ac55a8cc1140635a410e82eb050628746b380e5058a018c0e380cf017605f40b28d7d1ac62a7c3cc881f1ae607940f68d651afe01ec28c874f029e2afc255825f1aee35e42ef8da0953f2a4c6b582c5019e1e1c12f85df0bce2a7a564cdcf1ae52afe0598a931ad6179c25782611afe07ac0f68d63069235ca506ca0d1af12af607280e11577359c50e8cc095272ad454942f385920bca55ac0cf08ba35d42288ab39ed635da551c6631ae52a7e21d8d7695333eec6bb4a4b896212b45254a93915e3302548ca8d1add0bbe6608d7307c60b1c06f89f11ad20bbc1518d6d1ce6296a547cf3d1ad12a361398d7085e71a5c179495592aa3ce2544cf6b1ae92a1e2fb90ce950b07a40ab495580762552541c2c705aa35bc6c080fd09763d42502c4a107f611aa457c2771ae1098e22e843d07fe35d2006c1d700c20d24457874f1e361e1c0068262915f001c00488ae85e31a6407482c105ca0b846b58d6d140a35a47168e9305e129fe16082d905b635ac6b98221069229de131876521910d860e581cd1ac60d846b94a75888e35f2535c58b03f1299e2258d7a94bb0f946654a5b88a235da14dc1ed0e3618d414d49559ae209bc6b4414f80ce1e143c48f111d22053c0a68349202235c46b9808304fa07948188d6901a635b416d89551add1ece5018d688f631ec43d98e911dde0534006825e81eb019c07a80d294930734163874a82bf057c52a8a4902c235c252bc0a70162128c25084a5094e35dc6bc8d7f1b02021c6d0871501e635ba52ac1691ae1057e0b3815e949f0b141658d6f1eaa35b2227c4bb0e3616742c3415f82be293c2278d7a949f128c2508a4b93ee35da524ccc11afa113c2308d7a889f35f461389e1198206241ad8353089e35dc520c40b1cf528fe2038e7a880701ac6138f3d00e235a401a8225007a00cc2018d74947b072c0b38d629473111c5084a359ac628ae0b38d7c944b285c1a84867895e219c6bf4a21801a097250fc2c71ae528760bb8d70943735bc50cc27f1ae1285e2258447198205e46be42f185460bc250ac3591ae1198e1aa8d7087330e6438580bf05c20ab435083150c3619fc34986631b010d1e03e83469427098441387830002) (q (ReplayFast.packedGroup 6 0x9c0a780d501c6034c25c8d7a81170b2c045411382260b4c6b541138226359c0c88d6f05e635dc14d8d810bd602d46b182cb1ae20c4406f825c8623076428f801882270a6c6c081911ade0bcc6bb80b51ac6040408982db1ae60d241e08f7710c1044e1798d77053636042f580b51ac6076428f80111aca0b2c010811301c635ec4368d790f62203a14dc1911ade02d46b181d905e635dc28f82cb02020b742db8efb023b00446b2802f0239097613f8cc083232af4089c0b51ac607641798d770a3e00446b282cb005e00642f58d810226047603e807f1ada35e42608635033e11fa089c0b51ac60b2c0ec82f31aee147c045c1011df500663d788c7086100461798d77016a358c03082cb00f607441698d6b062235bc00c8abd0bbe022c6bf851f095e1d543da8010811709746b980270622008400c82d3016a062c08e82f31aee022c4f286008117022c6c0825d1ae61c6c01383111ade044c010814f157a0a6c06980b51ac6074403d8061059604043a6876d0322151c111425d862235bc1698d6b016a358c1a4825c8623022c6c082d31ad602d46b181d100f60bcc6bb82cb02020084013814f05ba16dc14d80d301fa35ec2518d7109f21e6c6bf8345069229746b9429b81163604179829b1aed00660458d8105e635dc00c829b897611246bd4019831600bc00c8021004e0efc1798d77016a358c0a7818b011636046b7811307320b4c6b583491ae60a6c6bf851f004e00840698abd03a20b2c03d806107ca1d543f1874d0eda040401783110e1615bc2a385491af218d423f4311892218d4188429b804e0084069802f003243346a8829b074d0f9605a8d6305a635ac1cc83491ae635bc089808b1b02062c1798d77005e00640108027029e127c25784a901a635fc6bc90cd0c6a0efe6a883a6873335bc08982d31ad60bcc6bb80b51ac60084013814f04ba35cc1cc849f0946219c0698351198220146b343999ade09746b98abd0116360405a8d6303a201ec1798d77059604040108027029e3c6c28f851b1afe35f47438f85219a113c32186aa84bb044c55e82d31ad60e641798d77016a358c0108027029e127c25180d31af603dc1a88cc119da359a089cabd011636041698d6b016a358c0e882f31aee0b2c080802f029e034417482e31ae635b41a4825d0732064425784a90a8e35fc6bc847f0d021622045c2d31ad602d46b181d105e635dc16585eb0962022c0898d6f157a0f941a487891ae5044e04580d105e635dc1698d6b0bd602d46b181d10202053c16b82db1ada35cc1108a7f06920efc28d881307ca35fc6be878501c61db46bd87930321022e1798d7705a635ac2f580b51ac604040108027029e022c06a80e301a635ec25c84b51afe1eb46bc408b85e635dc25882d31ad602d46b181d100f6018416587531dde11b46b78113011633042ccc0051dcd11b605a8d6305a635ac6b882f31aee12c40e882cb00f601843a98eef0bd609e48698d6887cb0bcc6bb84b1016a358c0e882cb00f60b4c6b585eb104d0f6625c859d0b010e6605a8d6300f6074408082cb0f350b4e17982d31aed0bce05a8d6300c20b2c61385f90cfa177c3b883991ad617dc6c083e51aca01ec0e887950ea61cc43ce83d91ae62a346b7869705e60ee433443d9816a358c0308771184e19f41cc8d6b07ca35940e882cb00f61e543a9879d0e9a1db42fb8d810bbe040401780190042009c0a789bf1aa211b427b81910cd219942cc861b1d361c2c2c483d88f2b19f41cc8d6b04ce0084013814f01aa038c06984b71af50f9608c811b08d90e6605a8d63005e0e640ec8f871afd0e660178027016a358c2fc83491ae60b2c33e85df0ee21e241a2814f1ae21e546b783e5101235ec07183df00c20d1c6b6839d1aca01ec4148753043a1e746b4839908691e563ca84c51f311e561658abd0ee219f42ef83471ada02d46b185f9069235cc6c088150f2a01ec4b248159b0200bc34c8e7b1af51e2616d82e11ade35b455e83468ee722bc6b54771805e127c21a476f816a358c0108027029e3e7407e8d731ea20d246b54691873a35b233ec02f087117e67cc84c31afe02d46b1849f03b212dc6bd80e302020b2c25e8d7900fe1e6a2f8ca8d1ad5166626184bd1afe15246bc425d8ede1e1c110811786920972089cabd0bd643e43d940b5816a03440178112816b00bc05a811393da10d46bb40b5816a045c07185b71af612dc6bb81131982037c6b3816313d5044e6c08a1d1ace03946b780e31af612dc13d800b1ad102d62cc8d73016a35c41ab89e2816b02d425e84b51aee35ec22584471456330205ac1131aca01ec165849f022e35ac03180b50ee204046bc8cd51afe130c2f7c9ed1aed16de0108027029e035407180d3097635ea008c0110861166608983b7022a0e8a08bca15022e04540168c2704d60b4c6bb846d8be217e436542d3915e17b2165c027058200840a782d308da360401682cb0b6e09ac33e80d30b3235dc2248d7b01ee17b62288cc08b6f0b2c5468d6f058e2a8a2ccc2cb0b3211b46c04599805e2a1a236c46d05950b4e16582d31b0211b61648a9087b335fc188ccd51af10b4e16984bb098a35ec185c4491aed0b4e01382c10042053c06982cb005e00640168c271aa20b4c185826b0d161a4418883d9143e35ba185c5ef0b6d0b4e01780270042) (ReplayFast.packedGroup 6 0x35d2035c0e31aee0ffc0718d77086a038c6bb84bd1af201fc21c85df01dd003e05980e31aee01b4007806b1ad60b140058cc1157a053c25b80f3018a034c1718d6d02020d1c2ef845d014d040607980e31aee01b425b814f018a034c174810081e7038c6bb811301e635e46c080e31aee12dc0a7806d023204048188d6d0c3e01ac6b58221001e0b141498e2c823303cc6bc807f01de038c6bb81138bbe240a077c0b3001e01ac6b582c50016330455e805f01dd04066b984b7029e076c0e68d7f1ace3e4474085a10f42161a079c0e313f902ce0718d770166360425689f6816702cc0798d7e8167003c0358d6b058a2af40058cc1020202cc6b980e31aee01b40a784a5096612ac6bd8d811af20ba477f40f38202358c05880e31aee003c55e800b1f1235d422a8d7b002203cc8314101801a053c0af815681df1664414406b80d6022e0458d7a80d701ac16f8d6d05ce36040078abd0016330434b89f11ad20a4430f8d79090211746ba406b80d6038c6bb406b811635ec035814f096e031406940e3801617b2033c0671ae1022e00589fe80cf10f40ec8d62801f35bc2f8800f018a053c2f285e71b0235dc16e8eb6801f002c660800f00da296a007c0671b020314005814f01c62a346b585ff001e3d4c0698d6d01160b6c03e8e2d1ae61e1c0058cc108ba35d47c48a4b19b235fa071c00b1982003c52d800b04c63302007c0c5001633040a780d108a235dc404800e80cf03140058cc1029e0084007c4631af5002e50d8a0301c636040628067001e35ec07b814f001612dc0698d690ee61a5c1608abd143a359c2f2821d04be3a543c382a30f3235b440f82e11ae5038e0628067001e35ec07b814f001612dc0698abd143a359c17182e91ada35cc1f18a030f2235a2005c00f1af603dc0628a1d1ace019c0a78d7701c6002c6c084bb01a60b9c17182e91ad635b46b98e2d0f0e1e6440087b28017280c6b488af0015038e07b80c500ce053c2f385e31ad636041738f20801f1dcc183830b143a359c0e582c500c61a6c55e84cb13f61d4c398881f1ae635c4505827d1b02003c6b440b59ade198c6b980b501060ea205ac361068a2af4006832b07761e943d3873d1e0a100c1b28d628167358c0eb89f4814f10dc6ba40a3802a1cea045ccc114b633040718d7b08ba3ebc6ba4027839e41ca010c0fd080d004600a80108033373c6b54011818a053c00882dd1ec100466b38cc11ade004424f814f01a600646b5802105de03bc0138fd70d1e17dc52d4027893e053c2c34021893e053c38d8587028e20da00cc011014e02c4059814f100a33b41a28d7319960f8400c858b1fae07e47c2877d0bbe1f9a00cc71b093e161a008c2e705d235ac6768d72801b053c6138027004200bc05a8d6305e635dc0088d650232046c006849f096212bc25484a31b0235fc6bc8d7b0aae11fc31886cb0e2e39f42688d6702420b9c16e82e91ad635bc6b981eb19da3302006c0111aca02d46b182cb02020084013814f022635fc0cc800d0032360408e84c701a6022c6bd83511ed2359c4258d6e811700340898d7f0032360408e8191033202d46b182cb0202022c6b381cb1df5022e1798a171aed00661798d77011635ac2f581131afe00340c88199016a358c1658021004e00640e58d67143a3f345338cc0801b06640458d6b05e635dc05a8d630596028c1118d810bd600346b982db05c235bc6b682f11c5a35ec3c687b520ee0fe450640a381a206640458d6b022635fc1798d77016a358c08080a301c62af46bd8d6f0ede0b7416b81511b0235b43b385eb03c1088e0cc808b1ad602d46b182cb02020ba41718d731ada075c1a48f588333022c6b581131afe0bcc6bb80b51ac6053c28d8d7d0332038c55e81911af635bc068859d0ede0b7416b85811b0235b42f587691e6a0a6a0ccc2f31aee02d46b1851b1afa044c6bf80111aca008401382230396075c6b38d73143a33040cc8fcd14cd06662cf80bd01a23dd474283d10332224a111c2231ae60bcc6bb842f011635ac0088d6505960d1c348422385e635dc05a8d63011635ac1a482231b02047421782cb0116209c6b5422384ba022c6b582f31aee0b2c2f5882705e635dc0458d6b0bd6195c0898d7f002235940178021004e053c03e807f036a35b46bc84bf0aae11fc06982230c6e262212ec08b1ad6044c6bf80111aca0bcc6bb802f029e034412e807d00fe35b46bc82e30aae11fc6c085890c6e17ac4c481b484bb022c6b580b51ac60184165874f0f0e09746c082e31dd235b212ec2f31aee0b2c2f582608117044c6bf825d05be35b41738d8100fa0b2c16c8d6f157a02d46b1806105ca35cc0eb87550f7a0a6c3a5877701a2053c0458d6707c6075c5358580853700446b282f31aee151c2ab88171af1022e12e82df1ada01f416582d91ade2af405a8d6300c20b946b981d70eaa1ef41738d8101a2044c6bf80111aca0bcc6bb808b0a3635f42cf829b1d0a35e42a388168117097416c8d6f157a02d46b182e51ae6075c16f8d6d00fa022a12ec25d05e60c2a14dc4bf136109760898d7f032200446b282f31aee02d46b1806105960084013814f1af63f3425c8d6701a6072c07b8cc104ba146c6be859d0b02151c2ab8d7900fe0ff44e9874c84bb0bcc6bb80b51ac60b2c0808efb00fe111450641918042))) (q (q (ReplayFast.packedGroup 6 0x2fa430a8bfc8bf3020c44f45f18ca240d22f7ce590892397a2f6c0e901ce376a227c6db089d13de27b84f5006517ae39085a701f616922edc757028a176a2e4c0b109821fba2dbc3b3154916861a48797058e0dd43cc459b87f21724038459985323dca2c4c08517c515ee05d80cf09c515be4988bcc8aab0f241d0453f9cd239bc53c45358ae642d21e7c52b17450cfe1d9892a80e300e406f807086570cfc195437387de1ccc1fa429ba15a0f3c1b9829a8a0b0a6431d44f98d861b1c2fe413b893204ec24a44f3813e195428244d18a5e13ac2b28f06899716c425ec417213112d625d84e289630c146e28c59091e0afa256c617162108ee11d82450065129e26d86aa83e707cc66642cd85a20b346fa43478b363b241a3449187562a9223fc617133511b608a8a8486bb1b1c36185fd06ba1c7a230c4eb0ad6148a227c6dd0dae2b5a1bbc41917850d460e4837681f703ec1a8435b9e3e0d6a21ec52b12b910c6370881c8837190c33743bf8d8a0efa00fc5cf003d0ef61de87a0880f12a487a41f98d7207e211cc0fd0471002e07e800a8807130442743f9834a218a1f6c64310910dee1bd83ec83bb06dc0ee43e58c8a3eaa1eac07911d9036e1ed8736811f036c04743c18a7e234a1dfc4f50a690ef686f8a4c865b0cb44d743bb87fe102428943a99d163ebc24c43a78c7218fc26288da8733230414440e38aae038a114c05704510dde06c89d083a3074447743758ec61e1c5108fc086cb079481841db83b61c3484941f98d7e1b1c0fc43618ad243921adce7500d107ce43a81f286b31b243608d230aaa3a72185c7f50616052a1abc8c51ff50d5640d87c710a90d4e388880b0d390d4625d80188433194c1808218868f048c28341ef80b607bc12a4055884e015424c433f867e2fdc3308bfc867f196c32f8bf286572fec6018659180108e625d8f7a8083087415580db008208e2188c0d30af619fc2ae85590d821b14392839d0c810c2e25d8bc7200603ec00c430792be1aaa17ec2e504d508860f283de80bb088402e42f386761b0c38042f187920a6c69142ef84220b7a171c0670bf90b862e68f8a85bf0c341fa42d983da1c6c0e084c703361622169c1cb03ed0b2e37885770d061c7214dc3f107de1c5438f4293881610d2148c02d00622724213426380b23e4a130c6f10e4109762559040849f015c02981c2844b01fc4ed4223821a06820eec10d03ba06820fcc40b087107ae1c288dc83c310645ee41d98e4e066430b861117c10666393819917d9069e35b8e748333173c39383d4831f010c06c81a7207e063a09ec64905320af2089c13d02250646336871e82bf13c430e415185fa23920a7c66b1071052e32783090d5504de84585d8823b0c8c1bb8137067d046e02b804d030904661218374822f195415f4113849e40ea080c565174103ce5bd8569174d03be5d586b31781038e0f38ec081ab0c241f740b981fa160a05ac3b7090d02ce0f685868163192414c863e814f11e47d6408b89e600ca036c6470caa01a2035c1dd11ba043457c40678d8e1afc1b440358ca6091c81a401985d241a2008c1af0e25003e08183490e5d00361a4880d0eca243a005c2dd0d3e0c52000c0011ad62a340058cc11ade003452d40018002003c05c86890115003600082c71ae60b0c6b682c91b020b146b586631ce5000600780b90002003452b8350801b00040058019001e03fc0068d79002227f2006c0671ac6002c25684ab0019006601a80010162019c6b1800f01aa02f40058cc1029e03f41aa8d7b1b02129400c8d7f1ad635c452e8ac8806b000405880671ac6003c06a800b19820d1401a8ef31ad500d61a280111aee02c40338d63001e03540058cc113e235a400c8d7b06a203f46b3806b1e0a02d48088731006a22ac6c04035801e00646bd80fd1ade0d446b38697103e0e746b94019802235dc25284a71afe36042fb8f908023019c6b1800f0016128c25884af1af60d44006cd81002235fa000c019000200346b58a09001e03540058955198100360008a09001a006600780671ac6072c6b3835103b235fc0058cc108ae35d450b8f891aed00360068d6f00ce358c00780d5017e002c660805f0e9e3b9c20d8787000a097c2178a98801b000450480671ac6003c07c8d67039603f46bd80d5017e002c660805f1dce00f46ba844b156500060338d63001e03540058cc11ae6075c00c8a91001e03540058cc100ce358c6b981d70032019c6b18d7303ae002c660805f001e0354000874b0e7201b46ba80a7006a00ec6b48225001e02e405b800b1982003401983ff14b5029e0338d631ae6075c0058cc100be003c06a80011dcd01b60058cc1007a029a000cd7300ce358c000800900da35a405387390f06045c4f88d6a814f003c06a800b00e23302036c07f1af235cc007806d1ace28944fe406d8016330403d8d6500fe35e4003800100ce358c0eb800f01aa00341f18fc31e7a068c39c873f0cce1e8c3af877d1afe201c0fc8569077901ae0a58ef11e79019e2f78a55001a053c0ab815f068a003c06a80bf0016330461380671af60d4407e8d67031235bc1ac835706b60d4c6b58d731d2e0b140e685df1425019e6be800b08c23302007c0e31aee01ac00784c300ce35fa007c00f1af6038c6bb800b11963302035c00f1af6002c660806b08ae) (ReplayFast.packedGroup 6 0x175436286bf00cd0cbe06280330ee6107448a40d58fea052c07d80d4840b137c26b80d282330c3c62c404d8c2201341028617060e0eac550811920c10c1e3088b2285c7185c5e2414790a624f444e811f028e439a149c3ab15610a3627b856084530eac53e420585c60f0c42141fb8c222f920d6c56f1749057e05d8de082871c1c3554131828604c20aac58703ce157a09cc64d1a010476062864d09b62c3c1838356816b185c57b40678452144a026c15f05c60a340268067023a0cb405a85270a5a04e44a540b585c60a340268067016a0dfc13486f509f217fc0d6836d09b2130c2d281630b5102d6171828d02be047411d80b502a9057e171828d009a019c1d5815f0a4e04e40fd415f85c601341d5815f051a0d9c19a806704d20dfc19784ad077e08142ff81ad1d16130c2ac42058ce605541bf86f504d2161406283bf02a615d42a6875482a7256c2ac413986fe09a437a8153018a04e20d6c2690dea13e42fe85ff0d720a4a026c379061e0814480804d04d21bd4062815302aa0dec03a85c7079621e4069406780ce09a41bf811d04760cb40d6835d8c2e2a52196c61714f508ee30b8aa8816b195c05a415f8c2e2c12045c61716c9019e1d5861705c60dfc13486f502a6019c0628af70da2057c196808b06ba0c1414187fd0475022e09a808a86cf185c595435d92c20ed44ef40739daa10f4410406784d21bd417180c506fe054c0aa8067079a0f2c187820500ea01cc06985c710f1019e13486f505c603140338671216e0ef41ae85ff09861c1c14940678c2e019a0aac37f04d21bd40628f57139e0d9c27c84c502aa19d4069854d8f0a01d41024067823a0dfc1348066823b0dfc13486f502a6031408e40678a9a0eac5548a9500ce29ea2a6cb1b160a019c595450f83da034a276c3b5134104763698323023a171c33e432f89d61bd4197856b0d8e13b209cc15f0a1e143409c85c70c3a0ffc2a642e38c2e0b8a298c3b31341019e27385690a621bd427686c700ce0db41db8147127913b636b86f50a9a17f421486570a463c9c27645b78c4e29c2292c3ab15010da61098018826304c4019432f8ad613ac1b4836d076e051c2924153865e054a171c2e3198a16da337c4c70eed0b8e37c81d90c322a943a986191e0106b637a81ad0cde195c1db82e28ea70f0c1bc89188b6f18644cd85b702320ed451345b78c3216da39ec83d12c11c2e1da8a228d130ebc1d98a588cfb1534205861c823b092408e466f8ad214c40c045eb95420ecc4cb45b78b6e266a2aac98d07662a5216fc21705bd081e1c88206894f0e4484e43c187220f020a0c14103d5044e0cd83250cde044c0f68de6883719ac81544158c9a129a1abc4db0b590c4e107908d06ae267a0c8c66d0c8606447b886c30d7e1c2c1d1430b87220c2a188c3c919bd0bfe484871e85eb0bd418180d2855b064c17b41fd841607f4742801503360e9214dc6d10c790846192867c827f1bac2f58b18811704fc045415f8d8a057a04ac095061e0f246ac83f31a1208440fe88310e5a1c7a108c3c91ab20fcc68481fd0e5a084471a87230d7e12e420d8894812b0f246ac820f1ff60fcc18982ff082a37940c9873d0e5a0252108c3c91a8a348a08dc68907923564192829b0aaa226c1c38e991cce251c6a788dd055a046c11382d70402084409581dd00660a7c23e8310861b35641868770882b267c20a85790ea506a62b981a88b1301a44614015802a16222fcc0150bf11c6600a871889ef005427b42f1802a0bc22f5c0150bd508a600a82288477005411d43a7802a0e9a188c015062103ee00a80fa86cb00541b24357802a0d5a183c015060d0c2e00a830a8f0b005459b4291802a0a422e3c0150b8d1e0e00a8efe804300540104019802a0062045c01501151dde00a88de8ee700547f340c1802a03023b8c0151eb91b6600a86d885ef005417b476f802a22323b6c0150fc11cb600a872c8ed30054448412d802a04b2284c0150a11032600a80c889c300542704121802a0482206c01508190df600a837c8ecf00546a84765802a334a1e0c01507811d7e00a90128eaf00547e64755802a3a1a3a9c0151ec11cf600a8eae81a700540694033802a00ca39dc5cd0fdd1cde2b9902c882b005420a463d9cea3c7c00f45518cda15cc14b86311ee21b041f6839d0ab50dce36983230525070e04f878f0386119c2a8429b802a1bcc14d42e1802a1c641868372833f1b3c78f4091802a22940cf902d08f2190c1ce82e10c7a3a1c26f809109311cce14c892f016118b631682a6814f029c1ce88a4814f191c23c80a70c7a17147c24731a05a1b14393472f83362292393c479014e0e742ae46318ae61b1435f85590c620a5a2e6c0150b991c9600a8573211e17ac14b4715825608aa386c67b10710a5e2b9871c8227044c14b422b802a08aa385c0e30c7106a669186b70d8215640d487088e0315cc2d34297802a316c80f829709ed139633d90b484a3094432984e48db70e1c365c21507e11a7632890388d23191c81c4207840e0fd2344c38711ba05bc6a74555864a155233ec2432019045e04f81168cdf0c9455542b584160ad22c7c91d0b1e26f2334c9350766270a178c3c91ab20bc2177c39105dd199e1c38ebe8cc7194421088f48c831afc2ec463f930625ec2b589948c773de402546379602)) (q (ReplayFast.packedGroup 6 0x2d211ac6c309f2233418384330d1905fe19186d306e6102c746415f867a0cc40bf411b85120bf41f74101973e2efc2b58c0280830874020899c81df12347dc40b9820203ba05ac0b9016a0e1c36d815f023608d434e832b06e214ac1b34235870e046c0af8b9f16e6300c46e84e70a561b8408f85010f961f9411a411b870e427436d82db042a0dac1e9824d04f60cec36189cd051a03d42bb85ab1f921c7205ac0b902360bcc293815f0db60e1c18b80b506e30cac1db88dd023e0dc430a850117262fc43e2865b0a790dc627383678c2a2e4a195c61516c50c5e34e81d885e7149c0af8387173e2dcc46e84e7023e14043e587e50236300c3708235846a1a745f64235882e0dc42e983170469057e1c3909d0706150c179827b049902e61c380b90656046c0af83670c2a02d45e5436782be15146c284cf1c7a0d9c722865b016a094630a8bf082bf15146c28c0317b226ac5cf8b730ad21b84721815f0b0638f41bd8bed04a20ed451d437b882e0dea1b8c5b309790cae1c385451b0a046c19540b981720e1c38240b991ae02e2077cb8717b615ac07741018d66040407740b9870e3b341928e8f025605bc0b984b107ea0f1c35081a10dfe1b041fa80b91d163d8c241832c817315647c880b906590cae195837088472dbc2958b9c884318543078bde883f05ac842441597a62e6c5b6885317fd0fa64d383b5146d0f36376838e8797151470140c3816e030c18a43c1876625621cfc23f20690de61d58a6886e30fa4722436f8756290a1b6c3af075a24a21afc5b91265094e192825280531b84230401b8052006a1a0c4db09390cc61af846c865f13c45454041858a0102007c063001d0ca66ac8768844b019411241098212228a0e9c1d306dd0a464e6876e81b7033406d41d583aa15b200dc01b05210c9e0728a48802701fc009430b93ae0ed44ac43078d061c6217fc4f708f61d5c2ac42e1864a098e3698f9304c6092481d402d87161384016422b87920bfa016c76d005a08aa146c6f105960b82085c18702162a12129c38b0e2a2372126c38b042a1b6c42881e90ff108ee1248e5084431bc43924211879209820edc3b312f906b618084a68313196c5f2410b8312042c0c3419d8a4a2c2a0a4c423035905062a4859a826f1a2439e4131833a0a3208ec95b0ab903ce079856712a1044e089811c825f0c3c096c28b05120fac17283ee82270ebc089411d92d20ed44f44113875a24e2065c4b303b502561928e8f012a088474f4095864a3a3c7f883a080e70ecc4a1406780e6025437c81d900ce032c1c58250819701cc04a86190c22019c37c81d9145e032c12583ad02262cba065c619012a184403983ca812b01cc033811d018a0254065864b049604b424986c704a5032e30b80730c22019c08e8a23012a04bc0a480ca825f01cc033811d00d2025208ec04d120e090c1828e6307160a0a065c3ad060d025603380950c9a1b4c212824b0c0a0cbc24983290d8a1afc1a0810d01950256308861700e61c2c4cb406780e6185c30881370c22186430b809500e604745f0812f0842019a097c0730c221864298811d812a0dc40974095826201cc30b86190c2202545f08aad16d2194c123882d0a7217742d78413009a2bac18c86dd16d242642738b96812b04c4308861700e6047404a8aa1060a045e1238116812b2704308861700e60c1455b87f50296025425d8751214d0476039811d095a04c6308861700e604c409bcaa1136a0de432587088263184430c8073127604be308861700e62354422411d8c22185c2f54073823a00d408e8073025e08ec30c861702622c9c1d7899b04221242098c0c507810476039830b023a186411d861720b9047611d86190c2e01cc1858a27023a050426c411d8476186430b807306160474513412f866200d411d812f066201cc098823b0c320932098c0c5026e3324771841f064e04c2198c33100e6186430b82a11d123ee2198c23b0c32185c513806902390cb62748d3b08a238ca185c5bd079908ee4a98072825f186403487f282270e1419840b5849617c2039cfeb00e5022e334812f06d9009606683c7004901ce30b8619011601cc59386fd0756195481c8aa480e701cc378839105e1022e03980c50c9a0ef2039c04d018a022c30b8619016a2fbc5c88b6115d208ec0398b2707720eac4158aa50ad62ecc1d78113133501ce1808073094e2f2211dc08b0c2e1864513905b0116186430b8a2709b2186430b8a270c320e7c08ec3b508fd022e37c808b0a4e04746c240b58c2e14cc29c8b448117185c26f864f009a0c2c11d8acb011613b405a423b89be0cb426b90bf04750cb626f86170616144c85f864f009a113c18286fb10420cb421e84b5082a2c6a196cb0507560cb2289c04d159e0c146d88821087a105456e44ed8a7e195c2fa44df8502185c5de86170dd2163a26cc3b11549135e30b861917de258c185c0c5061512d65a7853e896305bc0ba83f0895b091c32984b0883b02fc18a404d9fd6013217bc2f70d610f36210857086f318641bc4137849604da097c335076219a2033c6510cc6249c0978066879713b451743bf89ee15621bdc44912590de63088aac849b09344e1806906db0ed44a6424d876201a4334423f849a08fc0194137818a176409b85c10b8604c21b3c6330969019e30186cf018a) (ReplayFast.packedGroup 6 0x31dc384433998ee3cea195c32b1c0202fc19c84551ed637ea19cc32b1c0211246fe433583960cc60b38dba865703dc68e83251f5e0c8a192cd1d08a237f2191c45d1bf50c766fd8f891bf908c61ce8df4833313dc1eb8032822f0c8c19a8231005a2abc18e86e9005a2abc18e8325022e0662192ca3107620c8e0168aae863b0ecc4d1431792ae048c566430b8ad2399421842e38e920ec437742d98eaa020416c42e18ed63e8a0eac54903a90a7617089c4849f0b8c47941c1873a0702113c6cd0c7903561c980d4840b1dd46f68179025d080604080870931052610081491729026e04d88d5044e016c029834081370a74042809b040a23540c9824f044d026e326809b11aa089e113802d04a902c681b86c7016108060a48200860f12ec34741178602045a17fcdfd095e381217dc5810e390bde2b3897885df15a417742f383f2103c2ea42ef8b2a21d4690423f87fe08fa176c65f17d50b96284849885c71d0452342e193f2048c49b42df885e15a449642d19d160ea424d423192e22cc200bc01704610ade311847101a5026e04d88468373191c73c872e831b195439a8fdf1cea1af41e481b9031a348c337871e81d303a40708d3a8047008c06442ad8c8e08f4239409188f202c439986c501210a46321841a851b26dc1da8940850300b404541fd876626b20fdc61703f507261a481c88197131c0fe40b7816e0bda053c2d50195003e022800e81230244053873084c71b841b041c985a20dd20c7c1c9031d06c614c8781036104f632483e7027a1a1c040809904c603242e486c70b9a065c81b426b8da24052131c2990e660e943f884c10559094e28483be84a30f240c840578406015a126c24d128901ce039893e849b0ed41d989ba849715e406942498ff63e9a121c02d118508f6340867f01a508ee1e887b6846b15cc357817b0b49061e1f28066805b061c1c08187071a43740164187864a154c85f818684273edc3914187842600940c341958afa0652119c8bd00cd08c601584270c49088e26d854484271a4403341f38ae618c439b87271edd07ae066829f0a29061e0c383ad12ce0ed44f3402d871600b20f0c0d104d50686384859d090615620c3c937075e279a098d06312061a8a089c52b12e900b601683250c5d04460cd84f508fa157a085c0d108dd03ce0c38d1516cd025636086bf082101ae16e8314805b0094369823b139a0c9485f8ebf04a61a74017802d00d60ffc20480f305023c7c0338095017a033405081a1092e15642ce811312060f340858233022208f41e7865b0a562e7a088c4591c5d042e72286370fe6196c12840f3804a42fc01689cd04a601ac19286d3081607840668095099a17cc831406b805a2734129802f064a0094035828101e606840ab84f50ab211c4085811101a6044c3828130830f2dd442c8b7082631a740ec82670bfd044e66580150741044603a8213030d042e035802d139a094c012802f064a03cc0d084f50ab2237434e8ebf217e08ec369859d1e3e025405e80a1092e0b840f982670bfe099c16e85b481e7009485f822280d700b44e6825300623a3c34e8ebf217e0c9411d802503c2033405d80cf0a6e04c40798095099a01ac13888ff0cae172c46e811f005e0c944e686d31b0a044436086d5082208c420984e3021607ac2f741119b0a1804721811305da044420c41e1805e0c940d084f50ab2161c06884c7099a0252079c8dd0a4e00b408f89cd04a600c434e8ebf217e0c9411d8025019a14dc0988095099a172c32b81e10d821b5420884130a8a1bb411a85070f8a39b4089870f0292182c07941e19d7e1bfc2a2411185c6184430b81e08217042c28387c51cda044c388870f136604442b38a7915c5042e5ad810b16a6159c5bb402d939a094c01790bf064a08ec012802d08ea025406681a083e7150c37b410b96b625d457f8b7703e62b32035c06b03be042a11ecb730cb62dda11dc2491bd508d61b6830a8463173433582b684471b4c0668f1f0129085e068841c842b033405d8314834306846f3406b864a0e8c733806b030d07ae05c81eb0c262e54100cf2d176d07ae05c86130291062632c818883c3386c5d741dd883207841bb8565174506165148615147504ce6df8e2506923802012c1eb0266199c01240d581aa239a0bfce8b20c6331a08dc11b1a3900b604384770059057e0af85e50bce38e20afcdfd0bc6381a095c5091f5900963488024823737f42258e00816b01642134057842e1cb2012c025070e015c0c28387083e237202bc387004a217401280b502560e1c02b83391dc608c4456831d061e08f40b782890e0a36140af811b06c605fc131862082bf22b41c3830f05120b9418e8201047a0bbc19c862b00ae04ac4e6837d01a63a7c219867303ba0bfc35440b5870e0cf4361838f02be080410a85450169057e1c3815f07e1035641180d4830b0d0c0b59002816b3b640c24025804a088c1c380b5047601d41218e99068627340b5802d07e20fd416d827500ce08d45fe860f17e5090e05a80250446090c03383e884470e1c4ea4025870a3a3c12583850db608540af909d05f60b7c0d689cd0672009474f8291024226e411142338466108a125c3851d1e02d4126824b0c6d09361c280b511621c1437f909f1c3a1b0c3f5811f09620edc2108414830b1e2c0c240b580ce)))) (q (q (q (ReplayFast.packedGroup 6 0x37bc05780a5007237ec02c81cf00ca37fc0018da7065602146fa82cd059e087c6fc8e0700263e0411c877d010602042c5891703ed021604d8dbb01ae37dc16080391bf6021406e8e0705aa37e40f480df901237f422081671c0503760328dff00b212ac0018da7004208e40f1858b1b9a06940ea40d786560b1c16182c91bf237d470380851f01026e05782c100ca37fc01c8dfb07f6000c6d3804700b212ac0e7807f02061fb47c187610f72035c68e81011b22037c6fb82c301ba37d414182b10136012a06fc21b00ca37fc13d8def043e37d4157829f0c3611aa06ec0651bfe0cac16382c3059237e46fa8e0701de12ec2c584e281af3a4439f8134807300e46dd805901ba040406b40dd8a3e037201cc0651bfe016425581cf00fe000c6d3811b1a3a00e406f81251b9a078c79c808306560b0406984bb1c0e0b5416782311bf1049668e80031b4e01946ff814100b1046e06e81670375043e0b38d1c811b000c0f8818280b30164046810d9c0611646fd40d7891e364202cc0031b4e035c2478d91035e016206bce051c0202347018453088e0c72046ce0501ae37f404684491c01023670280d71bfa02342218dfa811b381425c859d0656138c32680651bfe035c6fe84a90a4e000c6d3848f1b2203640d788b30e8e1d6c3b1810f066a059c0638dbb012e1fb428e808d0d5a22e201fc0031b4e06bc01f40e382aa15fa06bcf91098610d4001810d065e035c071410d8986167421a8f910776038e84f854480cb3a2c0868d91024a37540018da7035e00fc08d80e300ca4292092c11b01c605e474590a48237038c0018da7091236447458481007e06bc6ea81790235038e0718d91021b122c19d40e39d1604346fd848101c504360868dfc81c7000c6d381b3007d03767d78dfc80b304a401fc03f0006369c02c81031b7638040b3836c807f34740018da71c02037401f883a80b3038c02c8e0281c7380406e80031b4e00fc071883b1a39038e2938127082638040018da702f237540b38dbb027237f425181251bfe038c0e580c681c7021c70080dd0b16164470284bf01c63734046c0610006369c01f832b011a20940e982c10a1e37e2092c4a300c2037401f807907fa023466e87470e861d6c3b1872b0f5604943f6831b08d6147429085bb213104e609381791baa059c6dd81cb1c02000c6d38f891c0a164406341279c0211546fd40978006369c0d7803f099236ec08181cb020204e43ad812709f622cc06387430b1614a43d58e030a8a025c2038dfd213e240a09cc0031b4e1d1c45941018006369c08181af007e1fb43b08e910eb20b8c092406588ce120424281011bf636443a387490e8a01e406c87630efa04e46e68a3f00c904e60018da70a4e13240828351031e33d40e8833080cb01940f3855707b101966fe80650006369c1958e0505fe073c073874d0a060b046dd81e30f0504d600180711b4d04060018da7090a22cc6c840ef865602143aa8e050006369c07d84bb1baa0d9407281cf1b9a06942a481f7119e0fe2073c5170a3e0cc470140d79c020cac06b83ff01ce013c213840f1d1610d457d8035198e3e1c328813904020b2c703813b0c0a23ac0338e0503321a5408040e780a2380206bce011bf603bc09a80d7038e37ec2c58e010006369c7458dff00fe12840bc8dd502ce039c0638dbb1b22018431d81a305a63bd43ae87790efe1ee43e18a0509a6186c32e86930c52381a09ac0ef1bf6380409a845702f2347209ac0ef1bf638046ea80d71d160cc46fd8e011bfe128403f80e70b16000c6d3832b00c2072c0638d91010218ec0d182d31dea1de43bf82c10f721f0c0698a0509a6131432e8e0681df37ec70084531c05000e0778dfb00061164701410d8882380a077c0ef1bfa000c0dd40ef8006380c7d7805988be3802019cfaf1c01000e0198003068637ec02c850b1df2194416840d788ae3472028c4631a39000e195800318ee39d402840339bfa05cc08740038066000c021cd91006f31dc6e54033800636440de8033006e34740b985ac806f118c70040038066010c6fd8003006e035c02181291bf5035e2d48f89023500de00181a3036e373401b81591b7500de1708d1d01ae1d0c01b40038066010c6fd80ef02e6380c0d1858b02b605ac6dd81351baa0b4c3bd8763000637f41ff810d06d60d8a001c15b1b76068c019858b01de05ac6ea82d30ef21d143bd8763039605cc701851b029a000c04640ef81b208246ea40438086035c06c8d1d02d63752021c033047e380c12d8dbb02e6010c0d1858b1a3a115c70085a301dd096e11f815d1c0508fe11f8dbb08b60d9a11fc043034600cc2c5823f036e03ba11fcdcd0086068c12d808c81df37547ca82d2806703bc0b98d1d00660c8a0ddc44d1c0500ce01980ef81de380c47f8d84806700cc094c48d067500ce0b980330235043e2288d1c806701640778c771df200cc094840f0b7a043c3768d85079504a601681448067031409480ef00b23be41ff8033047e006a086c0591df2020c086877307fe19441a481bb073e271a1a4c0591df2194401685da81df03bc700834906db117c701436b8a323e1c702436782b634721b0c067022d03be1a483611bfa03bc63b850d0d821b24520436383a237321b0c34901de380c2208dfa8693142c6fd834382e60cf622e8d1c8677) (ReplayFast.packedGroup 6 0x18e2026c6eb005a20c412740298bce38da011c723004216a2004c0cd078e064c43b4007804601340118619000e00a4016807a800f01e4417879f01f2008c0148053077229e46668657000e179403b834d0a0a0eb4060400780f2206c0118e690f3e03e430d8009000e02b405480ab0cca200c3b1878704be0d2c28c814c80ef008c03c879f0c1217941a6810880a7008c07d802901f20f840298921005a1c34117405381f200a403b8643029e0ef4029407b8756221a03cc02d00f201ec13580f880f701f404d87d9004601ec03f8fcf0202024430b88e88203270404d409181f201dc048409b813600a41d680c100fe01ec3ec8fcf10de03e41d981b9107d026e43583b1013501f601483ab013501e603e80298046019c03c8029020a008a07dc611036901e60838023020200b408380fb0052008c08c88a7021a019c02681870522120421b848f036a220403c410d8466008a084c02d112d041e30c8022820b1844321841b0369040630b890481f722844e0887c8053008c014806681f3019c0114029804600a430b88be805300a40ff8868818300b4432409f8aca398427586e5085e14bc67b409b805a223a011c09b01f2008c04d83ab119101f61d583ad10c9014e1d68884808740dc14c8333074a0f740324029805a222a011c029004600fe2a187748047014c011885b076640e4454402380ee00fc08280431236405435c85c90c920a640114043820a00fc1db8029041e01fc03e83c9078e0f0c1e2892311761b8c2c9891f1a9a193c18486bd0086103404985a905b21a9a01fc0f900523c9418081008053026c014802d079222a41d98dc310b500a604d892311c6027c01f809b01f601fc03d88f1018223647e787db0fa61f242948ea10a9e10fc01440fb807e027c04d88f10aca238a060c66710e23ee204fc09b11f900fe01f809b80a63d8a03cc07f00f2366c6c94053805a21c201fc053123600b407d885b0136248c03d807f00d2066c4d4803f056a22ec371809f123e353408e86bd18ba14dc25f80c0813f066c491807b00fe01e403e86930cb6164c1db809f0c5a0e942018d8c80a700b445480fb10b601dc088819b0762220c14c813d206e0f540298766820b00b445481018762220a07dc3b301f300b4454409b91f200b41e4835901f2216c0cd82a71062407c0ca83a50e3e005404d86350fb903e61d988a881770eac05d40ef8a96185c09b40ed9c2a388c1f18ddc81cf310c38440d78c7e15a406b40bd817a3cca071c439087600c40f040df805a29f206ec28d07620cfa06cc02d0b1d035e2b2898a81ab193c42040cb8756006205dc02d14d902de23c80e3205902be26782ee807300e455c40a59ece04aa04dc20f0195025e8508252811b02ec05b408b872a150c189403595be2f441dc8b1c80570c0410c824710f500660458a9b00562a5c00c80350c2a2a52045c01900562a5c0a7900900ce2a72015c02b0c162a52015c9c10033006454d808b0c1e2a5a00cc0190c8600ac7b18a9c81171b9c01588d7153900ae7f5835c803301a412640138ae6004c2728067011600b400c81a90a95006600c80130de2423c165802b21c100662b980130a6a1a141308221211e05bc357808d00321572046c013044205bc357808d0d762442046c0130a6a1a142b98261211e156c00cc1e50241004e0f980190d5e1c042b98b5109aa004c36086b70341004e009868b052d022e2b9908f0a8604fa00cc0190116023404b8018811700b42a8857301160a5a04bd08f0cee0da2046c02d003215442b9872101171b040a940199fd600642b98c6903b100660458019017a02fc10680ed011a0a5c7ef86550352090a046c1a9005a1a2c2cc88c28033423c2b9808d003203ec26285a5046a05e4196408d83be0f6c04d408b8352423c2b980f9011a022c0ef876505b6025c04dc2970d820ada04bc573098239dc2ac408b81f215cc39087230d820b742ac84c10115023603582128117423c2b985f900323dbc2ad40858cb60c2a032c23d0e7501667a58f4f0d4d01461d9884c8087070415d40399fd600e201fc295078a0e9201ccaa5150200e4538852d06aa36c201ccfeb154a0a6c3688e75011500de018801d04a900ce01f803915ea235c1c9803313de035437f80370d7e20b45aa403f96b600fc30b8b54807f00cc4e089ee807300b41bc403796ae181c5ac4033805a2222015c75f002715cc14b82e90e41000e0098dfb00060cf2009c01300660144001c02b1c020db400181791ba900ae0018dd502f2004c7d7810c80270c946fe80031baa05e40dd4003800600fc6c88013067237ea009c00308aa3802001c02b002601640e780651bfe000c6d38039006e364406c88b3018e1d1c3a185650ec6009c3f6805f021e36ea01cc0651bfe00e46fd80031b4e0164255804307f622cc5228468805700e40864013807237ec02c856300ca37fc0018da706560b0400980851a3a026c6fe84b71cf610ec015840901a6025c701808d0a221c0c27e81e31b9a15842a4810716a5025e0428d1d00ca37fc63b8167014a025c6e58d90814b021468e805902ce36ec05280651bfe00e46fd83fb0006369c0d281090f76097204dc0e700b1021601c8322802700e46fd833d013636ec06b8df7058200e46fd80031b4e004c0828dcd0106078c06f4013813636ec06b8df704f6)) (q (ReplayFast.packedGroup 6 0x10e405240218542008402b809d01623ebc481801d18321b3436884591842151426d80810722305200ec0b11cf600744818faf0076117436886cd08ca00f42a285a30b3a03f461a8c631956028426d81cf034607d4040403d88ba32a201dc03d007631ba058c09d0146123c052c0a5051e306a052c44308a23062051cc3708a2301204ec27504fe002c04e84851865027635b86b90c021b3c366870703b21a7c43f863906c1002e13f827501fa264435c86b7096e240c2fe800b047203243654057813a015c04cc27f1931015e04e802100ae026460f809f88a232ba04ec02100ae023442f80998e0e0262046c707011a026674588730929023613f8449192d015e36786d10e0e30e422a8c3505a2126461b84010896109c0278c048043023404482a10e0e015c01082d100f5025622e809388aa307a03dc6cf0da21c1c657845508c6328c03d8c1a80431b3c35c86b70d9a1b4404880211946117422c8c1b196209d42a2860106820762048c70705a1015e22880890d9e1b4438384430892015c6538c1f00f73d9c00d804f05c9015e22684430852022436786b90d6e1b3436886d3004230646378ca904ea15140b985a30c0231e462381c518c6179c0d78f0c804303f416b89910d721adc35e86d10e0e006c240829f0c72015c010869f001608e406482030a6e0fc4139807a811b022436786b90d6e1b343688707011a3d9c168809108a2006c0498275009e1804052850903b2019c24c81170d3e21fa049cc1105523032046c0890e0e02341688443012331c41548c88811b31bc1548c8680af033c05f80d10d721c1c0108056810f1b3c36681dd0c2e0522041c4551929020610a80c30d721adc07e802109de0c5203fc6cf0d9a0762032c0650cc219645f7406997be06245f0406585da2f9a02bc7830c71014e0fd8611090e2b9c1dc8b22809b0eac04d404391ae0e4c10240239d160e9c2e281f88013019c37c80090046010c0048023005a07fc4614043805a03ba011c6170046019c14c864900a60af42cc8303048a013405880870085013614c864900a60af412285990606020c02640538102024c04c8043009b065c0c98064807314e4086402380ce067c004802d1779004e01180130dd61bc47f581d8802700e400984db0c9a42445dd871700ae2d4201cc6b71cea1bac01680671b69004e009806700471adc78f401380261adc73a804c80271bac01c86f1022e004c37986d500a601a4046807f0046182c5e5407f84822d2c56a8b7f063224cc35a90990f8a1f7c2098501023e048c4bf81c30711008e37586f1022e014c034808d00721bcc361807f159a2b6c0118337116e1f143eb8f2f03163a744b640238dd61bc408b805300d2023403f86f3159a2b6c2b282410072004c01686d510221ad484c8fb50fa21f3420984670a4622dc2148317012a13cc011408d8b6216e45f4407f80720c6403486eb04821bc408b890b0f9a13445a98855176901a602986510dd6151412080390de2045c00986f30d7e183c0348493122a0544098810908260fac27f87c50f9a1f3c03f808d15aa0d7c5ce408d885e3b6c70585650bc2242c56d407f97122b8c5d689dd17a901a65fe8bd915de2e7c5df85b906321342029c6eb0de2045c009864700d201fc2a2817f013a2e7c5df8bd9085e1afc2b2809f08ce014c72c407f80d21bac01c86f1022e1bcc0468bd915de2e7c5f6807f177d023604686470dd6090401c86f1022e004c37986d50d7e19b41f685450c72398c2338da101b210bc0518e0b1cb62b8c0488bca81b32b545c983190995028e217809f1d7a382c5da8adb012317a420b83192131023601c86eb0de2045c379803316962b345a98b6300ff0c642d884d080d31bac378860f022d00e637586f1022e00b4034803900fe181c553407f8d7e20b4375807f0c8a3f7a03fc02d004501a601686eb00d2008c1288db480d31bac01686f1022e1afc416860b154d008e034824e80271bac6c240099fd601fc004802300fe0234034807f1e3e1adc3238ea70046004c1e48d590122037c105823d055a0bea048cd430e4102360c6807e804701fc004807f0792083c8468f2501be15dc011407f8026023406c807f079206c40d380db045501fe06c814b06121fd4327807f07920ca486c80910145036601686170b1d023630b80d9021e0b2c11d83c904223564046824a821f0f2430b801301b21bc438f8261098e0c04048858081bf0c341f94013805a3fac00983c900ce064406f867b063e356430b831106b224740ca8dd10479037e1e486171fd60c44016871f1062163a06bc0d70c7e0bdc4c0407780ee2c1c016822880ef00b406f8a7d072601dc1d88a0081bf037c0878b8d07622704500410f8c2e045a04dc10f01362bdc088822715fd026e4e0809a8223019c04d861703fe2bda087c02d0782294204ec66d0fee16fc48a84810139043629d8032821300b453982471291001e0038f82814f001c0534107800e0c9a007c007001d04160038f388203001c42540fb800e435a07cc00719b1030600387288167001c3a540ad800e1d3a055c007104d02a608580b2813700b46d74091921a436203fc67905f21a9203ec07d05520aac641407d98d60a94636407b8db223ea03cc0791c321a6c72040798d2a1a5c70b40778ffe1dd40bc88b5213e0c0409640538e2e) (ReplayFast.packedGroup 6 0xe600b81770019002600b800d02ee0022018c00b1942324c1f18c66801300e401885630012195c367803b03021864033861703f619ac5f7403b8a66238201cc017001a05f40b88c4b0a721b3c368861900ce185c3088b610cd62d7201bc171189500c601880370012005c32b800d00161b3c35c86b70d76011c4198207197609dc1bf80670c2e021c029855908fa333a018c0370da2002400b800d0d9e1b4c01c803b008e32ec65b80410b1a32a40198019009e3d9c21381450062312c04b812301ad011e0be800c80831b4401c86cf0da632dc2c68033082e155201dc6d10072002400b800d0d7612ec0be8cbb00ce02dc0434037802e283c0064017802e1b343688037192e11340464037802e1b34368807b192a11640464017801a1b3c3688017193211542248c95131e325a00bc6d10d9e1c1c00680f70976010400b858b0d721adc36681d9006e325402b804f130e325c300844d05ce326c06981730076071c07380c718c100de36680410d9e07642ef800d00161c1c369844308b2325c64d85f702e6000c14180e702ce011c73d82d1189a0fdc01b82b102060174642404189b60202013c1790b5100360448027001a1b343688092804f009c0478c20807b123c0a14027807a009c22e808f1f1232a2013c03d0d9a1b440138db300aa115c2228041195d01566d986d1007a1b3402d80418b3a1512013c00b0d9e1b4436984511962323c013848f186e092415082ab03de31c2013c6d10d9a1514006800b0e0e1a9c36886cf002e00f42cf8c65008232b42008489016a0d3c07f8c37189201bc3aa81af004d010601e859f18ca162c657800d00161c1c3538c8f01c21b3c368805f0d26119c2508e8300aa1f043df83f70f72041c2348c9f0a8e1c6c0f68058807b003436686d101120104047803d09b636142288cb0807b023c020809908ca00f204ccfaf011102564198c748127136c6c240918a562382046c5451935010636686d118460234604808f184214644708c071b0a01042d3408f81121b4400686cd0445023660a86cd0da205a40b08c210b4e3612044c00d0103002c0a1405b9946329c2258c18808305b460a400d80b6002c14286cf0da201040408c19001a307c1a783ff0892306a040c00d012601060068463008202546534041801a118c04f86cf0da2003402d8c7d01021c1c1ff8873069e271c61c8c730bbe010203dc70700f50206006800b1922020460940838d9e1b34368899316c502060058457191a1c1c2258c8f00f721cc168405b80b601fa00ec6cf0d9a1b4c00e8b2880df1834639405b8016016c609800d08c6324202dc00d00f6016c34b869b197217dc006809e80b701ec00686cf0da202542288463195e329c77c85f710e6016c65c8c3900de31ca03dc00d0d9e1b4460f869b012a112460c8c1b10e63be42fb8c0500b63094606806f8592023a006c06f001a002c36786b90d9a1c1c0ec82850112020c240848f010218e42fb80a300f6349a044c45908ba3082041cc1908ca32a2040c70700160afc36786cd00ce08b4040406f801a002c145828500de02940ba839100f90206035818480fb1b3c36681d90bee12dc13382650076031435c87070da60244078848501a618e403e88f701dd01f635e81ea80f7002c2288249191e0aac638406f8d9e1b44247803b001a002c366828b050a076413380c502ea3ebc05185450b1604840e3806f018e302c2288c6480df31242288c0680d7002c03e8c31185a0a8c617404983da0f7a01dc6cd0da2168c2a240278016323c64f8c650e2630da010c6d10072137200ec23714c10036006805b130e007413786cd0d6e1ae430086cf03b100360528021096e007400586cf0d9a11740ec8459004e09bc2ef8c21181e05a4604837f0b6a05ec1c88c071816040c00681cb182e0ba401d857b09c60f7c0788009038a261420b89928077011c36786d30b162bec1fb803700ba031c60882b11809008600e8c19004e0e4401040278d9e1ae435b86cd03b209bc2fe402188ca32a41378169189e002c6468c79058a1194654805f01c20dfc2da817b080a311c6318c9d00e2332c39c8cab1d16009c652401d803a325460a86cf0da21b4c1a78057006e0a84124401d88ba3052005c6cf0e0e1b4c010803b00f62bec00582d1003a0a1c1598036803b0074005807b004213147b58c1908b2308438380950d3e0b4407e803b181e2bec1fb90630bbe09e40ba839102d23034603806b18120124157810300ba3042005c02100f6131416e89910d7a1c1c07a8081001601bc168408184fe3264010807b04fe13147b5808280f700ec010801d0d9e1ae435b86cd0c02076434f8081183632bc13d808d00f5020601086cf0d9a076434f801d0892026460f403b803a00ea010c01d004200ee13a82731829008601d86cf0d9a1c1c010813103b1008601d80210d9e1b340ec887f060a045c30b8a2280771ae435b85fd15fa1c1c35c8e8b0c72007413a826d184a30341688067003a3a2c60e86cf0d9a21cc8608c191822174430f8be8803b00ec3838e8b05a221cc24a801d132212dc17a86bd00df0abc28a401d80761c1c74582d110e6125473d80890d9e1b4c01b801c80af32542478c32807700ec010846308a232bc2478249186d00ee03780a480431b3c35c86b70da21b4c1508021006e09ec1a7826d199e))) (q (q (ReplayFast.packedGroup 6 0x385c07488b1007211744558e2b1c8201e47b58f89021638fc0538e24802300041c0827101c600e2007c51f015238fa003c0130022095c1438009004e006c71d8df100220874031801d02ce05cc0bc8dbf1b56377c0e58045020600ac00f8e3307fa003c06080071c4a1d8428f82db101a38fc1a28048803f000484f8001001200ac0628075004e00742a0906303f210ec20780251c8217640678e2b062a007c32480228057004412b8282804f4374000401b80024374745801104ae009c006c01d1d1638cc006801b0bce059c0b981791b2e01dc6df8dab1bbe10b42158258804f000437682830bfe180416e85c51349004600080031396000401382751c2e00740bc8ddf02ce36fc0e581731b56040c1c08010803712247458e2b088638ca008c00101ca37c4022801d0a82398c0718e111c66087c1618443044a38ac71d801b09120bf46cb80111c49009e0008d3b070200e44e580e2803b0004381801d1c7a103c22c8e2a804b034421d401f804e105c079401d9c7a11347194015864200260008393007a007c012800900660ecc02b40098002002400a802d007e00ac06e4009800200dc01f802b0b9e002402380250eea149c02884cf015e014c04283b10826007201bc001007e00ac00a8037050100fe01b8015004a010c0ed80010086002401f81f1006e005401287750a4e139c02085690b2e1fa43e38ea110ae105c4cd40418002010400f8047004a1dd4293804f17922b845e7850113321f12021c0510002010c73580528087000420b8e6b00b9002602180550c1e011c004861517c9015601b8009002a07f40124043806e002400a802503fa00040238043082600ac00f800900a6183c5e84053800200fc0f880250eea149c267834700a900fe01b87ff007e0054140403f80a6016420b841300a21ffc02384cf00b6012c02e803f07ea0fc417583b706a6051c32f807680bb005448e802480b7002401280431a5501663ff803d005a00540394053807a1ffc016801500a601ca02bc001006e00f40238009002a1dd4293897312ee25bc057896a80a7000402887ff006e011c00480150eea149c37f86d500a601544d0897d05be26b202ac047002a009430788d080a70ecc0124037806e0002028c025001200541f0801f00a100fe842803e809f007c0048015004a00f41f0803302462132004c03d0011012e36f86e100ed00fe00086410dfd005600a8000806f1dd41878d1f006d005601f8014808f235c0004043800242ac35f8570804b00b400f80190002010c016858b004a3d8a021c001008e0e04021404780020e54000802d0c16185484f8aac806f00041c08036808322d400040378002235c01b403d9a1e000201cc00d007100ee84f80008073118c719400b819a3b5a000c00b0001003622884491a75000601680010019007e01f801f005a06b4006401f811600060058001003d00de1c9812e806300b4149400780c2001a010c3b904c50036006824e803f003400f8feb0041009e0328068804b194432a806d0b1d00860058a29005a29ba00eca2307ca28b200bc02d14a60ec400589d88003000478f401580020d6a009c0011f4100367f58617000200340168067202a2ef2006c0250c2e002c2c7800b001a1ba430b83b10c32289a006c617004a003430c8aa4801b000480080668017000473a400980260bc2000c0150012000400686cf0d721adc36681d904ee17f2004c0090016113464b400b801201ec22c8c948013000400587070d4a002400681670002003436786b90d6e1b3400b40098002003436786b90d6e1b340048015002f07642fe827719350056000800b0e0e1a92004c00900022bf400587070d4a01fa004c0090e0e1ea47c48e8b0b3a1252004c0170002002c38386a5002a00340be817702e2002465e8c9318a632ec63385a702060b242598e7f0202147c44c4017803a0054006801700160fd40c1800100161c1c35286cf0d721adc36681d90bf601f42fe401d801a05cc64d401782f2326a00ac015002e000400587070d4e1adc38e86bb197a324c2d28cbb196e32c434c80b91d16156200bc00108522bf400a8cbd18a632ec28f85e300ed005600686cd0da2009c2a24009801a05f401b4001802e00340be81710002312c2268459189201ec6234001802e003400e87070016000415f82b901d605f401c80090d7a008401888330b4e14dc00a40318da21b343678b63001631d44c285d10286123c6544021802e003400e8707001600041c8827705720a840b8816502fa00e400486cd0da602446338c9318a631fc2d08ca1073a06fc2a5401d84fa0032000c00d002e05c40be80390012002c36786cd0da2000400e8a2913f2105c0108091195200f40c24021987a312c6238021091e16b200ec039001a005c0b88001009606fc1c88009001600c461e8c411876007415183e3187e0e7462240318072003400b81710002012c0df839102fa002436686d10da600ec00e8031012228ca018c00b192600c4151839d191500ee63a809511c20d5c29589848003003400b817102fa00e400486cd0da2071401d806b0002010462f8c2d18ea06bc08988e08083003400b817100720714004808302fa00ec36686d10da608dc1c88a73129e29840d5839d012200c2000c00b187a3104155800080771b3436886d313f20a74625852b140d) (ReplayFast.packedGroup 5 0x24252800b0037006c21789131b7a17b40e480f88037019400388d5005a0182005c017002a09c4032800711aa009c016805f1e86057c0304009804e01940058009089238da005c053000e005c00a817904e209ec01388d500ca006c005815f007e1124076401b802e00541388003000e009c46a80651c4e00a401a401991aa009c016857b0f060c1c663805c802b00641968007002e091c46a8065017a005200cc007002e091c46a80e30876006c1444017800e005c2eb86bf0055005e00388bd00ca00b4329805c801f003c00b4015808e0e62007c007005a0eac4e08056800f00b401d8013000e01dc307805a800f019400f8013000e00ec025802d001e032c00780530a4e15a400a80af085e24b440c84170faa2ba441a89f2802b014c293801517c22b9c2678020802b014c293802d082e019c1d58018801f014c2938015001e00fc020841700cd003e2b480af085e003c026401580a2012401c8024801f105c496400780ca007400f8033002a001c027802d06dd001e027802d0772003c00384c901aa249200ac01f003a0194019803b00a600b4293801500c602bc02c401d803a014a00fc027003e0eac011802d0c162aa2011c027003e00ec018401f802e00ec0298527005a00dc013801f0086008c18c85b1003a013c20b8e548073139c0298527005a16c420b86071d42011449987c4806f00f401c80130c0e00da023c0fd008d019e8128ea080cb015402940638176013a01ac03f006a133c5fc83b915d5018600c83ab007f00fc26780508017002c7f940198032133c5564009801202a201ac0090069017e004810a80bb00242c4405b8012067202cc0090b6d00061c0800080af00246b040558a860002029c705000101460048b1c802f002400b404f8012026a026c009164d01260048b1a808f002418a40458012297a021c00914c501060048b22807f0024597403d80122b1201cc009158500de0048ac680571bfc000402580122b02011c0091655007e0048b32803b1504000401b8012085a008c3970001003e004804c801b00246f3400794ca0e6c131400580020e0400089cb0002002400e802302ce36fc0bc8ddf039622c40038e170036007c00880030a86003421d8e3b1c6612a42f38e29001e0012003c00704f6008e69d803908ba38ac01d840e803f0024000849f1c2e007c71290dd0215007e00d801100060b14031801d003e02cc0568739039236fc0b3815d02c634ec6d580711bbd007e00e81d7039a36fc0b18dde8037007407480e502f2377a002c01100060b1400e80fb01560014099810502ce34ea008c0010012001c1388d3b00be00442ef826904da)) (q (ReplayFast.packedGroup 2 0x4c001805300aa00142bd8157022a009c733800c800b000c01d8005065a000c0b38052800b10e421d802f019e055a001c03b000e005c00788d500ca014c00a827b04e205e400e8019017a001400580030012129400d401d8ca20bca00cc01500ea014c003801702f209c413d8247001e01940018019000a) (ReplayFast.packedGroup 0 0x110002))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok27333 : (runProg 6 (evenMask 217) (s27333,get4 s27333 0) p27333).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H1_R1_H2_R1_H4_R1_H3_R1.H2 := by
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
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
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
  have Z395 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z745 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z748 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z751 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z754 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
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
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z903 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z904 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z905 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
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
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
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
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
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
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1585 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1586 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1588 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1589 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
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
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1956 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2030 := (m.sepC 39 (by decide))
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2081 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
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
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2289 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2525 := (m.upC 48 0 [52, 56, 16] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2669 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2672 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2884 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2885 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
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
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3032 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3121 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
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
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4202 := (m.poolC true [21, 31] [2] 1 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4237 := (m.poolC true [21, 52] [2] 0 0 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4305 := (m.poolC true [25, 59] [2] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4351 := (m.poolC true [26, 50] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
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
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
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
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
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
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [25, 52, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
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
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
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
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [47, 52, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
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
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6258 := (m.poolC false [12, 30] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6270 := (m.poolC false [12, 36] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 9, 36] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 15, 36] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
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
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [23, 46, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  intro h28 h30 h36 h52 h64 h76 h84 h93 h100 h102 h107 h110 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u38 := (R u102 Z1924 102)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s27333 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3820,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u76 Z790 76),(R Z5280 u107 107),(R u76 Z790 76),(R u76 Z790 76)⟩,⟨(R u65 Z1692 65),Z5871,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R Z2663 u116 116),(R Z7592 u28 28),(R Z2663 u116 116),(R Z2663 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z4246,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1017 84),(R Z5387 u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R u102 Z1951 102),Z6446,(R u102 Z1951 102),(R u102 Z1951 102)⟩,Z2866⟩,⟨⟨Z387,Z4675,Z387,Z387⟩,⟨(R u84 Z1219 84),Z5616,(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6775,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u76 Z594 76),(R Z5028 u107 107),(R u76 Z594 76),(R u76 Z594 76)⟩,⟨(R u84 Z1429 84),(R Z5796 u107 107),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2449 u107 107),Z6900,(R Z2449 u107 107),(R Z2449 u107 107)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z823 1),Z5297,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u102 Z1755 102),Z6014,(R u102 Z1755 102),(R u102 Z1755 102)⟩,⟨Z2738,Z7731,Z2738,Z2738⟩⟩,⟨⟨Z294,Z4303,Z294,Z294⟩,⟨Z1076,Z5403,Z1076,Z1076⟩,⟨(R u7 Z1981 7),Z6586,(R u7 Z1981 7),(R u7 Z1981 7)⟩,Z2920⟩,⟨⟨Z450,Z4727,Z450,Z450⟩,⟨(R Z1256 u29 29),Z5636,(R Z1256 u29 29),(R Z1256 u29 29)⟩,⟨Z2209,Z6811,Z2209,Z2209⟩,(R (R Z3260 u125 125) u128 128)⟩,⟨⟨Z647,Z5048,Z647,Z647⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5815 u107 107),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2489,Z7031,Z2489,Z2489⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4058,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z895,Z5314,Z895,Z895⟩,⟨(R u36 Z1820 36),Z6126,(R u36 Z1820 36),(R u36 Z1820 36)⟩,⟨(R Z2771 u125 125),(R Z7762 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z4448,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1129,Z5436,Z1129,Z1129⟩,⟨(R u71 Z2019 71),Z6713,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u121 Z2956 121)⟩,⟨⟨Z485,(R Z4943 u107 107),Z485,Z485⟩,⟨(R Z1339 u94 94),(R Z5753 u107 107),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨(R u76 Z2284 76),Z6848,(R u76 Z2284 76),(R u76 Z2284 76)⟩,Z3357⟩,⟨⟨(R (R Z702 u94 94) u110 110),Z5204,(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R Z1579 u29 29),Z5836,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨(R u121 Z2541 121),Z7265,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3690⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4189,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z942 u20 20),Z5350,(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u36 Z1836 36),(R Z6310 u28 28),(R u36 Z1836 36),(R u36 Z1836 36)⟩,Z2836⟩,⟨⟨(R u7 Z340 7),(R Z4614 u107 107),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u71 Z1169 71),Z5491,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2076,Z6740,Z2076,Z2076⟩,(R u57 Z3030 57)⟩,⟨⟨(R u76 Z578 76),Z4985,(R u76 Z578 76),(R u76 Z578 76)⟩,⟨Z1384,Z5776,Z1384,Z1384⟩,⟨(R Z2347 u125 125),Z6878,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3424⟩,⟨⟨(R u71 Z740 71),Z5242,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1606,Z5854,Z1606,Z1606⟩,⟨(R u52 Z2617 52),Z7454,(R u52 Z2617 52),(R u52 Z2617 52)⟩,Z3752⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3825,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u76 Z797 76),(R Z5284 u107 107),(R u76 Z797 76),(R u76 Z797 76)⟩,⟨(R u65 Z1700 65),Z5962,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u52 Z2668 52),Z7613,(R u52 Z2668 52),(R u52 Z2668 52)⟩⟩,⟨⟨Z247,Z4262,Z247,Z247⟩,⟨(R (R u84 Z1021 84) u116 116),Z5391,(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨(R u102 Z1957 102),Z6466,(R u102 Z1957 102),(R u102 Z1957 102)⟩,Z2873⟩,⟨⟨(R u1 Z398 1),Z4686,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1223,(R Z5621 u107 107),Z1223,Z1223⟩,⟨Z2164,Z6784,Z2164,Z2164⟩,(R (R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126) u128 128)⟩,⟨⟨(R u76 Z598 76),Z5034,(R u76 Z598 76),(R u76 Z598 76)⟩,⟨Z1433,(R Z5800 u107 107),Z1433,Z1433⟩,⟨(R Z2453 u107 107),Z6920,(R Z2453 u107 107),(R Z2453 u107 107)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3875,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R u65 Z845 65),Z5301,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1765,Z6038,Z1765,Z1765⟩,⟨(R (R Z2744 u54 54) u61 61),(R Z7741 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z308 7),Z4307,(R u7 Z308 7),(R u7 Z308 7)⟩,⟨Z1082,Z5407,Z1082,Z1082⟩,⟨(R u7 Z1990 7),Z6614,(R u7 Z1990 7),(R u7 Z1990 7)⟩,(R (R Z2929 u116 116) u128 128)⟩,⟨⟨(R u76 Z467 76),Z4927,(R u76 Z467 76),(R u76 Z467 76)⟩,⟨(R u121 Z1271 121),Z5641,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2243,Z6822,Z2243,Z2243⟩,Z3319⟩,⟨⟨(R u30 Z655 30),Z5053,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5819,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨(R (R Z2504 u110 110) u128 128),(R Z7130 u28 28),(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩,Z3613⟩⟩,⟨⟨⟨(R u1 Z45 1),(R Z4086 u107 107),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u84 Z904 84),Z5321,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u52 (R u36 Z1824 36) 52),Z6142,(R u52 (R u36 Z1824 36) 52),(R u52 (R u36 Z1824 36) 52)⟩,⟨(R u126 Z2807 126),Z7777,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R u71 Z328 71),Z4463,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u7 Z1139 7),Z5441,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2030,Z6718,Z2030,Z2030⟩,(R u121 Z2963 121)⟩,⟨⟨Z509,Z4947,Z509,Z509⟩,⟨Z1358,(R Z5758 u107 107),Z1358,Z1358⟩,⟨Z2310,Z6857,Z2310,Z2310⟩,Z3376⟩,⟨⟨(R u7 Z707 7),Z5209,(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1583 93),Z5840,(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u121 Z2548 121),Z7274,(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4203,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z952 84),Z5375,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1893 u38 38),Z6338,(R Z1893 u38 38),(R Z1893 u38 38)⟩,Z2850⟩,⟨⟨(R u7 Z344 7),Z4627,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1175 71),Z5496,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u57 Z2089 57),Z6744,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u57 Z3034 57)⟩,⟨⟨(R u76 Z582 76),Z4990,(R u76 Z582 76),(R u76 Z582 76)⟩,⟨Z1389,Z5780,Z1389,Z1389⟩,⟨Z2407,Z6887,Z2407,Z2407⟩,Z3430⟩,⟨⟨(R u71 Z748 71),Z5246,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1640,Z5858,Z1640,Z1640⟩,⟨Z2626,Z7464,Z2626,Z2626⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u76 Z801 76),Z5289,(R u76 Z801 76),(R u76 Z801 76)⟩,⟨Z1706,Z5982,Z1706,Z1706⟩,⟨(R u52 (R u36 Z2674 36) 52),(R Z7647 u28 28),(R u52 (R u36 Z2674 36) 52),(R u52 (R u36 Z2674 36) 52)⟩⟩,⟨⟨(R u102 Z286 102),(R Z4278 u107 107),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1046,Z5395,Z1046,Z1046⟩,⟨(R u102 Z1966 102),Z6514,(R u102 Z1966 102),(R u102 Z1966 102)⟩,Z2877⟩,⟨⟨(R u65 Z422 65),Z4702,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u84 Z1227 84),Z5626,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨Z2186,Z6788,Z2186,Z2186⟩,(R (R Z3233 u61 61) u64 64)⟩,⟨⟨(R Z625 u29 29),Z5039,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨(R u84 (R u76 Z1437 76) 84),(R Z5804 u107 107),(R u84 (R u76 Z1437 76) 84),(R u84 (R u76 Z1437 76) 84)⟩,⟨Z2463,(R Z6961 u28 28),Z2463,Z2463⟩,Z3519⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3883,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u65 Z856 65),Z5305,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1791,Z6058,Z1791,Z1791⟩,⟨Z2757,(R Z7748 u28 28),Z2757,Z2757⟩⟩,⟨⟨(R u7 Z315 7),(R Z4334 u107 107),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1108,Z5411,Z1108,Z1108⟩,⟨(R u7 Z1996 7),Z6638,(R u7 Z1996 7),(R u7 Z1996 7)⟩,(R u57 Z2941 57)⟩,⟨⟨Z476,Z4932,Z476,Z476⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5645,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨Z2248,Z6832,Z2248,Z2248⟩,Z3326⟩,⟨⟨(R u30 Z664 30),Z5193,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R u62 (R u30 Z1518 30) 62),Z5824,(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨(R u57 Z2509 57),Z7154,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3647⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4102,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z908,Z5342,Z908,Z908⟩,⟨(R u52 (R u36 Z1828 36) 52),Z6206,(R u52 (R u36 Z1828 36) 52),(R u52 (R u36 Z1828 36) 52)⟩,⟨(R u126 (R u102 Z2815 102) 126),Z7812,(R u126 (R u102 Z2815 102) 126),(R u126 (R u102 Z2815 102) 126)⟩⟩,⟨⟨(R u71 Z332 71),Z4570,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u7 Z1146 7),(R Z5477 u107 107),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u36 Z2048 36),Z6725,(R u36 Z2048 36),(R u36 Z2048 36)⟩,(R u126 (R u121 Z2997 121) 126)⟩,⟨⟨Z519,Z4951,Z519,Z519⟩,⟨(R Z1366 u28 28),Z5765,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2320 u46 46) u61 61),Z6864,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3386⟩,⟨⟨(R u7 Z716 7),Z5219,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1588,Z5846,Z1588,Z1588⟩,⟨(R u52 Z2576 52),Z7378,(R u52 Z2576 52),(R u52 Z2576 52)⟩,Z3718⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4231,(R (R Z162 u12 12) u20 20),(R (R Z162 u12 12) u20 20)⟩,⟨(R u84 Z999 84),Z5379,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u102 Z1899 102),Z6374,(R u102 Z1899 102),(R u102 Z1899 102)⟩,Z2856⟩,⟨⟨(R u71 Z364 71),Z4643,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1205 u20 20),(R Z5608 u107 107),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2117 121),Z6756,(R u121 Z2117 121),(R u121 Z2117 121)⟩,(R u121 Z3055 121)⟩,⟨⟨(R u76 Z586 76),Z5017,(R u76 Z586 76),(R u76 Z586 76)⟩,⟨Z1393,Z5785,Z1393,Z1393⟩,⟨Z2429,(R Z6891 u28 28),Z2429,Z2429⟩,Z3446⟩,⟨⟨Z758,Z5271,Z758,Z758⟩,⟨(R (R Z1655 u94 94) u128 128),Z5862,(R (R Z1655 u94 94) u128 128),(R (R Z1655 u94 94) u128 128)⟩,⟨Z2655,(R Z7526 u28 28),Z2655,Z2655⟩,Z3776⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z808,Z5293,Z808,Z808⟩,⟨Z1732,Z5998,Z1732,Z1732⟩,⟨(R u52 (R u36 Z2683 36) 52),(R Z7696 u28 28),(R u52 (R u36 Z2683 36) 52),(R u52 (R u36 Z2683 36) 52)⟩⟩,⟨⟨Z290,Z4292,Z290,Z290⟩,⟨(R u93 Z1058 93),Z5399,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R (R u102 Z1974 102) u110 110),(R Z6550 u28 28),(R (R u102 Z1974 102) u110 110),(R (R u102 Z1974 102) u110 110)⟩,Z2888⟩,⟨⟨(R u65 Z430 65),Z4714,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u57 Z1239 57),Z5631,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2196,Z6799,Z2196,Z2196⟩,Z3256⟩,⟨⟨Z632,Z5043,Z632,Z632⟩,⟨(R u93 Z1484 93),(R Z5809 u107 107),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨(R (R Z2478 u46 46) u64 64),Z7009,(R (R Z2478 u46 46) u64 64),(R (R Z2478 u46 46) u64 64)⟩,Z3547⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3955,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z885 u20 20),Z5309,(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R (R Z1815 u100 100) u107 107),Z6082,(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨(R Z2766 u125 125),(R Z7753 u28 28),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u71 Z319 71),Z4358,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R Z1124 u94 94),Z5415,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2012 71),Z6686,(R u71 Z2012 71),(R u71 Z2012 71)⟩,(R u121 Z2951 121)⟩,⟨⟨(R u76 Z481 76),Z4936,(R u76 Z481 76),(R u76 Z481 76)⟩,⟨Z1322,Z5649,Z1322,Z1322⟩,⟨(R u36 Z2256 36),(R Z6841 u28 28),(R u36 Z2256 36),(R u36 Z2256 36)⟩,Z3351⟩,⟨⟨Z680,Z5200,Z680,Z680⟩,⟨Z1560,Z5829,Z1560,Z1560⟩,⟨(R u57 Z2518 57),Z7195,(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3663⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4114,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z928,Z5346,Z928,Z928⟩,⟨(R u52 (R u36 Z1832 36) 52),Z6258,(R u52 (R u36 Z1832 36) 52),(R u52 (R u36 Z1832 36) 52)⟩,⟨Z2826,Z7827,Z2826,Z2826⟩⟩,⟨⟨(R u7 Z336 7),Z4583,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u71 Z1161 71),Z5482,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨Z2064,Z6731,Z2064,Z2064⟩,(R u57 Z3020 57)⟩,⟨⟨(R u76 Z573 76),Z4981,(R u76 Z573 76),(R u76 Z573 76)⟩,⟨Z1375,Z5771,Z1375,Z1375⟩,⟨(R (R Z2342 u110 110) u125 125),Z6869,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3413⟩,⟨⟨(R u7 Z723 7),(R Z5238 u107 107),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u93 Z1592 93),Z5850,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R Z2610 u116 116),Z7427,(R Z2610 u116 116),(R Z2610 u116 116)⟩,Z3735⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4238,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1007 84),(R Z5383 u107 107),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u102 Z1905 102),Z6418,(R u102 Z1905 102),(R u102 Z1905 102)⟩,Z2860⟩,⟨⟨(R u71 Z368 71),Z4662,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1212,Z5612,Z1212,Z1212⟩,⟨(R Z2131 u107 107),Z6764,(R Z2131 u107 107),(R Z2131 u107 107)⟩,Z3071⟩,⟨⟨(R u76 Z590 76),(R Z5021 u107 107),(R u76 Z590 76),(R u76 Z590 76)⟩,⟨(R u84 Z1425 84),(R Z5790 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2437,Z6895,Z2437,Z2437⟩,Z3470⟩,⟨⟨(R Z783 u12 12),Z5275,(R Z783 u12 12),(R Z783 u12 12)⟩,⟨(R u1 Z1663 1),Z5867,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2659,(R Z7588 u28 28),Z2659,Z2659⟩,Z3805⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3821,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z794,(R Z5281 u107 107),Z794,Z794⟩,⟨(R u65 Z1694 65),Z5872,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2664 u116 116),(R Z7593 u28 28),(R Z2664 u116 116),(R Z2664 u116 116)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z4247,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5388 u107 107),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨(R u102 Z1953 102),Z6450,(R u102 Z1953 102),(R u102 Z1953 102)⟩,Z2868⟩,⟨⟨(R u1 Z389 1),Z4682,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R u84 Z1220 84),(R Z5617 u107 107),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2160 u58 58),Z6780,(R Z2160 u58 58),(R Z2160 u58 58)⟩,(R Z3121 u116 116)⟩,⟨⟨(R u76 Z595 76),Z5029,(R u76 Z595 76),(R u76 Z595 76)⟩,⟨(R u76 Z1430 76),(R Z5797 u107 107),(R u76 Z1430 76),(R u76 Z1430 76)⟩,⟨(R Z2450 u107 107),Z6909,(R Z2450 u107 107),(R Z2450 u107 107)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3864,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z828 1),Z5298,(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R u102 Z1756 102),Z6018,(R u102 Z1756 102),(R u102 Z1756 102)⟩,⟨(R (R Z2740 u54 54) u61 61),(R Z7734 u28 28),(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z304 7),Z4304,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,Z5404,Z1077,Z1077⟩,⟨(R u7 Z1984 7),Z6602,(R u7 Z1984 7),(R u7 Z1984 7)⟩,(R (R Z2925 u116 116) u128 128)⟩,⟨⟨Z459,Z4731,Z459,Z459⟩,⟨(R u121 Z1265 121),Z5638,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2210,Z6812,Z2210,Z2210⟩,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨Z652,Z5049,Z652,Z652⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5816 u107 107),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2498,Z7077,Z2498,Z2498⟩,Z3606⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4062,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u84 Z901 84),Z5317,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u52 (R u36 Z1821 36) 52),(R Z6130 u28 28),(R u52 (R u36 Z1821 36) 52),(R u52 (R u36 Z1821 36) 52)⟩,⟨(R u126 Z2800 126),(R Z7763 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨(R u71 Z325 71),Z4450,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u7 Z1132 7),Z5437,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u71 Z2021 71),Z6714,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R u121 Z2957 121)⟩,⟨⟨Z486,Z4944,Z486,Z486⟩,⟨(R Z1340 u94 94),(R Z5754 u107 107),(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨(R u76 Z2287 76),Z6849,(R u76 Z2287 76),(R u76 Z2287 76)⟩,Z3372⟩,⟨⟨(R (R Z703 u94 94) u110 110),Z5205,(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R u93 Z1580 93),Z5837,(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨(R u121 Z2542 121),Z7267,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3696⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4190,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z943,Z5351,Z943,Z943⟩,⟨(R u52 (R u36 Z1837 36) 52),Z6318,(R u52 (R u36 Z1837 36) 52),(R u52 (R u36 Z1837 36) 52)⟩,Z2847⟩,⟨⟨(R u7 Z341 7),(R Z4615 u107 107),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u71 Z1171 71),Z5492,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R Z2081 u100 100),Z6741,(R Z2081 u100 100),(R Z2081 u100 100)⟩,(R u57 Z3031 57)⟩,⟨⟨(R u76 Z579 76),Z4987,(R u76 Z579 76),(R u76 Z579 76)⟩,⟨Z1385,Z5777,Z1385,Z1385⟩,⟨Z2401,Z6884,Z2401,Z2401⟩,Z3425⟩,⟨⟨(R u71 Z742 71),Z5243,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1614,Z5855,Z1614,Z1614⟩,⟨(R u52 Z2619 52),Z7458,(R u52 Z2619 52),(R u52 Z2619 52)⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3826,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z798,Z5285,Z798,Z798⟩,⟨(R u65 Z1701 65),Z5970,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u52 (R u36 Z2669 36) 52),Z7614,(R u52 (R u36 Z2669 36) 52),(R u52 (R u36 Z2669 36) 52)⟩⟩,⟨⟨Z268,Z4263,Z268,Z268⟩,⟨(R (R u84 Z1022 84) u116 116),Z5392,(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨(R u102 Z1960 102),Z6478,(R u102 Z1960 102),(R u102 Z1960 102)⟩,Z2874⟩,⟨⟨(R u65 Z415 65),Z4695,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨Z1224,(R Z5622 u107 107),Z1224,Z1224⟩,⟨Z2177,Z6785,Z2177,Z2177⟩,Z3211⟩,⟨⟨Z599,Z5035,Z599,Z599⟩,⟨(R u84 (R u76 Z1434 76) 84),(R Z5801 u107 107),(R u84 (R u76 Z1434 76) 84),(R u84 (R u76 Z1434 76) 84)⟩,⟨Z2454,Z6925,Z2454,Z2454⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3880,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R u65 Z847 65),Z5302,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u36 Z1767 36),Z6042,(R u36 Z1767 36),(R u36 Z1767 36)⟩,⟨Z2748,(R Z7743 u28 28),Z2748,Z2748⟩⟩,⟨⟨(R u7 Z309 7),Z4308,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1088,Z5408,Z1088,Z1088⟩,⟨(R u7 Z1992 7),Z6618,(R u7 Z1992 7),(R u7 Z1992 7)⟩,(R (R Z2930 u116 116) u128 128)⟩,⟨⟨(R u76 Z469 76),(R Z4928 u107 107),(R u76 Z469 76),(R u76 Z469 76)⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5642,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u36 Z2244 36),Z6823,(R u36 Z2244 36),(R u36 Z2244 36)⟩,Z3321⟩,⟨⟨Z657,Z5054,Z657,Z657⟩,⟨(R u62 (R u30 Z1513 30) 62),Z5820,(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨(R Z2505 u128 128),(R Z7132 u28 28),(R Z2505 u128 128),(R Z2505 u128 128)⟩,Z3620⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4094,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u84 Z905 84),Z5323,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u36 Z1825 36),Z6154,(R u36 Z1825 36),(R u36 Z1825 36)⟩,⟨(R u126 Z2809 126),Z7778,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R u71 Z329 71),Z4464,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u7 Z1141 7),Z5467,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u36 Z2035 36),Z6720,(R u36 Z2035 36),(R u36 Z2035 36)⟩,(R (R u121 Z2964 121) u125 125)⟩,⟨⟨(R Z514 u12 12),Z4948,(R Z514 u12 12),(R Z514 u12 12)⟩,⟨(R Z1362 u28 28),(R Z5759 u107 107),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2316 u46 46) u61 61),Z6858,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3382⟩,⟨⟨(R u7 Z710 7),Z5215,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1584,Z5841,Z1584,Z1584⟩,⟨(R u121 Z2550 121),Z7300,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3712⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4215,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z969,Z5376,Z969,Z969⟩,⟨(R Z1894 u38 38),Z6354,(R Z1894 u38 38),(R Z1894 u38 38)⟩,Z2852⟩,⟨⟨(R u71 Z361 71),Z4631,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1182,Z5500,Z1182,Z1182⟩,⟨(R u57 Z2095 57),Z6745,(R u57 Z2095 57),(R u57 Z2095 57)⟩,(R u121 Z3045 121)⟩,⟨⟨(R u76 Z583 76),(R Z5012 u107 107),(R u76 Z583 76),(R u76 Z583 76)⟩,⟨Z1390,Z5782,Z1390,Z1390⟩,⟨Z2413,Z6888,Z2413,Z2413⟩,Z3441⟩,⟨⟨(R u71 Z749 71),(R Z5268 u107 107),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1649,Z5859,Z1649,Z1649⟩,⟨Z2632,Z7465,Z2632,Z2632⟩,Z3760⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u76 Z802 76),Z5290,(R u76 Z802 76),(R u76 Z802 76)⟩,⟨Z1712,Z5986,Z1712,Z1712⟩,⟨(R u52 Z2677 52),Z7668,(R u52 Z2677 52),(R u52 Z2677 52)⟩⟩,⟨⟨Z287,Z4286,Z287,Z287⟩,⟨(R Z1049 u29 29),Z5396,(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u102 Z1969 102),Z6518,(R u102 Z1969 102),(R u102 Z1969 102)⟩,Z2878⟩,⟨⟨(R u65 Z424 65),Z4703,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1228,Z5628,Z1228,Z1228⟩,⟨(R Z2187 u110 110),Z6790,(R Z2187 u110 110),(R Z2187 u110 110)⟩,(R (R Z3234 u61 61) u64 64)⟩,⟨⟨(R u93 Z628 93),Z5040,(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R u84 Z1438 84),(R Z5805 u107 107),(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2472,Z6965,Z2472,Z2472⟩,Z3521⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3884,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z859,Z5306,Z859,Z859⟩,⟨Z1803,(R Z6062 u28 28),Z1803,Z1803⟩,⟨Z2758,(R Z7749 u28 28),Z2758,Z2758⟩⟩,⟨⟨(R u7 Z316 7),Z4342,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1114,Z5412,Z1114,Z1114⟩,⟨(R u7 Z1997 7),Z6642,(R u7 Z1997 7),(R u7 Z1997 7)⟩,(R u57 Z2945 57)⟩,⟨⟨(R u76 Z478 76),Z4933,(R u76 Z478 76),(R u76 Z478 76)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5646,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u36 Z2250 36),Z6833,(R u36 Z2250 36),(R u36 Z2250 36)⟩,Z3337⟩,⟨⟨(R u30 Z669 30),Z5195,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u62 (R u30 Z1519 30) 62),Z5825,(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨(R u57 Z2512 57),Z7155,(R u57 Z2512 57),(R u57 Z2512 57)⟩,Z3649⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4103,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z910,(R Z5343 u107 107),Z910,Z910⟩,⟨(R u36 Z1829 36),Z6218,(R u36 Z1829 36),(R u36 Z1829 36)⟩,⟨(R u126 Z2816 126),Z7819,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R u71 Z333 71),Z4571,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u7 Z1148 7),(R Z5478 u107 107),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R Z2054 u38 38),Z6726,(R Z2054 u38 38),(R Z2054 u38 38)⟩,(R u126 (R u121 Z2998 121) 126)⟩,⟨⟨(R u76 Z522 76),Z4953,(R u76 Z522 76),(R u76 Z522 76)⟩,⟨Z1370,Z5766,Z1370,Z1370⟩,⟨(R Z2321 u61 61),Z6865,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3388⟩,⟨⟨(R u7 Z719 7),Z5220,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1589,Z5847,Z1589,Z1589⟩,⟨(R (R Z2585 u54 54) u58 58),Z7404,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z3719⟩⟩,⟨⟨⟨(R u84 (R u76 Z181 76) 84),Z4232,(R u84 (R u76 Z181 76) 84),(R u84 (R u76 Z181 76) 84)⟩,⟨(R u84 Z1001 84),Z5380,(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R u102 Z1900 102),Z6382,(R u102 Z1900 102),(R u102 Z1900 102)⟩,Z2857⟩,⟨⟨(R u71 Z365 71),Z4646,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1207 u20 20),Z5609,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u121 Z2119 121),Z6757,(R u121 Z2119 121),(R u121 Z2119 121)⟩,(R u121 Z3057 121)⟩,⟨⟨(R u76 Z587 76),Z5018,(R u76 Z587 76),(R u76 Z587 76)⟩,⟨Z1421,Z5786,Z1421,Z1421⟩,⟨Z2430,Z6892,Z2430,Z2430⟩,Z3449⟩,⟨⟨Z774,Z5272,Z774,Z774⟩,⟨(R (R Z1656 u94 94) u128 128),Z5864,(R (R Z1656 u94 94) u128 128),(R (R Z1656 u94 94) u128 128)⟩,⟨Z2656,Z7547,Z2656,Z2656⟩,Z3778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z811,Z5294,Z811,Z811⟩,⟨(R u102 Z1743 102),Z6002,(R u102 Z1743 102),(R u102 Z1743 102)⟩,⟨Z2719,Z7698,Z2719,Z2719⟩⟩,⟨⟨(R u102 Z291 102),Z4294,(R u102 Z291 102),(R u102 Z291 102)⟩,⟨(R u93 Z1060 93),Z5400,(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R (R u102 Z1975 102) u110 110),(R Z6554 u28 28),(R (R u102 Z1975 102) u110 110),(R (R u102 Z1975 102) u110 110)⟩,(R u52 Z2897 52)⟩,⟨⟨(R u65 Z431 65),Z4715,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u57 Z1244 57),Z5632,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2198,Z6801,Z2198,Z2198⟩,Z3257⟩,⟨⟨(R u93 Z635 93),Z5044,(R u93 Z635 93),(R u93 Z635 93)⟩,⟨(R u93 Z1485 93),(R Z5811 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨(R (R Z2480 u46 46) u64 64),Z7016,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,Z3550⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3963,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u84 Z891 84),Z5310,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z6110,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨(R Z2767 u125 125),(R Z7754 u28 28),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 Z320 71),Z4363,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R Z1126 u94 94),Z5416,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2013 71),Z6690,(R u71 Z2013 71),(R u71 Z2013 71)⟩,(R u121 Z2952 121)⟩,⟨⟨(R u76 Z482 76),Z4937,(R u76 Z482 76),(R u76 Z482 76)⟩,⟨(R Z1336 u94 94),Z5650,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨(R u36 Z2259 36),(R Z6843 u28 28),(R u36 Z2259 36),(R u36 Z2259 36)⟩,Z3352⟩,⟨⟨Z683,Z5201,Z683,Z683⟩,⟨(R Z1574 u29 29),Z5832,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R u57 Z2525 57),(R Z7217 u28 28),(R u57 Z2525 57),(R u57 Z2525 57)⟩,Z3666⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4115,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z932,Z5347,Z932,Z932⟩,⟨(R u36 Z1833 36),Z6266,(R u36 Z1833 36),(R u36 Z1833 36)⟩,⟨Z2827,Z7829,Z2827,Z2827⟩⟩,⟨⟨(R u7 Z337 7),(R Z4594 u107 107),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u71 Z1163 71),Z5486,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u102 Z2070 102),Z6733,(R u102 Z2070 102),(R u102 Z2070 102)⟩,(R u57 Z3021 57)⟩,⟨⟨(R u76 Z574 76),(R Z4982 u107 107),(R u76 Z574 76),(R u76 Z574 76)⟩,⟨Z1377,Z5772,Z1377,Z1377⟩,⟨(R (R Z2344 u110 110) u125 125),Z6870,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3415⟩,⟨⟨(R u7 Z725 7),Z5239,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u93 Z1594 93),Z5851,(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨Z2611,Z7437,Z2611,Z2611⟩,Z3737⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4239,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1008 84),(R Z5384 u107 107),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1908,Z6422,Z1908,Z1908⟩,Z2862⟩,⟨⟨(R u71 Z369 71),Z4666,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u84 Z1213 84),Z5613,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨Z2136,Z6772,Z2136,Z2136⟩,(R (R (R Z3094 u28 28) u58 58) u64 64)⟩,⟨⟨(R u76 Z591 76),(R Z5022 u107 107),(R u76 Z591 76),(R u76 Z591 76)⟩,⟨(R u76 Z1426 76),(R Z5791 u107 107),(R u76 Z1426 76),(R u76 Z1426 76)⟩,⟨Z2441,Z6896,Z2441,Z2441⟩,Z3471⟩,⟨⟨(R u76 Z785 76),(R Z5277 u107 107),(R u76 Z785 76),(R u76 Z785 76)⟩,⟨(R u1 Z1666 1),Z5868,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R Z2660 u116 116),(R Z7589 u28 28),(R Z2660 u116 116),(R Z2660 u116 116)⟩,Z3806⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3823,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u76 Z795 76),(R Z5282 u107 107),(R u76 Z795 76),(R u76 Z795 76)⟩,⟨(R u65 Z1695 65),Z5954,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2665,(R Z7594 u28 28),Z2665,Z2665⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z4251,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5389 u107 107),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨(R u102 Z1954 102),(R Z6454 u28 28),(R u102 Z1954 102),(R u102 Z1954 102)⟩,Z2869⟩,⟨⟨(R u1 Z392 1),Z4683,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R u84 Z1221 84),(R Z5619 u107 107),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2161 u46 46) u58 58),Z6781,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,(R (R Z3123 u116 116) u128 128)⟩,⟨⟨(R u76 Z596 76),Z5032,(R u76 Z596 76),(R u76 Z596 76)⟩,⟨(R u84 Z1431 84),(R Z5798 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2451,Z6910,Z2451,Z2451⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3866,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u65 Z840 65),Z5299,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u102 Z1757 102),Z6026,(R u102 Z1757 102),(R u102 Z1757 102)⟩,⟨(R (R Z2741 u54 54) u61 61),(R Z7736 u28 28),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z305 7),Z4305,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,Z5405,Z1079,Z1079⟩,⟨(R u7 Z1986 7),Z6606,(R u7 Z1986 7),(R u7 Z1986 7)⟩,(R (R Z2926 u116 116) u128 128)⟩,⟨⟨(R Z461 u12 12),Z4921,(R Z461 u12 12),(R Z461 u12 12)⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5639,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨Z2212,Z6813,Z2212,Z2212⟩,(R Z3263 u125 125)⟩,⟨⟨Z653,Z5051,Z653,Z653⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z5817,(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨(R (R Z2501 u110 110) u128 128),Z7079,(R (R Z2501 u110 110) u128 128),(R (R Z2501 u110 110) u128 128)⟩,Z3609⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4070,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u84 Z902 84),(R Z5318 u107 107),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u36 Z1822 36),Z6134,(R u36 Z1822 36),(R u36 Z1822 36)⟩,⟨(R u126 Z2803 126),(R Z7765 u28 28),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u71 Z326 71),Z4451,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u7 Z1135 7),Z5438,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u71 Z2022 71),Z6715,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u121 Z2961 121)⟩,⟨⟨Z491,Z4945,Z491,Z491⟩,⟨Z1341,(R Z5755 u107 107),Z1341,Z1341⟩,⟨(R (R Z2289 u100 100) u107 107),Z6851,(R (R Z2289 u100 100) u107 107),(R (R Z2289 u100 100) u107 107)⟩,Z3373⟩,⟨⟨(R (R Z704 u94 94) u110 110),Z5206,(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R u93 Z1581 93),Z5838,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨(R u121 Z2544 121),Z7269,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3707⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4191,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z947 84),(R Z5373 u107 107),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R u52 (R u36 Z1838 36) 52),Z6322,(R u52 (R u36 Z1838 36) 52),(R u52 (R u36 Z1838 36) 52)⟩,Z2848⟩,⟨⟨(R u7 Z342 7),(R Z4616 u107 107),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u71 Z1172 71),Z5493,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2083,Z6742,Z2083,Z2083⟩,(R u57 Z3032 57)⟩,⟨⟨(R u76 Z580 76),Z4988,(R u76 Z580 76),(R u76 Z580 76)⟩,⟨Z1387,Z5778,Z1387,Z1387⟩,⟨Z2402,Z6885,Z2402,Z2402⟩,Z3427⟩,⟨⟨(R u71 Z745 71),Z5244,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1637,Z5856,Z1637,Z1637⟩,⟨(R u52 Z2620 52),Z7461,(R u52 Z2620 52),(R u52 Z2620 52)⟩,Z3757⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z799,Z5286,Z799,Z799⟩,⟨(R u65 Z1703 65),Z5974,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u52 Z2671 52),Z7636,(R u52 Z2671 52),(R u52 Z2671 52)⟩⟩,⟨⟨(R Z269 u38 38),Z4274,(R Z269 u38 38),(R Z269 u38 38)⟩,⟨Z1023,Z5393,Z1023,Z1023⟩,⟨(R u102 Z1962 102),Z6502,(R u102 Z1962 102),(R u102 Z1962 102)⟩,Z2875⟩,⟨⟨(R u65 Z418 65),Z4698,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1225 84),(R Z5623 u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R Z2183 u110 110),Z6786,(R Z2183 u110 110),(R Z2183 u110 110)⟩,Z3231⟩,⟨⟨(R Z620 u29 29),Z5036,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨(R u84 Z1435 84),(R Z5802 u107 107),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2459,Z6931,Z2459,Z2459⟩,Z3506⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3881,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u65 Z849 65),Z5303,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u36 Z1770 36),Z6046,(R u36 Z1770 36),(R u36 Z1770 36)⟩,⟨Z2749,(R Z7745 u28 28),Z2749,Z2749⟩⟩,⟨⟨(R u7 Z310 7),Z4310,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1103,Z5409,Z1103,Z1103⟩,⟨(R u7 Z1993 7),Z6630,(R u7 Z1993 7),(R u7 Z1993 7)⟩,(R u57 Z2939 57)⟩,⟨⟨Z472,Z4930,Z472,Z472⟩,⟨(R u121 Z1276 121),Z5643,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2245,Z6824,Z2245,Z2245⟩,Z3323⟩,⟨⟨(R u30 Z658 30),Z5055,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5821,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨(R (R Z2506 u110 110) u128 128),Z7145,(R (R Z2506 u110 110) u128 128),(R (R Z2506 u110 110) u128 128)⟩,Z3644⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4096,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u84 Z906 84),Z5324,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u52 (R u36 Z1826 36) 52),(R Z6194 u28 28),(R u52 (R u36 Z1826 36) 52),(R u52 (R u36 Z1826 36) 52)⟩,⟨(R u126 (R u102 Z2812 102) 126),Z7799,(R u126 (R u102 Z2812 102) 126),(R u126 (R u102 Z2812 102) 126)⟩⟩,⟨⟨(R u71 Z330 71),(R Z4554 u107 107),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u7 Z1143 7),Z5471,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u36 Z2036 36),Z6723,(R u36 Z2036 36),(R u36 Z2036 36)⟩,(R u126 (R u121 Z2992 121) 126)⟩,⟨⟨(R Z515 u12 12),Z4949,(R Z515 u12 12),(R Z515 u12 12)⟩,⟨(R Z1363 u28 28),Z5761,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2318 u46 46) u61 61),Z6859,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3384⟩,⟨⟨(R u7 Z713 7),Z5216,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1585,Z5842,Z1585,Z1585⟩,⟨(R u121 Z2551 121),(R Z7322 u28 28),(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3713⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4221,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z997 84),Z5377,(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1897,Z6358,Z1897,Z1897⟩,Z2853⟩,⟨⟨(R u71 Z362 71),Z4634,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1197,Z5505,Z1197,Z1197⟩,⟨(R u57 Z2097 57),Z6747,(R u57 Z2097 57),(R u57 Z2097 57)⟩,(R u121 Z3046 121)⟩,⟨⟨(R u76 Z584 76),Z5015,(R u76 Z584 76),(R u76 Z584 76)⟩,⟨Z1391,Z5783,Z1391,Z1391⟩,⟨Z2423,Z6889,Z2423,Z2423⟩,Z3443⟩,⟨⟨(R u71 Z751 71),Z5269,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1653 u94 94),Z5860,(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨Z2651,Z7469,Z2651,Z2651⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3840,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u76 Z803 76),Z5291,(R u76 Z803 76),(R u76 Z803 76)⟩,⟨Z1720,(R Z5990 u28 28),Z1720,Z1720⟩,⟨(R u52 (R u36 Z2678 36) 52),(R Z7690 u28 28),(R u52 (R u36 Z2678 36) 52),(R u52 (R u36 Z2678 36) 52)⟩⟩,⟨⟨(R u102 Z288 102),Z4290,(R u102 Z288 102),(R u102 Z288 102)⟩,⟨(R u93 Z1051 93),Z5397,(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R (R u102 Z1971 102) u110 110),(R Z6538 u28 28),(R (R u102 Z1971 102) u110 110),(R (R u102 Z1971 102) u110 110)⟩,(R u52 Z2884 52)⟩,⟨⟨(R u65 Z427 65),Z4706,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1232,Z5629,Z1232,Z1232⟩,⟨(R Z2188 u110 110),Z6792,(R Z2188 u110 110),(R Z2188 u110 110)⟩,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨Z629,Z5041,Z629,Z629⟩,⟨(R u76 Z1439 76),(R Z5806 u107 107),(R u76 Z1439 76),(R u76 Z1439 76)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6994 u28 28),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,Z3545⟩⟩,⟨⟨⟨Z35,Z3885,Z35,Z35⟩,⟨Z864,Z5307,Z864,Z864⟩,⟨(R (R Z1813 u100 100) u107 107),Z6070,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2761,(R Z7750 u28 28),Z2761,Z2761⟩⟩,⟨⟨(R u7 Z317 7),Z4350,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1115,Z5413,Z1115,Z1115⟩,⟨(R u71 Z2007 71),Z6650,(R u71 Z2007 71),(R u71 Z2007 71)⟩,(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,⟨⟨(R u76 Z479 76),Z4934,(R u76 Z479 76),(R u76 Z479 76)⟩,⟨Z1288,Z5647,Z1288,Z1288⟩,⟨(R u36 Z2253 36),Z6834,(R u36 Z2253 36),(R u36 Z2253 36)⟩,Z3339⟩,⟨⟨(R Z674 u46 46),Z5198,(R Z674 u46 46),(R Z674 u46 46)⟩,⟨(R u62 (R u30 Z1520 30) 62),Z5826,(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨(R u57 Z2515 57),Z7164,(R u57 Z2515 57),(R u57 Z2515 57)⟩,Z3651⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4106,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z915,Z5344,Z915,Z915⟩,⟨(R u52 (R u36 Z1830 36) 52),Z6234,(R u52 (R u36 Z1830 36) 52),(R u52 (R u36 Z1830 36) 52)⟩,⟨(R u126 (R u102 Z2818 102) 126),Z7823,(R u126 (R u102 Z2818 102) 126),(R u126 (R u102 Z2818 102) 126)⟩⟩,⟨⟨Z334,Z4574,Z334,Z334⟩,⟨(R u7 Z1149 7),(R Z5479 u107 107),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u102 Z2058 102),Z6727,(R u102 Z2058 102),(R u102 Z2058 102)⟩,Z3018⟩,⟨⟨(R u76 Z525 76),Z4963,(R u76 Z525 76),(R u76 Z525 76)⟩,⟨Z1372,Z5768,Z1372,Z1372⟩,⟨Z2334,Z6866,Z2334,Z2334⟩,Z3390⟩,⟨⟨(R u7 Z720 7),Z5221,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u93 Z1590 93),Z5848,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨(R Z2607 u116 116),(R Z7413 u28 28),(R Z2607 u116 116),(R Z2607 u116 116)⟩,Z3722⟩⟩,⟨⟨⟨(R u84 (R u76 Z184 76) 84),Z4235,(R u84 (R u76 Z184 76) 84),(R u84 (R u76 Z184 76) 84)⟩,⟨(R u84 Z1002 84),Z5381,(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u102 Z1902 102),Z6386,(R u102 Z1902 102),(R u102 Z1902 102)⟩,Z2858⟩,⟨⟨(R u71 Z366 71),Z4654,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u84 Z1209 84),Z5610,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u121 Z2126 121),Z6759,(R u121 Z2126 121),(R u121 Z2126 121)⟩,(R u121 Z3059 121)⟩,⟨⟨(R u76 Z588 76),Z5019,(R u76 Z588 76),(R u76 Z588 76)⟩,⟨(R u84 Z1422 84),Z5787,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2431,Z6893,Z2431,Z2431⟩,Z3458⟩,⟨⟨(R Z779 u12 12),Z5273,(R Z779 u12 12),(R Z779 u12 12)⟩,⟨(R (R Z1658 u94 94) u128 128),Z5865,(R (R Z1658 u94 94) u128 128),(R (R Z1658 u94 94) u128 128)⟩,⟨Z2657,(R Z7568 u28 28),Z2657,Z2657⟩,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z814 1),Z5295,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u102 Z1744 102),Z6006,(R u102 Z1744 102),(R u102 Z1744 102)⟩,⟨Z2731,Z7713,Z2731,Z2731⟩⟩,⟨⟨(R u102 Z292 102),Z4295,(R u102 Z292 102),(R u102 Z292 102)⟩,⟨(R u93 Z1064 93),Z5401,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R (R u102 Z1976 102) u110 110),Z6570,(R (R u102 Z1976 102) u110 110),(R (R u102 Z1976 102) u110 110)⟩,(R (R Z2902 u54 54) u64 64)⟩,⟨⟨Z436,Z4722,Z436,Z436⟩,⟨(R u57 Z1250 57),Z5633,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2204,(R Z6808 u28 28),Z2204,Z2204⟩,(R (R Z3258 u125 125) u128 128)⟩,⟨⟨(R u93 Z641 93),Z5045,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨(R u93 Z1487 93),(R Z5812 u107 107),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2485,Z7017,Z2485,Z2485⟩,Z3559⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4054,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u84 Z892 84),Z5311,(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R Z1817 u107 107),Z6114,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R Z2769 u125 125),(R Z7759 u28 28),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4434 u107 107),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1127 u94 94),Z5417,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2016 71),Z6698,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R u121 Z2953 121)⟩,⟨⟨Z483,Z4939,Z483,Z483⟩,⟨(R Z1337 u94 94),Z5651,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2280,(R Z6844 u28 28),Z2280,Z2280⟩,Z3353⟩,⟨⟨Z689,Z5202,Z689,Z689⟩,⟨(R Z1577 u29 29),Z5833,(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R u121 Z2535 121),(R Z7250 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3670⟩⟩,⟨⟨⟨Z88,Z4116,Z88,Z88⟩,⟨(R Z938 u20 20),Z5348,(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u52 (R u36 Z1834 36) 52),Z6270,(R u52 (R u36 Z1834 36) 52),(R u52 (R u36 Z1834 36) 52)⟩,⟨Z2829,Z7837,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z338 7),(R Z4602 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u71 Z1165 71),Z5488,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u102 Z2071 102),Z6735,(R u102 Z2071 102),(R u102 Z2071 102)⟩,(R u57 Z3022 57)⟩,⟨⟨(R u76 Z576 76),Z4983,(R u76 Z576 76),(R u76 Z576 76)⟩,⟨Z1378,Z5774,Z1378,Z1378⟩,⟨(R (R Z2345 u110 110) u125 125),Z6874,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3417⟩,⟨⟨(R u71 Z733 71),Z5240,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1595 93),Z5852,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R Z2612 u116 116),(R Z7446 u28 28),(R Z2612 u116 116),(R Z2612 u116 116)⟩,Z3738⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4243,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1010 84),(R Z5385 u107 107),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1914,Z6430,Z1914,Z1914⟩,Z2863⟩,⟨⟨(R u71 Z370 71),Z4667,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u84 Z1215 84),Z5614,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2151,Z6773,Z2151,Z2151⟩,(R (R Z3118 u116 116) u128 128)⟩,⟨⟨(R u76 Z592 76),(R Z5026 u107 107),(R u76 Z592 76),(R u76 Z592 76)⟩,⟨Z1427,(R Z5793 u107 107),Z1427,Z1427⟩,⟨Z2443,Z6897,Z2443,Z2443⟩,Z3472⟩,⟨⟨Z787,(R Z5278 u107 107),Z787,Z787⟩,⟨(R u1 Z1672 1),Z5869,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R Z2661 u116 116),(R Z7590 u28 28),(R Z2661 u116 116),(R Z2661 u116 116)⟩,Z3808⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),Z3824,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u76 Z796 76),(R Z5283 u107 107),(R u76 Z796 76),(R u76 Z796 76)⟩,⟨(R u65 Z1698 65),Z5958,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u52 Z2667 52),(R Z7596 u28 28),(R u52 Z2667 52),(R u52 Z2667 52)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z4255,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R (R u84 Z1020 84) u116 116),Z5390,(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨(R u102 Z1956 102),Z6462,(R u102 Z1956 102),(R u102 Z1956 102)⟩,Z2872⟩,⟨⟨(R u1 Z395 1),Z4684,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1222,(R Z5620 u107 107),Z1222,Z1222⟩,⟨(R (R Z2162 u46 46) u58 58),Z6782,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u76 Z597 76),Z5033,(R u76 Z597 76),(R u76 Z597 76)⟩,⟨(R u76 Z1432 76),(R Z5799 u107 107),(R u76 Z1432 76),(R u76 Z1432 76)⟩,⟨(R Z2452 u107 107),Z6919,(R Z2452 u107 107),(R Z2452 u107 107)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u65 Z843 65),Z5300,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1762 u100 100),Z6030,(R Z1762 u100 100),(R Z1762 u100 100)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z7738 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u7 Z306 7),Z4306,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R u30 Z1081 30),Z5406,(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u7 Z1987 7),Z6610,(R u7 Z1987 7),(R u7 Z1987 7)⟩,(R Z2928 u128 128)⟩,⟨⟨(R Z462 u12 12),Z4924,(R Z462 u12 12),(R Z462 u12 12)⟩,⟨(R u121 Z1270 121),Z5640,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2242,Z6814,Z2242,Z2242⟩,Z3317⟩,⟨⟨Z654,Z5052,Z654,Z654⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5818,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨(R (R Z2503 u110 110) u128 128),(R Z7097 u28 28),(R (R Z2503 u110 110) u128 128),(R (R Z2503 u110 110) u128 128)⟩,Z3611⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4082,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u84 Z903 84),Z5319,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u36 Z1823 36),Z6138,(R u36 Z1823 36),(R u36 Z1823 36)⟩,⟨(R u126 (R u102 Z2806 102) 126),(R Z7767 u28 28),(R u126 (R u102 Z2806 102) 126),(R u126 (R u102 Z2806 102) 126)⟩⟩,⟨⟨(R u71 Z327 71),Z4462,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u7 Z1137 7),Z5440,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u71 Z2023 71),Z6716,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u121 Z2962 121)⟩,⟨⟨Z493,Z4946,Z493,Z493⟩,⟨Z1355,(R Z5757 u107 107),Z1355,Z1355⟩,⟨Z2295,Z6856,Z2295,Z2295⟩,Z3375⟩,⟨⟨Z705,Z5207,Z705,Z705⟩,⟨(R u93 Z1582 93),Z5839,(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨(R u121 Z2547 121),Z7273,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3708⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4202,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z950 84),Z5374,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1871,Z6334,Z1871,Z1871⟩,Z2849⟩,⟨⟨(R u7 Z343 7),(R Z4618 u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u71 Z1174 71),Z5494,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u57 Z2086 57),Z6743,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u57 Z3033 57)⟩,⟨⟨(R u76 Z581 76),Z4989,(R u76 Z581 76),(R u76 Z581 76)⟩,⟨Z1388,Z5779,Z1388,Z1388⟩,⟨Z2404,Z6886,Z2404,Z2404⟩,Z3428⟩,⟨⟨(R u71 Z746 71),Z5245,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1638,Z5857,Z1638,Z1638⟩,⟨(R u52 Z2623 52),Z7463,(R u52 Z2623 52),(R u52 Z2623 52)⟩,Z3758⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z800,Z5288,Z800,Z800⟩,⟨(R u65 Z1704 65),Z5978,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u52 (R u36 Z2672 36) 52),(R Z7645 u28 28),(R u52 (R u36 Z2672 36) 52),(R u52 (R u36 Z2672 36) 52)⟩⟩,⟨⟨(R Z270 u38 38),Z4275,(R Z270 u38 38),(R Z270 u38 38)⟩,⟨(R Z1044 u29 29),Z5394,(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R u102 Z1963 102),Z6506,(R u102 Z1963 102),(R u102 Z1963 102)⟩,Z2876⟩,⟨⟨(R u65 Z421 65),Z4699,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u84 Z1226 84),Z5625,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2185 u110 110),Z6787,(R Z2185 u110 110),(R Z2185 u110 110)⟩,(R (R Z3232 u61 61) u64 64)⟩,⟨⟨Z621,Z5037,Z621,Z621⟩,⟨(R u76 Z1436 76),(R Z5803 u107 107),(R u76 Z1436 76),(R u76 Z1436 76)⟩,⟨Z2461,Z6939,Z2461,Z2461⟩,Z3517⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3882,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u65 Z854 65),Z5304,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u36 Z1773 36),Z6054,(R u36 Z1773 36),(R u36 Z1773 36)⟩,⟨Z2755,(R Z7747 u28 28),Z2755,Z2755⟩⟩,⟨⟨(R u7 Z312 7),Z4330,(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1105,Z5410,Z1105,Z1105⟩,⟨(R u7 Z1995 7),Z6634,(R u7 Z1995 7),(R u7 Z1995 7)⟩,(R u57 Z2940 57)⟩,⟨⟨Z473,Z4931,Z473,Z473⟩,⟨(R u121 Z1277 121),Z5644,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u36 Z2247 36),Z6831,(R u36 Z2247 36),(R u36 Z2247 36)⟩,Z3325⟩,⟨⟨Z663,Z5056,Z663,Z663⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5823,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2507,Z7153,Z2507,Z2507⟩,Z3645⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4098,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z907,Z5325,Z907,Z907⟩,⟨(R u36 Z1827 36),Z6202,(R u36 Z1827 36),(R u36 Z1827 36)⟩,⟨(R u126 Z2813 126),Z7809,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R u71 Z331 71),Z4562,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u7 Z1145 7),(R Z5475 u107 107),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u36 Z2047 36),Z6724,(R u36 Z2047 36),(R u36 Z2047 36)⟩,(R u126 (R u121 Z2996 121) 126)⟩,⟨⟨(R Z518 u12 12),Z4950,(R Z518 u12 12),(R Z518 u12 12)⟩,⟨(R Z1364 u28 28),Z5762,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R Z2319 u46 46) u61 61),Z6863,(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3385⟩,⟨⟨(R u7 Z714 7),Z5218,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1586,Z5844,Z1586,Z1586⟩,⟨Z2560,(R Z7355 u28 28),Z2560,Z2560⟩,Z3716⟩⟩,⟨⟨⟨Z141,Z4223,Z141,Z141⟩,⟨(R u84 Z998 84),Z5378,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u102 Z1898 102),Z6370,(R u102 Z1898 102),(R u102 Z1898 102)⟩,Z2854⟩,⟨⟨(R u71 Z363 71),Z4642,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R Z1203 u20 20),Z5506,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2115 121),Z6749,(R u121 Z2115 121),(R u121 Z2115 121)⟩,(R u121 Z3048 121)⟩,⟨⟨(R u76 Z585 76),Z5016,(R u76 Z585 76),(R u76 Z585 76)⟩,⟨Z1392,Z5784,Z1392,Z1392⟩,⟨Z2427,Z6890,Z2427,Z2427⟩,Z3445⟩,⟨⟨Z754,Z5270,Z754,Z754⟩,⟨(R (R Z1654 u94 94) u128 128),Z5861,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨Z2652,(R Z7491 u28 28),Z2652,Z2652⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3854,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z804,Z5292,Z804,Z804⟩,⟨(R u36 Z1726 36),Z5994,(R u36 Z1726 36),(R u36 Z1726 36)⟩,⟨(R u52 (R u36 Z2680 36) 52),(R Z7692 u28 28),(R u52 (R u36 Z2680 36) 52),(R u52 (R u36 Z2680 36) 52)⟩⟩,⟨⟨(R u102 Z289 102),Z4291,(R u102 Z289 102),(R u102 Z289 102)⟩,⟨(R u93 Z1054 93),Z5398,(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R (R u102 Z1972 102) u110 110),(R Z6542 u28 28),(R (R u102 Z1972 102) u110 110),(R (R u102 Z1972 102) u110 110)⟩,(R u52 Z2885 52)⟩,⟨⟨(R u65 Z428 65),Z4707,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1235,Z5630,Z1235,Z1235⟩,⟨Z2194,Z6798,Z2194,Z2194⟩,Z3254⟩,⟨⟨(R u93 Z631 93),Z5042,(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R u84 (R u76 Z1440 76) 84),(R Z5808 u107 107),(R u84 (R u76 Z1440 76) 84),(R u84 (R u76 Z1440 76) 84)⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6996 u28 28),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,Z3546⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3947,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z882,Z5308,Z882,Z882⟩,⟨(R Z1814 u100 100),Z6074,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2764,(R Z7751 u28 28),Z2764,Z2764⟩⟩,⟨⟨(R u71 Z318 71),Z4351,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1121,Z5414,Z1121,Z1121⟩,⟨(R u71 Z2010 71),Z6674,(R u71 Z2010 71),(R u71 Z2010 71)⟩,(R u121 Z2949 121)⟩,⟨⟨(R u76 Z480 76),Z4935,(R u76 Z480 76),(R u76 Z480 76)⟩,⟨(R u30 Z1294 30),Z5648,(R u30 Z1294 30),(R u30 Z1294 30)⟩,⟨Z2254,(R Z6840 u28 28),Z2254,Z2254⟩,Z3341⟩,⟨⟨Z679,(R Z5199 u107 107),Z679,Z679⟩,⟨Z1553,Z5827,Z1553,Z1553⟩,⟨(R u57 Z2516 57),Z7194,(R u57 Z2516 57),(R u57 Z2516 57)⟩,Z3661⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4110,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z917,Z5345,Z917,Z917⟩,⟨(R u36 Z1831 36),Z6246,(R u36 Z1831 36),(R u36 Z1831 36)⟩,⟨Z2825,Z7826,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z335 7),Z4582,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u71 Z1158 71),(R Z5480 u107 107),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u102 Z2059 102),Z6728,(R u102 Z2059 102),(R u102 Z2059 102)⟩,(R u57 Z3019 57)⟩,⟨⟨(R Z545 u107 107),Z4964,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1373,Z5769,Z1373,Z1373⟩,⟨Z2336,Z6868,Z2336,Z2336⟩,Z3412⟩,⟨⟨(R u7 Z722 7),Z5237,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u93 Z1591 93),Z5849,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨(R Z2608 u116 116),Z7416,(R Z2608 u116 116),(R Z2608 u116 116)⟩,Z3733⟩⟩,⟨⟨⟨Z194,Z4237,Z194,Z194⟩,⟨(R u84 Z1004 84),(R Z5382 u107 107),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R u102 Z1903 102),(R Z6410 u28 28),(R u102 Z1903 102),(R u102 Z1903 102)⟩,Z2859⟩,⟨⟨(R u71 Z367 71),Z4655,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1210,Z5611,Z1210,Z1210⟩,⟨(R u121 Z2128 121),Z6760,(R u121 Z2128 121),(R u121 Z2128 121)⟩,(R Z3069 u107 107)⟩,⟨⟨(R u76 Z589 76),Z5020,(R u76 Z589 76),(R u76 Z589 76)⟩,⟨(R u76 Z1423 76),Z5788,(R u76 Z1423 76),(R u76 Z1423 76)⟩,⟨Z2435,Z6894,Z2435,Z2435⟩,Z3469⟩,⟨⟨(R Z780 u12 12),Z5274,(R Z780 u12 12),(R Z780 u12 12)⟩,⟨Z1659,Z5866,Z1659,Z1659⟩,⟨Z2658,(R Z7578 u28 28),Z2658,Z2658⟩,Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3861,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R u1 Z817 1),Z5296,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1746,Z6010,Z1746,Z1746⟩,⟨Z2735,Z7714,Z2735,Z2735⟩⟩,⟨⟨(R u102 Z293 102),Z4298,(R u102 Z293 102),(R u102 Z293 102)⟩,⟨Z1072,Z5402,Z1072,Z1072⟩,⟨Z1977,Z6574,Z1977,Z1977⟩,Z2914⟩,⟨⟨Z440,Z4723,Z440,Z440⟩,⟨(R u57 Z1251 57),Z5634,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2207,Z6810,Z2207,Z2207⟩,(R (R Z3259 u125 125) u128 128)⟩,⟨⟨(R u93 Z644 93),Z5046,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨(R u93 Z1490 93),(R Z5814 u107 107),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2487,Z7018,Z2487,Z2487⟩,Z3574⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4055,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u84 Z894 84),Z5312,(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u36 Z1819 36),Z6122,(R u36 Z1819 36),(R u36 Z1819 36)⟩,⟨(R Z2770 u125 125),(R Z7760 u28 28),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z4447,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1128 u94 94),(R Z5434 u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2018 71),Z6706,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u121 Z2955 121)⟩,⟨⟨Z484,Z4942,Z484,Z484⟩,⟨Z1338,Z5652,Z1338,Z1338⟩,⟨(R u76 Z2281 76),(R Z6845 u28 28),(R u76 Z2281 76),(R u76 Z2281 76)⟩,Z3355⟩,⟨⟨(R (R Z701 u94 94) u110 110),Z5203,(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1578,Z5835,Z1578,Z1578⟩,⟨(R u121 Z2538 121),(R Z7252 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3689⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4118,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z940 u20 20),Z5349,(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u52 (R u36 Z1835 36) 52),Z6294,(R u52 (R u36 Z1835 36) 52),(R u52 (R u36 Z1835 36) 52)⟩,⟨Z2830,Z7843,Z2830,Z2830⟩⟩,⟨⟨(R u7 Z339 7),(R Z4603 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u71 Z1167 71),Z5489,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u102 Z2072 102),(R Z6738 u28 28),(R u102 Z2072 102),(R u102 Z2072 102)⟩,(R u57 Z3029 57)⟩,⟨⟨(R u76 Z577 76),Z4984,(R u76 Z577 76),(R u76 Z577 76)⟩,⟨Z1379,Z5775,Z1379,Z1379⟩,⟨(R (R Z2346 u110 110) u125 125),Z6875,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3422⟩,⟨⟨(R u71 Z739 71),Z5241,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1604,Z5853,Z1604,Z1604⟩,⟨Z2613,(R Z7448 u28 28),Z2613,Z2613⟩,Z3739⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4244,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1013 84),(R Z5386 u107 107),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨Z1923,Z6434,Z1923,Z1923⟩,Z2865⟩,⟨⟨Z386,Z4674,Z386,Z386⟩,⟨Z1217,Z5615,Z1217,Z1217⟩,⟨(R (R Z2157 u46 46) u58 58),Z6774,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,(R (R Z3119 u116 116) u128 128)⟩,⟨⟨(R u76 Z593 76),(R Z5027 u107 107),(R u76 Z593 76),(R u76 Z593 76)⟩,⟨(R u84 (R u76 Z1428 76) 84),(R Z5794 u107 107),(R u84 (R u76 Z1428 76) 84),(R u84 (R u76 Z1428 76) 84)⟩,⟨(R Z2448 u107 107),Z6898,(R Z2448 u107 107),(R Z2448 u107 107)⟩,Z3475⟩,⟨⟨Z788,(R Z5279 u107 107),Z788,Z788⟩,⟨(R u65 Z1689 65),Z5870,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R Z2662 u116 116),(R Z7591 u28 28),(R Z2662 u116 116),(R Z2662 u116 116)⟩,Z3809⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p27333 ok27333)
