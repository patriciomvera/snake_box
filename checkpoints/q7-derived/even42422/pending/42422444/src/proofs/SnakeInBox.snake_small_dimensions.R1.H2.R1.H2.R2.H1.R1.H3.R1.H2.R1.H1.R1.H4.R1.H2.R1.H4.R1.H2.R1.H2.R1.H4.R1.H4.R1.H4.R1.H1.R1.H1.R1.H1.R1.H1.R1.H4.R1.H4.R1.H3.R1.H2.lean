import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1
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
private def s39016 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3391851) (lf 57349) (lf 57349)) (node (lf 4228128799) (lf 7527172387765978988572) (lf 4228128799) (lf 4228128799)) (node (lf 5033746499) (lf 918836586618650682) (lf 5033746499) (lf 5033746499)) (node (lf 131407277777063) (lf 999900282278887444) (lf 131407277777063) (lf 131407277777063))) (node (node (lf 900803498022609030) (lf 116553870016523) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 1368103) (lf 1053952271081603112) (lf 1368103) (lf 1368103)) (node (lf 14027399305) (lf 1026940575230410824) (lf 14027399305) (lf 14027399305)) (node (lf 16040927441) (lf 7674737335355692335136) (lf 16040927441) (lf 16040927441))) (node (node (lf 14027071633) (lf 1035937874518523976) (lf 14027071633) (lf 14027071633)) (node (lf 97318390292621) (lf 1026937274816430124) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448525) (lf 8559919828922833928200) (lf 14027448525) (lf 14027448525)) (node (lf 3260681) (lf 999900284157935664) (lf 3260681) (lf 3260681))) (node (node (lf 1677910025) (lf 7822320290746845429784) (lf 1677910025) (lf 1677910025)) (node (lf 11437512784544503480342) (lf 1053962166686400564) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 761947) (lf 6493920523659648335884) (lf 761947) (lf 761947)) (lf 3391797))) (node (node (node (lf 1204359) (lf 3449251) (lf 1204359) (lf 1204359)) (node (lf 14966579351) (lf 8486457122796149047324) (lf 14966579351) (lf 14966579351)) (node (lf 14295867593) (lf 1035930176930496570) (lf 14295867593) (lf 14295867593)) (node (lf 9076870067985174806694) (lf 7010483406417541988374) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 95118293049477) (lf 100059182432267) (lf 95118293049477) (lf 95118293049477)) (node (lf 8486322024707295297670) (lf 1035947767908483112) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 129206375243971) (lf 1053954470104973388) (lf 129206375243971) (lf 129206375243971)) (node (lf 974899) (lf 7453250307880231714852) (lf 974899) (lf 974899))) (node (node (lf 7748434236364146507923) (lf 116556286296075) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 1053936878858616876) (lf 4228243495) (lf 4228243495)) (node (lf 1744981) (lf 6493974564656153624584) (lf 1744981) (lf 1744981)) (node (lf 3211543) (lf 999907981276201030) (lf 3211543) (lf 3211543))) (node (node (lf 720660063086346376) (lf 83570937479192) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 7010591510958326464662) (lf 954863182198341686) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 778271) (lf 7453178237092054122508) (lf 778271) (lf 778271)) (lf 3277119))) (node (node (node (lf 11074084997) (lf 3441023) (lf 11074084997) (lf 11074084997)) (node (lf 88521290481808) (lf 94563771711528) (lf 88521290481808) (lf 88521290481808)) (node (lf 1630279) (lf 116554004594752) (lf 1630279) (lf 1630279)) (node (lf 61030076801099) (lf 7674701301061115166742) (lf 61030076801099) (lf 61030076801099))) (node (node (lf 647215) (lf 100064618348598) (lf 647215) (lf 647215)) (node (lf 90067113590792198824411146) (lf 7822239236948668891180) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 12249124504285802504204) (lf 8486484175180238897236) (lf 12249124504285802504204) (lf 12249124504285802504204)) (node (lf 991351) (lf 828759099599880230) (lf 991351) (lf 991351))) (node (node (lf 86321931657349) (lf 7822122132363240767512) (lf 86321931657349) (lf 86321931657349)) (node (lf 35737416605713) (lf 102262634922036) (lf 35737416605713) (lf 35737416605713)) (node (lf 991319) (lf 7305658325498614562824) (lf 991319) (lf 991319)) (node (lf 3522845) (lf 8560226103384309628990) (lf 3522845) (lf 3522845))) (node (node (lf 120407060603027) (lf 1026915283509805084) (lf 120407060603027) (lf 120407060603027)) (node (lf 1414162721943142426) (lf 918834387595395126) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 663585) (lf 7010555458514021908492) (lf 663585) (lf 663585)) (lf 3195211))) (node (node (node (lf 1122313) (lf 954848891969896476) (lf 1122313) (lf 1122313)) (node (lf 12013887651) (lf 102258876825640) (lf 12013887651) (lf 12013887651)) (node (lf 57729796874311) (lf 128650914381888) (lf 57729796874311) (lf 57729796874311)) (node (lf 7315742765) (lf 6125057710773940551712) (lf 7315742765) (lf 7315742765))) (node (node (lf 3288473613) (lf 125356808290315) (lf 3288473613) (lf 3288473613)) (node (lf 1053944579064422562) (lf 94566053576748) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 7449862223) (lf 1053967671760863322) (lf 7449862223) (lf 7449862223)) (node (lf 210014640652350) (lf 8560226090190170095654) (lf 210014640652350) (lf 210014640652350))) (node (node (lf 84023517546408279781031942) (lf 83568655499288) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 12550856883) (lf 125358016397364) (lf 12550856883) (lf 12550856883)) (node (lf 52232909840411) (lf 7674701293364533772296) (lf 52232909840411) (lf 52232909840411)) (lf 3195179)) (node (node (lf 10478164982626875818004) (lf 8043600157037493141532) (lf 10478164982626875818004) (lf 10478164982626875818004)) (node (lf 4228341791) (lf 918836583665762362) (lf 4228341791) (lf 4228341791)) (node (lf 127558718603428) (lf 8559982885914686996500) (lf 127558718603428) (lf 127558718603428)) (lf 3473755)))) (node (node (node (node (lf 548869) (lf 3244399) (lf 548869) (lf 548869)) (node (lf 6375596059) (lf 1026930676672823324) (lf 6375596059) (lf 6375596059)) (node (lf 1859779) (lf 8634031091878768312378) (lf 1859779) (lf 1859779)) (node (lf 131407143526599) (lf 8560145015501272629268) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 614411) (lf 94561490010123) (lf 614411) (lf 614411)) (node (lf 88858040197222780681601030) (lf 125358016397352) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 1663051) (lf 125357748322376) (lf 1663051) (lf 1663051)) (node (lf 16040730801) (lf 8191291205416773091360) (lf 16040730801) (lf 16040730801))) (node (node (lf 1543675923) (lf 954875276826345483) (lf 1543675923) (lf 1543675923)) (node (lf 792728653582860428) (lf 981879282807259180) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14027432081) (lf 8191020976244990836744) (lf 14027432081) (lf 14027432081)) (node (lf 3195149) (lf 7674737344151785357360) (lf 3195149) (lf 3195149))) (node (node (lf 2214797321) (lf 8486403077401597247512) (lf 2214797321) (lf 2214797321)) (node (lf 105015777091735) (lf 15301804084) (lf 105015777091735) (lf 105015777091735)) (node (lf 761941) (lf 7453151215494289850380) (lf 761941) (lf 761941)) (lf 3522869))) (node (node (node (lf 1597587) (lf 3187075) (lf 1597587) (lf 1597587)) (node (lf 35736342749213) (lf 1053928081825906716) (lf 35736342749213) (lf 35736342749213)) (node (lf 14295834757) (lf 109956934729792) (lf 14295834757) (lf 14295834757)) (node (lf 57731273269289) (lf 6125057705276382412822) (lf 57731273269289) (lf 57731273269289))) (node (node (lf 774704907479523460) (lf 109960223064116) (lf 774704907479523460) (lf 774704907479523460)) (node (lf 26940786663433) (lf 15301804072) (lf 26940786663433) (lf 26940786663433)) (node (lf 129207314768067) (lf 8634058123372137234508) (lf 129207314768067) (lf 129207314768067)) (node (lf 13651122103079349665842) (lf 7674638258362913259556) (lf 13651122103079349665842) (lf 13651122103079349665842))) (node (node (lf 29139004497941) (lf 9060679766) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702695) (lf 954863182198259764) (lf 11879702695) (lf 11879702695)) (node (lf 14295916693) (lf 8560009900915381501960) (lf 14295916693) (lf 14295916693)) (node (lf 3326231) (lf 999910180299456586) (lf 3326231) (lf 3326231))) (node (node (lf 828750302635262088) (lf 85765396955164) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 9076653869361651826838) (lf 1035927976698970166) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14967062734) (lf 7674566187574735667212) (lf 14967062734) (lf 14967062734)) (lf 3408193))) (node (node (node (lf 1155205) (lf 900803493189844999) (lf 1155205) (lf 1155205)) (node (lf 2885984291) (lf 100059182432296) (lf 2885984291) (lf 2885984291)) (node (lf 98531217821732469624815622) (lf 116556286296128) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 13355938164705535279146) (lf 8560289131788860375062) (lf 13355938164705535279146) (lf 13355938164705535279146))) (node (node (lf 1433745) (lf 918834384642424843) (lf 1433745) (lf 1433745)) (node (lf 96218878664867) (lf 7379535393577343860780) (lf 96218878664867) (lf 96218878664867)) (node (lf 14027432077) (lf 1053967671358210132) (lf 14027432077) (lf 14027432077)) (node (lf 974951) (lf 891813892429758502) (lf 974951) (lf 974951))) (node (node (lf 954848893111279762) (lf 702645112806801432) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 11215908654132681342992) (lf 119852807749684) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 8120885273) (lf 8781397851398063046664) (lf 8120885273) (lf 8120885273)) (node (lf 3277089) (lf 8191291226307494019142) (lf 3277089) (lf 3277089))) (node (node (lf 120409073901723) (lf 918820090991247388) (lf 120409073901723) (lf 120409073901723)) (node (lf 104466155454634) (lf 8634031089679745056822) (lf 104466155454634) (lf 104466155454634)) (node (lf 15504023779) (lf 999900281742016524) (lf 15504023779) (lf 15504023779)) (lf 3457357))) (node (node (node (lf 40134926082057) (lf 125354795655196) (lf 40134926082057) (lf 40134926082057)) (node (lf 29139809902627) (lf 981886979388424232) (lf 29139809902627) (lf 29139809902627)) (node (lf 57729259986953) (lf 8633995070778330677320) (lf 57729259986953) (lf 57729259986953)) (node (lf 7449960527) (lf 828753601639006240) (lf 7449960527) (lf 7449960527))) (node (node (lf 5435957257) (lf 102262634921995) (lf 5435957257) (lf 5435957257)) (node (lf 59926672416811) (lf 8043681230626878980140) (lf 59926672416811) (lf 59926672416811)) (node (lf 16040730831) (lf 126459138998374) (lf 16040730831) (lf 16040730831)) (node (lf 3195139) (lf 8781695105466144456742) (lf 3195139) (lf 3195139))) (node (node (lf 100615985488019) (lf 819738700836945944) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550824083) (lf 116554004594740) (lf 12550824083) (lf 12550824083)) (node (lf 12765570287955624935450) (lf 8560181037701221892104) (lf 12765570287955624935450) (lf 12765570287955624935450)) (lf 3326251)) (node (node (lf 88521223397525) (lf 7379535384781250838556) (lf 88521223397525) (lf 88521223397525)) (node (lf 860289795624386718) (lf 125356808339514) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029942616103) (lf 8560009907512451268628) (lf 61029942616103) (lf 61029942616103)) (lf 3408225)))) (node (node (node (node (lf 286739) (lf 3482023) (lf 286739) (lf 286739)) (node (lf 10805829787) (lf 918820091662532636) (lf 10805829787) (lf 10805829787)) (node (lf 14161633475) (lf 102262635151418) (lf 14161633475) (lf 14161633475)) (node (lf 135805726941351) (lf 8781587009179482718228) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 80999653353768227677749252) (lf 900814488306286603) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 88859811120685952352403462) (lf 125358553333800) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 99739700883462732043010058) (lf 954875276960628812) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 1712305) (lf 6494001601647080685604) (lf 1712305) (lf 1712305))) (node (node (lf 10403094675) (lf 112158239719435) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 94566053756972) (lf 1433647) (lf 1433647)) (node (lf 6107603027) (lf 6493929528659879837704) (lf 6107603027) (lf 6107603027)) (node (lf 3211535) (lf 8560226095687728234544) (lf 3211535) (lf 3211535))) (node (node (lf 88520954929289) (lf 918817892639277080) (lf 88520954929289) (lf 88520954929289)) (node (lf 135802102669463) (lf 7822257256844736544822) (lf 135802102669463) (lf 135802102669463)) (node (lf 6241820701) (lf 8781316788803793485836) (lf 6241820701) (lf 6241820701)) (lf 3522871))) (node (node (node (lf 872488965) (lf 3416479) (lf 872488965) (lf 872488965)) (node (lf 4362346521) (lf 1035953269090598940) (lf 4362346521) (lf 4362346521)) (node (lf 15369609349) (lf 109959216431168) (lf 15369609349) (lf 15369609349)) (node (lf 13282196222757367775272) (lf 8560054944608236683286) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 253969) (lf 119852807651339) (lf 253969) (lf 253969)) (node (lf 57727649128485) (lf 900814488306352172) (lf 57727649128485) (lf 57727649128485)) (node (lf 1053962173263995074) (lf 1035940072535146572) (lf 1053962173263995074) (lf 1053962173263995074)) (node (lf 1859795) (lf 999900283352629284) (lf 1859795) (lf 1859795))) (node (node (lf 46731190509573) (lf 15301804039) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226795) (lf 1035927976698888244) (lf 12819226795) (lf 12819226795)) (node (lf 5839052823) (lf 7305649318299359805448) (lf 5839052823) (lf 5839052823)) (node (lf 3277083) (lf 1071971072872398928) (lf 3277083) (lf 3277083))) (node (node (lf 50031738724379) (lf 918820090991149084) (lf 50031738724379) (lf 50031738724379)) (node (lf 12416630936) (lf 900819986804178998) (lf 12416630936) (lf 12416630936)) (node (lf 14966964382) (lf 7010501415318493364236) (lf 14966964382) (lf 14966964382)) (lf 3547567))) (node (node (node (lf 73735) (lf 83570936971271) (lf 73735) (lf 73735)) (node (lf 6644097059) (lf 8053489704) (lf 6644097059) (lf 6644097059)) (node (lf 127007486189767) (lf 8053768256) (lf 127007486189767) (lf 127007486189767)) (node (lf 131407411765419) (lf 7674566195271317061658) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1695879) (lf 100063611633675) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 8633913990591875072044) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465223) (lf 125358956036182) (lf 5436465223) (lf 5436465223)) (node (lf 16577773750) (lf 1044936279760633894) (lf 16577773750) (lf 16577773750))) (node (node (lf 1237015) (lf 83570937102360) (lf 1237015) (lf 1237015)) (node (lf 97318457409680) (lf 918844280247222324) (lf 97318457409680) (lf 97318457409680)) (node (lf 8120868937) (lf 8560081958509419560968) (lf 8120868937) (lf 8120868937)) (node (lf 3211559) (lf 8781650087062056714310) (lf 3211559) (lf 3211559))) (node (node (lf 981886983952629915) (lf 1035913683047710748) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 855786745484361882) (lf 100063611895862) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 15772475619) (lf 8560289126291302236172) (lf 15772475619) (lf 15772475619)) (lf 3244369))) (node (node (node (lf 79791760605869319544422404) (lf 3489988615) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 125905692565667) (lf 119852807749672) (lf 125905692565667) (lf 125905692565667)) (node (lf 7047028745) (lf 8486457146985404858440) (lf 7047028745) (lf 7047028745)) (node (lf 16040943847) (lf 855785095008075808) (lf 16040943847) (lf 16040943847))) (node (node (lf 9731940489) (lf 126452897726528) (lf 9731940489) (lf 9731940489)) (node (lf 59926672416805) (lf 900814491527741484) (lf 59926672416805) (lf 59926672416805)) (node (lf 14966972615) (lf 720652914045222924) (lf 14966972615) (lf 14966972615)) (node (lf 3318163) (lf 1044936280029069354) (lf 3318163) (lf 3318163))) (node (node (lf 819742003801809030) (lf 837753099346460696) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 1387172460461703188) (lf 1053958868151468084) (lf 1387172460461703188) (lf 1387172460461703188)) (node (lf 122610245066907) (lf 8560289124092278980616) (lf 122610245066907) (lf 122610245066907)) (lf 3522861)) (node (node (lf 720662262378037388) (lf 1026922980091314204) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015575691422) (lf 7822320309438543102010) (lf 105015575691422) (lf 105015575691422)) (node (lf 65428391780423) (lf 8560036929110215540756) (lf 65428391780423) (lf 65428391780423)) (lf 3424615)))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 1106053) (lf 1106053)) (node (lf 10671579287) (lf 918820093944234012) (lf 10671579287) (lf 10671579287)) (node (lf 15369576643) (lf 981886981401952314) (lf 15369576643) (lf 15369576643)) (node (lf 9076870068535266394278) (lf 7453178242589612261398) (lf 9076870068535266394278) (lf 9076870068535266394278))) (node (node (lf 112709673787525) (lf 981879282806915083) (lf 112709673787525) (lf 112709673787525)) (node (lf 819750800901554310) (lf 15301525544) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 113813212455107) (lf 8634031101774372962380) (lf 113813212455107) (lf 113813212455107)) (node (lf 958547) (lf 8191102056431446442020) (lf 958547) (lf 958547))) (node (node (lf 12013723795) (lf 125358553333771) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 981879284820557868) (lf 7449485359) (lf 7449485359)) (node (lf 14295916691) (lf 7453178234893030866952) (lf 14295916691) (lf 14295916691)) (node (lf 3326223) (lf 999903583229689918) (lf 3326223) (lf 3326223))) (node (node (lf 101715631349909) (lf 954846691940007960) (lf 101715631349909) (lf 101715631349909)) (node (lf 105015642742935) (lf 8486340043499488362550) (lf 105015642742935) (lf 105015642742935)) (node (lf 778331) (lf 6125012663782550487052) (lf 778331) (lf 778331)) (lf 3473723))) (node (node (node (lf 2483134469) (lf 3539325) (lf 2483134469) (lf 2483134469)) (node (lf 725166411895472272) (lf 1053928082765594652) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1026932878649868420) (lf 125358016397376) (lf 1026932878649868420) (lf 1026932878649868420)) (node (lf 15638241481) (lf 936849887629803542) (lf 15638241481) (lf 15638241481))) (node (node (lf 385035) (lf 9060679732) (lf 385035) (lf 385035)) (node (lf 10920940892388331913224) (lf 1035922479140732972) (lf 10920940892388331913224) (lf 10920940892388331913224)) (node (lf 44535388921869) (lf 1035944469373567060) (lf 44535388921869) (lf 44535388921869)) (node (lf 991349) (lf 8560226089090658467876) (lf 991349) (lf 991349))) (node (node (lf 83418980840614172431630340) (lf 128651921129578) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040583343) (lf 102260353220660) (lf 16040583343) (lf 16040583343)) (node (lf 5839167561) (lf 8781388844198808289288) (lf 5839167561) (lf 5839167561)) (node (lf 3391773) (lf 7674737351848366751806) (lf 3391773) (lf 3391773))) (node (node (lf 87421711769747) (lf 85769960357916) (lf 87421711769747) (lf 87421711769747)) (node (lf 34638576050203) (lf 918834385313693750) (lf 34638576050203) (lf 34638576050203)) (node (lf 778273) (lf 828753600296828940) (lf 778273) (lf 778273)) (lf 3260743))) (node (node (node (lf 1122439) (lf 819740897712504843) (lf 1122439) (lf 1122439)) (node (lf 15235063971) (lf 954863182198259752) (lf 15235063971) (lf 15235063971)) (node (lf 1035941177416278150) (lf 119854821228608) (lf 1035941177416278150) (lf 1035941177416278150)) (node (lf 130857655943338) (lf 7453250302382673575962) (lf 130857655943338) (lf 130857655943338))) (node (node (lf 927837191354318982) (lf 954865381221548043) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 981879282807078956) (lf 837765199746654370) (lf 837765199746654370)) (node (lf 6375989323) (lf 15301804118) (lf 6375989323) (lf 6375989323)) (node (lf 893021) (lf 7674737338654227218470) (lf 893021) (lf 893021))) (node (node (lf 84022336846697872777953286) (lf 8043555118842196099096) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3557187619) (lf 1053952271081603124) (lf 3557187619) (lf 3557187619)) (node (lf 991257) (lf 999900281473581064) (lf 991257) (lf 991257)) (node (lf 3326247) (lf 8781695125257353756746) (lf 3326247) (lf 3326247))) (node (node (lf 18143888236557) (lf 7379517370382741323804) (lf 18143888236557) (lf 18143888236557)) (node (lf 4362592311) (lf 125356540362806) (lf 4362592311) (lf 4362592311)) (node (lf 15772442787) (lf 8559964871516177481748) (lf 15772442787) (lf 15772442787)) (lf 3539285))) (node (node (node (lf 684626317392527492) (lf 102263641554984) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 1026915284114751620) (lf 954873077803057192) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128107132035271) (lf 125357748043848) (lf 128107132035271) (lf 128107132035271)) (node (lf 16040911023) (lf 1044936279357980704) (lf 16040911023) (lf 16040911023))) (node (node (lf 10805715081) (lf 954873081225707592) (lf 10805715081) (lf 10805715081)) (node (lf 11068532859376786292772) (lf 1026932876769853484) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 1712209) (lf 5460866824533992112136) (lf 1712209) (lf 1712209)) (node (lf 3383707) (lf 8560289142783976652842) (lf 3383707) (lf 3383707))) (node (node (lf 13745439023113) (lf 954846689523925016) (lf 13745439023113) (lf 13745439023113)) (node (lf 34638307581975) (lf 128649974693940) (lf 34638307581975) (lf 34638307581975)) (node (lf 122060489244826) (lf 5903624713299868942348) (lf 122060489244826) (lf 122060489244826)) (lf 3260721)) (node (node (lf 87971467526284) (lf 981870486714056732) (lf 87971467526284) (lf 87971467526284)) (node (lf 175926223028256) (lf 900822188109135930) (lf 175926223028256) (lf 175926223028256)) (node (lf 128108608643271) (lf 7674638249566820237332) (lf 128108608643271) (lf 128108608643271)) (lf 3228009))))) (node (node (node (node (node (lf 90117) (lf 3441003) (lf 90117) (lf 90117)) (node (lf 6375612447) (lf 7822320292945868685340) (lf 6375612447) (lf 6375612447)) (node (lf 1630403) (lf 954865381355978810) (lf 1630403) (lf 1630403)) (node (lf 135805324288199) (lf 1044936278552674324) (lf 135805324288199) (lf 135805324288199))) (node (node (lf 106507) (lf 119852807553035) (lf 106507) (lf 106507)) (node (lf 56628003282983) (lf 109959216431144) (lf 56628003282983) (lf 56628003282983)) (node (lf 15638012041) (lf 981894677983346760) (lf 15638012041) (lf 15638012041)) (node (lf 16040927409) (lf 8560181050895361425440) (lf 16040927409) (lf 16040927409))) (node (node (lf 14027202705) (lf 1053952273028038728) (lf 14027202705) (lf 14027202705)) (node (lf 95119232770189) (lf 8486457131592242069548) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448521) (lf 6124985639985762959368) (lf 14027448521) (lf 14027448521)) (node (lf 3293449) (lf 1044936280431722544) (lf 3293449) (lf 3293449))) (node (node (lf 18143619751945) (lf 900803494129762328) (lf 18143619751945) (lf 18143619751945)) (node (lf 101717107957927) (lf 119854821228596) (lf 101717107957927) (lf 101717107957927)) (node (lf 6241869909) (lf 828743704692031500) (lf 6241869909) (lf 6241869909)) (lf 3424565))) (node (node (node (lf 1335431) (lf 3473785) (lf 1335431) (lf 1335431)) (node (lf 14966841503) (lf 8634031075386093895708) (lf 14966841503) (lf 14966841503)) (node (lf 15369609417) (lf 1053944575440011322) (lf 15369609417) (lf 15369609417)) (node (lf 1908841) (lf 7674566193072293806102) (lf 1908841) (lf 1908841))) (node (node (lf 112710479093893) (lf 102263641554996) (lf 112710479093893) (lf 112710479093893)) (node (lf 26940786663461) (lf 1053962166686400552) (lf 26940786663461) (lf 26940786663461)) (node (lf 129207314784459) (lf 112158239801420) (lf 129207314784459) (lf 129207314784459)) (node (lf 811091) (lf 828759099465662500) (lf 811091) (lf 811091))) (node (node (lf 1220629) (lf 15301926998) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 837769590141796404) (lf 7449468967) (lf 7449468967)) (node (lf 5704933397) (lf 828750301493461000) (lf 5704933397) (lf 5704933397)) (node (lf 3227927) (lf 1044943977549987910) (lf 3227927) (lf 3227927))) (node (node (lf 828750302635278484) (lf 981868289704280088) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 9076653869361651925158) (lf 100061330014262) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 6376087639) (lf 7674539165976971395084) (lf 6376087639) (lf 6376087639)) (lf 3309887))) (node (node (node (lf 1122437) (lf 3506559) (lf 1122437) (lf 1122437)) (node (lf 88521156264080) (lf 125355868651560) (lf 88521156264080) (lf 88521156264080)) (node (lf 56630687899719) (lf 125358553333824) (lf 56630687899719) (lf 56630687899719)) (node (lf 61030076604459) (lf 8560181045397803286550) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 81605370723245044590002182) (lf 900819985864507399) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 90068884478223274941366282) (lf 819749695953223724) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 14027432139) (lf 8634058127770183745620) (lf 14027432139) (lf 14027432139)) (node (lf 8121147495) (lf 7305703377987562766374) (lf 8121147495) (lf 8121147495))) (node (node (lf 117108525703317) (lf 702645110525100056) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416572945) (lf 112155286831156) (lf 35737416572945) (lf 35737416572945)) (node (lf 712729) (lf 7674593206973476683784) (lf 712729) (lf 712729)) (node (lf 3178785) (lf 8560289153779092930622) (lf 3178785) (lf 3178785))) (node (node (lf 120409073885339) (lf 774704905868115996) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015911276715) (lf 954863182332723254) (lf 105015911276715) (lf 105015911276715)) (node (lf 1585318752055590944) (lf 8560081960708442816524) (lf 1585318752055590944) (lf 1585318752055590944)) (lf 3244363))) (node (node (node (lf 40133852209157) (lf 954848888546885643) (lf 40133852209157) (lf 40133852209157)) (node (lf 15235113123) (lf 900822184887795752) (lf 15235113123) (lf 15235113123)) (node (lf 44535120453641) (lf 7822338331533634011208) (lf 44535120453641) (lf 44535120453641)) (node (lf 7315497005) (lf 6493992592248802672672) (lf 7315497005) (lf 7315497005))) (node (node (lf 5435957261) (lf 1035930177937129530) (lf 5435957261) (lf 5435957261)) (node (lf 1417261) (lf 7527172396562072010796) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 125358956281946) (lf 14027448523) (lf 14027448523)) (node (lf 210014640521278) (lf 8781587019075087368230) (lf 210014640521278) (lf 210014640521278))) (node (node (lf 87421443301523) (lf 83570937200664) (lf 87421443301523) (lf 87421443301523)) (node (lf 12282388643) (lf 1035940071326974004) (lf 12282388643) (lf 12282388643)) (node (lf 50033349713947) (lf 8560145008904202862600) (lf 50033349713947) (lf 50033349713947)) (lf 3244331)) (node (node (lf 10478164982626875817996) (lf 1026920781068025884) (lf 10478164982626875817996) (lf 10478164982626875817996)) (node (lf 96111964126363120197550110) (lf 954865381221597242) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1892455) (lf 828750302298767380) (lf 1892455) (lf 1892455)) (lf 3490139)))) (node (node (node (node (lf 155659) (lf 3285391) (lf 155659) (lf 155659)) (node (lf 4228112407) (lf 8633977032190565351452) (lf 4228112407) (lf 4228112407)) (node (lf 13624729795) (lf 954865383637680186) (lf 13624729795) (lf 13624729795)) (node (lf 131407143526567) (lf 7674737328758622568468) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 1155085) (lf 819749693805658123) (lf 1155085) (lf 1155085)) (node (lf 88859811084653856798556166) (lf 1053954470104891432) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 58829174317131) (lf 8634112164368642523208) (lf 58829174317131) (lf 58829174317131)) (node (lf 1908945) (lf 8560226086891635212320) (lf 1908945) (lf 1908945))) (node (node (lf 1812111379) (lf 981896874993221643) (lf 1812111379) (lf 1812111379)) (node (lf 96768634470540) (lf 125355868995628) (lf 96768634470540) (lf 96768634470540)) (node (lf 14027399313) (lf 8559955857719852957704) (lf 14027399313) (lf 14027399313)) (node (lf 3244301) (lf 8560181059691454447664) (lf 3244301) (lf 3244301))) (node (node (lf 88520954929301) (lf 8633977029991542095896) (lf 88520954929301) (lf 88520954929301)) (node (lf 135802505339063) (lf 126451891093556) (lf 135802505339063) (lf 135802505339063)) (node (lf 761933) (lf 7674512144379207122956) (lf 761933) (lf 761933)) (lf 3359031))) (node (node (node (lf 1597603) (lf 3219847) (lf 1597603) (lf 1597603)) (node (lf 35736342732825) (lf 85769960734748) (lf 35736342732825) (lf 35736342732825)) (node (lf 15369576581) (lf 125357747929152) (lf 15369576581) (lf 15369576581)) (node (lf 66527500509225) (lf 6493992586751244533782) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 918820095555379332) (lf 112155286732811) (lf 918820095555379332) (lf 918820095555379332)) (node (lf 57727649128487) (lf 126451891093544) (lf 57727649128487) (lf 57727649128487)) (node (lf 981897982156300482) (lf 981896877006602316) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 2023651) (lf 8560081973902582349860) (lf 2023651) (lf 2023651))) (node (node (lf 46731190542357) (lf 8053768203) (lf 46731190542357) (lf 46731190542357)) (node (lf 12819243183) (lf 100061329932340) (lf 12819243183) (lf 12819243183)) (node (lf 14295908500) (lf 6125057697579801018376) (lf 14295908500) (lf 14295908500)) (node (lf 3162395) (lf 1044946176573243466) (lf 3162395) (lf 3162395))) (node (node (lf 1269787) (lf 819740897712603164) (lf 1269787) (lf 1269787)) (node (lf 9076653868811560468630) (lf 100063611715638) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610177917086) (lf 8560009903114404757516) (lf 122610177917086) (lf 122610177917086)) (lf 3440961))) (node (node (node (lf 11074183301) (lf 900803497418096664) (lf 11074183301) (lf 11074183301)) (node (lf 3422855203) (lf 112155286732840) (lf 3422855203) (lf 3422855203)) (node (lf 98531217821735768226848774) (lf 119852807929920) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 13355929156955920744490) (lf 828750302701420570) (lf 13355929156955920744490) (lf 13355929156955920744490))) (node (node (lf 1695889) (lf 954863182198259723) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 837764094462738476) (lf 102816082665643) (lf 102816082665643)) (node (lf 114362968260748) (lf 125358553628756) (lf 114362968260748) (lf 114362968260748)) (node (lf 974935) (lf 909828290939273254) (lf 974935) (lf 974935))) (node (node (lf 954846693886673028) (lf 837753097467265048) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11215908654132681310224) (lf 15301345332) (lf 11215908654132681310224) (lf 11215908654132681310224)) (node (lf 696393) (lf 828759097586614280) (lf 696393) (lf 696393)) (node (lf 3195173) (lf 8560226107782356140102) (lf 3195173) (lf 3195173))) (node (node (lf 120409073868947) (lf 954848888547082268) (lf 120409073868947) (lf 120409073868947)) (node (lf 104466155454618) (lf 954863184614424630) (lf 104466155454618) (lf 104466155454618)) (node (lf 15772459235) (lf 1044936278015803404) (lf 15772459235) (lf 15772459235)) (lf 3490125))) (node (node (node (lf 79790579942186610048679940) (lf 125354794778635) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 29140078338083) (lf 1053944574500093992) (lf 29140078338083) (lf 29140078338083)) (node (lf 7047094345) (lf 918844283200045128) (lf 7047094345) (lf 7047094345)) (node (lf 7449927759) (lf 8560036935707285307424) (lf 7449927759) (lf 7449927759))) (node (node (lf 3288604689) (lf 109960223064128) (lf 3288604689) (lf 3288604689)) (node (lf 24741897609229) (lf 1026930677746565164) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198023) (lf 128658162253930) (lf 13893198023) (lf 13893198023)) (node (lf 3227907) (lf 855785095679164458) (lf 3227907) (lf 3227907))) (node (node (lf 6715326495144419672198) (lf 819738703118647320) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 837769598262853778) (lf 981901273039798324) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 12765561280206010400794) (lf 8781541966586139164680) (lf 12765561280206010400794) (lf 12765561280206010400794)) (lf 3391789)) (node (node (lf 88521223397517) (lf 7527109337371195686940) (lf 88521223397517) (lf 88521223397517)) (node (lf 105015844192430) (lf 1035930175722225722) (lf 105015844192430) (lf 105015844192430)) (node (lf 57731273252903) (lf 8560027921910960783380) (lf 57731273252903) (lf 57731273252903)) (lf 3490145)))) (node (node (node (node (lf 548883) (lf 3359091) (lf 548883) (lf 548883)) (node (lf 10805829783) (lf 1026932875696111644) (lf 10805829783) (lf 10805829783)) (node (lf 15235375299) (lf 1026940574290886714) (lf 15235375299) (lf 15235375299)) (node (lf 131407143297191) (lf 8560289130689348747284) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 81000833945388945089052676) (lf 918828887084204043) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 127005338427555) (lf 1035944469373550632) (lf 127005338427555) (lf 127005338427555)) (node (lf 99740291179273090748661770) (lf 8043735291414593568844) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 130857454665904) (lf 828753601907441700) (lf 130857454665904) (lf 130857454665904))) (node (node (lf 12013707411) (lf 116557292945492) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 1026940573351362604) (lf 3288719403) (lf 3288719403)) (node (lf 6107619411) (lf 828744803935240200) (lf 6107619411) (lf 6107619411)) (node (lf 3244303) (lf 891817192172601406) (lf 3244303) (lf 3244303))) (node (node (lf 101715631349911) (lf 918817894920978456) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015642841255) (lf 837769592020877366) (lf 105015642841255) (lf 105015642841255)) (node (lf 6241755165) (lf 7674521151578461880332) (lf 6241755165) (lf 6241755165)) (lf 3359035))) (node (node (node (lf 1409359877) (lf 3441021) (lf 1409359877) (lf 1409359877)) (node (lf 87045020344130017658339344) (lf 1053967667600113692) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 15369674885) (lf 954875276826345536) (lf 15369674885) (lf 15369674885)) (node (lf 15638257893) (lf 7674638250666331865110) (lf 15638257893) (lf 15638257893))) (node (node (lf 385041) (lf 15301926964) (lf 385041) (lf 385041)) (node (lf 57727112224777) (lf 918828887084269612) (lf 57727112224777) (lf 57727112224777)) (node (lf 1053962173398212802) (lf 1053954471044661324) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 1859763) (lf 1044936279626416164) (lf 1859763) (lf 1859763))) (node (node (lf 46732801187861) (lf 15301927032) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 100063611633716) (lf 16040452267) (lf 16040452267)) (node (lf 52232641372183) (lf 7674584199774221926408) (lf 52232641372183) (lf 52232641372183)) (node (lf 3293467) (lf 1044957171689521246) (lf 3293467) (lf 3293467))) (node (node (lf 85231410240267290920763402) (lf 85767678656540) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 12416630936) (lf 8633977046484216512566) (lf 12416630936) (lf 12416630936)) (node (lf 122610177917086) (lf 7453223273088327909388) (lf 122610177917086) (lf 122610177917086)) (lf 3162439))) (node (node (node (lf 188423) (lf 83570936971275) (lf 188423) (lf 188423)) (node (lf 11208532131) (lf 837769590141796392) (lf 11208532131) (lf 11208532131)) (node (lf 927851487757353094) (lf 125358956036160) (lf 927851487757353094) (lf 927851487757353094)) (node (lf 129207851638955) (lf 8560009910810986151962) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 1433759) (lf 102263641604154) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 837764096744439852) (lf 129205167038635) (lf 129205167038635)) (node (lf 6376005711) (lf 119854821228630) (lf 6376005711) (lf 6376005711)) (node (lf 8121147497) (lf 1071957877524906022) (lf 8121147497) (lf 8121147497))) (node (node (lf 30238650343447) (lf 7379472332187444281368) (lf 30238650343447) (lf 30238650343447)) (node (lf 1466419) (lf 954873077803057204) (lf 1466419) (lf 1466419)) (node (lf 8120868889) (lf 855785093397463048) (lf 8120868889) (lf 8120868889)) (node (lf 3227943) (lf 8781695123058330501190) (lf 3227943) (lf 3227943))) (node (node (lf 981886983952621714) (lf 85769960456220) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 1564735) (lf 1026940574022451254) (lf 1564735) (lf 1564735)) (node (lf 15504007363) (lf 8781695091172493295628) (lf 15504007363) (lf 15504007363)) (lf 3342673))) (node (node (node (lf 79791760605869320014209030) (lf 9060122664) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 125905692565637) (lf 128649974513704) (lf 125905692565637) (lf 125905692565637)) (node (lf 14027399367) (lf 8634031099575349706824) (lf 14027399367) (lf 14027399367)) (node (lf 16040943823) (lf 909828290536620064) (lf 16040943823) (lf 16040943823))) (node (node (lf 10805715085) (lf 9060679744) (lf 10805715085) (lf 10805715085)) (node (lf 59926672416781) (lf 7822338316140471222316) (lf 59926672416781) (lf 59926672416781)) (node (lf 16040714439) (lf 855760902866583564) (lf 16040714439) (lf 16040714439)) (node (lf 3350935) (lf 8560181056392919564330) (lf 3350935) (lf 3350935))) (node (node (lf 819742003734659206) (lf 8486340027006813945880) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 11363716796102272647188) (lf 116556286296116) (lf 11363716796102272647188) (lf 11363716796102272647188)) (node (lf 122610245001371) (lf 8781695088973470040072) (lf 122610245001371) (lf 122610245001371)) (lf 3178801)) (node (node (lf 87971467575444) (lf 837755300651417628) (lf 87971467575444) (lf 87971467575444)) (node (lf 860289795624386718) (lf 900822185827434554) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 61029808136231) (lf 7453250299084138692628) (lf 61029808136231) (lf 61029808136231)) (lf 3457383)))) (node (node (node (node (lf 1204357) (lf 3375481) (lf 1204357) (lf 1204357)) (node (lf 12819095707) (lf 954848888681562140) (lf 12819095707) (lf 12819095707)) (node (lf 14295867587) (lf 1035953271103864890) (lf 14295867587) (lf 14295867587)) (node (lf 8781695141208057757862) (lf 7674539171474529533974) (lf 8781695141208057757862) (lf 8781695141208057757862))) (node (node (lf 95118293082253) (lf 125355868651527) (lf 95118293082253) (lf 95118293082253)) (node (lf 1035923583015338118) (lf 128649974693928) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 120410416455883) (lf 954875279242330188) (lf 120410416455883) (lf 120410416455883)) (node (lf 958515) (lf 8560036937906308562980) (lf 958515) (lf 958515))) (node (node (lf 14161207443) (lf 1035944471588290644) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 1053967668673855532) (lf 3154468903) (lf 3154468903)) (node (lf 14698569923) (lf 8191047997842755108872) (lf 14698569923) (lf 14698569923)) (node (lf 3195157) (lf 1044939579503476798) (lf 3195157) (lf 3195157))) (node (node (lf 101715094446217) (lf 981868287690981400) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802505322663) (lf 8633913996089433210934) (lf 135802505322663) (lf 135802505322663)) (node (lf 778327) (lf 6272586616372495335436) (lf 778327) (lf 778327)) (lf 3506491))) (node (node (node (lf 2483200005) (lf 3359103) (lf 2483200005) (lf 2483200005)) (node (lf 725166411895472272) (lf 94561490010152) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 1026937276696379524) (lf 1035940071326974016) (lf 1026937276696379524) (lf 1026937276696379524)) (node (lf 128108541542600) (lf 999900282413105174) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 385031) (lf 8053489675) (lf 385031) (lf 385031)) (node (lf 1400875) (lf 1053936877918650412) (lf 1400875) (lf 1400875)) (node (lf 59928551710733) (lf 1053958868151484500) (lf 59928551710733) (lf 59928551710733)) (node (lf 958549) (lf 8560289139485441769508) (lf 958549) (lf 958549))) (node (node (lf 86321931657363) (lf 128650914381835) (lf 86321931657363) (lf 86321931657363)) (node (lf 8781505959783715651750) (lf 981886979388424244) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8120885333) (lf 6272640657369000624136) (lf 8120885333) (lf 8120885333)) (node (lf 3440925) (lf 8560181067388035842110) (lf 3440925) (lf 3440925))) (node (node (lf 102815008792731) (lf 7379472334386467536924) (lf 102815008792731) (lf 102815008792731)) (node (lf 1414164371814629418) (lf 8043699250522946633782) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6376005665) (lf 8560036924712169029644) (lf 6376005665) (lf 6376005665)) (lf 3293511))) (node (node (node (lf 1237127) (lf 837755296490422283) (lf 1237127) (lf 1237127)) (node (lf 11476983971) (lf 981884780365135912) (lf 11476983971) (lf 11476983971)) (node (lf 1035941177349128326) (lf 126459138850880) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 129207784521898) (lf 7453277323980437848090) (lf 129207784521898) (lf 129207784521898))) (node (node (lf 1187857) (lf 102263641784378) (lf 1187857) (lf 1187857)) (node (lf 1053937981860438178) (lf 125355868815404) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449731147) (lf 126451891093590) (lf 7449731147) (lf 7449731147)) (node (lf 208914994790492) (lf 8191246172719034187814) (lf 208914994790492) (lf 208914994790492))) (node (node (lf 84023517438318590189256710) (lf 774702706844860440) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3557187603) (lf 109959216431156) (lf 3557187603) (lf 3557187603)) (node (lf 8120770585) (lf 1044936277747367944) (lf 8120770585) (lf 8120770585)) (node (lf 3375401) (lf 8560289163674697580624) (lf 3375401) (lf 3375401))) (node (node (lf 15944730714125) (lf 7527091322972686172188) (lf 15944730714125) (lf 15944730714125)) (node (lf 4362592303) (lf 1035927977907241014) (lf 4362592303) (lf 4362592303)) (node (lf 15638241507) (lf 828747003763834900) (lf 15638241507) (lf 15638241507)) (lf 3359067))) (node (node (node (lf 7379382255801213173892) (lf 9060220968) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 125355399856260) (lf 109956934729768) (lf 125355399856260) (lf 125355399856260)) (node (lf 114912455614601) (lf 1035937872303800392) (lf 114912455614601) (lf 114912455614601)) (node (lf 131407411994831) (lf 7674701306558673305632) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 11879456905) (lf 109960223178824) (lf 11879456905) (lf 11879456905)) (node (lf 11068532857727317475340) (lf 918828890037256236) (lf 11068532857727317475340) (lf 11068532857727317475340)) (node (lf 5436448841) (lf 6124949611188743929864) (lf 5436448841) (lf 5436448841)) (node (lf 3178761) (lf 855785096081817648) (lf 3178761) (lf 3178761))) (node (node (lf 1677910037) (lf 83568655597592) (lf 1677910037) (lf 1677910037)) (node (lf 11437260579116744491030) (lf 8053768244) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 122060489179290) (lf 6051198665889813790732) (lf 122060489179290) (lf 122060489179290)) (lf 3309873)) (node (node (lf 1302559) (lf 125354795073564) (lf 1302559) (lf 1302559)) (node (lf 1441187619047604256) (lf 7822338323837052616762) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 128108608643239) (lf 8560081965106489327636) (lf 128108608643239) (lf 128108608643239)) (lf 3309929))))) (node (node (node (node (node (lf 155653) (lf 3457387) (lf 155653) (lf 155653)) (node (lf 2080595991) (lf 900805693153017884) (lf 2080595991) (lf 2080595991)) (node (lf 1663171) (lf 8043735281518988918842) (lf 1663171) (lf 1663171)) (node (lf 135805324288167) (lf 1071957876316946452) (lf 135805324288167) (lf 135805324288167))) (node (node (lf 221195) (lf 126452897726504) (lf 221195) (lf 221195)) (node (lf 56628540153895) (lf 954875276826345512) (lf 56628540153895) (lf 56628540153895)) (node (lf 128107132035209) (lf 1035953272043389000) (lf 128107132035209) (lf 128107132035209)) (node (lf 1958097) (lf 7674755349754201849888) (lf 1958097) (lf 1958097))) (node (node (lf 7674638256168252833928) (lf 109960223457352) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 97318390243469) (lf 8634031084182186917932) (lf 97318390243469) (lf 97318390243469)) (node (lf 14027432137) (lf 6493920521460625080328) (lf 14027432137) (lf 14027432137)) (node (lf 3326217) (lf 1071957878195994672) (lf 3326217) (lf 3326217))) (node (node (lf 2214797333) (lf 8043681219631762702360) (lf 2214797333) (lf 2214797333)) (node (lf 101717107957911) (lf 126459138850868) (lf 101717107957911) (lf 101717107957911)) (node (lf 6241869901) (lf 7010429357724455305228) (lf 6241869901) (lf 6241869901)) (lf 3473717))) (node (node (node (lf 1597575) (lf 3506553) (lf 1597575) (lf 1597575)) (node (lf 8191210140627843104918) (lf 954848890963263516) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 13758963845) (lf 918844280247222336) (lf 13758963845) (lf 13758963845)) (node (lf 66527500755017) (lf 8191075027137100775446) (lf 66527500755017) (lf 66527500755017))) (node (node (lf 112711552835717) (lf 102258474123275) (lf 112711552835717) (lf 112711552835717)) (node (lf 22542605918217) (lf 119854821228584) (lf 22542605918217) (lf 22542605918217)) (node (lf 120410416439491) (lf 1026940575498846284) (lf 120410416439491) (lf 120410416439491)) (node (lf 811059) (lf 7010555471708161441828) (lf 811059) (lf 811059))) (node (node (lf 29139004465171) (lf 15301525515) (lf 29139004465171) (lf 29139004465171)) (node (lf 7449600047) (lf 100059853537332) (lf 7449600047) (lf 7449600047)) (node (lf 6241820693) (lf 7305631303900850290696) (lf 6241820693) (lf 6241820693)) (node (lf 3277079) (lf 1071965575314260038) (lf 3277079) (lf 3277079))) (node (node (lf 828746454143238280) (lf 125354527096856) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 9076653869361651925142) (lf 981884780365217846) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 6376087631) (lf 8781343810401557757964) (lf 6376087631) (lf 6376087631)) (lf 3350935))) (node (node (node (lf 10000375941) (lf 3539327) (lf 10000375941) (lf 10000375941)) (node (lf 1335331) (lf 1053936877918584872) (lf 1335331) (lf 1335331)) (node (lf 98530627489893313900199942) (lf 1035944469373550656) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 13355938164705535475786) (lf 8560199059796312801302) (lf 13355938164705535475786) (lf 13355938164705535475786))) (node (node (lf 1187975) (lf 900819990092513334) (lf 1187975) (lf 1187975)) (node (lf 90068884532267570048622602) (lf 1026920782141767724) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 114912724082829) (lf 981901275053113428) (lf 114912724082829) (lf 114912724082829)) (node (lf 8121147479) (lf 8560081975002093977638) (lf 8121147479) (lf 8121147479))) (node (node (lf 117108257235077) (lf 8043483061248158040088) (lf 117108257235077) (lf 117108257235077)) (node (lf 91880723694654925561987088) (lf 116553870213172) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 8120885321) (lf 8191102041038283653128) (lf 8120885321) (lf 8120885321)) (node (lf 3211553) (lf 8560199086184591867974) (lf 3211553) (lf 3211553))) (node (node (lf 102815008776339) (lf 819740897712701468) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015911276699) (lf 8043735279319965663286) (lf 105015911276699) (lf 105015911276699)) (node (lf 1859683) (lf 855785093665898508) (lf 1859683) (lf 1859683)) (lf 3342667))) (node (node (node (lf 22541666230281) (lf 981870486713761803) (lf 22541666230281) (lf 22541666230281)) (node (lf 8338730055520019054755) (lf 918836583665713192) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 7047028807) (lf 918844280918343752) (lf 7047028807) (lf 7047028807)) (node (lf 1957999) (lf 8560027928508030550048) (lf 1957999) (lf 1957999))) (node (node (lf 2214731785) (lf 1053944574500093963) (lf 2214731785) (lf 2214731785)) (node (lf 26941055131685) (lf 7822320301741961707564) (lf 26941055131685) (lf 26941055131685)) (node (lf 14027448519) (lf 1035947769116541018) (lf 14027448519) (lf 14027448519)) (node (lf 210014103650366) (lf 8560289140584953397286) (lf 210014103650366) (lf 210014103650366))) (node (node (lf 100615582834835) (lf 7379517368183718068248) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282388627) (lf 1053954470104891444) (lf 12282388627) (lf 12282388627)) (node (lf 12765570287955625001034) (lf 7674737322161552801800) (lf 12765570287955625001034) (lf 12765570287955625001034)) (lf 3260715)) (node (node (lf 10478164980977407000588) (lf 819740902141902876) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 105015911309487) (lf 102260353269818) (lf 105015911309487) (lf 105015911309487)) (node (lf 57731273482279) (lf 7674566191972782178324) (lf 57731273482279) (lf 57731273482279)) (lf 3539291)))) (node (node (node (node (lf 286731) (lf 3309935) (lf 286731) (lf 286731)) (node (lf 6375596055) (lf 900805695434719260) (lf 6375596055) (lf 6375596055)) (node (lf 14161600707) (lf 981886979388653626) (lf 14161600707) (lf 14161600707)) (node (lf 127008828350631) (lf 7674755343157132083220) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 15944059559941) (lf 837764092583575563) (lf 15944059559941) (lf 15944059559941)) (node (lf 88859811120682653817520134) (lf 112158239719464) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 58829040083011) (lf 1035937873511891016) (lf 58829040083011) (lf 58829040083011)) (node (lf 1908913) (lf 8560289137286418513952) (lf 1908913) (lf 1908913))) (node (node (lf 1812127763) (lf 125358016397323) (lf 1812127763) (lf 1812127763)) (node (lf 95119165653132) (lf 1035922479141011500) (lf 95119165653132) (lf 95119165653132)) (node (lf 941365585509941392) (lf 6051207670890045292552) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 3326221) (lf 8560199074089963962416) (lf 3326221) (lf 3326221))) (node (node (lf 84122774184073) (lf 900803496411463704) (lf 84122774184073) (lf 84122774184073)) (node (lf 101717107859607) (lf 128650914381876) (lf 101717107859607) (lf 101717107859607)) (node (lf 761885) (lf 8191020978444014092300) (lf 761885) (lf 761885)) (lf 3408183))) (node (node (node (lf 873787397950718084) (lf 3375485) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 2214830105) (lf 1026940572277620764) (lf 2214830105) (lf 2214830105)) (node (lf 15369674957) (lf 1035937872303685696) (lf 15369674957) (lf 15369674957)) (node (lf 1621361843598311496) (lf 6494001593950499291158) (lf 1621361843598311496) (lf 1621361843598311496))) (node (node (lf 918828891648401540) (lf 116553870114827) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 57727112241161) (lf 128650914381864) (lf 57727112241161) (lf 57727112241161)) (node (lf 1053955576194228418) (lf 1053967670821339212) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 2023635) (lf 855785095276511268) (lf 2023635) (lf 2023635))) (node (node (lf 46732801155093) (lf 125358956036107) (lf 46732801155093) (lf 46732801155093)) (node (lf 16040468655) (lf 981884780365135924) (lf 16040468655) (lf 16040468655)) (node (lf 6376054855) (lf 6493992579054663139336) (lf 6376054855) (lf 6376054855)) (node (lf 3195163) (lf 999913478834339920) (lf 3195163) (lf 3195163))) (node (node (lf 32437673631771) (lf 837755296490520604) (lf 32437673631771) (lf 32437673631771)) (node (lf 12416630936) (lf 7527172402059630149686) (lf 12416630936) (lf 12416630936)) (node (lf 14967062686) (lf 6272631652368769122316) (lf 14967062686) (lf 14967062686)) (lf 3506497))) (node (node (node (lf 1220741) (lf 900803493189845003) (lf 1220741) (lf 1220741)) (node (lf 2886000675) (lf 116553870114856) (lf 2886000675) (lf 2886000675)) (node (lf 98531217821735768159698950) (lf 15301525568) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 13355938164155175485482) (lf 7010483408616565243930) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1302663) (lf 100061329932299) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 8043618180232095678508) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 1035944470581657684) (lf 1695823) (lf 1695823)) (node (lf 974903) (lf 936849888703545382) (lf 974903) (lf 974903))) (node (node (lf 954848892909928580) (lf 954846689523728408) (lf 954848892909928580) (lf 954848892909928580)) (node (lf 11879702701) (lf 126450682822708) (lf 11879702701) (lf 11879702701)) (node (lf 991317) (lf 7305703361494888349704) (lf 991317) (lf 991317)) (node (lf 3309861) (lf 8781587036667273412678) (lf 3309861) (lf 3309861))) (node (node (lf 837756402579759250) (lf 981870486713958428) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 104466155389082) (lf 125356540084278) (lf 104466155389082) (lf 104466155389082)) (node (lf 15369789635) (lf 8560181039900245147660) (lf 15369789635) (lf 15369789635)) (lf 3178833))) (node (node (node (lf 79791760533807327459983364) (lf 85770967646236) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 29140078370853) (lf 102262634922024) (lf 29140078370853) (lf 29140078370853)) (node (lf 5436416009) (lf 954873077937373256) (lf 5436416009) (lf 5436416009)) (node (lf 7449927727) (lf 828759099197227040) (lf 7449927727) (lf 7449927727))) (node (node (lf 5436088337) (lf 5771886603) (lf 5436088337) (lf 5436088337)) (node (lf 59926403964965) (lf 8486403088396713525292) (lf 59926403964965) (lf 59926403964965)) (node (lf 14966972619) (lf 1053968764695822438) (lf 14966972619) (lf 14966972619)) (node (lf 3252619) (lf 891813892698193962) (lf 3252619) (lf 3252619))) (node (node (lf 711652314142883974) (lf 7379535382582227583000) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 29140480991253) (lf 125358553333812) (lf 29140480991253) (lf 29140480991253)) (node (lf 12765570287405265141786) (lf 8191291192222633558024) (lf 12765570287405265141786) (lf 12765570287405265141786)) (lf 3440941)) (node (node (lf 86322065875085) (lf 7822257242551085383708) (lf 86322065875085) (lf 86322065875085)) (node (lf 105015844192414) (lf 102262634971194) (lf 105015844192414) (lf 105015844192414)) (node (lf 61029808365607) (lf 6494001592850987663380) (lf 61029808365607) (lf 61029808365607)) (lf 3514795)))) (node (node (node (node (lf 548899) (lf 3391859) (lf 548899) (lf 548899)) (node (lf 12819112095) (lf 8486421093999130017820) (lf 12819112095) (lf 12819112095)) (node (lf 13758963907) (lf 8486484160886587736122) (lf 13758963907) (lf 13758963907)) (node (lf 135805189808295) (lf 5903651740395191353366) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 81000834017453136398098442) (lf 954857684640038923) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 127005875298467) (lf 1053958868151468072) (lf 127005875298467) (lf 127005875298467)) (node (lf 99740291233317385855918090) (lf 1026937276963913804) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 974965) (lf 7305658340891777351716) (lf 974965) (lf 974965))) (node (node (lf 14161191059) (lf 125358553333767) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 8486484153190006341676) (lf 3288719399) (lf 3288719399)) (node (lf 14698586323) (lf 7305586267904576503816) (lf 14698586323) (lf 14698586323)) (node (lf 3260687) (lf 909831590682116158) (lf 3260687) (lf 3260687))) (node (node (lf 101715094462601) (lf 954846689658306584) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015642841239) (lf 8043618185729653817398) (lf 105015642841239) (lf 105015642841239)) (node (lf 1826911) (lf 8559964867118130970636) (lf 1826911) (lf 1826911)) (lf 3391803))) (node (node (node (lf 2483101701) (lf 3473789) (lf 2483101701) (lf 2483101701)) (node (lf 88521357631641) (lf 125354795532316) (lf 88521357631641) (lf 88521357631641)) (node (lf 1026937276964864194) (lf 112155958018112) (lf 1026937276964864194) (lf 1026937276964864194)) (node (lf 128108608659657) (lf 8560081966206000955414) (lf 128108608659657) (lf 128108608659657))) (node (node (lf 647185) (lf 15301246987) (lf 647185) (lf 647185)) (node (lf 57727649128457) (lf 954857684640104492) (lf 57727649128457) (lf 57727649128457)) (node (lf 1679437) (lf 981901273039814740) (lf 1679437) (lf 1679437)) (node (lf 1728691) (lf 1071957877390688292) (lf 1728691) (lf 1728691))) (node (node (lf 83417800140907063963435012) (lf 15301804043) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 918836583665713204) (lf 12819226791) (lf 12819226791)) (node (lf 65426780905495) (lf 8191093033839028895752) (lf 65426780905495) (lf 65426780905495)) (node (lf 3326235) (lf 1071978769453793374) (lf 3326235) (lf 3326235))) (node (node (lf 85232590831888008332066826) (lf 125354794876956) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 1515672) (lf 900819989085880374) (lf 1515672) (lf 1515672)) (node (lf 778333) (lf 8781388846397831544844) (lf 778333) (lf 778333)) (lf 3211591))) (node (node (node (lf 319495) (lf 774704900767711243) (lf 319495) (lf 319495)) (node (lf 11476967587) (lf 100059853537320) (lf 11476967587) (lf 11476967587)) (node (lf 8486430125394151096454) (lf 1035947767908483136) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 130857656139978) (lf 7453223280784909303834) (lf 130857656139978) (lf 130857656139978))) (node (node (lf 1695903) (lf 900822189115768890) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 900814488306450476) (lf 129205167055019) (lf 129205167055019)) (node (lf 7449747535) (lf 126459138850902) (lf 7449747535) (lf 7449747535)) (node (lf 1693419988264583272) (lf 8560145025396877279270) (lf 1693419988264583272) (lf 1693419988264583272))) (node (node (lf 47830836387863) (lf 7822194189957278826520) (lf 47830836387863) (lf 47830836387863)) (node (lf 3691421747) (lf 109956934729780) (lf 3691421747) (lf 3691421747)) (node (lf 991305) (lf 891813890416492552) (lf 991305) (lf 991305)) (node (lf 3260711) (lf 8560226109981379395658) (lf 3260711) (lf 3260711))) (node (node (lf 1286173) (lf 6863008536317934354460) (lf 1286173) (lf 1286173)) (node (lf 35738356244535) (lf 8486484158687564480566) (lf 35738356244535) (lf 35738356244535)) (node (lf 15504007331) (lf 828744804740546580) (lf 15504007331) (lf 15504007331)) (lf 3424597))) (node (node (node (lf 110511187370117) (lf 3489988619) (lf 110511187370117) (lf 110511187370117)) (node (lf 94569074278532) (lf 8053588008) (lf 94569074278532) (lf 94569074278532)) (node (lf 15638012103) (lf 954873080219074632) (lf 15638012103) (lf 15638012103)) (node (lf 16040943791) (lf 936849888300892192) (lf 16040943791) (lf 16040943791))) (node (node (lf 11879456909) (lf 8053587979) (lf 11879456909) (lf 11879456909)) (node (lf 59926403915789) (lf 918828887755554860) (lf 59926403915789) (lf 59926403915789)) (node (lf 16040845519) (lf 855768599447978010) (lf 16040845519) (lf 16040845519)) (node (lf 3449251) (lf 8560199070791429079082) (lf 3449251) (lf 3449251))) (node (node (lf 1253401) (lf 837753101628162072) (lf 1253401) (lf 1253401)) (node (lf 1387172460461588500) (lf 119852807929908) (lf 1387172460461588500) (lf 1387172460461588500)) (node (lf 120410684874907) (lf 5534689831825006821388) (lf 120410684874907) (lf 120410684874907)) (lf 3211569)) (node (node (lf 87971467575436) (lf 918820090991345692) (lf 87971467575436) (lf 87971467575436)) (node (lf 35738356162593) (lf 1026930678686089274) (lf 35738356162593) (lf 35738356162593)) (node (lf 108203214782563847118798886) (lf 7674611227969055965204) (lf 108203214782563847118798886) (lf 108203214782563847118798886)) (lf 3178857)))) (node (node (node (node (lf 1335429) (lf 3408249) (lf 1335429) (lf 1335429)) (node (lf 14966579355) (lf 8043735265026314502172) (lf 14966579355) (lf 14966579355)) (node (lf 15369609411) (lf 1053967669613379642) (lf 15369609411) (lf 15369609411)) (node (lf 9076843046387410583718) (lf 8559982887014198624278) (lf 9076843046387410583718) (lf 9076843046387410583718))) (node (node (lf 112710479126669) (lf 125355868651531) (lf 112710479126669) (lf 112710479126669)) (node (lf 1035927981061849222) (lf 8053768232) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 129206509478091) (lf 981896874993303628) (lf 129206509478091) (lf 129206509478091)) (node (lf 974947) (lf 8781397866791225835556) (lf 974947) (lf 974947))) (node (node (lf 12013756563) (lf 1053958870097805396) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 125355869274156) (lf 4228243499) (lf 4228243499)) (node (lf 14698569875) (lf 6051252706886319079432) (lf 14698569875) (lf 14698569875)) (node (lf 3227925) (lf 1071961177267748926) (lf 3227925) (lf 3227925))) (node (node (lf 101715631349897) (lf 125354526818328) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802505322647) (lf 837769594302578742) (lf 135802505322647) (lf 135802505322647)) (node (lf 6376054815) (lf 828747003226963980) (lf 6376054815) (lf 6376054815)) (lf 3522875))) (node (node (node (lf 9463472261) (lf 3383707) (lf 9463472261) (lf 9463472261)) (node (lf 88521290514584) (lf 837764092583575592) (lf 88521290514584) (lf 88521290514584)) (node (lf 1026937276964814980) (lf 1053954470104891456) (lf 1026937276964814980) (lf 1026937276964814980)) (node (lf 1925227) (lf 1044936278686892054) (lf 1925227) (lf 1925227))) (node (node (lf 385055) (lf 837769595309211702) (lf 385055) (lf 385055)) (node (lf 58826892337187) (lf 94566053478444) (lf 58826892337187) (lf 58826892337187)) (node (lf 12249124504285802504266) (lf 116556286312532) (lf 12249124504285802504266) (lf 12249124504285802504266)) (node (lf 958517) (lf 8781695104366632828964) (lf 958517) (lf 958517))) (node (node (lf 117108257235091) (lf 7379400274593406222360) (lf 117108257235091) (lf 117108257235091)) (node (lf 1450033) (lf 125356808290356) (lf 1450033) (lf 1450033)) (node (lf 5839167513) (lf 6494001586253917896712) (lf 5839167513) (lf 5839167513)) (node (lf 3473693) (lf 8560199081786545356862) (lf 3473693) (lf 3473693))) (node (node (lf 120407194837147) (lf 7822194192156302082076) (lf 120407194837147) (lf 120407194837147)) (node (lf 1414164371814629402) (lf 1026932877440942134) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 761937) (lf 7305676342096147333132) (lf 761937) (lf 761937)) (lf 3342663))) (node (node (node (lf 1368199) (lf 900805696441352220) (lf 1368199) (lf 1368199)) (node (lf 12013854883) (lf 125356539822120) (lf 12013854883) (lf 12013854883)) (node (lf 1646665) (lf 15301804096) (lf 1646665) (lf 1646665)) (node (lf 1071985919098699946) (lf 999900282681540634) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1140957193) (lf 102260353220619) (lf 1140957193) (lf 1140957193)) (node (lf 1053944579064430763) (lf 1035922479140831276) (lf 1053944579064430763) (lf 1053944579064430763)) (node (lf 6375989319) (lf 128650914381910) (lf 6375989319) (lf 6375989319)) (node (lf 7449862207) (lf 8560199068592405823526) (lf 7449862207) (lf 7449862207))) (node (node (lf 84023517546404981246148614) (lf 83567179104280) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3959873587) (lf 954875276826345524) (lf 3959873587) (lf 3959873587)) (node (lf 1794139) (lf 1071957875511640072) (lf 1794139) (lf 1794139)) (node (lf 3457321) (lf 8781695128555888640080) (lf 3457321) (lf 3457321))) (node (node (lf 18143888187405) (lf 7822239228152575868956) (lf 18143888187405) (lf 18143888187405)) (node (lf 4362592287) (lf 1053942376416755766) (lf 4362592287) (lf 4362592287)) (node (lf 15369789605) (lf 7453178241490100633620) (lf 15369789605) (lf 15369789605)) (lf 3391835))) (node (node (node (lf 900799099506311300) (lf 109960223064104) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 1026915284114751620) (lf 125357747929128) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 128106595147913) (lf 1053952271081717832) (lf 128106595147913) (lf 128106595147913)) (node (lf 1076488969238724782) (lf 8191210140623480274976) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 14026940553) (lf 981894678989979720) (lf 14026940553) (lf 14026940553)) (node (lf 11068532859376786243596) (lf 954857684774584364) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 12396576851988690042896) (lf 6493884492663606050824) (lf 12396576851988690042896) (lf 12396576851988690042896)) (node (lf 3211529) (lf 891813893100847152) (lf 3211529) (lf 3211529))) (node (node (lf 18143619768329) (lf 83570937298968) (lf 18143619768329) (lf 18143619768329)) (node (lf 11437512784544503578662) (lf 125358956036148) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 120410617757850) (lf 6124985642184786214924) (lf 120410617757850) (lf 120410617757850)) (lf 3326257)) (node (node (lf 2214846491) (lf 1053928081825726492) (lf 2214846491) (lf 2214846491)) (node (lf 175926222913568) (lf 8043699252721969889338) (lf 175926222913568) (lf 175926222913568)) (node (lf 135805726957799) (lf 855785094202769428) (lf 135805726957799) (lf 135805726957799)) (lf 3342697))))) (node (node (node (node (node (lf 286725) (lf 3162479) (lf 286725) (lf 286725)) (node (lf 4228112411) (lf 8043681221830785957916) (lf 4228112411) (lf 4228112411)) (node (lf 1728707) (lf 1026937275755954234) (lf 1728707) (lf 1728707)) (node (lf 128108608413863) (lf 7674701299961603538964) (lf 128108608413863) (lf 128108608413863))) (node (node (lf 352267) (lf 8053391371) (lf 352267) (lf 352267)) (node (lf 56628540203047) (lf 112155958018088) (lf 56628540203047) (lf 56628540203047)) (node (lf 1044949476249747592) (lf 1053967670552903752) (lf 1044949476249747592) (lf 1044949476249747592)) (node (lf 1958065) (lf 8560199065293870940192) (lf 1958065) (lf 1958065))) (node (node (lf 1204243) (lf 954875280248963148) (lf 1204243) (lf 1204243)) (node (lf 96768634470564) (lf 954857687056285740) (lf 96768634470564) (lf 96768634470564)) (node (lf 114912724066449) (lf 828743704423596040) (lf 114912724066449) (lf 114912724066449)) (node (lf 3178765) (lf 8560145030894435418160) (lf 3178765) (lf 3178765))) (node (node (lf 1677893641) (lf 1026930676404387864) (lf 1677893641) (lf 1677893641)) (node (lf 105015777091751) (lf 128658162139188) (lf 105015777091751) (lf 105015777091751)) (node (lf 6241869853) (lf 7305577262904345001996) (lf 6241869853) (lf 6241869853)) (lf 3506485))) (node (node (node (lf 1335443) (lf 3539321) (lf 1335443) (lf 1335443)) (node (lf 1318945) (lf 125354795253788) (lf 1318945) (lf 1318945)) (node (lf 15369674953) (lf 954873077803057216) (lf 15369674953) (lf 15369674953)) (node (lf 66527500754985) (lf 8560009908611962896406) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 112711552966797) (lf 9060220980) (lf 112711552966797) (lf 112711552966797)) (node (lf 57727112241189) (lf 126459138850856) (lf 57727112241189) (lf 57727112241189)) (node (lf 129207314800843) (lf 8486484170782192386124) (lf 129207314800843) (lf 129207314800843)) (node (lf 679987) (lf 7305703376888051138596) (lf 679987) (lf 679987))) (node (node (lf 46731190509587) (lf 126450683002891) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 900819985864507444) (lf 11879702699) (lf 11879702699)) (node (lf 12544308438262509879316) (lf 7674566185375712411656) (lf 12544308438262509879316) (lf 12544308438262509879316)) (node (lf 3293463) (lf 936859785516154954) (lf 3293463) (lf 3293463))) (node (node (lf 828750302635278472) (lf 1053925883742339096) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 9076626847213796245654) (lf 125356539904054) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 6376054863) (lf 828750301761896460) (lf 6376054863) (lf 6376054863)) (lf 3375425))) (node (node (node (lf 11074117765) (lf 83571943735320) (lf 11074117765) (lf 11074117765)) (node (lf 2617548835) (lf 94566053412904) (lf 2617548835) (lf 2617548835)) (node (lf 98531217785703672605851654) (lf 1053958868151468096) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 13355938164705535475754) (lf 8560226081394077073430) (lf 13355938164705535475754) (lf 13355938164705535475754))) (node (node (lf 1302673) (lf 900819985864507403) (lf 1302673) (lf 1302673)) (node (lf 90068884532267569981440010) (lf 819749698234925100) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 13758980237) (lf 1035953272848695380) (lf 13758980237) (lf 13758980237)) (node (lf 8121147447) (lf 855785095410728998) (lf 8121147447) (lf 8121147447))) (node (node (lf 702645114753925252) (lf 8633778871607937433624) (lf 702645114753925252) (lf 702645114753925252)) (node (lf 11215841098488869093392) (lf 5771886644) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 5839069209) (lf 8560036922513145774088) (lf 5839069209) (lf 5839069209)) (node (lf 3244321) (lf 8781560015069509140550) (lf 3244321) (lf 3244321))) (node (node (lf 120407194820755) (lf 900805692213329948) (lf 120407194820755) (lf 120407194820755)) (node (lf 105015911211163) (lf 1026937275487518774) (lf 105015911211163) (lf 105015911211163)) (node (lf 7181492323) (lf 891813890684928012) (lf 7181492323) (lf 7181492323)) (lf 3391821))) (node (node (node (lf 40134926016521) (lf 125354794778631) (lf 40134926016521) (lf 40134926016521)) (node (lf 1351717) (lf 102260353220648) (lf 1351717) (lf 1351717)) (node (lf 4899528713) (lf 8043699260418551283784) (lf 4899528713) (lf 4899528713)) (node (lf 7449960551) (lf 6494001599448057430048) (lf 7449960551) (lf 7449960551))) (node (node (lf 3288473609) (lf 102263642062906) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131661) (lf 900814489246040108) (lf 26941055131661) (lf 26941055131661)) (node (lf 14966989007) (lf 1053962167626055770) (lf 14966989007) (lf 14966989007)) (node (lf 3187075) (lf 8781650069469870669862) (lf 3187075) (lf 3187075))) (node (node (lf 100615985504407) (lf 7822239225953552613400) (lf 100615985504407) (lf 100615985504407)) (node (lf 12550824099) (lf 112158239719476) (lf 12550824099) (lf 12550824099)) (node (lf 12765570287955625000986) (lf 8191246156226359771144) (lf 12765570287955625000986) (lf 12765570287955625000986)) (lf 3309867)) (node (node (lf 10478164982626875768844) (lf 837755296893321244) (lf 10478164982626875768844) (lf 10478164982626875768844)) (node (lf 105015911309471) (lf 981886979388473402) (lf 105015911309471) (lf 105015911309471)) (node (lf 61029942616135) (lf 8191075026037589147668) (lf 61029942616135) (lf 61029942616135)) (lf 3318163)))) (node (node (node (node (lf 548875) (lf 3342703) (lf 548875) (lf 548875)) (node (lf 6375858207) (lf 7822338307344378200092) (lf 6375858207) (lf 6375858207)) (node (lf 15235342531) (lf 125356808519738) (lf 15235342531) (lf 15235342531)) (node (lf 135805726941383) (lf 8560226080294565445652) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 42334217805837) (lf 900814492534374444) (lf 42334217805837) (lf 42334217805837)) (node (lf 88859811120685952419553286) (lf 116554004594728) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 58829979623499) (lf 1053952272021405768) (lf 58829979623499) (lf 58829979623499)) (node (lf 15638077617) (lf 8781695102167609573408) (lf 15638077617) (lf 15638077617))) (node (node (lf 10134659219) (lf 112159246712908) (lf 10134659219) (lf 10134659219)) (node (lf 96768634421388) (lf 1053936877918928940) (lf 96768634421388) (lf 96768634421388)) (node (lf 1728595) (lf 6124994647185017716744) (lf 1728595) (lf 1728595)) (node (lf 3162383) (lf 8191291214212866113584) (lf 3162383) (lf 3162383))) (node (node (lf 101715094462613) (lf 7822338305145354944536) (lf 101715094462613) (lf 101715094462613)) (node (lf 135802102669479) (lf 7379535399074901999670) (lf 135802102669479) (lf 135802102669479)) (node (lf 6241820749) (lf 8559955859918876213260) (lf 6241820749) (lf 6241820749)) (lf 3424567))) (node (node (node (lf 1089541) (lf 3391869) (lf 1089541) (lf 1089541)) (node (lf 4362346525) (lf 981870488727535644) (lf 4362346525) (lf 4362346525)) (node (lf 14295867525) (lf 1053952271081603136) (lf 14295867525) (lf 14295867525)) (node (lf 1621353597059530792) (lf 828753600967917590) (lf 1621353597059530792) (lf 1621353597059530792))) (node (node (lf 918828892453707908) (lf 5771788299) (lf 918828892453707908) (lf 918828892453707908)) (node (lf 26940786647049) (lf 94562295382060) (lf 26940786647049) (lf 26940786647049)) (node (lf 1053962173398221003) (lf 125358016757836) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 2023603) (lf 909828290805055524) (lf 2023603) (lf 2023603))) (node (node (lf 29139004465157) (lf 119854821228555) (lf 29139004465157) (lf 29139004465157)) (node (lf 11745452199) (lf 125356539822132) (lf 11745452199) (lf 11745452199)) (node (lf 6376054807) (lf 828752500516749320) (lf 6376054807) (lf 6376054807)) (node (lf 3244315) (lf 1044949475108126800) (lf 3244315) (lf 3244315))) (node (node (lf 50029859676187) (lf 900805692213231644) (lf 50029859676187) (lf 50029859676187)) (node (lf 1515702) (lf 7822320307239519846454) (lf 1515702) (lf 1515702)) (node (lf 122610177917086) (lf 828752500785184780) (lf 122610177917086) (lf 122610177917086)) (lf 3522881))) (node (node (node (lf 1351813) (lf 83571944112152) (lf 1351813) (lf 1351813)) (node (lf 3422871587) (lf 119852807651368) (lf 3422871587) (lf 3422871587)) (node (lf 127007083520195) (lf 128649974693952) (lf 127007083520195) (lf 127007083520195)) (node (lf 131407411962059) (lf 7453205266386399789082) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 1433735) (lf 125356539822091) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 1026922981165056044) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1053958869091172436) (lf 5436465227) (lf 5436465227)) (node (lf 16577781943) (lf 999900283486847014) (lf 16577781943) (lf 16577781943))) (node (node (lf 954848893111279748) (lf 83568655400984) (lf 954848893111279748) (lf 954848893111279748)) (node (lf 11879686289) (lf 8053588020) (lf 11879686289) (lf 11879686289)) (node (lf 696345) (lf 7674638242969750470664) (lf 696345) (lf 696345)) (node (lf 3162407) (lf 8560289158177139441734) (lf 3162407) (lf 3162407))) (node (node (lf 981871590655615122) (lf 125354794975260) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 102816283967642) (lf 1053942375477067830) (lf 102816283967642) (lf 102816283967642)) (node (lf 15369789603) (lf 8560226075896518934540) (lf 15369789603) (lf 15369789603)) (lf 3211601))) (node (node (node (lf 79791760605864921497911300) (lf 85769960259595) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 10773096719422698307588) (lf 5771886632) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 57729796874249) (lf 1026937276695478344) (lf 57729796874249) (lf 57729796874249)) (node (lf 13503516619794991923246) (lf 8560081971703559094304) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 5436219409) (lf 15301926976) (lf 5436219409) (lf 5436219409)) (node (lf 26941055082509) (lf 8633977040986658373676) (lf 26941055082509) (lf 26941055082509)) (node (lf 16040714443) (lf 666609718516678668) (lf 16040714443) (lf 16040714443)) (node (lf 3260675) (lf 999900283755282474) (lf 3260675) (lf 3260675))) (node (node (lf 819738705199775878) (lf 7822257240352062128152) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 1387172460461703204) (lf 1035944469373550644) (lf 1387172460461703204) (lf 1387172460461703204)) (node (lf 122610245066955) (lf 8560226073697495678984) (lf 122610245066955) (lf 122610245066955)) (lf 3457325)) (node (node (lf 88521223348365) (lf 8043618171436002656284) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015844126878) (lf 7527172404258653405242) (lf 105015844126878) (lf 105015844126878)) (node (lf 56631493189671) (lf 828753600833699860) (lf 56631493189671) (lf 56631493189671)) (lf 3359079)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424627) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 14966595743) (lf 8633995046589074866204) (lf 14966595743) (lf 14966595743)) (node (lf 14295834819) (lf 8634058113476532584506) (lf 14295834819) (lf 14295834819)) (node (lf 9076870068535266394310) (lf 7010456384819777716246) (lf 9076870068535266394310) (lf 9076870068535266394310))) (node (node (lf 81000834017453136196747268) (lf 94563771711499) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 127005875364007) (lf 116556286296104) (lf 127005875364007) (lf 127005875364007)) (node (lf 99740291233317385788735498) (lf 8486457149184428113996) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 958563) (lf 7674593222366639472676) (lf 958563) (lf 958563))) (node (node (lf 10403111059) (lf 125358553751636) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 8634058105779951190060) (lf 4228259887) (lf 4228259887)) (node (lf 14295916739) (lf 8559964864919107715080) (lf 14295916739) (lf 14295916739)) (node (lf 3293455) (lf 936853188446388286) (lf 3293455) (lf 3293455))) (node (node (lf 88520954912905) (lf 1026937273474252824) (lf 88520954912905) (lf 88520954912905)) (node (lf 100617327796375) (lf 1026922981836144694) (lf 100617327796375) (lf 100617327796375)) (node (lf 6376087639) (lf 6051225687487578062860) (lf 6376087639) (lf 6376087639)) (lf 3440955))) (node (node (node (lf 1409392645) (lf 3506557) (lf 1409392645) (lf 1409392645)) (node (lf 88521223381137) (lf 1035913684256079900) (lf 88521223381137) (lf 88521223381137)) (node (lf 954875284611940484) (lf 981896874993221696) (lf 954875284611940484) (lf 954875284611940484)) (node (lf 15638257865) (lf 855785094336987158) (lf 15638257865) (lf 15638257865))) (node (node (lf 253963) (lf 126452897726516) (lf 253963) (lf 253963)) (node (lf 10920940892388331929636) (lf 125355868717100) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 59928820162635) (lf 125358553350228) (lf 59928820162635) (lf 59928820162635)) (node (lf 135255098540210) (lf 7674737337554715590692) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 83418980732527781374738436) (lf 126451891093515) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 954865381221548084) (lf 16040452263) (lf 16040452263)) (node (lf 712789) (lf 8560027915313891016712) (lf 712789) (lf 712789)) (node (lf 3375389) (lf 1071984267011932264) (lf 3375389) (lf 3375389))) (node (node (lf 85232590957989897410068490) (lf 1053928081825529884) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 1531963) (lf 7822338321638029361206) (lf 1531963) (lf 1531963)) (node (lf 778321) (lf 6494001588452941152268) (lf 778321) (lf 778321)) (lf 3227975))) (node (node (node (lf 581639) (lf 85765396856843) (lf 581639) (lf 581639)) (node (lf 12013838499) (lf 918834384642424872) (lf 12013838499) (lf 12013838499)) (node (lf 1035937878814244998) (lf 1053962166686400576) (lf 1035937878814244998) (lf 1035937878814244998)) (node (lf 130857656139946) (lf 828753601236353050) (lf 130857656139946) (lf 130857656139946))) (node (node (lf 1695919) (lf 918836583665713163) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 94563771875372) (lf 129205167022243) (lf 129205167022243)) (node (lf 5302214727) (lf 128658162139222) (lf 5302214727) (lf 5302214727)) (node (lf 958573) (lf 7453376409769309945894) (lf 958573) (lf 958573))) (node (node (lf 47832447000599) (lf 774702704563159064) (lf 47832447000599) (lf 47832447000599)) (node (lf 3959857203) (lf 125357747929140) (lf 3959857203) (lf 3959857203)) (node (lf 598041) (lf 936849886690279432) (lf 598041) (lf 598041)) (node (lf 3309863) (lf 8560289160376162697290) (lf 3309863) (lf 3309863))) (node (node (lf 18143888236565) (lf 819740898383806492) (lf 18143888236565) (lf 18143888236565)) (node (lf 4362592315) (lf 1035953270835429430) (lf 4362592315) (lf 4362592315)) (node (lf 15772442819) (lf 7674521155976508391444) (lf 15772442819) (lf 15772442819)) (lf 3490133))) (node (node (node (lf 110511187435657) (lf 100059182333963) (lf 110511187435657) (lf 110511187435657)) (node (lf 125355869642914) (lf 918844280247222312) (lf 125355869642914) (lf 125355869642914)) (node (lf 13490512009) (lf 981894675970048072) (lf 13490512009) (lf 13490512009)) (node (lf 16040911055) (lf 999900283084193824) (lf 16040911055) (lf 16040911055))) (node (node (lf 14026940557) (lf 918844284206678088) (lf 14026940557) (lf 14026940557)) (node (lf 11068262641749675245580) (lf 8043699245025388494892) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 8781650092566125297862) (lf 101166210785318) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 3547567) (lf 8560226092389193351210) (lf 3547567) (lf 3547567))) (node (node (lf 18143619768341) (lf 900803493190172696) (lf 18143619768341) (lf 18143619768341)) (node (lf 1499191) (lf 15301525556) (lf 1499191) (lf 1499191)) (node (lf 122060489244874) (lf 5682263784414951669772) (lf 122060489244874) (lf 122060489244874)) (lf 3244337)) (node (node (lf 86321998758028) (lf 954848888547180572) (lf 86321998758028) (lf 86321998758028)) (node (lf 175926223028272) (lf 8486403096093294919738) (lf 175926223028272) (lf 175926223028272)) (node (lf 131407277777123) (lf 8560054943508725055508) (lf 131407277777123) (lf 131407277777123)) (lf 3211625)))) (node (node (node (node (lf 1597573) (lf 3424633) (lf 1597573) (lf 1597573)) (node (lf 12819095703) (lf 1026937273742688284) (lf 12819095703) (lf 12819095703)) (node (lf 15369674947) (lf 125356808798266) (lf 15369674947) (lf 15369674947)) (node (lf 9076870068535266164902) (lf 828750302432985110) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 112711552868493) (lf 94566053412875) (lf 112711552868493) (lf 112711552868493)) (node (lf 1035927981531652230) (lf 125358956036136) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 120410282221763) (lf 125358016479308) (lf 120410282221763) (lf 120410282221763)) (node (lf 974931) (lf 828755800930730020) (lf 974931) (lf 974931))) (node (node (lf 14161240211) (lf 116557293224020) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 1035922480349102124) (lf 7449468971) (lf 7449468971)) (node (lf 981901281160872082) (lf 6125039683181291503624) (lf 981901281160872082) (lf 981901281160872082)) (node (lf 3162391) (lf 936857586492899398) (lf 3162391) (lf 3162391))) (node (node (lf 6789122479188201341064) (lf 1053925882802651160) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 135801968320663) (lf 900819985864589366) (lf 135801968320663) (lf 135801968320663)) (node (lf 778319) (lf 7305604284502109274124) (lf 778319) (lf 778319)) (lf 3244351))) (node (node (node (lf 10000343173) (lf 3408255) (lf 10000343173) (lf 10000343173)) (node (lf 88521290514576) (lf 900814488306286632) (lf 88521290514576) (lf 88521290514576)) (node (lf 1026937276964864132) (lf 112158239719488) (lf 1026937276964864132) (lf 1026937276964864132)) (node (lf 61030211084363) (lf 1071957876451164182) (lf 61030211084363) (lf 61030211084363))) (node (node (lf 647199) (lf 837769590141796363) (lf 647199) (lf 647199)) (node (lf 58827831877675) (lf 7379517379178834346028) (lf 58827831877675) (lf 58827831877675)) (node (lf 12249124504285601153036) (lf 1026940576035717204) (lf 12249124504285601153036) (lf 12249124504285601153036)) (node (lf 2023543) (lf 828755801064947750) (lf 2023543) (lf 2023543))) (node (node (lf 117108525670547) (lf 7526974227183351070744) (lf 117108525670547) (lf 117108525670547)) (node (lf 35737416605737) (lf 1035930175722176564) (lf 35737416605737) (lf 35737416605737)) (node (lf 712777) (lf 828753600028393480) (lf 712777) (lf 712777)) (node (lf 3490077) (lf 8191291221909447508030) (lf 3490077) (lf 3490077))) (node (node (lf 102814874558611) (lf 774704903586414620) (lf 102814874558611) (lf 102814874558611)) (node (lf 1414164371814563866) (lf 8633995060882726027318) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 761889) (lf 7453250294686092181516) (lf 761889) (lf 761889)) (lf 3162443))) (node (node (node (lf 1630343) (lf 918820090991050763) (lf 1630343) (lf 1630343)) (node (lf 15235080355) (lf 100063611633704) (lf 15235080355) (lf 15235080355)) (node (lf 5436416071) (lf 126451891093568) (lf 5436416071) (lf 5436416071)) (node (lf 7315742797) (lf 1044936278955327514) (lf 7315742797) (lf 7315742797))) (node (node (lf 2214731789) (lf 981886979388424203) (lf 2214731789) (lf 2214731789)) (node (lf 1053944578930204834) (lf 1053936877918748716) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 7449731143) (lf 1035953273251348570) (lf 7449731143) (lf 7449731143)) (node (lf 210014640652382) (lf 8781559997477323096102) (lf 210014640652382) (lf 210014640652382))) (node (node (lf 84023517546408279848181766) (lf 954846689523826712) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405331) (lf 112155958018100) (lf 3691405331) (lf 3691405331)) (node (lf 51133398212635) (lf 7305766411889671651336) (lf 51133398212635) (lf 51133398212635)) (node (lf 3162411) (lf 8781695136252470034526) (lf 3162411) (lf 3162411))) (node (node (lf 51129505521677) (lf 819740899860201500) (lf 51129505521677) (lf 51129505521677)) (node (lf 4228341815) (lf 900822184887844922) (lf 4228341815) (lf 4228341815)) (node (lf 15638241445) (lf 7674539170375017906196) (lf 15638241445) (lf 15638241445)) (lf 3440987))) (node (node (node (lf 900803497552822404) (lf 112155286634507) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 125355869642884) (lf 1035937872303685672) (lf 125355869642884) (lf 125355869642884)) (node (lf 15638077641) (lf 109959216545864) (lf 15638077641) (lf 15638077641)) (node (lf 1958121) (lf 8560145022098342395936) (lf 1958121) (lf 1958121))) (node (node (lf 11879587985) (lf 125357748445256) (lf 11879587985) (lf 11879587985)) (node (lf 97318390292645) (lf 8043735273822407524396) (lf 97318390292645) (lf 97318390292645)) (node (lf 114912858317001) (lf 8190984947447971807240) (lf 114912858317001) (lf 114912858317001)) (node (lf 3227913) (lf 936849889374634032) (lf 3227913) (lf 3227913))) (node (node (lf 2214797335) (lf 7527172385566955733016) (lf 2214797335) (lf 2214797335)) (node (lf 11437512784544503578646) (lf 1035947767908483124) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 999919527894007962) (lf 6272559594774731063308) (lf 999919527894007962) (lf 999919527894007962)) (lf 3375413)) (node (node (lf 2214846487) (lf 85769960554524) (lf 2214846487) (lf 2214846487)) (node (lf 1597507) (lf 1026932877709377594) (lf 1597507) (lf 1597507)) (node (lf 131407277777095) (lf 936849887495585812) (lf 131407277777095) (lf 131407277777095)) (lf 3359083))))))
set_option maxRecDepth 524288 in
private def p39016 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x435a86cc3792041435e08690d586f2418a866d0cd096542fe07384d7217d4346267805108024342869c05121a3118c22350cf81ce13742f590bea197432c06150cd804a036280dd01b0185432e389906700dd1c6638c80c2a19301440be815aa18f18cc13d50c58c86125a861c3770531430683387d0a17f0ad423486ed80a21bb285ec70f018509fe13f828a902b20c440a86a894a70f5c52950bb80a20a9401a806aa173419c3bb50b78992143285ac17d01ca0aa418a9020a1670fd41a5502180a2412c3f38757051200440039020a09701443818727209540e681c828e8f43202c3d050b1a0821cba3b3c7e70ecd05be02d816ea15f095418547bd8f4a1ef2856c7e70e6542ae02383032153095413a47118e22030a853c0f506a140ce1299032a14b06641da50a380a20374048806d2143419c385509f821a0562160c3b9058142762c085130b2e159a805c05d2015426e10d909986560fba84bc0870581425683f82b70eba208a83fc6b920fd424e08881f8a1230cfc1fe508f87ae0fda846c83f0f2b20c43ca508b90161d92386c7d30f4a1c32229c05f09ca100c229508981ea0c141a8504f81ea0c148275087903e1eaa842c3290531420e36a86db103a20c4417475d90221d72823c0c7019a411a840c05b021e05ba805c329201541fe36086d4a0fb20fc3eec8310fb93fae36386d506fa0aac1fb47939fd61e4a40fc821103d1c5e38b80c2a0f71af41ab8370a0f30fdc7f8cff10f2541de365859b0dc541d61ab836ea0e7086c1f9500f81e6403a41dc83d10763ffa838c0f9032201e2837c4e901b141b627a85ae8de703c4379506b84a609d2830c6bd06ae4182812c2c30ec3030c81287608ebf20a43af5069849a17cc148475390321d4a833c8190dfd41960be8232a0c7014c061903f02c141861b78fdd0779417e41e8792a0bb040412050498ec241241a3470990561c2282dd013068d3dfe35486db1efe204a37cc6f90dc5416635c86f91ffd413e02380a8a07b20ac3b05039a07a1d4a3a7c055209d1bce01e80a88de31ef406186f30e311b9e3a787570dce1bc437d87bb2071415e38980c28ddb030c38787130dce1bb437d87b7207340e4037505590321eda829c7570fce1eea828c77b068d413e126828aa09b1004299844ca09701ac00281589f3301047cc504990561dd2823c03f00f1411627180d8a08740fc061503ba076030a820c8190e4540fe391903d90321c4a81dc7151f5a05623bdc6f10ef540e60048446a01f07bc807471f90521c7a81bc053006a03940be903580d6404606190110df540ce19a805d070e0a62818c80b0e6140be2398438a03b40743a7502d840a0562815c8290e9d40a602c80788e5b20ac396502784aa0b823d9c8290f6540964158710a037406c38b5023818e0d42392c72510161d52810c15900d6407e38f901d90521bea38dc82b0e35406e14490198de21d5a80bc83f100320c4400427f8eae030c378871684ef09dc00e827ea02b0934144501381861dcc808c8290e1d403e02280a8a01b017419a900b84a60a6203fc05900fd402602f840308ad401e00f802b04e93e3e0218f8ea00b1b247bac6e10df320ec37c882d905a1b6a1f6c6c11ee90fae1f680d307d51e4606a83ee8def1bdc3c84fdd9fba1e4a801c25d04be1ada800c1b103c13ffe36086e29fab3f543c94ffd903a1e0641887808deb207c37a87ab07ed3fee19e83f68f9b1b9c3e684fc9ff3040411f4ff784460fbc06b85b08fd31b6c2e187e9105d3fd63d683f89fe73e9c0164ff18df21e9a7f7c6cd0dc53fb611883f89fd71be43d383f89fd30fe41bf8fe78f4e1e2e41e878a8fd320c43f44fe5845e0fe27f1c2371fc3050c0f947838f060fe437a87aa9fbf20ec7eec83d0efd3f6e1b88fa98db63ea43c14817902e1aa23eac8210fa91f6e3ed883d0e6d3f663f187ed0f353f5e41e87da9fab20f440d4fd381fe0d427e8c3cb079a0d9c16d4fcf8e763f3641087829f970cc416c4fc9865e0b6a7e3c6cd07b20df27e2c01b005210da7e1c25704aa0f3a7e0c3cb079e09547dfc33105b53ef602c80fb00f13e462058f909f7713ac20584b29acb35a46b784651ac93ee61a38fb78e9e20a43b94fb5818e032c2d54fb389e208842d54d6988d6117c6b44fb180be114a000c009000a0004268845f0a6211140ad8faf8f723eb640587248c0711542fcc5f90c061ada7d5c0d100593ea641088329f4f095c12c86b69f4b017c27584529f4713b42594fa189ea03627cfc1150a3d3e7610b85aa9f3700a40a642438b32170a11dc0f90426064411d419d81f201640ce8078847b090c063823c9f330164242807c9f2f034c11f4f9580b203ec03e4f9380b2120c03e4f9189d612aa11cc21704713e2e2028f8a8b5b139402f8473080611522d4c5ad01aa16a27c7c05901fa120403e4f8d842e139c2d7407b80b203f4240807a9f17130c7c4c4e309553e1e272847b08a53e1636d83f7105e20c43d44f838b0a123c32f85651f031b6c3ed8f7f907a20b27bec2f91ef71b6c3b7881110693de63098f689eef16042b34f758daa1b8440d8f73907a20ea7b8c11f039d3dbe35886ad0c3a185c19b82989edb145c28c802c9ed70d741ea83ba9ed3096c19782a09ecf16042cb85130ac93d962a0855518513d8e2a0855517613d86628853f1861) (ReplayFast.packedGroup 6 0x462e0e681d1023e15da80dc08500aa0c84103901aa237176488d51898aba16aa8c3c4e70b61103e304860f0d6d1036207840d0d6d1d86043831d07721d828c2d03d058d460e80e828aa13f0de484f87250511460687d8436a2ff0cac7e9517d9f8609ea8bdc24721764074144517988ea11528bbc05b043e0362850d0a1012545d68b483eea24f0c6c126808700aa415c38b87530ece449a8b9c1952219441602d9104a2e30c7c82b516f81ae14328b6c55d036d45ae1dc8207036545a61f8916786c20f3a8b2c32b044643d27d0c2231f41458e33980d8a2c3043c0b9515f809e10da3a2c7090e89457687d843aa2b71f2425e5159873a0e5435b515789e2116a8aac3150bd219ba7d0c3391f411c762e5865a8e171c743855153880645462788fb0a29f0d5c1dd514d8bba1ada1f4c37707d1452e2728fb0a2930dbc3c087a907ed451e23a8fb0802f056c7d68016a28b1394286514388063ec28a0c7ed0e321bec3de806f0012111289fd061026944f618a85e91f733ee4145513b8a660582824c0ef209144e6201845aa1f31d4c87c51278512449c16351378ef60d2a89ac5e308b544ce2798458a2630104814512f867244b627980d8a2570ce41f7504986264122894c71f2059449e1bb9125876e0fa2891c0f7099202b2885c6db220f1ebc1fc50fb8812101c35b50f98412134c82b50e980d6407c81650d789aa13f2869c33907e1433e3c5877ea1930c4c17282492093412416150c58b0a201a85fc0f9032e42f601f9028a16b040428650b38f9620ca1d4c17d20590e861d086af0751414e82984468e27017438945a5841e169213fc05504fd40e602a90388c07017c3014f9b809a3e6a851c089217d41a618a90ce8de3135c37846e780ae1b9a81bc1ff206d1cc618e87308583021c160504d862e42ca6b4c0892189359604490e8907b0c8486b483980ae41a241bc4d9209920d604190a29063188c6b2482f9eca3d82415c1ff22151c5602c87149053017c87d482180be43e240cc1ff2191205e0ff90b490231344869480f88da35a2037c05100dd01ae028806a80e30144038406d80a201b2039c05100e506ce04281b28513015414440978106025a161c087058506d604281b4836f02140db444980ae1122223c057088d0246041809089270224249444580ae1112226c0570899112e02b844a851b0154146429180aa0a42145c05505150a3e02a828e82c3014c0b0415b80a6056a0aec05302b9057e029815e82b3014c0ac44918112124224ac0890929024e0418092812b020c04a43738d7a0dca1b8c6bd06e10dd635e83748a4f1aec293436f8d7a0dba163c087058d125e04484968dab1ae436a42c5810e0b1203cc05b00f120360c991069017208440b47f190421fc23c7c8210f1d201e418882e8f8f20c43e3476b90621daa39cc8310e711bae40c86ea8ff320643fc471d90321c723f6c82921791efe41488068f6320a43df47af8f621eba3cec7b10f391e263d887888ee31ec43b847418f621d023f5c7ed0fd51f8e3f687e28faf1fb43eb47cb8fda1f2a39fc7ed0e7d201640888048fe720443f947c990221f22354c83d0d511ffe41e87fe8fdf20f43f747a58f4a203a3fec7a50ff91f4e3d287d28fcf1f9c40647fb8fce1fea3a6c7e70e991d2640587488dd320ac374474b90561d2a36dc8390db520ce41b86da905f20bc36d4813906a1b6a377c8330db51aa640986a8802f1bbc00b46eb8dd6005a374c6e9002d44861dc8207063a0f8a80ac055202940b608680532059447e078803d205143ae27290eaa10b017484250758d7a41d2838c05920e13e1e02f8f869ef301747bc429980ba0a62150c05d05410a7602e829c8537017414d429f80ba0a7a22ac05f08a905ae02d816a82e7016c0b9408180b202020b6c05b02d901f602c807c88af017c22b445980be11627d2c40b1f493e560208f949f3303f47cc4f6980ba3da2840c05b007a41c20c7c18f210144761718274a237175c016476f90221dba37fc6ff10321ddc8595119855242ca0b8c05b02e1445e02d8213032205aa88ac31701d60fd41a24731810e081c1dc87310365444e1518346a13f081c02a8379213d44461fa83488b4b168c2d2906288b7017c22d50ada0821e7a398c731058d422e10b85b08e63422c39847a38fce1e8a3abd0ad0ead443e2cd8b088f8b1e943e2510d80823ef203cc03f00f11cae414872a8073020c07082ef00720242885c10902ee0562884c21d21e9441e02e8213071a05aa882c21301b1440e015843ca203094c13d50ff82ca04823b0c761058d01ee021807a9eff0ccc33e456380b2010403e455f8ac6157c7bf47158c6e01f2061c715018543f6020819ca1f711f403e50f9820643de27280d8a1eb040c861c4e701b1279e4ea83d913cd1c8e0c8805b02da006c8384079831a01e2389c0510186014438988190e46430c0ac50f385c60d1a878c3f5046543be04390628f9b1ecc37d470f81861f3438746f180a2022437890d0a1db1cb43da50eb80ba11e43038458a1d310048625039a072030a80ac31b2029439e08190e2a1cb1ed43e0c82b0f81438e19380d8a1c30144061870f10521bec037800704fd437e1a780d8a07f030c81f815a8f6f030c38787131052206437d87b700da002422250dd87320fca86dc05d0652036286bc207010a)) (q (ReplayFast.packedGroup 6 0x4cb6233846d1e3d4cae126827e8e9f0c6c3a7517b854a45ea994c2bb1ed54c9e1bb83f0907720ec83f53259aaa117c6ab532385464b8a990c1c325b54c7e350837084a311b42388f4a849f094412786a8a63b1ee482a8fad20ae002c0ad531b8b92178297dd2fb1a8d4c6619090d88c3f1e041ba461b8c3e1aac30d4efd88ce3c8a776ceed05ce3bf298bc71f02b14c5636086dea627128c32a531186f20c84821530f8aaa14fc494530d8ae616ba985c3d71ffd12462008490a4c708149315309903a1e041b7470b8e1604da8d6c015000e46b2983c3d91e314c1647c813310b945262c086f8a177118c2308d709d8742ec37d82870fd93a561aa91489c5314c4714484f9d2a0abc761484b9096150c2ab88fa9097212c29f884ea60705fc6894f5f9ebe05f40c18dd49ebf378c0bc8e1e9ea30a4439281609dcf033406282409db73d447728edb0bce3b9a7a8cf5f1e9e17a47a84f5f8bd617cc7af530187b23fbc97fc3f725fb1ebc42252fb8546354297cc1c303e54bde425823111d54bd668f82ab1a414bce15682b51ccd4bc617f83509a0b37ec68282ad1bd93a5e74b82ad1a654bbe15482a51d454bb61528d6ea5d7017c02e92e98b921872973c7010f72118c222800900d94b9632886530c2d468610091a0a5c70c5413f46e78dce0a2a7f4c205040e3fa2970c6b10d6a099296fc11d022607ca96ec2e125b70d841e552d98a82289a96bc24725ab0c8c14552d389e61152968c60724d54b3e73782a91cd54b3633d85d10c2d437619a90dca597032c064867ca593131c963c40509554b1607f823ea587400c14c52c18ac206da95fc205021a058295ec053041a1c5a95dc4130d6d4ae60c5816ca56f0c6c14852b5809a121c21c52b3823605ca958c1ed029d4abe1058160a55b03c403e52aba5561d623b4c2c30ed24aae3d2866e8c9f13bc327841309594aa60d584890af54a9e40287e0a54b017406c41e38ace1f6c0f144bd8cc612f2951c03f00fd4a8610a923ea4171784027920aa53f172c1668656a53b198c047929b90261f2426052998b0216642b25297814e0c2a94ac419085600b2949c3d907f14a4602480aea50b1af4942528f9d7e3b2c3218ed2a51b0a147685183a30601ba945cef11b960b9c781528982ae38ea6edcde31bb607646c1528786aa0dc2907d20f0db5370617582e51b814a167d490749d4b36c41738ea4a507123c32547d98f121f622fbc5f70d6d1e664028798a35f135c8d751cba396191a940c51124ff16647c1527d8dee209a93dc3571fb5433e2cc856686ff1b1c1ae8371219e0dfa93cc6c706ba0f547f44da383ba075c6d15277865e096c14d5275865249aa939c04901590bd635e8781100e0bd41ba50058cc2199c80252718cc20afc416905f077549be13082630d6d49b604383130e2d49ae129829aa4d3135c200844d21ca125a8bcc40322f1499e26d84010be61132932c5f30895498e086903ea4c3022426c87eca4bf0c841079056a4bb06040af525b84360f1c0e652598d921b8292bc0ff24ab085406c525381fe085c06c5251864e0bfc927c25505b144c607c9130907720ec40d519ba3361112926c1811ae9492e83e8566a35704040798d8a8703134423191ab08950dee1bd86a10701492632190c8a48f12e404952458096052a921c205021a06ca860d0c109f949063d787e4a47f0cc406c523d8cae3eea91dcf8b1b1148e619a8298a46f04240868d76a46b04740e952338dd21bf2918c7a907f140fe029903ea16308140d990b102b548be02785df04f548b6027802ca457174c914c6cf0d6d489e04f830aa44b0c4c12482e50585488e26f85e7088d488610c811702e548462759210a08707fc821815ea43f0f1c7e5521d8c8e0f4c90dc2bb07911a7634e86dea43303d405652179f9a1eaa90ac3610791484e05381f8829f04440e64149829e006c0a4493786620fc2493c927126d48462058454a41f1d040f2443f8d7a204a21ac435003e10fa906c049098e482e2028436a4130d543c4836ea40f1f5c419520586aa0f641fb8fc705460dba901c5150a5548062d1856ca3ff0f5c1df51fd814e070c0fb51f78d82172c251857723ee19528fdc66123f320b43ff8648a3ef19942ca86dea3eb204c402864aa3e71ac42f0804f080e10da8f8c1c323df128c2be51ed8f2e3f3483d51eb85a60f3a8f4c5cb0ca9479e1e983caa3cb128c2bb51e38e7e20ca8f0c1c30af1477e2e7802ca3bb16642b451db86620fba8ecc5cf23af173401651bd8b1a46f2493c541124d475628a8576a3a71ab42bb50df869a437a8dcc5832371474684383f8a39f050c29551cd826607928e5c805102547261e983f8a38f0b4c32b51c5905a0d5c82f83c0a3870b4c1e451c186ae0f028dfc25505b546f60428083237708bc0f151b98a2215aa839c331078e41ca8dbc0550f76415480c9057001a0a2a8dac0f301b146ce00d82748e8b08cc3a28090a363012405551af880211a48d6c44723571f3403751a9842e040486151a780a614cc41b8faf02c1469601b805301be468c415871f0e0d468e0ee8090a3430c5c1fa83e2a33f174432a519d862e0fd438b87a307c5466e3e6806ca33300f40555117822e445a8cbc219022e07328cac5711ee1464e2f3866ea32303ec7c9c0431f25463e105837902b146362ef852b0879) (q (ReplayFast.packedGroup 6 0x186a77fc1331c0139b677f8e6d0b763c02a16c5990b3632d2a0fc5c723e9203e00c880f283d508e2a0855518d94906671851107fa490494c461f8c3e2072982c5112531203e27784990a02035406580d128463eec11f880f00364ff4211807d0d1a09449ea8c6d0a8231d2407c2cf005a10c4212868d260a310c6658a1f197e2a44637822f0b3218ac746425184a2203aa11c2cf284550aea1483ed1076199c2cd8cb8a85331d429f8cbca7834f04a13cb730aaa2d4aa12c5991075508e2639027061e5086027827aa83f0064a0ec4050965506e51c854114512de65c6854116f15066077870ea82f150465b508787fa421c36a54158a822ddaa09cb73282315045b453cd803e09ea3edc9fb18861f6c62952898b464a223edd3bd0fb6473200cd3cd0031503e9bf81a6a81b008c06782e0a79b126c24f940d23fa029c0fb81f50af20454a07801d279a050417080d30481503ea00814b046a4f3aa06c49f093647f405381c1037a4f3c1709401064e013c1875409a3823f7483a53cf8046095486f830ea3fb029c16581c3059e47f40fa8579022a4ae435686b5279e0f2c95082150482017447cc3f103320e9a00cc0190af21ac447c940d28114fc69f8864ca81350249fd540d803223e42bc86b1281919362e386670c995036a0493dca8170f5c60f54098986379e2638de6a80f17cc0779322a80b1e543d48fe4a807211483b540185c2033c01648f98af21474167849f11f200b49ffc43127fb4f749fdccb70a82332a9fcd3e527ef333c9e4c541197523e698788b3279223e29fac53716f138166fe8e050dba38029f9c81f20fd4f3e062809f279d4fc64058802a7df1ae435d8b72a7db178431186d4a7d7084406c53e9826647b29f3c807103a41fa821c053208500662638018a7a706849e953e58a9a4f8e29b8cdca7b30f5c8304019898600629e8d30f11514c162a5854d19113fc62a5854d191d22ce2a68537125100662ba849f00324f6498288b327b206ac15d93d1067a2db46218a1f180e08bc1ab83fd1fe20f02982c01927b215d424f93dd116722cc3558de79bce409c928914d8d1a1782813c30f0bbe1a4a6f3c6870666409c18748b3a4de0b840678327005a0c3c08e914c90d30ccc349485d9bfe378c2dd8e008033126c24f81cb059e21749e493e30031217616781cb093e21a4211843127ae00b406292f3261e22a442e93051bce23aa434c49b093e006416781cb093e10949eb802d018a4bcc47788b310d204cc6f3c22f1bce16dc6f253e3886200b49e5d30f11f14f262118425122e00b200cc43b0032013c9e593c8a7c308bc0f053df84b60cbc17053dd8a9a4f6e29b8cd8a7b3007400d82e101a607329ebc11102994f562a5854d0a6e31fa9e9cf5f133226562a08994a7a30c3c12a827aa79f00b49e6c04f27970d3c18753c98596072406c53c78d4e0dc29e2c805087d483e35d8133241d4f0e2a6853716f54f062a5854d16b54bce108823e83c7161c0f152e78b264a728c6c04f23191d861038760a59f03a49734ea5a5e64b3a6e0cdc11d494a36313928ca77f03bc1a5525f80aa497a1c0c0e90701469e10691a6a327137c8c9509f8642427a89ec2ab22791bc607486f0a67b042c99e52c184124b02932c4df24c9495e1959256a163043485851a3806e468a900c51324014ef62c091dc85830c74160504d81d641326b4c4db1ad1359626b8d6490730c7c41c483780ae20da41ac03110690fb635c83ec84871604121538f84ba4e3a9bbc04f26ed4eee10e930ca6bf03d49af52b984264ae286ec21f21b94ee61ec8feea76f088c86953b5842e3fe2415c05310554ab601e92aca32b08748ca53b3a73a4ebc05653b1880a12b216fc4af095a00ac20891e105bd4ebe00e801f275b0b6c9d5c0d709594ea62f986e6a74f1a8c2b553a5838615ea9d1c1c3274315e435a83cea73f021404391c0a73b032406582db005612b29cdc4f5066603629ccc12306e94e5e0e19372a72b094c14c539386520a7a9c8c027003609ea3dbc7b70006003c8cd538f87060a729c6c253053946b68d6828ca7171b3c1d393898d6618729c3c5cb0bc14e160be9318a707039c37353818d6a0e9a835c04120d54dfe0b891610351445617291148dcf46b437352b7849a4ada9bec04b02994dee649866315fd3d7e7af8d131ebe05fc69151d78d9e172430b4831873a045c8eb86b684a309444184d6f879e0bfc7e0480f84a2203c6b7425188ce09429bcccd50a6e331a8ccc0f123314dde17f85df26eb095413c53738a2a15e29b8c21d029d40062c39000a6df1adc87d936d8baa00b299fc5ff25a53f2612d8fc8909f213c154933ea61b13b4986536b8bae128432a536981fe09029b3c5370a8231229b2c21f07e14d8e1698306a6c30ca414d535f86024d7602480a8922715342a08912a6b71b5440a881ca5ab17cc96a535983d602aa991c24726454d5e338861aa6ab07fc075903ea6a70ddc839474581be1d129a8c51f0d6d4d3e35686b507554d3606880c5216d3bbe79a8f290c863bba9a5c20d269314cc0ad534789863e2c9018436a68b08340ac53438a4204da9a0c3d710754cfe1528ea6a67b00dc0ed8136a6771a2430d533986f2205a99bc17506ee0ec299ac2bf1ed54cce3c48374a6631b547fe8370a65f039c15483150fda40fc37d800500d5) (ReplayFast.packedGroup 6 0x28d462e942f0d7608bc5c486db02661ebc3a093e103ce06ac04583cd06160f4c631542f8cbe32ba639c2670619318e19e83fa9273197c509491d84ce0c1a483c831059e4ff449c82bb28fa52044838ccf123a4a5448dc55518e5241e244942f0d7a241c64d941f1999241e35e8489120e507c48d92950aaa31c2483c907252a1554631542fa7de2d74a0f8b6e92734ff4167942f0a9a24e4a3e92951fe15126133836ea85f4ff4418942f0d760b3c15d88b3091251f4a4094850cbe51242a6941f146d512635d813323ea1a8ca2454858a9a520e29b8ca2a903172431985e104e610147d584aca8ff172431985e0a85f4ff441893d3059e0b2c15d848928fe197c35d941f23f2520ca4086650c6650baa41c65f0d76507c8fc8665290218cc8eb54818a9a2e2aa3fc54d16cd51f628e81cb0af151ee29d8a26a8f351e4a3d9463283f197ca0f547b8a6e3352a3cc537193d518e67594618a76335aa15c36124554f4e20584eb09594f3e35a83ca97eb199c92c4b578086121a459c1c30af24e8428e8411059e12b406580d51f5602840fb81f502820902418c01927461f6e459947928f60f4c3ed801928c222cc0128b5727ee4f3c5fa8693069e0d34263823f07e245a41868361004e006c21185dd079e01f47b893d710621adc1c593d297eb13bc19c8bf4a79f188c319863928552d5e00c88b30fb65184a3d947d28fe0f4c012848929060d841f283cf17ea45a40d593cf16ae518c9eb84ef022e5204349833d098e0c34133842300fa06841fb87a90f021f741ba91b9026604b44a25483a1a60fc41a68693290318e49ea547f8fb6108c417547da8f60f4c45993c316d62d145b989cb045e16647ff9107a20e2112a3dc019116600941e483cd06ce0da49e7945ca2d3073c8b447db91661f6ca3cc0d5283951de2a08bc2978b0f645e2547386c20f9c1e447db803222cc3ed83cd079e0d9c1b083f101ae0d3425993cd060d1f6e00c88b303564f3c0e7836907920f4c9fd848900324f0c01387db28ee0cf413d830d011651cc1fb87a9145a1f748dc47db84f60c3404587daa8e708bc8dd947307f551de9c88306a8eb0f3c48bc3c90436073a459c019093e126c9d081cb0392245ca2c84232796127c24d93a1039607244599459a1be50041388306922f00649d081c9039606ac24d849f28b2245c86f9401060e0c2c12b808b07920f4c50f8c431fca46eca39c7390f515186262869106154c2683f835526115166459801909364e840e49441a1be131c1855401a1be00b4052830a990315345b84bf5a1be489c06c4b57818e5182553c62b0c4a2a9a47fc8ff130e51042178fbb0842130c20284c709665004065825505760c3c346807d04a22d5c5fa8a09190206c4a2c54718d4a192aa37cf6d0a56101409f802c930f10b44c353f186aa4fc24c3c2cf11fe00942178f6d130d51b6403883f20ed261e47f82cf085e261aa35c13d21fd261e01284210a561014016813d28d615542ac8986a8d732242ab89a4a8d303541f85467a8ca15542ac898aa8cb323c29f8cdca8c7084411f9461839e032c01484b2a8bf14ac088945d880a00b2a02c59b19a14f3e00d801f039e035425948ff8a2a127c24d857911fe501405381c1037a10bc9e79400828f04440a3545b8d722e22a02c5150af223fc0d582bb084210b4a2d94050aaa5162a02cc1f146a501462e545b971215545ab545994122fd4615940587ae50148e048ff893e5134210842d11fd515e9878904a8ab4c3c47548ffa61e23fa481d30f1205514e09193e0a8a31ae435e88b8a89b072c167842f0059512635d9206a883009c01482e101ae12ca9edc21b07dd1e160d591c080330064a2694410f0a0aec9ed944928a651446038cbf18860f5c3608599229e42343715453a88251446655449966e2d145b68b6b07ae1664a24862310762dca9edc0190f0a51342a6944127b65146a2480a70d161a348134fdd8bbe0c3a283c50701b100960128fdca89f0cf41fe544d80321e14167880f27f9512e2a69416a88f4f6c665543f8d9a0f6437053a7846a03629adc237029549ee09181ab03ed203e053841d101e3f7606884b2901f107421884b3005a032c06a81bf03ee07d409d82408f0b00644078785274d3f662e386c326b5379e7ee914e94631af493d4785857612246f3943f0f0a28c46038a1f036247043cd87e3277928c66f3943f09120aec35e878528824f7c7dd85111fb227c41ab93f11462186c31b8a090aa228d29f8c5c70d924fc27ecc48905763f642a68c1e8f0b51049ef8fbb0576122465f8a2d182604cc671907b28861e1431188050c36193466f543f9bce0aec2448ce1288e302451181b123821e6c3f1943ea88f379c67082bb288e28ca7eac3d720fe3f548a75447891230747ecc1b123723f648e05443a0f63ff67fe907ea88313bc1999440a74f203c00c8de728851a669d386970d32192c953856aa74f20b48fa8fd7274d379ea2382e10056098c25985011bcd5126a2282e1288f035ca0e544584c609542f05443857612245b68b3d16fa273c0d891b90fca1e741df83d716955106170802b096550fe9008cbaa87b4fcc420543b9fbe1b82a1cc219022e073aa1bc783250d4c7e40386ef103a3f3498f86d4a86b06ac9f0543383560f2aa18c7d70a4d481e90385269f033e04982542f8532)))) (q (q (ReplayFast.packedGroup 6 0x6ac1e64f818d762c7467186611f014a0607980a8a3931aec657928119c531160e78c44a2d310142584cc796c247e49d98b62988b45a41e64ae58b361b7a501c0cb09c61fbe1a886928b3f09b454a43738fde206a1a0c2272391098e3618b30813b098c1b98c4506820274211947b14061554512409d988a4d9c62293f709120dcc622834104c62db4a4f866128fa126ca4781c3274615e415d8fc90a1e1ab435886b507960f4c19882db003a008c04e80d925420f9c0fa81f3098a048c57287a9103a20fc1fb833d198e199433386930c46167c83f8fa50c423332663c6e1287e1b045e54ae58f022004a3883708b3f0f4c35e86230c6e167c5e593f11999167e1f68667198d0d061318341188a108c2cf8c4912371554613459f84c60d0462283730846167c35e8ae51236333c330858d045e1b6c3d79091152d246e1b9826308462b9448d826328fa108c9e586bd093e1984a0b91df04ce52828efc5e10862477aa50d4a309865282a51c6bd100a163440954a189121af4a0b858d0d7a1b6c3d7878906de1a941a991f50c8a0aec33283c90d26509e1e98ffaa82f1b0431186d5103a504e2c6880695cb2c1c48ac55515c9167e1318341188a108ca13434189120dcc1318c450682505c6244341a82616349fb949f1232332ca1186bd0cc21bbc40f86c10daa188c409880523f220b47b986db0f5e1174282822f07f20ff484883db07ba0cf41a086930cca4c5448a862f0b3e1fe482b549f960e150457e547ba8fa126c0e193a30af21ad41e58331098e10c416d81f5013a008c95054498d9e0e9a9eec7af21214d6e2a58c30988b4f74131842327a92dc62ba86b691f341dc5bd47cb81ea1a4a04ec09d03ea4d6c0fb44a5844e0ff2131c263274612942c494490b1a129613193a306e612943e589cb0d7a288c4de866127a61224409880523f2288450f8405095a138c27793b28f970dcc25287cb160a32640478b710912198c35e88b28f97129413193d306e612243e58405095a138c27793b3293e1af4a3d86610db6204c3a0880523f2325c04788f9188951ee579947b1605527e5598b6f27de50d23e5c4a506e61f2a057c047015d1f2e2448ccb273a2c0435c88330f96310c64a53f58cca188c631c33d0d25129613193a3094a318c13193a3094a1aec9e9848927ea101425684e309de4ecc2a6949d943228dca3dc65f286928568fc8a14a7eb098c9d184a5146a4e8ca3d53ad86aa0dba4dfc53b137d483e20284ad09c613bc9d9943513a112961318373094a4fd42a68cb31642198c90752bb88224aea999d3330db5129613193d306e612949d68405095a138c27793b30d7612242a694990cbe204c402920f293747e458f549995f632c4a4bc661286b204ca18c80523f1483e047920f03564e829d9c63328fe186c34991d720154ebe133947ea75b129413183730a9a4eb49ce86bb0db61d0409993a10356483c04793e1187d4eb635d939d0db61d0409993a1286a2b82252c6bb04c60dcc2a68ab30db61d045b38abd169e4e8404784a4a3f3171c33386449567198432f8ab29887023c25f48f9a74212960d591ba84c70dcc9d68263188612942c68a1f05bf4eb49d793b31f920b7a252c58918850b7e16f81c303ea035c06a84a51f5615e40fb8fd104c21ab40a592b911f1310e1b993ad04c647e4a18949727ee1af49d98a1f273a310c16f81c303ea1b6c06b82270f5e0fe41e98fd0a92f0dcc9d68263275e272c16f84a5087950c68fc8373275a098ca4b8cc90d7a1224a18549786e64eb413191f916d950c664a8b01273a47f2904d2090db532b658d866319594e76330865f15f147e61b993ad04c64ecc7e482bb27a612249ce854d0d7647e451c8b211966070c0fb86630af2048c419850f286147e6a1791f523f228d42e285c70cca070c674862128f31ab42bc539d86e64eb4131854d18ba0dcc2a693ad275e07540a68263171208bc15d813303aa4ecc9ce8fc928f24bcc6bc8b1d011e32baa3cc4890d764f4c2bc86ad0d621044a3c84ad09de1882a2ccf7b05f54eb60138029275947f604788b390661f2c25f4263a75e10142568fab04c60954430c5e10c7210da1b9c8b30936127c1b9947d23fa4e840e481c30b1216344309459143d47f6459849b093e0dcc8fe94970b1a523aa4bc58906e5525602380aa916722cc1b994918b125242a49ca250b26326aa48c58d2893162c507490786aa5122418c22f22150dce1b993f7106222cc1b98907291f2894a45c5411435241e4188373120e522c35e94911936523c6245491a9224d9e9b38c40a9231af4a46948f8cbe1b6c48ec7890f5e08bc1fd83fd06a60cf448e836ea91b1504648548b968a4fbc5ae865f0db61ebc11783fb06c24a4c5945489867a0c1aa43c65f1871481632f8b6086e70dcc9f24c638a9a28e21b9c907106222cc1b98c630a9a27fa631c6bb0a9a274c50c89b90cbe1b6c41687af0f121bdc7b98c63240a2792a42c2a307ed318e1b083c907a641dc5154373920e318c41883730a9a31ce29b8c5086e71aec117854d290a04cca41865f0db61d043c483fb03ce0d4c0458c7306e550de1ec9436a90b2d9c32f86db105a0fec7b9836706c20da4a408b331716199ca1f43fb8e821ebc11783cf079206ac1e991bb07f6022c19e830aa8c71a9c2934c63a8c6241c41888b30a9a) (q (ReplayFast.packedGroup 6 0x1a34210807d04a232224c3c86d1d1207946158019085a029c21780250912338c2cc8987061a51bc1b38fa71f860f2435f81ab07a61b8c83e93bc9feb1b3c2ea86b69f7f16046714f81808a03d4054486d83ca00644368e8980321af461581e5091210b46718b1d0b0219844168fd71ece3362678c3cf1f7e0f2a61dc0d728d130ae0f2916900322b7621693fa942b15042aa8c78923b175436782950c4123fe117908690db261c2168405098e12cc18680d701aa4e4462248038d660f22326c6610b7b150458541e5803214542bc81ab28fa4e5c24485bd03ca200ca29864d169e274c5b3865f1856247447f886d142a2e2a48ec9d3169e08bc5b38405157a12b404780cb23624bcc678464d89121af448e88ff293a23fc35e84890c9a30fc32f8adc8c9b23fc244886d0e7a1cdc3a088051ee61b6c32f8cb10cce1934a1f925905763e045e0491d8d7a4f4c2448405095a138c27793b32932197c419882d0e7e1ffca4d8add123a023c8dd4adda86a317a50ad4310e79200e00c842d0b791fbe2cd8b1083cb16f400c81e5085a0064a3e9397294e4f4c2448add080a12b406b80cb09c613bc9d9858d142a200c40f907f0c461fba56ec48911fe163450a88031f9a480c21984050246507a50ac6d90b1628520f2c5bd003210b42de81e500324e5ca3e8add0d7230ec3778fcd103e10147fa84ac987700649cb8add27a61ae4244920e95bb197c2aa84271401079600c851528fa15e49e986b90b7a06ac2448e89204e4f9420284ad09c613bc419882d27661cfc3ff9203024607948fc8c3b011e2b729f2c6b910661cfc9018433080a048c25681e51f56022c796c2711e59409e35c942a9feb480c21981231f560dd41b885cf04ce1a849f64f2d859e0c32744c65f0032331e2aa8541084e3192615d3d3091220cc416873f0ffe21b420284ad2376138c2778cc72766023c8fc8ab891ff51fc138948090db46ec04593b10866101427184ef1f56409c2e78271229916f600c85bd11fe21b2504cfa50c3523fe9cb88ef8b1a28d2436c01910da16f45c48b1d0cc231749cb8a350d7a23ba2dec8ff00324e5c50494ab084216f42df85b50aaa156426192031d123cb40cc893c9413163447fc86d00323fd447f8019272e10842aa8a0891ff108461588ff0cc215545754ff580324e5c96c886d09124e747fa86b9187247f456d4ff5a73a1ae447780189407035c50148ff8d7223be419873f0a2a15e40d593e490db006428a857903924e5c477849f0936528c47f858d10da5134a2048ffa94623bc24d849f003214542bc81c9035651f49cb88ff18ba28d4117893321be5004185836701160f248dd83d30e7e3fd2a51c8ef27f60062a43c36107ca0f22615c55518554fee2aa8541240b108463c48ef803214542bc81ab272e4814477945327f63172a29c58d0b1628629fdc515146a50bc35e93fa923b47e451b48efa40a00649cb88ef123a47d400c891d290e1af4a298ba6923b00649cb94a3123952be27184ef0d2552b60759322a947162c2c689db12730f642df85b507f24bf47f7491d803214542bc81ab272e247435e893913c6514e37783551f9a0dc4a1bc1232405247635e822f123a2ef432f942b90661cfca299202923b14543ef943691df4e5c48e88ef23eb162c2c689f491df24749cb947d290e0d8435e8515091223bc41687ff23f2316c367942b0d6e12b42e285d5019647d401691b10576528a48ed397123a52ae2c5858d1425507e25683751f56032c13382cf23620c329b7c6cf26dd247628a8579035651f49cb92d906c21454117891d0d9e50ac35b84ad0baa0344065802d2362013c187833d07fa1ea439c93e4923b0d8435e941f079224741e988450db641dca54c65f193d507e24482bb2952507c2a08cd4a953150464f5205a40a2e22a52c22f252548c6403822f07b248c2902c019272e529ca2d92052949529e2c5858d139152962a08b46a947013c1865205803214542bc81ab272e48144e793fb90661cfc9f2d3e10fbf048c29540198fbe006466787df00324f228f3cfff0356479a920c33f1f0933066608585192d405e33391f9202e496257fc6bd100d1bd62c0858d1439027637a86d4803302747c5809d0fbe4f949fd91690912528c57f8cc5199a16042cc80192482198458354a39f764ecc277841d09652bfe3ef809d09122bfc2c086d9198216d49204aff8d7a1f7c04e848900322bfc330882d0ffe47e4a0b4aff96062bfc2cc87db107e1f747b38afca943197c92054979ece32f274ac3d91d2951c61e983cca82f150465c53fb8fbe4fea252c33d09494f9604e87df16d616047dd84890b324f94a388019080a2ad425986610a0213bca0b54719f7612242578b5d09c613bc32f9417a76649045b753e58fbe2db2920d1f9202e1f6a8e4c7e70f75203e3c491c88fbf4f9404e87df101e3eec20284b309de12c428093b30b12122435d854d24821aec98285990fc6210c3ed8b1f0cc220ca920cb19292e33927c0c3d32429203e3ef809d0b1200648b447db8cce1b2436f40198fb602744078019014e09c418647df8fbe02747c051678356459a8e4c6a106dd3e0624485890a9a3e023efc09d278647242a6809d091216243ed8019014e4a5c186833d04ce31746719241260a089c3ef92131f9a4e628e4c54d23914fc61179436a797) (ReplayFast.packedGroup 6 0x160c2c28c9a8c8333142c78caa804b009432090268c9b1504a7846418c8200943269433272e190435c80250a8233448598c9f0aaa4812a78c559133950ce32080252895282e2a08cd08d470d54a784641804a2c745c486bd0cc23174320836117b21b341ec86a319c63efc5054641804a2c745c486bd0cc219049cb8ce31f7e1664a198cd8a9e314ac0918fdaa6db174c9b654338a2620cca3687e307a650cc2b354ef83860f2a8f3c5a3103a206c3ee8f7323ce159a9e5c54127862da234fc5410a9a2bf2320c02519961aec6758b1d0cc216243208807107e0d845ec8c5d0d464ee434ec59919c519060128ccb0d7633ac58e86610b12201c41f94ef19c61a7c34e864127963362a77c1c307960f4ca76d07719b11a8e35a86a2a9d716644d154e98cce3332a73c33f1551539607784fca9c74eb45d554c99fae5322383c7b10e0d5386077831920b51f663ec8526a9bf1b2c28985a324961b8a051c0a303f153760d581f2a9b70da467853cb8b0220b47eb8807107e1b2c83b909d0abe0f4c0d5835307951a762cc86bb100e4f2c41f869ca79716642c08807105a20fc7eb87ff0dca31c432383d3279553668839076a21f166488754d7a77253567ef93aca9a716642cd899aa73b1af437c86a11fb51a8e0e186a323c14aee90b8370a54f08dc082450789de4aec25944ff89fe141a322d2a70c8944b602f912c995b4e7465654d1881a116aa67c337258553360278274870314cc1c054cb81aa1432a63c11b02dd4f7611893dd0db552fe136833f1d5152dea629481809207daa14c38707913206a3d857c926f0f3c49b83ca97931b2463d4b75804e00ac28f459f8b1616245ae42df819616c2012d429004a0b7c2cf4ab3900e20fc36f42df83862acc16f94c70d6a15f42028b6b89da12b2559c639296e10ac20c86b506ce0da47d584ad0af90b7e0e182df0af5167e2cf8ab3170600945b5853b16e92ace012859f15662dcca148b6727de14445c694811f052acea14859f004a4fbc5598c810a9a42cc5ae459fa852167c5e48025292f331429b8cd2a7c70cdc14c50cf86aa3f6a5e4c025260a2f249f186bd0a6e4fec41987e31576328a5e4c025260a1af49fd88330fc6333c64d848f292d167e2cf854d179132d612a941e979300942a08cb48b3f50a4867854d297e00945b293052996533435e8b0517920d543778fcd0b3e0dbaa65d4bf004a2d9498294cb299b123c35e869ea9970d8435e86c10b3220cc37c87e307a60f2c0d5909d197552fe01286bd260a52faa60c23107f952fe5b2882d1ee6326436085990df21f6c1e98c97085652fca3f53058b1253025b2cb650cc6197c5824b65993219845794abb891e4c12559cab316ca2aeaa64c5111eed531ea618cf0a98b07cc0fb80f30159530e00e802b086d53062c58581192552dea5b8fc10bc148a62e49228a19f00949ea4c718a22433a549ca930c4a189c53c4a9398e218ac54954bfa15209d4a5ec367079152ee2a58bb4a9730d54363837ca96f1acc2e78cf0a7e70fe49f987aaa96b0cfc1fb5429804a508e21193d5a7aa508ca1454b3a8820f22a58d3d5130626642a18cbca94f3ec430d4905a61e23ec2a08904a94705b41d0549d89da4f1a5c0c59917013f8e0a18fe324e607da012c025084e526ea4d85550a7e2deaa4dcb5b293315045aa54818b2e2deaa3dc4ed0b6151c62cd859916e951a61da83a10da151962ac944d8a8225825b2c66316c93cfea2083ca9e1f256c2a18b10930715642a08555130539f61fa8f0e9cf739ec79f85c11cf939ee2dc85b71cf551061b38369005950c66308c591f0630fa7edc6bd1fb550ae2c585811775507e19382da804b00949cbc515272e070c351c57d09da1a8c2d854058f1250062c586daa78f10b49d850b3891e1a7a487d0b3097900962168427004a4fec744865f280100962198427083e10b4a0280250d7a21b44168f73121e483e641853f19a5243e2cc869f0fb6123c658890f187e483c9dc8bc0804b5014213842d004932ce9e38566804b009435e8cb319ce3184647859909f64a6c3f4808b044e08c40fc8143134d5016213842d1d1250142a0855518ed48762e38667243a4962a02c6bd0d3e123ca00c5410aaa31929fdd3fb0cbe198457d53fb9642198c65953cb85764f2a9f6c35306dd4bfe97f86e0a7cb09b41b7529d9f920f3290dc3612435483e1b086330b921b3c35b8f6d052a47d630e86191fa313cc7d846a381a6088c7e8469f8b0220b47eb8813100a16649de929903561a8c34f864b0df20aeca384ca984da4eb25c3c7a907f90b7e9d1947b05bd2d661778374942f16342c58a169417166437c4019a41e00648b440258b1616046544019804a282c5c68b87004a00642aa842716b1282e0128019272e483c28a8579035651f4505902799d6150466b4f2d8d7a478a505c405084e10cc2568903005a032c8d88f2d084e1af45058cb314722c8464794532539282e35e91f50aaa31a45058aef0b16409a8fac9fd187a2b7c61791f5253b13ec94e50278cc6409a9f0c58d27c1483e0128019210f1084a328e898a82155463e4c2b8b3250124c3c58b0b0232920f2c3d920ed00960f2802522d121b62c0858b195500966158025003210b45c44025803230ac0f280251f7621b4744842f085a261c28b8f6d09660b3c0658501252e))) (q (ReplayFast.packedGroup 6 0x8840d350938cfe0b2444790931a96012493980c701964f5420f88732a2a16bc01381d31fc60ed4a33910f1ddd45360b281a0a127352c164804905ba03247ecc0ad1e0f10b49ea4e3f8d723f626a5c67f23d122de45b8d4a85930b2418185df060a177471f920d117252bc9e348b99172195a542c5a90a2a2a1276ac36500593ac6273850c9c7f0b24181871d060a177c138804927aa107c71f85191eda3eac067934d1ce319f43494e3f8092212e8e7884a9ab33c1c6b182a91da930361ec83df14c12e6e987887c95fb0cdc14d49818a9a15644c04a858b5215f40de85b109ea139c34948d58dbe1b943648c2107ae317a43dc055265d0b26053887b0592483420293c7096213b428a88c18af207b429542c985924f5420f8afd00921a342f085cf1097212ca8a48738a2a15f40f69202859321ec053887301360c1c1649445181a1a4a164c87b060e50349ea841f15fa012443988c105925452460c6230d160c1c170940d24ee0aec04d92ad08ae23040f681ef0a5215f493783b50b521b4427b837701b220bc46a821f11ce3b3c6ac8f011c76205c73b48d58b52239c7948f3509b63ac2460c45705c20984013940d24ee4ab42959203076a1ab42d48b9b09ee0fac0b780d91c0a07ec46a9467105e199c334892711822a1478c4bab97da0f7c5d54a85950a2e726aecf170b8239c246ac8d51aba05e471f4b9b874e2e6c1d14f318b36334a606d16f05c12bf657e8307181a050c34685e10d6214aa782c627120108d601682351e0a13da11ac02d01b208d40dc81f29e0b16a475ac1c10af9303657e83070092029c21b85cd22992bf643d8049014e21cc57e80d705c200aca22843702861a2c22b84f7240616a21dfc3d70dc642341df4afda7aa4ab4024809b10f6503457e91ce97370cc410f83ee95fb050c7b682c901b208d4a6a81a8950b41fc41d881b07ae0f647b98b9b0fb62e62478cc230cce3082475cf310dba3c5a473c5990b3651c46698fd5181921ee43985cb23d2195c2f082d10c4621ea471ce3b1d9e3c046ac8f19267239da46aced31d6a357471f8f051e3a0a8c073931891831b747568f131e2e3beca038ec6916f0abc1518d3e90f74834024946f261e515c47d88eb11aa166c9a04879837a08d40f9487390e621e4343830690f30ccc170867f288921ce2e5867f0bc1025633986711172194416882cd057653ec2e5863d05c6230431c85e124a20c0c04a86390bc2099c3328873252a4a9c43c8665053621cc94a92a7076a109c38388f110f622f4a7c8afc90f7252c2a18a6690f344c484981f490e721cc43d88bd11ce238c3138878812b199414d86390bc2099c213845d03aa22dc94a92a7076a3cac6e58f031da202542d684771e5e356c25c88350552153c54240959e060c5402a8dcb01c23cac04480951e46142c24084d701b2356c0fd82a920b54a9ea8c80d900ee142c95348b790e622dc45e891311cd546e6ad8f0305523b42a8cc1b9027608d40f855179cf2356c71e8f1b1e064ce476848c191720b4415d94fb0b964f5433f85e1009e107c13388c12a2b3db4016813f0a55540e2a58bf89527153454954ff83f207dc11a81d2a9ab0ed41d794bb82ce0682a34c2350449519605384caa7a31ad41d151c58d7a47125c9c3d707b22e4a9adc54d1721246e9ad854d12354c1e1eb83ba9a973b049778d4a9d634c1c75847b780ae1eda80dc04d02953ac66ac8f191d9e39747808eb101ce4bbc123901a97c72f8c1ef8ba0973b0f641eb8b9ca74f52ec5e552df8f1e210292cc3d711a9481608981150d6d379e46d81f491e71b0490248f1a8ca294246dc0cb01aa090204acf2b012a10047914237846e4e9a469c21507dd1c1ea818ec1055a352a04acf2b1e463c0c6e58f2f09ae038425c84930e0e0252460d3d1261e515446a88bda0ea0f5c6f348b98cca53ec2e5865b09de19fc2f08405009e099c13886710cea0a6ca7f84ab0d0e1a1418588b9013600b406c81c10a3a15e47d08221042e4b7c0f986b7027651a245cc05900be21cc45c88c111a6189c45e48d3a61e017c02c848710f92306987805f00b2121c480487b91e621ec31388f09173017c02c88b7117222f62439456917350f41f683d70b36236a45bc8f31ffa234a453d4d5287d228e02d8f1b1da238f41bc88bd07ae2302439c8a310e6229c45b83d724b2210440f88b92a27189c83f55119ee61b92a87c78320e94d6e9ad8c48aa1b1b4435b550b8b6215e23b0c24d0ec154262218f209ffb3ff483a550780b603341f783a0aa0b14742bc54a3876a528aa81c2ab056a34faa80c285164553ee2e582d30cae53ec0e193a1079a0ce41119174a9f753ec2e582d30cae53fe3439296a87b50f498a54fd879e0f240dd90d2a9f7172c584c2d315d3196c32b84ef258d25665848ae90a8e256257ecafd189153e6a7c853b29f2154c4bd54f9988215244bc4afd98a214f44be495795fa2b9c2ad895695fb15142a4895292ab255429d855312ad255657e854912a9245648a85510a762b9aa7bcb07162214f44ad488fa61e223aa7ac1c30af953ce4d18585132553c63648cdaa8671b449375289876a0e82757c0c9018e0fc2563cb11158e4a244ad4e9f9d3e3ad43218eaea72f0cac1f8524b8d9e1862902c6cb0d9a2f42859d2fd0dc1409e36585a30a26492c36f46418c82) (q (ReplayFast.packedGroup 6 0x12f2754cbf91682300427d86bd121f198c2c5890e91f350141eb8ea928021ea43d387951ee6453c47c5401a8ce52d41fb86bd229e2a34178879d28013aa645e8a5116b62d9c19f84fb1d5150165fc8a6d1682300427d94be95c32d3c5f68ae1187e54e435e90750cc65012a9ed2ef15d24b1c12a95209bcf2ba496380d701aa0b6401381d31fc6379aa81c433083e540ca208ae903860f3aa81c2d72a292b5e15d95028fe32b5c3f85485a90a198441686ef0ffe3f348fc9075184152165568c2307ae51423f8cad315c22af45238b1f16420f5c36485c70cce1b8441f8841108a1e043f887af20ea52142fa553b94da2ab41eb9270aa732d3c1368a74aa6f0f5ca5a54558b12162c64d5259a5961a4a447d455261e4964447553584460f2aa99c0d301aa39c6a658e70aa630f5c1de50a583ea42940fb552f83360ed2a96c691099554160e09504aa4b035ca92552b864e0cb432b55238b9651fc33892510cad2a4e35c8a932a45532e06394caaa5308640b645db8b96176aa93cefb1b8a0bbc75645db8bc2013c2ed48c5a8aa515c98783ed07b22312811c0d3204554960658350a367009c8d955238a9a2d949f34861803a00ac430552181ae0b62a8fc10902b52ba62e58ae892df15344b7551d86620b821dfc3bf15790b0e32182c2aa2f104425548b98b9622e2a85c143130522a65c18b19183222a467349598aaa2562447c88f173652d4a2a47838f060dbaa83d14d0342016c01649018cce2402a81c6650cad4fbe35e93eea9e31b2ca7854fd866a0a6aa7cc3390cf953562788454a93b14cc9314f318b323cc23f0c3d707f11dbe3f0876f05ed3f7e7ef9074a8cf2af4a5a8a50a8a352d490b9074a5df172c8f4865b04aa2aba975c3b912953eae7d5802d0a1a033c7384bab875e06925c0c51d03822304563cb6b0af923062bb8579095a07047d54873837a15e23e5cb810b32199c5bf42c980920b249ea842d083e21cc319887d1182009489192730ce21f2a460c63328fe026c1388303060a2eac33c8677079e53f40dd80d90d9e4baa43ec6af25d65102439d3d5083e10b4164804910e6009493980c7019621f425586a290fb070c28a950a8d471a8c8f44873a7aa0b24a7d8873293a0062439c2c929f6026c9ea841f085a012443e887304e20c0c18288c10d2623f428648c191820f3c1e494fd037e0f947d5867c91830da4460944090e721f416494fb01364f5420f842d0092178435986ab0b9e23f42868ac7060e0f3c1e4834d037645dc1f8829b10e60e9a563c301059639c247ec0d12a2921f616494fb27aa107c2168049255a177c346830724ee0b3c439887d2a2921ce02483b5028614aca8a88730a1e5144481930f11f623dc47e859b1f0521f698788b710f925665d7854d1769130627d84c08d4719fc2ed460f950613ec54642c9859218cca3f8049255a1a8c171912327aa10b420f9273018a031c06580f301ea28fca8a8693004e095c1298671278e21cc0e994c51fc614a41da8ff51f4e05cc307951704a21c1c4c18a8291530afc45e46a3859218cca3f80490d46448c9ea842d083e49cc06280c7019603d4a8a8693004e095c33893c710e616bc0e994c51fc614a41da8ff502e625644c18ac68d470b242e4863328fe012495680a7013609c4181830511722eac33b850d27aa107ca8a93c700be4bac481887304a21ab436788fd11ee22a446285810cbe1a8a906c6cf1ec33b5435b4bab8c661a4c28680d709ca186c8eb8298973b2e745d548e787ae2e3a460cfab019e19f2164c8e705920b8c891804927aa10b493980c7019603d434992cb0bb64b2428a88c09ddf166c6084c0d806601b252ac66305f9239e16482e311ce4834263927301964b2428a82e324e6032c06388c18b622302529c6630b1612fa475cc0d14a6295245bc8b71a5e4bbc74948e7a7aa012416482e3085a49cc06280c70196107c51f85b123aa0324311912301165354473871d2596545401381d31fc60ed4a338eef0b6e23aa473c2e305760b748f486651ec2239c46a94f9153a14fc54154f9908a1ebc41f876b286652d41eb8b40a9ab4f5402482c905c610b493980c5018e032c20f85b123aa545401381d3295f3f8c4c1543384da0cfc17b42b784da0ada7f8c54b1fe24014646540d92360f5ca81934c97e315342aa8bf0a80f09b483a534d98920f5c6055341874e424e08d86b6947f032406383ee8fdf3b541d143bf96820afc5c642c980920b2489187ef067a03d40568351083a035c1df8a3e9fb33d3c85d8f5a947f11549568251147d3556230846f1aa928fe56a8aed147e2bc456486c90c4e0f5c04e47ef8592448c1df86930fde483426384ef0c9e4b242f0851524e6032406383ef009209d401382531f4e1b448e794a295af2bc458f8629148d2abe32d867505b11fbe16483bf22461a4c02485db25963f622edc5cb0cb642a42f043bf8592176c849920d080a131c93980cb278e4b2428a9273018e032c0628049077e542c28a81c1005a19fca198656877f145493980c7019603140248ed50d6e1afc28a86230b6215e40d5867f0cae0aec1df87ef20fe2abc2cd8ad6955f20743ca91ff15950efe5578ae1077e2b4a557d07f107620743ca8acb07ae47045574acb959214fc5654ed586c63b52997c05d019e541a891c0492245424e7839092a54f) (ReplayFast.packedGroup 6 0x45ca94554589d6102c22d5543a36e111c8e4c00f002a09fa881c6610cdd2bee8e4866e95eb0cdc14f427d809e440c13e4af395ea2bec2a2853b15c62bcc2138af8aa83133c27e553f809e09f2a9ec29504e954ee35885790afa104c5b554f789da12aa4aac95529ed54e62e88618aa4312a42bb550b8b0e201aa81c6b90b264f9aa78c04f28b952fe02d8f3f022e00b2a57c5f30bd23c8a9c1c3152705516e10881cca19701448655457a0060a72a28c60722f122a6019810b03ae03940da88a900d94e3e9c7845b29a200ac1c7829ca8770834297951e82731c8438d8138a81b03f402c8223218550162058fbb247a174422d53dd865e03629e7c4d7080211129e3c47322a54efe102815aa277083489d530f8b96195a499d30f0f5124a6073806e923f17448e348fb91f624a4a2b85371266247a9d3c1c3279d24ce213893291f7150447d532fa5fa1f8298ec4890ca94c4632884aca61f1e5497b492383624272489c133250d23ee489930f11f6109c49152f786ae0ef2967c35d06f94aee0bc81771a514ae61ae83d506f9498e1b091c2a3f7017c02e805b23a31b3c21f86b30755468e8e382d310054676343830ea3370ccc93792dca14b184c57e505389a24b3a81dc319277d3c3e0bb8f0e8deb162437a501781be468a800c6bd28b53fc608792b89d8701547614feb8d723faa7f4c05526213f8e029903a9fbb07f47f44fcf840246727d5c05326393d862f9905325a93c3e0ff951e9e0b05f496784631f5a2064009800523352e1e042926296b301047f942f596b20bce17982f5170d2d6640386ef0f523f345ac83fc9dcf16143774e75826641ea739d0011ce33f3c83d4de7a3a21b526e0c32d24a52fb695d87e0973716647f74b8d808601fa570c38b0d6d25661ab83d70f05241635686af024123e607880ac91ef0f5c37c48c58d661aac1d248a98e5a1bf2451c6c129e1223e30886b68a4f144429344bd84460fba21fc6cf0c390b264ac93a6812b4f542168094846b280c18540d18d9e3db47b04095887e0254a3f827127aa10cc20f89052a29025606893d50592025411a8021019a4cbc1da90a50286480c0e94235887e4f54164841f15c223f42199514812b10fc9ea82c915c223f406883af07d60a7404a9457261e2e6c78288a2812b10fc164841f15c223f4219802d027e07dc0e0823506160c3c47c84bd012a3e2c3494235887e107c21982c915c223f4016813f03ee04740e081f904223db41a7834d0d221a1c9b486d108ae08d435b85cb0961034621f8b8d11fa53ec9ea841f08660344a8a8021018a3eaa068d3d50866107c21f8b8d11fa223ca7d82c9069e0d343488687118a22a406680d1261e4bdc1da8241278e23dc7398da7097239d247ec5cf04e21782462c84b07ce23f406c48a9828607dc0fc8457038612c42d484f7120a08da447c43f29f622a49ea82c9083e10cc447830b05962312447d4fb069a23141868271111d231616788c5109522a6a2b930f17363c144544b8d887e0b24570c68d1fb92a4e08a81f694ff51141704a038ce219e417049038422074a480c5eb14fd23e692882e10192035c199850d0d25231683983f1042a07d2430c5cf10c122a698788c51202240a447d441005a06fc6b7484b805a06fc79f47f1827643fa3e5c30d061e0d3417044bd812a47a221fc4bd27aa107c216947f009e099c2e4863304ea42a41299467140622a4012843f23ea260c35691ce8d470f5ca1d9074897b3c1c3e58bed059212f4425945727f62b843f886a30a2a480c20f84332a2a050c2e793dd07ae23e46e085e114061e9c7d391d51ee61afc2ca86e28d474f049f79455281a51447f88c0a897b4f5421987cb2406050c2e58bed0d46212c57084890a2a12f4787484b8f964f54a8592028f972fb41648de70f962e34219841f295e223c35885cf1095223e219841f1bce223c2f091b303a6034c06a90231ce1223e311907f104e1ebc4479515004e074c108950b03f11f2e48d930515261f2c3f84de78b962ba4a9e85e10cfe47a46f392c710c254825f6cf0705923b9c0e18bec9dcf07d40fb8025009a1a8c20284372a063f8c7734bed804a4f5421995030d4603449634b8da7f61fc45f691fb07ae50147548b8317162d9c80b8b8ca80b2a345558aad154a405e2479016a3f73064600858528092fb66308b4f18be2fb461f8c59057e1af4333848f0b0a47eaa28c3d706ae3aa454b8a8d0b1e54ea8adc3572a613aa61369450950b0b941fb48a98a2a47542be821d150a54942d8443fa7f62b84454886d087e3aa41eb8dc10b321ea43d388071ee61a54371443fa7f62af45788b2115f610fc27d848f22b552162c0858b17f9519e3388656a7bb29b45a08c0112ea1af42c593dc8f974fec43687cb280b308c5368b411802306435e826d091e5212501d3c709de280a47cc3d70a2a23e48ea857d0b2a06ac6e087a90f4e1e547b983bd28031a843714dc187ae52d4a00858b151923e62ef93c701ae0354271952507de370447c47cb87ae50043d487a7100e3dcc34a86bd0dc21f2c371540187ae519ca5a86bd06ae54ea754cc23180230642478ea8921f198c3308c3c897b3aa41eb84bd0d7a50041368a83151a13ec487540187ae22f49ec9075057606ac3bf86570af23dcc33285950dc912f65ad8b6728ce13ec2c587a90f8e))))) (q (q (q (ReplayFast.packedGroup 6 0x10046c4800f07fe1be46c7831901de134402b87190e2e1c3c3d28767096a1df433785e30be635f42db8d8d2ad615bc8c68d7b244a1f4693b8d7e8efb162c2008cef0cbe22ca37cc31901de134402b84610efa1be481d82b505560ac467c8d831afa35ec87e90331af2361410087d124460ffc00784010e321c3c6c487a50b7612d48c98d8d0c7a2daa3e8c77d0df240ec1588d7b056a33e46c190fd1af20aac6be90331b0a0804077831906920b8c26880570f7641543f390572326021c31e8fc91afd1be637c82b505560ac467c8d831afa35ec87e90331af20fd46c246f98bce118426886f9088e1eec3fd862e8df30c64077877d068e179c23084d100ae003c37c844b0f7641543fd87e70fa2415c318910329ca0f742d0858b20b11be6007831901de1df41a385e708c2134402b8cef2bda1f44404905729ca440c2c5859d0d960f7437c55ed8bce11843fc85410c611df62f38461063213443bb87730efa41543df87d32446112c8c994e507fe10042cd863d096a36245b58d8cabd705c4af4cd832bcf06542338cf8aba748846bb5173a322363c1538d7b22e6360aa05c5fd010240a423e801b1b0e574c0b545fd832a360a2fbc5fd0bed4cfe23a933ea42f026c0fc4e25a96a485c9f249818aaa26024a0c9410a9a25226edc54f1815369e6d38dda9753502c62e4ba797522e9c1ef8be897530f641eb8b9697332ea41ec83d71731387e71185b71c49348e69181811c3d4d6e5ce8be397c60f5c1ec935a97c715345f1506581ca4192624cc4913fe04cc5a755e587720b1aaf1c17d02bd578607590c8abbf038c25c84cf0e1a0242aeec4f3214a184c015845aabb707fc298815eab8b021cae255d9803a02aaaebc4e10fd95756027843caba70ddc41c414d809a0532abac323055a4382a9cc4f308b5546e29d8c78a5eb058c090470d8e1a13f2752c4e1206d3a4633895389bdb40fc7d58013088934be6978eb31da20a946ad4d2f9bda0ab41538d2e9bdb3a4c1598d3e9b874e4caa48e4a9b6f0f3c10d83c899fb370c6db8cfd055633ea6dbc2ad056a36da6e1cdc32aea3402383c7072a3534e675292f51a5134de15382ad1a7134b673082ad1a39341615982a71a3d340e6828d031a160aa46f84d039bda0aac6814d2b9a6e574c7488d2b1a6e574c7488d2c91cf0f6447355d39a6e0ac415982a71a7934ae1558d2aaba3198c17d55cf8d7a4b9a5e4c6cb1791573607d95cb808601f27a4d20b086935b66b684691e91518e09994631fb557261eb87e10b723ffaae3c6b91f095636099958c9dbb3b749dc4645891e197c3228564ab8b0c747f14ded855a0ad46f655c38d5e1acc30b48318b1a20c25f6c35717d93a4615682b505663a42ae0d0750f021ea48474eed8a26159a6b5c5eb1ad5371e7768dc6ab7f40c40db53898d5e4e22876c83721da4b0230fc61f20fd56f6015802906d556ee32f8593100d56e62c6858913d9554e014851b0afa554c2bb49f78b1a27daadbc30106560f3c10d80d8ab6b162451255b38b1a162450f49ef8b0216344f755b1ab5e0b3ca5955af805a072c79f55ad8b9600a41698369238e1c741e784ef039612aaad5c2d326c656a618680f5015542ce1eb90b30fc104961ad812506e124ce1eb89330fc1569e19c86569f3b15cc7ce55a582120572ad1c247054a0a32ad0c6a506dd2bee57d844a8f9b1f349e7559f8df601aaacec09f061d566e26491b0ab33082ca8f5597803215da6f3c6c71bcd04b6512812d13a503c607b80f1090d404e0779012ab2b1b3c1d5559386ae0afc1e055918ba2195aac7c2d305ae09e2a44c2bb291156362c88fda882310442b784b2ab174814016558987460e9c10f934102d94dc62be93710aed54d635b8621200654d275bc2cf079d34ce69984671d6d54d619a83930531370627a8dc0a6df128c9d2527d87be1b1c74dc6271d3649f483f52fb89ea13b48cf52cf843a54d2755ced526dd3a6e14292ce9a6f3a6c97d8d369d373a6c15482a51d553a6e74d82af1d89561e10282091c913456028805300ae3452011c023003a52ca85cd561055e42e2a35c51506c2072ca355585827a0482abfc599262923e601e88f8a8cf0f7c1ae83ba96e32dc41e74e4b8ba2519a6d3d57f1c96369aac1c111022a15e2ac0c671233d55fe0ee8da6aafb3c4c2f58ec6a7a30c841474beb8d5a4f425d4cbeb07be2ea29d4c4df27513c3e2988f0ea0f30ccc1704f5989ca11627a3cf6b07aa41e2781cedf1d663c0c1518ed09dbf3b7c15882a71d813b7e75182ab1d251a662c086989dbb4bf49494ed79dae3b747a285f31eb13b5e7a38ed70bce3b7a7a3c5eb0bd23d1a6d3cda703ae3672725c1db1c9555ee0ee81db1ca555e61368b88aaef2cbc1368ac4aaeb0aa46dd5561806a5582ab9c2b500e555c601a806ca6070624981556f853e0a6c1c79002aadb00c4048526f821a056a16cd26f05b1462e10d83c7231555ae27692c6aad305fcab3c531128555962048438a17342e41a255638bf61ada70bc2011c2d5586157806aaabf0ab42f586e6aabb11cc229555b8802135c2235559806201b2aabc4e3276155561ae83bcaaa708740e65551844205c26cdc087010a366aa9fc5dd2a7d404e18c90132075553e0bb8d82aa9b0c4c1a5554ba09e0c04132554984b60cbc14c5547a72a01040649028aa53) (ReplayFast.packedGroup 6 0x362ab2dc45d08b1589eb138d80a25f17ac2f48d87225e3642b2cc3371b22035c06986dd2c95595e1978d7f010e0ca46c083371b22014c18880d701a603bc26a87190e221e94396866f0c861b746c48d8d0b6615742b98d77246e59561dc81b6aca7082c02983791ea2415c831875300220a427a8c00b001a3d427dbc0ef06220cd41988d7d1afe57c4af98d7b0e9e3edc3fd565185221c9495f564f9aea0e646c25649ac9258d467c56498c26361c3008d8f01b600d423482b300de1c0cb24877b1b02593618982e5068d424e1cc81730232424ab24c0ff1af2040cb14501da03a01bab21c1031b16591c06d80fb19f2040c6c580ff1af2590c6be80c92c9a361cb24829aac9b03fc6bc80fb19f2040c6c580db0196031c78285332c9716c46c656498056032c22d5647899e1344b22cd892a8a361ab21c08702fa07fc18d82a522f640dc98c837709a613546c28d8d276e3642b20c17502fa58fe0b58d74ac130c4c1729125212d49862999608a22f083410482031aea35dc6bc911724c233e2b1ec7b32a9e3de47b48d870bc6180422584691b1d3f2e22e80db1b1646ac07e84791af233e47e58d8eac7713546c55639844616c2b1bcd83206635eab1ac0f91af203f4b1456338c7a0b82b18c013002a056c392828aac5f1ee43dd8fad2032056c008828aac5b1a3c6c7562b9f0e362ab14c5c11b15589e3418d8eac4b016407d80d8ac3f3634296961eac470edc0ea81ccac3f3634af487b300ea05d406d8445001e00246c1806d071a0e248338d7d24be3612b0ec201062e1fb2b0dc087063a415a03ac0752c3e439e0c98d828fdf0c5418d8d8121ce35fa03ac19100ea362cb0e8d85072a0e743f78d8709be444c19c8d908fdf10347c34075832a016c26884cf09aa361c6c48d91081655147d2961b0d9e184c03a87eeac3f133467c81a9071a0e441c283891afa3614b0f961d055a362c6c784d109aa361c6c885ff29a158868d584d109a6361c86c8d8cac3f33e40ba8377016a13340d48391070a0e246c2961d1b1613442368d8700e6534437d85e32c3d58766bc961d020603f46c08cf903520fd41c68d7d055229be53a854114dd58760b3805b02ea0ddc2fe8cf903520e341c883851afa58746c3840d08e6452ab0fd02b27a1587605a80c1099a119c26f8d9101b20ccc1968d7f1b0209341548289203a01cab0dc4cd09a2134c26a8d871b1a36442058fb100ee3e82b0cc2a52c2f360c1c68d7ca45b43ec91656159b06584e1c68d74ac231a0c6c8560d8b763632ae9c4470bd6363a930c45f00ae360407782af006a01bc37d902b2c1a35f418a82472aea0a246c8837709ea13bc6c68d8924c2083410495d31ae9583622f8d8101de0abc01a806f0e061dec37d87b32c1a178cb078d9109ea13bc6c68d890a5a4f3ab07cd81055e03bc18c9277068e0b946bf560da1a23624277859d1b21582e07c91ab19f2117c1578035101158260b98d74ac0b581400e847700f9581eaf78d8aac0b032c23b802b1f6150367d880cb00f9444e26e940d1b191c8e1098722901303a4037419d808606746c147fb85ca444a3bed5f11afa094c077880920aa1f9c26f80570b3a178c93b926b1afe0cd49368d85041635d414e8775871a360a2cec46309be2044868844b0efa36242ce87fb1b190d263218313010e4894172903d0eea1c441ee8348ac0701c415682b31afa4e546bd4769863e1da2b00c4ed082157feaa4954f870e360a921cfa51b0d08e69ef83b7078e35dc91b92c1205a490c6c681752a9e075411c8d78abfb11dcae555fb80aa1c6413f87c5002a125a995c087265557e66bf90731aed57de8c38d8ca27b0a3c81c902b0006567a7b0c0fd1ec211742b14f619ec203ac6bc90fd1b053d867cc8d8f0646137c2f995f32bda2024337863d0eee550c1a583dd1b0a44f47b084012beb555c6c455f385560a8c1548d8f1af633e4af88f991b1557c6aba8cf91b0643f4af7c5c11af157b62f984df20aa1d4c223801525a955d607783230552118c9d455578986555aa72c2171b1953863408d8ea81b1344a068d8aa31b15cc7dd4631816217a4155874f0eb21e94318863d0c8636248c68fbaa27b17a4155831500aa09140068015000e09346bf833105b60b8417183c7068e35dc3bb905520ce488c0378d8719f244f46c684e104120f0a89ec05f066213c4111940d247e362c07c84d529c207f46bc463187a617a4155831522aa137c26a84e109b6361c6c58d8d1b12017c1118631049a35fc19891a9281a35e467c913d264e0a3a318c40b0bd20aac18a828b0c623e1c67c46318eb21ff43188fff108a1ebc3a9877706960fe489ed02b0df63f2e0c4957285bb17a415583150786021c042800d1afe35dc89e828b078e0cc4171875905ba1e9431e866e87870c5402a827f0e2e416c122824d0fce0b8c6bf866f243e3f2c31e83c319e14fd62f491832ae946360fd80bf27ea13e49b291ab1af207f4101918ca6cb13ac02f85e905560c5491f8d7f0e9e1d643d2866f0c7a130c9e95193841e081c8c6cd8d0ae635da8c1c003001a460a8c2c089099e4382881c11b2419436610b84f10b6140ee6ba924d21b122ce25a88b31b0a081c9dd8d76916713b405880bd03f653e41f7863d0ca20edc27e8d7f230a1f3a3fdd3bb1aee081c1028d851aea0cd41cc93648efb)) (q (ReplayFast.packedGroup 6 0x85c97595dd1aee35e46c78d9101ca4b4475290e9006a35ea825c22501a60a64aa4825d2c0a35fc6c3904b1aea14c4ab88223043a36146bb83d10772299aab8c19d230b35e42dc8d8ca09735fc10f8219044236146bb83d11b1a0ee42968a668bfb17f48144225acd633e489782249f571ca43de844a8a0f1a3c6c0422583f6034c67c82251b1e141c9359277053e35ec8c28d7f06ee0abcb0c8d91010e0c7c6c08d751b060e1c3478fab1b1635e4b2380e9042248dc7f14507844a363c3008d910a0e35d410f82212095141e1128d8f0c0236443038d8709be33e4af185071b1a088c10b9570abc70ebc6c155719f5635e2283cd870a6636442f181fb06ee057c39487bd206e1134033800f00263f8c192831f2bfe3612112ccf903f6034c97582b3056a36346bd8d831b024e54935838d070e0e0c1bb838f1aea36141128d7904223f4c6bb923705fe40b47258d7f0e420ee439692c1036e1b746c4855d0a0e3642975c2210446085c6ba82251af11126069829b0c02363c8528d8705320ddc2f181fb08ca4bac0b38d750a62057c3948fad0f7a1c04224844b001213440388d8b271f3e3c67c52eb81a60a6c3008d8f018e4bac9c78d8d0442085c6ba8d792cbe08929c7d0a51b0e14b44a752eb843e088c6ba8d8d0a5e253a917ccf903f6094c6bd8035230a48bc6c28215043e086c1118d791aea48dc6c680e50a5e01ac80f815aa45f33e4129918504b635fc12e83d3245e35e41088d7707a24baa917c25b1afe0c741e98cf904a646140438d7b006a01440fd80e500d640d4381877b222a360491786831b1a363c11082251ae948be26e95dd1b0d46166bd82b3055e589a897d24d0312084c6bc5043a08636020b7c38d02dd412e6c686dd1b0940de299844a9d4b19941bb80c701a60a64aa4829f04a635fc6bd8087063e40dc752968119f140de1bb95491afe0c7c04380d30532094c6bd801d053e07ec063903700fa581422e8d8709be14c46f680ed2cb940de67c8225206e363c26f86071b0d3eae1128d8f19f203946c281fb01a601447d58377272a552414f8d7b1afe181c30082af1b0e36446c084df2c36419cab8846320871a3c6c54fab844a363c67c80e51b0a03548258d7b055e36046c186831b223eac6c38607271d3eae0fd832509be3eac2998d8d043a35dc91b80851fc53eae7d59043010e003c6bf844d0bc649da825c2251b1e1046129922e844b33e40728d8501a603341128d91209610441598d7b1b06094c9ca9275230a0e3c1c183770bc6182c6c386b708d244bc6c6821d1aee0ea43948fad0f7a1c04916806d0a3a002440884471b16135c91d4411a09608946c88cf901ca36140fd80d501a60144af18377201635ec01a8af50532552403585e30c22184c1228d7f0df6419c8018d87063a586c3af91af09ba36246c68411043a18f4af28d76abc733e407281fb2d0635ec01a90e900d635dc37d821d0e3e363429795e2ad0708946c88cf901ca36148c28d8708d244bc0398d8d0df6087438f9137875235da825c2251b2233e40728d8503f6034c6c0831707ea0ad485c8377226e412a85cccf9056a36141fa831701ca4e546bd803521720b8c1728d7f04b63de47b482db1b0e178c32891af1b11089667c80e51b0a08946bb821d2cfb1b746c65365a06e4b8eaa480871afd4616069861324d544be07281fb08d214cc26e87b71e0a0c9418b8d8b1b221a246c04225a25e07ec67c8085044a361c2f384df08d21bb48c282b304a635ea112c22702a206ac1128085225e03543328cf925c600ac12f825304b635ec22d82b30c2a40dc80184db2cfa3622971d12f19f2461426a84db1b16362420580d508e63ec28c2c10d010a07ec0698712a25f035406380d3019a33e4059831f064a0c646bf8d851b02096c950821f043635e46ba8d7702fa44bc6bd8035056643a48aac377053144be80583e724a118c602f80d9247e0c4419a832b1afe35f46c08087049a44bc14580e725c61d6431887a508de45546c5864326ca36222d0c323055a13c427284eb1b1a362c6c4846f01d216848c24ea5842a088c6bc8ea51b195a0600e807d2d0211dc6c35681803a01f422e902904b635fc6c8831f052a009c2f184df2d02112cb4196771ae95a0e3dc8fad02ea06746bc81ff1f56056c07580ed246e36046c5821b0a06436ab40c0272cee59cab3fcd750a66363414a833504460fc2b3ec657082159ee3099538acf30c7c6c883131b025924b215677843e05cab3ad66f1b0a59c4affd5ff1afd59be18b83252cdd59c6189831f2cdf36046c8810309d2436a480c37700c2015c26880e92cde1bec83387b3205659c44808d75235a35f41c392771b0a59b46bf51ad88d20ab42f591ac92030184b3786fb0f6659c427c84690c4611041c68d7d090e0ab4480566f88c603a40ba957300e655c46c082ad1af635f4129900b071a59bc6ba567189a233e42f18463089659c4b39c5311ae959c60c995eeacdf03a4194846100ba05d42688377070e0e3c1c1829b1b0a178c105966f1af655c437d87b30e3e20440098158acdf082c916804f04ea041c17f95c51afd59b6105961aacd73e3c0ce960682df0a64013816eacd320241598d7b1b060e34805566780ba0e5c35b90fb02363db428f566588fa363ab31c19d2bdd59862008446acbf010c814565d9f1e) (q (ReplayFast.packedGroup 6 0xc546c080cd062202e4b128cf90042495c6bc80c1020e00a42b092c10e5e1cd483387c5092e00242008d871fa2117482d40bb9afa03341908d850636476c6bf40b99afa0c846c28311019a0fbc1918d9109de36242798d87080213d46c680210fde362c18d8d7f062a36041908d85018202ec05c81070052006c1db9441078e35dc2b092c10e5e1cd482a87c5092e18f46b78d7b048e1bac01a8cf92322117cae947ef8646364406684e90fdd57feb38831b1af957961068209040635d46bb8d79022e0334873816cabaf00ac22d84f12ae316dc6c645a18bd21682aa1c6431afd4fd623c914aa7a30c8c29985f32ca14efe26a84df1b1620846c3538f863a35fa975c20b20ce014c141961b1afe1bec3d9800b00261fb41908d7d2cd633e493b85e30c2620446c347d18416014c141817d26924e1437d90670f661c7c0ac800b00264bac6c895dd1b0e1344408961b0bc61f429c2c28321f601b422e846308de361c6c7860708ad4d2610580530506000c0048005006a05646bd8729208249d43de85e31022361c3098d9125d71354192905692530aa4494523782ea09028a3c4f3019a44de1969624a25f0ce484fc0cd07e141be196906ea0b703940c4806c9fa71104332868f0c3520663ac902b0f7a1bec223800900e120364068d828a0f49dc14d8d7f048a0b0e18f82c2844b021c172905a82df406495b40cd82de33e4066845d018e572a0b7c0cd044a11b46c540cd844a362c06684d31b1a085caf740cd844a362c7e98d790a0e08946c5828302de3f4c6bc80cd103235d2066c0cd1afa01541128d8b0506427c0fd832120ae1d4c1bc8291002205fc7f1509f844a362c14180cd1afa021405c8d770432086c10e8d751b0a36342979652a097100c8a34fd3844a362c14180cd1afa07ec0ce82130422085467c8d751aee48dc6c2808506420de48978fe288933604143d6111b1d0a0e07480ed1fa505be1128d8b02de598c67c416f889203346be8321050e0a0c6c29349270a05ba224c5e30892361c0668d7d01aa44bc8bc8d8f055a44dc001904a935b01b40048446889308946c584491aea084c6bc881984425832283cd8504465832224c2251b1613440668d7d0a6211246bc819d0422085467c8d771b0a03a441e4449ac5208969c782251b1e11fc22484531b0d11262248d85043635dc04282231b1a087c6ba9349044a363c0668d7d03f61374299887b0a0d11261128d8f0a0e11246ba82131af2039410c8d77010a08846c682251b1e03346be82a9019a35f4190805503f61a048268d912bae1dca224d12f019a35f41128d8f08920aa42834449819a35f41128d8f03f64c640738506844b03346be82ad103203946bc8213042208546ba8d771b0a0de48978225213e1c9c7d6800720321c0422485e327a1206640c80cd1afa0ab40fd92eb1b0e17ac2349543064236149a489ad270b407c03952eba25e4baa9a4c215043e35e40be8d74a5d749746c48089103244de0668d7d055a44dc6c6847100e61bec833871f24be361410f821b1aea35dc2979237277d49762398fa4a09744bc0668d7d00aa07ec81a80851aee086410d904aa2db0ab419193f4a22b17443288618903303346be82ad016a44dc6c684d91b12206422e84c32995206688a8d91016a44dc6c684dd1b0e206437d912f00e544de0668d7d03f6088411182171aea44dc6c25115816a03040668d7d03f613846c682210446412e81d8d84903340ac395871f018203346be904b0bc61d3c145828f1afe091400891151aea0de46c28215044635e46c6852f103144560fd80d501a608641108d771b1a13646c4840b0ca20b8425983b722d9412e05a80cd1afa07ec88a8d852096363411082171aea44de9c28d78a22b088c6c6904b89b255146c4502d81d6039c7e9cd79033a33e24d6c1fb043e086c1118d75246e4d246c6434b86320d2a224c06b00e203a42348d8b0b5a361a112c213042235d48168d7682df085410f821b1af244dc6ba40cd8892033467c87752095033622480d3019a05d40b78d82819b033422482131af2039402882211b1a087c6c2822503f6034c035870320ce1dec4d682992a92094c6bf8d7b222a586c6c084e109a63644752c6891b1526b63ba8448819b112406980cd006a35ec129829b05321b3c1cb8169245911261128d7508923644b358cf91fa644bc75289aca45f553c6c250a58c0e0a6a7e9cd75044a07ec0698cf9225e26b407292eb24ba3eb4380807300d611c423380351b1e361c9688d7a889335d411280d3245e0a6422490a506ee361cab88cf902fa35e41088217042a35dc91b8d8d1b0a3f4c89d55719aea53960ce817f1af148beb358cf9245e35e4ab894e4a45f33e46ba822702fa0684917557184a635ec01a825b1afe021c12e822503f635e410882151aee0f446c283b9063a55c434186891b1e362c23780e909a6432aab8cd7f1af6360418482e514793f4e3908729207a1ef4ab8824504a6096c6bd8d7f05820b8c1728fd31b0155c614d90a50bc618046c38d8f09ba11a481b49ad9af208546c282171b1a08944d68449289f1b746c849ad9af208546c282111aee089406a80d3019a33bc12e825304b635ec6bf83d10772252c11b89ad14c216340f387410e7e1b6c3d682ed147a513c18452eb99f20894069912f0a5e14c46c68d87043a) (ReplayFast.packedGroup 6 0x9349d480d70172041c014903d0e5a0b1c0db863d0c8620a62ae84b31b110e7e3b080d70236046401488291afa0e7c6c3894b8c2a116a1cfc8291afa40b49c78cf909be009c08c811b2816360c08b8d770ec20cd46c2832f1afe0ee408c83d12752021405c8027071a0a742f1839f0dda579c4a5540b856a363c6c1838d053a1814ab1538f8ec2032400d85fc90531d84064801b271e0aa4af982ab19f2361c4148d8ea71f40b49d4876101ae045c6bb8085017200a49c78d8d09c2502c67c8f611b0e57b42f185e92cca1152af6c19d1af2015481687170ef64cac6bf8331209a36127b0d02d0be64c8c6bd95f11ec2362a870d0e122da178c8bc8d8eabd701cc22e8fb0a71f4e3c26a84df1b164f1c6c3538f80aa40b49d48761022e35dc042811b023202e401487170ef640649c78d85281633e40ce904d1af1502e9d48055022e35dc04280b920ae1d8406b8029019a502c6c385f32bda40e41bb95eaa817116c7d885e308ba43829c7d02d01ae0324066833105ba35fc6c7824d28164b5467c938f1b0d4ea63b080d70192045c6bb811b023202e40148021016202fc10481fd040e36346bc8d851f42067492b83351b2233e46c08d7d05524e3c6c3846727514e3e06686311b1e17e422d4faf88be4ea467c47618ec2361406683f1135b0e246c14779855a58b23b2c4cd020e009c27984f509de361c6c68d890ac24b04200938e8ec33ebc6be8055022e35dc04281190172041c01383d3040e1d94aa8877920621d8426684f309ea13bc38c8d871b1a36243e28561258210041dc89ad092d1d863bc90310eca554408b8d77040e0f4c7d78d7d010a046c08c80b9004e03343b085e3081e17dc6c38d8f2b1e58446bf95ff0b6218f43288d8d1b1213742b095faac23081c05c8107005209341dc932b0e9e06dc26b87510aba362481e84b30c7a0b1aac7c0cd05560ab46c0962519f11d863bc90310eca554408b8d77040e0f4c7d78d7d0232041c01480272b1e5844b0c8d890ec257fc7d18d7f0aba5952b0cc0290eca5844a9c8d872aa2045c6bb80850172081c7d78d7d00aa563c38c87c5080219f4066863d2312125ab08c7652aa2045c6bb80850172081c7d78d7d00aa00a408c811b2b1e1c643e2877920620f4c08380271b1a58446c4856125820ee46bf95ff0c7a125c2009118ac2335dc3b0857909651d8602a863d0ca21d846bf558fac1a363426e9119aa72361a3bcc7652aa2045c6bb82071f5e35f402a80850236046405c80c30ef213442678d871b12103caa247798052046408d87650e02045c6bb8207010a02e47d78d7d00aa55440618021019a133406c958f1b1a1de46c591ab21ea03f46bc8d81223233e2ac7c4d309ba362c6c38103081e4b4c7e58d80aaa3008406680db050603642748d8a8ecb00840668d910eca036c14180d91b16139cb3e49ad8c7a57fc6bf47659b221d94b3e92fb0052455c6c38d831f5e35f42f98055022e35dc04280b9040e415c83390552b1e55440ba81952bce26b467c558f9f5e35f42f98055022e35dc04280b9040e1c5c80c83d30236046400d802706ee0e4495b829120721adc6bf82472be64b746bd8d810b96563c92852fb89be136cb2247659b2203342f196110d9e05c43b28d910dba363497d960d819a16c23b2c1171aee081c1e98faf1afa015408c80b9004e57fc6bf824d07721d9416082c71b060b8c32181951b1233e4b06932b054a46cc6bd56119b22045c6bb820707a63ebc6be8055010a046c08c80b9020e00a401386b70ba257fc6bf824d07721d9416386431b1258340619031036e15747d1967cac1b00a401080cd099a135426f84ad1b16361c27f914a8ecb021405c81070eca40f48188711036e137c26d855d1b0e3eec6c455ff87960b827d7c7751f5d185630686150d6d4e3e24b83b72c650e7e066817502e102e6188802701720e7c14c519b9b1646ac08180fd1af2360467c817d08d255ca1cfd38f1b22466c6c3839f0172030408380cd06ee0d94b0685e30c0219ec4478d8f023614746ba85b31b1a44ec8d387291b121ef432890371afe1184aff8d8aac1b02e418895d3804e0a6a9c7c0b90622009c14c8325271e36128cdc0b9233648bc05c8029064a59ec6c8538faa9e02e28cdc0b906223ebe0138298873f02e41888027053202e41cf8d91064a48ba1f9cfaf02c10e7e05c8311020e009cae984e909e613d42778d8b1b0e36346c483f305420ddc22f839f1aea14cc89d8faf9f5e4f3a1cfc02701720c441f982a1022e046c1cf83991b0a466c9c750dd86ca045c1cc83ca87e7574c2798d8709de362420084f51b1a13a46c580b90182041c014801b0042178c3008d8f08c2111c3da872d07e60edca2092c1111e047c6bb43f3aba6178c2778d8909ea36342798d8701720c440838027019a0b846bf831d1b0a0fcc86e83772c0b469c6ba55d381720c440108027019a0364ae982e11afe0c746c2829b2c9258daae9c311004202e4014801b004e5104ae9829b111f182c44755d380520edc05c8311020e033408d851d023e35d42598d771b1219f42f186131b0e43b405dc5b31b1902e61888021004e03346be8315063636046bf80b90176437c16d40bb9afa0c846c280b9017658e46c647358a3a16ca05dcd7d063635fc1918d910ca2362431e83211b0a02ec1e38d77076e)))) (q (q (ReplayFast.packedGroup 6 0x6dc2ae86570966362496080ba873f06ac1608d8700ca35d401080cd0c460e7c19b955107c6133426880d91b1646ac8cd810301fa35e437d8d8119f21c7c1d4817d06ee42e21f1c065058206ac311839f066e55443058d75040a02146c380530172041c014801b0042009c06680c31f5a0f8c89d8d8d09ea16cc28e920d05310e7e48295c30c2e1ac409042dd89ca362a160c2dd19f218542f1839f06ee01946ba80b9005200841608d7d06f236142ff80b1041a07fc10281531b1a35e46bb84f120e6495c6bf8d81049a0aa4145902b0df657aa2ffc0651aea0e7c1608d7d06f2361416e8cf90bfe18542f18377017203341f8847d86560cc46c08d7f205a0aa499542c185ba33e42ff8615073e0ddc0328d7500a6009c30390852a920a646c78d811afe0cd481682b51b0a082c160926d07aa1decaa642dd8c2a178c1cf837700ca35d4013819d1af207fc16e8d8506f235f43ab829908f6595c6c542dd8eae01946ba819d1af207fc2ff861500420334228847b08fa58d46c58d8f01b20a0c19c832b066a36446c082dd1af91d5e014801b281917fe2ff87571b0917fe2ff8cf9017e18542f1839f06ee01946ba8029004e0de46be82992cae58aa3abc5ff19f213340148021019a58d406c83391b223e1cb1d45ff80ca17fc92687568bff133430a839f06ee009c0668763019217fc6c782b5055a360486d8d7c8bff181c2ff8d7d1b220aa426a8d810ef2362a3b1c0cd053235f415682a91b1e36042ff93bf1b211d5e3ab80b5099a00a4af5476186f24edc6c24757899a041c05f80651aea1bec38f815b019a14bcb2547339b0a48fc6bf472f80ca35d401080cd0e5d1856014861508b51cbe8b281031b0a436c1bc8d7c8e4b0f1c6bf461580ca35d405c8107099a13c427584e51b1a36246c5820d01120a0c30a8603207d19a60be8d788c07180c6ba461580ca35d4278852f1b190e7e0328d750172041c1cf84cd09e213ac2728d8d1b12362c1068089050614bc831439f80523ec4032845d0c2a3eb4380872519f219a46be839f1b02493481695730bf351446c7439f804e03341cf83290bf119a63928cf90c2a3eb438087272032117405c86ff0cd2360405a839e8e4b067423d96068cd3117405c8669055a11d46c746698cd201ba37fc2a9125219a600382888c2b01946ba8615041a58346c6461580ca35d408381590c0753949268cf88bfb184c34943d1855a460c81c439f80ca35d402980b9020e00a41e8832d06520cac1938d911afa36146bf820b010e0e7c82b82831b163ec423c8d8f0bd24adc80c847b0e4e33e4926918e8b4b1c9495b43d180ca35d405c81070052008406680d91042589406d80ff1b1633e46bc817d03fe05647f18fad010a000c3808d7700da047408f845d08de180c6c742c1810e01946ba80b9020e009c066820b058236041e88d7d0652169486d962501fe33e46bc817d0b4e3f8c2fcd3bf1b22184c14d45a786520f8e013915487a316940328d7506f209341608d810416021c02980b900520084066839f0ec6415c163863d0cd23644196914701b219f467c80ff0bfe35e46c7817d2b1e4082160c0651aea082c0438053017200a41608d7707a236241f18d7d06f216941cf879f20ae468426784d91af2362c6c693b503823e321f1c3e30b4b13c4279944f1b190f8e1608d77023a047c30a940a87a30b046bb811f023a00a427583d1129635f21e8c4eb058235dc0328d750416021c02980b9020e00a41268379073e1d8c3cf9057058e425c1f1863d067e463480a8d8d0eaa169c7d692ae873f1d4c89a92b68583041c0328d7504160b040db80b9010e15741e8839f1afa0de42d28d8d0052116c2f192b70eaa43643d091a11af10f4627884eb1b1a15846c4439f817201946ba820b00a60aec1cf926d0fce00a41e88d912816178c306923d1b12190c33745f786ee0a721cfc029099a0e7c1e8c61308b50e7e2668d9109b650146c442c180ca35d4105808700a602e4397903120ce030c0b88d7d05820cdc6c884d51b1616b419b8d9109aa362c26680650052181c6c78f871f6233e422e924d2ae50b0626680290042033406c845b0c26364426a8fcb1f6105c639987a30ece1cbc3a9824d06f20b04144833f2241019601480651b220e7c88c801b0ec203240328d91065a360419b8d7d0bee0ce46c2902d0172360c2fc8cf902e205d4af3819300e61bfc6bc41718ec201946c883371afa0f441998d7f003603241968d810bee40541bb80cd02e117e60ca90288bef0aa42fe8cf887a31d840328d91066e35f402a81171aee0ce46c283331afe0ee4126832d1b0240b49d480d7010a02e408380290ea21d4c81e872d20ae0b1c0db84d70c7a20a21cfc76100ca364419b8d7d066635fc126832d1b0240b419c8d8501ae045c6bb811b023202e42f1840f0bee361c6c782ab2c221d5c1454065a7521d8408b8d77010a046c08c80b9073e360419383291afe35f49c7875100ca178c3a7917319f20ab46c783d10bf2361a1e8cd7d00aa137c38882831fa6362a032d38f0ea21d841cf8d81065235f402a81171aee0cac6c283271afe0ee4126811907a24ea404280b925f61c44ab18d870be64b548b98d8319f203940328d79032625caab1c76101ae502e014845aa71f045c6bb8761073e36041958d85064e35fc1dc83291afa) (q (ReplayFast.packedGroup 6 0x57cc7db874f1b161d643de92672475058606b849702aa35f40078d8d0582361c0328d75020e02c4141902d1b163604397832d064e05846c88d7f0e4e17cc0b74535892e05546be80651aea02e40838339066636146bf820b06f243ba1dcc49702aa35f40078d8d00d235dc0328d750172041c2b98d8901120ee429a8d910672361410590d48a6b0ee40348d77001e36342b98d890aba125c0aa8d7d0582361c0328d75017217ccb2992691b0a190c1988d7e8773035c24b800f1b1a01946ba810701620a0c8168d8b1b021cbc196832702c236446bf87210f820ee224bc2c11b0e0194b394155801e36340aa832f1afe0cdc6c8808701720ca46c0902d00ca35d402983351b0a082c38c87c50772035c06685aa877301a46bb82c11b0e15742b98d651b1105560aa83b90582361c0328d75020e009cb358cf908c6574c2f1844b0f723eb414c8377255e48ba0aac3b9001e36340348d770582361c0328d750172009c24b81552cd633e40be8d790b4a362429a86f0892f125cb358cf8892f01946ba800f1b1a05c405c8107004e125c389820b1b0a009c1f145a789ea422a2d2c4ed1f39125e0078d8d00d235dc0668089261a36221dcc00f1b1a05c40348d7700ca35d405c81070042009c0668d8b2352139c6bc80d903fe03f467c817d0b5615cc6c480890e2505c601080cd01b60a0c06c84e71b15003e01381711afa0ee419a915502e235f41dc833500ca35d410682c11b0e14cc0348d77023e047405c8107004e44ec39487bd092e418c0438089001e35fc6c4844d078e178c9ef82a10ca60e6c35b4497804e16921dcc1711afa009c6c283b9092e40b46c083290b4b17dc29ac5e30535125e6c282c11b0e041c0328d75077244ec82081711afa083429980530172418cb0d8d7f065e0e7ca2743b982e235f41bb80272cb20a620b8c0651aea05c41bc85351b0905c60b88d810582361c1dc8d910be6125c0328d75041a14cc05c81070bee3d44831453582e236041608d87077236442f98497019a4c9a24bc2c11b0e01946ba8107064e0cac6bf8d8506f2169489d43b982e2360419683b9073f01a46bb8029004e021c0448d7f073e36221dcc1711b020cb4aa880651aea08341608d870a6602e4083906306ee0de48978d8482e301946ba820d0582361c29980b9020e40b40b88cf9033a35e424b8d91077212ce0bf903e8773009c04380891afe36241dc865120f1125e81680651aea08341608d870a6602e423ec5f32be602ea1dcc0691aee0b046c380651aea041c1db83c71b0a0de489d90ad234105c681680651aea08341608d870a6601a46bb80b90052009c15480bb0be636440b88087011235fc6c48333073f13bc32882e1039612ca0b8c0651aea02e41068d830582361c2998107207e4cdc83140bba36e47242264069817601a46c8839f1afa01946ba8205010a0b046c380b9020e0084066832d2aa205c406c962501fe040c67c8d791b1605f4268949d1fc636341bb876082e301a46c880651aea081404282c11b0e014c05c84cd09de13d427487191b1236346c587bd080214cc22f8444817701946ba839f1afa05c41bc8d8506ee360405d909e82e3360405d839f1afa0b046c380651aea008406681711b0a0ee426684d1222603648d58cf9102e35e21dccd81205a01a46c880651aea081404282c11b0e02e408380cd20c614cc6c6824f89ea16c20b8c0bb205a01a46c8839f1afa01946ba8205010a0b046c380530172008401380cd02e21c4441e85a70b661cb43e085331afe0edc6c6876505c2036431e86511b12100424b855d1f6905c61608d8700ca35d401080cd099a134406c8d8b01fa46ac67c93391af102ee81680691b220e7c6be80651aea08141608d870172041c06680d706720ccc6c28d7f06f20ee40b885a7036e13742ae80ba80d30e7c6be80651aea081404282c11b0e02e42f984df00d214d46c0902d1ec2093c67c837908fa361229ac06901ae0b046c3839f1afa01946ba8205020e0334193832b1afe361412683b906f24f4441c8d8d0ea21cb48c481b680d30b046c3839f1afa17cc0328d75020e008406680690a6a036c14185f701b2362c1bc84e709c636146c68d89224a43b229ac0651aea0e7c6be824f06f23614034909e849f0b042ff8d8680d30b046c384df073e35f42f98065035635d4102808500a602e40838021019a33bc1bb83650242143c2fb87170e323f8c831903920321ef429985352be60a446c68d81002a091c12790f5088e1d6c6c5806908c20ae22fbc2c11b0e01946ba81070042033406d828301b2362c27384e31b1a469c6c4439f804e0e7c2fb902d26c236022fbc1ab073e18540138757065e0cd41948d7f1b0a36042fb85a68eaf0e7cae946158582361c0328021004e033426684df09ba36446c68337054203641b281210a3a3ed21cfc027073e0cd41f1d54f05310e7e1cf8d8f07c60a0c816904287c736141cf8d8f0bf618041f182c11b0e36442ffc4df00ca35d410280850172041c29890628b6701946ba8085040a041c05c8fe302ea014c388872d1f9e06cc6bc81d50479169e0328d75010a081408380b91fc605d402987110e5a45ac1dc81d51f9e08f46bc43e38582361c6c884df00ca35d4102808500a602e40838029004e03341bb85a71b0240b414c95490e22035c6bf872d0772) (ReplayFast.packedGroup 6 0xab4442966b19f201c402e8d7d055a02cc067805a82e3568c01a901c80b7016c6ba966b19f2033430a8846819f1b3c02f805d0c464e2402d83a70c36361cb358cf912023a92059c0710166033c84f40b3acd633e402e8d7d055a017c6c3805b016635d4311800f019a36148fd8321041619a498c84d102ea59046c580b5a0ba35e2038d66b19f2003c03882ad056635f46bd8d832016094c1c78383245901c62fb8d912cd633e406680711afa02d487180d91afe05c43a7902b0df608e4b35847119f101c62d085f71b22188cb358cf9001e033486d84cd0eae361cae184690506362c27184e72cea36246c6840101721ef438285ff201635ec01a872f00e202cc3acc17502d517feb358cf9080202e43de8705011211a406686cf096617fc376807101ca05d49b48d788507003c141872f1af6402c12986cf24591d5e2788d8d0652033441085b71b151686b358cf9019a16846be83e3065249d46bd87550e5e361c41084531b151d56b358cf9001e0394059880d1af11d46801829a8e5f59ac67c8469006a133400780cd235e01bc6c486fb09da1ecc6c6844b206e585493045a18bee3644b358cf9019a0c8c05a90e301b235fc0b8874f20561bec2d08d8709be19a22d0d65b2cd633e411cc07302ea08e492640b5864659ac67c84cd016a19a42d08d868cd311a437340b5acd633e405a80b28bef59ac67c80cd00ca0cb46c580d90506133427984ef09ea361c6c48d8d21a202243dd9055203219a438991af006a35ec93a85f71af91c4eb358cf9055a0acc6be92751af519a606680651b1659ac67c84ef1b1213cc6c390d10f7a1c143dd901920aa022427a8d8d099a11bc141832d0bee35f430885ff2cd201b46ba81750c2b4da433445ffacd633e40078005006a35ec8058253245a0ddc1cb96048bef59ac67c80cd24be46b49938d848b6703342dd964a8a6b13bc89b4225867a364427a8d8d00ae0a0c266825304b635ec6bf8313044a12cc88b45079b0240b427984eb1b22362414d825304b635ec6bf82b1249112ce106820f2c9d114e2299570892f575c852445389e244e21f1c0cd21b60ee69c980ff1af2040c6c5839f9b060ddc1c68387071e0e0c6ba87d11b090b061548315205a003c06690670ea601cc37f8175249a0ddc0b5419d9aea082c81d416f88064cfa05ac0e5058235e2059d02d1b020a0c6c580cd00c205c44108d871aea14c40ce8d75205a36041418d8b019a01840b888211b0e11a405a80b1016605bc6c690f509ce01746be958f0bd658c4b17844682df06746ba902d1b020a0c6c580cd00c205c44108d8708d202d4058839f02de40dc02e85eb1af90e7e23487b90f7a3eb4382815f26960ddc0029602833b03946bc82831b1603340ce417199f240b46c080b5001e03341968329064e36446be8d7f0bd20ab43a781711b0e11a440c817502da49320b8ccf901ca35e40b882c1a1ce08e600780cd02d905c60728d790506362c0668d7502e206760ba905c82e340b46c083291afa0cac6c28379055a0cb46c885e9064e35fc3a7902b0df61d547d682831b1602c40ac800500e21174229416f819a036c1418d8b205a36048378d91104203646c384e3017210046c4415586520f8a05dc75f019a0cd40aa8d7f0c8602ec6c3860725a235ec9128d810536575c4108d8a82ab1cac38f84db0cca1224aa4927706ee0e1c1cc919f02aa35d406d823882c30c3c90f4155866a01743d98089019a178c30385fb0c0a361c02b84010fda111c8498d75106e07fc6c68d7908be46a46c540bb866a0f4c20080570f621ecc3af84db0112359432184930b0a02ec81692250fda35ec935900d0bc60e642268d75040a537a05dc4db0c861efc6c080bb0bc619ba05dc3350ebe49ac9c985071af60e641718d752c860d4205cc469244501a6010918480cb040c8374021819a13342d8400f8582361c0348d77001e137426b8d8d27763622007c0691aee01946ba80b9020e0084066800f1b1a125c0b080bb1b220e7c27a80d902aa362c8d5910901fa35e46c08cf902fa4d520aac15502de35e20aac3b902c202ec6c8839f001e36340b8849702aa35f41608d8700ca35d402980b9004206746e0845f19f236048a084b30f761ef480c87050dfe054c03944b38582361c0aa8d7d08be008405d8d91001e36346e08d810772067467c93830bc601946ba80b900a6125c0b08171073e450427a80691aee00a49e784451b1200542b988b309550ee605d8d9102aa35f40078d8d004205bc6bc819d1b8233e41548d8082df058405d8d91073e003c6c68171092e01946ba80b9020e07fc25940bb801e36340b08171092e01a46bb82c11b0e01946ba80b9020e006c01080cd02de36048848d8b017635e40ff8f0519f2589407d84ed205236240ba8089207d02ee05d8161001e363401080691aee05bc6c091091b16125c0aa8d7d01720b046c385f3033a494c22f8cf909da549493282a51b121eec6bd87e705fe550c33740bb82c2003c6c6802100d235dc0b78d812212362c1608d8702aa35f42f98171092e01946ba80b9017607fc6bc819d1f5d05be1608d8702aa35f42f9800f1b1a05840b8849700ca35d405c80212be602ec0ff8d79033a46a467c95751b15058624b81551afa0b046c380651aea02e41dc81610a6a36442f996531b0a0cac1988d811afe))) (q (ReplayFast.packedGroup 6 0x846c380891b1213ac00a8d7d22f2249c2f48d8e833b00846c3819d1f62067405d80211b0e59ac67c805b002a35f4154902d09e613ac6c88d890112115c2f182250786361205fc0bf1b1602ec0108d8700b600546be83152cd633e4154902d00a20334043824d265649b482b85e30ece100c0ce921125a611546c48d9101ae190c80982c707ae449c6c2419dacd633e402d80151afa117416040bf817600846c3805f00b600546be83152cd633e4154902d019a139405f80d9066635fc0ce932b0bc616b20cec0bf0042361c02f84e5019a036419c820e817f06740108d8704f202fc6c48d910042361c27280cd00be0cec107923f1afe190c00a8d7d0176016c18a966b19f20aa4955874e867702fc6c480890042361c27280bb00be016c00a8d7d062a59ac67c82a9205a033419d932b044a1cca19dc0211b0e067413cc5e31eb1089605d805b002a35f418a966b19f20aa48168051001e033413f9039000e0ddc1bc90350eb235d2107cd8509ca0334107964a833b02fc6c480891b2200846c384e50176016c00a8d7d062a59ac67c82a9205a033422e8479058243846c787770c620d2c1ee8d84817f00846c39545002a03340108d8700be411402d833d1b2202fc19d8d8509ca02ec6be83152cd633e4154902d001e178c112845d08f2460c0ce817321c21b3c8c991151f7508960109242817f00846c3840b09ca02ecb358cf900b600546be82a9019a18c49fa8d8e817702ec1128d8a817702fc6c6805b002a35f418a902d2cd633e415480bb033a36140108d8700be13547d08d90844b00846c382251b22136c92e8d88844b02fc6c6805b002a35f418a902d2cd633e415480bb033a36140108d8700be3e8205fc05b002a35f418a902d2cd633e415480bb033a36140108d8700be033426984e109b2362c6c88d890672411205dc00f019a0892010c00f019a02ec05f8021044b05b403a817282a70ddc00780cd02ea054cb1f40bb802a35f405d8d8b02ae59ac67c805b05520c5481684670dcd05ae273908a82af17cc2f594e11b21008605d8d8b00b600546be83152cd633e4154902d02ae178c0b58d9129c219a426e802082d7016c00a8d7d1aea02ec6c58315205a033426f847d0a6657da0abcd7500b600546be83152cd633e4154902d00a205ac6c885f309be11f4493827f20721fb400381572b3d05ae05d8d8b00b600546be966b19f20aa4a7085eb08d2249c9c19069004300846c640bb802a35f4b358cf900b60aa418a84d1205a118c37385eb1b1e55d433f8d90802b016c816966b19f202ec19b832f1b2235fc00a8d8b044a361c23186f904f205ac6c742258176035ca2880bb066e016c00a8c62816b00b420c827a802b02ec02d966b19f2089400a82b508fe363a00ac311066e36441978d7f066a36141a4845d01ae40b4b358cf9019a0f8c00a86fb0ee601cc826817501690056043902d2cd633e402880cd0ebe1ec43f6820f040e0f846c68d770b5e0b1c9dd855d002a35a46c443e3866e364426f84731b0d09e601a82af00de1c0c3bd964c844b02ec1978d7f066e364402d902d2cd633e41128d8f056a09e46bd90c9069318f432195f484f308946c7805d001e094ca78825300b659ac67c82b501760cbc6bf83371b2201740078d890c86013c01684030812361c32e84691501089611290eb1b0d089605d832f1afe021c19a8d85066e3644188805b205a59ac67c805109be08946c49557080a130c7c5863d261e10e48c9804f0e2e35ec3b39224844b02ec1978d7f066e364426f83351b0a016c816966b19f2014420883491af505ae2088d7a8177017402d902d2cd633e402880cd044a362c8228d89011205ac6c380bb09ae100415a82af29c235ec6c18d9124d640cc9ca838d0632178c6c28d750416415c82a8467088d05ae1128d8b00ba033487b40bb844a362c02e80cd0176430c6c640bbacd633e423384d7011208946c5805d00b640b4b358cf904f2363ca708d91063202ec37690cb0bc600d49358d7a817759ac67c800f019a12cc107820d1b0a35d405d816b0df605d4039427980b659ac67c80cd01b213a46c885e706325794851422580ba016c19e966b19f2033413c8d8f056a11bc06c83e30a0e361c37c8d91044a13d427782a11b1a36241bb84b32c2a14cc1f993cf000a1ef438280b287c7363c02d84f9067a0f8c2fe8d8687c7178cb358cf908de016c81680cd0df2364427a84ef1b1a362486887bd0e0a16ecab992371af109e602d966b19f203341f18d8709a2114c2f186010c0a17ec6c88319092e09e41578d7b1b061df48199395071a19bc6c283831aea18f436e86b7041636343788d8909da15bc8664279a05a59ac67c80b3005e002401a88111af61eec2ef82530ef643cc13c4497acd633e437d87b30b39114e1f18d8700b60cf4b358cf9019a49ac6bd8035055e02cc381877b2c1e0a6c11292a487c7181c24b42dd8c861da202dc05b1b010a0eb0d8753256d08e6aa4900b0619033e1cf8d788167118c404405b80b61a346c74071854a091c01a880904de1d34381405bacd633e400780cd00b6178c38980711afa0f8c93a87551af600d40598d870bce11a46c8806f09de13d437d8d891b1a1ecc9e78d830a66584c93040b388a60b72038c05b019a17a42f58d911b0e0cb4896405bacd633e4038805d1afa) (q (ReplayFast.packedGroup 6 0xcb1080690007018c0038d7d00060016aa780211aea005406d80c92cd633e414c829f201a35ec15782b31b02363c08180ff0c0e362c6bc8d872cfe3c12001c0071afa018c00181751b060e1c1d64003800a02fc381877b004235d41028d7700c6001c6be800300be36040048393073600346bd80751afe096c0b04075802a036cb26400d802a0314007820e8013005400280bf0df61d7c0108d75040a35dc03180071afa000c02f8d81019203348398d7f2c6e0924b04400580c6001c6be8003004235d400a80db2cd633e40289035000a00d47f18d7b06ee0a42001c0211aea005406d80c92cd633e40668087010a02dc001800b1afe35dc03583c70df61c7c1f48158800f59ac67c80cd000e35ec123801501b60324031800900ea1bec815828906ee00343af80b31b0258246bf828b004235d405d90731d8608146bb400d800e35ec123800900ea1bec815828900c6005406d966b19f201440a9800d0fd901d60038d7b2cd633e401a80090042005406d924d00d5001e03a8006801b021c042800d1afe35dc9a98288800f02cc6c0800900c600846ba8015019259ac67c80cd0176001c102820d03fe35dc6c68d79235602fc37d902b019e361caba8d91276e0ddc1f790150e49033e00a800901960314007804f080600b4122819d051502fe00a80211aea07fc6bc91ab01b659ac67c846d00e5001e0598d81001200846ba801501b6032cb358cf900a21fb482b903510f61bec3a9800700e60a2c22e84430bc611646c340bb804235d400a80db2cd633e40438085016e35fc6bb9353204102ce0048063004235d400a80db2cd633e407f8d7903fe40841bb805f010e0214afc405f804235d400a80ff1af207fc0818d8b01b659ac67c80510fda1bec02f4009804235d400a80db01960324b358cf900a20aa4ac782a51b02363c6bd810301fe362c6bc817d03fe02ec3f690570df641540598009000a3f8c14288112096361a059c01501b659ac67c846d00d9018e0108d75002a036c065966b19f201446c2820b00c6360408180ff1b1635e40be80b31afa0de498c82ad22f6363c05f8d7a816700846ba966b19f200540318d8101fe35e40678d85201635ec9b2806facd633e48058d7b006a00541dc80211aea03fc6bc817d0206362c10580db00a20acc84295491b1e09746bf86052c36419c9c24063819e59ac67c8063055e0aa413c8d7b04a635f2031c01501b659ac67c8051004235d46c2820b02ae415c3a990410fda1d0c37d80cb00de35f41bc931920721bfc14385e300c602cc89c8d8680df033cb358cf900de00d46bd829184a60054141c0c9053101be06780211aea3614105966b19f2014400a80db02ae1fb437d80c9001e033481a96411af246ac9ca806f1af5055e00a80c5001e021c0448d7f1b12055c6bd825529e109e600a80c92cd633e415482991af9055e06780211aea3614b358cf9055e055c6be837910ed055e97180cf804235d46c2820b002a036c062966b19f2003c1bb81571afa0a0c0438089001635fc6c4825b29e235ec0678d8b2356040c6bc8d8102fa0a3a067c00f010e35fc12d80891b12005406294f11af6002c1bb80211aea082c06d966b19f2033c6c0924d051d01beb358cf9055e005406d80cb00de582c13c428f82b2407cab0428386ee00846ba820b002a036cb358cf900a21fb482b874320820a0c143c0211aea082c00a80db2cd633e4028800f019a362c8d581031af236041d483f51f9e35dcb119064850700846ba820b2cd633e4028801501b61fb437d80cb018a003c27c80cf1b0204146c18383071e083c6bd8035055e582c86582799b0e11bc2fc420f84a648b2067c0152cd633e407f80ce82af0ddc0108d751b0a082c00a80db019659ac67c805100ea4c648bd82ad055235ec6c78d810206362c05fc0bb0fda415c7f186fb0ea60014008806d0522118c2f191791b0d02ee04393771afd01d6010860280bf11b40c480728043003c06681732c2e017c6c080211b0e003c066817302da05d400a80db019659ac67c82a900ea055c6c5846300e61bec2d8961e80eb017c6c083152cd633e415480211b0e003c066817302da01d400a80db2bd21b9a02fc00f019a05cc02f89ad1b09017e0108d87001e03340b9816d00ea05d41bb805f1afa02ec2f985eb050d02ee00a80db2cd633e4190917b1af603fc6bc82010206362c231805107a2363c9bb82831afd017e00780cd0eea05ca010c00f019a05cc0b6807502ea0ddc00a80db019659ac67c80211b1646ac0818d79035236041c6838907220e146be8d8529a20aa418a82010bc644f202dc5410a9a3102010c05b0042360202dc01501fe57ba010d66b09f2003c066816d002a0cf48738104802b00846c380bb002a13c4af28d8c802b02ec066820f1aea07fc6bc92370042361cb358cf900b600546be82a90176083c6ba820b1b0a033402f923f1afe0c5481680bf0df61c0c815877b0e9e0d1c3fd85e305c635ec803845a841f00846c3805b002a35f418a966b19f20aa400780cd02e605b41bb8175017e1bec815828f033b178c89c40bf8042361cb358cf900b600546be82a9205a01cc22e9142817702fc6bf80bb0042361c02f805b002a35f418a966b19f20aa48168051019a100c0ce90570112362427580d90666364410785e32306089622e8fa4841f) (ReplayFast.packedGroup 6 0x19764b38bc30a922f2a1f0c0f900b206ac1f0865d0012347c2bc86b10cad347e0d583e100b203e432e82150b61347677b8dcf05ce3c4249bc3eb288224da570ced515c11976253857b0afa3e84358865c87c303e402c83e1094e15ec2be8fa10d621952689c9830a862632683c77906e1341604380831b7933e624890e5279d33be31c89bc99670b4c9874c71a7c216348f14c63930626842ab8c7e98831abc359861897db4d742654ba3995e198c58e4b91963a19846754b818946467a5acc2670f052c8e36485990dc52bd6070903e8a0f141c1fc4837836220dc73a85b929921dfa572c19304792a063ca87dd077a1a9c7bb479387aa1e4c48049f78d724c7a4f3c0f90ac5247e31a931a8e4f0f5c9f9437f81161f120bfc4ef0955043636383d506ba0dfc1b8877f0f121e043c5905f104e1ea4a5c95551fd60fe41fb83151fba04340bf80eb02b6414439348438fca1f8c3ce8843123d275e7cd81a092530aec49449d58576564241bc1b1026620da4dec8fd252926b659189d502662e424cac9e707ae0f7c4eb498f8b0e078439d87371f9a3f5c659412d8b223cb4301412b931e04b4095812916e5263e4cc89490266258a4b9c12126d9252e846915a92530cf4184491fa80254c2482c58d13d524061ea955491ab08bc3f048b3910a0f5cadc48a99bd24aec71348858b1227da43dc3652529211e364883d845e42ca41cc9cf045e2d2a41bce710c052066099881886430c8418e8ebe85433da41508337261d20a613393d89043075c3f04819845e2fb240bc1192ced051609e8145005920460b28eaa8c0b0404302445383fa114a406c17f2bb520263658ae48ff7127caa947ef842e09023b9c0270ee51f462c891cc8f8b16348dd449189ae124201ac46f00690f8602c83e08f7f0964a9f47bb81ba5562195c32b11a50ea60bd943a83df01749ee404583de01120f4c1e907511e8e0418d9a8f4303dcacd479f80b22d623ccd31511a91df61b293408ef31aec7d4477581d63f3a3b9c01b17011d9e2c18c708ecb0d8c7fa47638b3631da3b0c0f323611d6e35c86bd17051d6623991448eaf03cc9ac475580963fca3a9c20524dd1d3e173956c806b00d415988088e9b15cc7d147338d5a4e02397c5030cee11449d9429f866a0a7a392c403205d1c4e3c7837c8dff166c37346f980ee026c08246f1a272121a376c515239d1b9e1178edc8cd30a5413246318d960f5c84792fd0dc5185609194dc8c0f1ae49f3460589d200222d0c5a11ed20f22301c1330b220782300c08f0b263dec17e45ff82320daa2fec663282517ee21180948bf3021c81245f7a3664df2206d5bd081916ce16b82648b4f1354a0c45a1866a0a822cec59526e5141e7f3837c89f316344de44f38d8e136e35c908289b30d7440a44d3802a1ac48f744b3908a1b8a006c00d0c3112be11085b0892f0f5c83b447d84ee42bc13d4479a236196a22ac4d11e09114e0c188a888930d941b19294888f180457a4413881a3ec2208c0270056530c8ef843a881301248ae43e98c724e1a1f1c6390bc10f8607c92a087a3012c02381f687870b4cad694fb28e90eee323879907750ee67bf94f907910eb608881ce8753044410881ce808b03cc02280aa873f2e4c5d1434b8cc62c4a1a4ccab0cc62c6219dc65b061a13bc96442c78bb20052160c2c1058e34841528e66858f0abc1518d1e8583398c68e82a91cc101fe020807e855b0b4c1864291882612c2145c6bd1f090a261448ee91d7a0a946b942899a6e35241598e9c850f0a1c1448d2d051616ec74b428b9d320ab469a42899a0a0acc1538d450b76350a143c2871cca3aec2dd8eb8850f0a1c14482a51cd616ec77242899a5216ec6b84287a5da3b8213cd5811c963e44972419d8ce2247a0b0c67522c505562ac815482af138c26284ae82ab150c2a78cbc82a703344cc85371341033e0678dd5030e344a067c18102f6341a066c54d132903164c7854d1325030657e8656817f47a4ab28654817b017410740bba606348a059c66323f901d6331808f0b265162037c51323cd01ae7d48ca880d30b5c94a406387b252d202fd1e129ea4b3ca3d402f85a6196a010c02d0bb20b5c00ac4a30cb5003e2c695b4801b1acc35583a280130ce492a400784a65332002c04928b9000e00183772bc5000e0068d7d004235d4b358cf9001235e40be8003002a036c00780051b02041418c8313062e001c6c88d7f1b0a361ca70825b08d255cc02f86fb225235da002c00d1afa000c0108d75002a018c6c280051afe59e46bd825302a900160318d85001a35f400280211aea59ac67c80091af205f400a80db001e096c02f8d7721d200bc01a8d7b05fe09d2031c0150206362c0068d7d000a00846ba966b19f200246bc817d0006030405e80db064a4d246c8806b0df64bac98b405fa4b6485c90f400d801235e400a8003018a1fbc6c580cb0b6500160018015019603240028d7d062a0c8cac78448800b00246bc8003018259ac67c80cd000a361418b966f1b02362c1cf806e800b000c06080048013000c00a80ff1b020c5c6c283131afe0c646c883151afa03040108d752cd633e40038d8700121becb1e85330b4e3632004c01501fe36040038d8700060c5c6c283151afa582cb1b400780060c5c6c283131afe0c646c883151afa553c7bc4003802a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x10423b819b08323b5411990fd074a1cbc00442338082094c02c848300ba11dc0cd8d890c16362c02c804104a601746c484191daa4a5402982331b36068a119c25300b2120c6c4805d008211dc0cd84191daa09d481983cb14061a1c185419b84a6475c13d405d84a60a6419b900b09063592029c4831f1e094c02080591b1a09ec0b29294800f001c23b8f8f008244c488695472052447c1bb80db03e2014c0a8805d033635dc308882b02ee368c82087470466250c3a2853107ea3c22308ce511d0236a40ed817b2acd066e22e8477000e014c0208f8f2262443488f815100ba04240f895470d9e0ddc02c8393041e048435885190c2e066c3088e511d023a141f9c20507e518460bb8da3128101761298e1b1c66364c71181fd030a01741fa8e41206638e20a8c0412a8e1b3c1298059072e083c08d8d9080a744c488f81f11f1e377c6f2800303b2014c6eb8d851bfd014eab48e0a800f001c23b8f8f08ba014c0a88dd71c1614c430885e310f644c4aa38de506ee203439487bd279e112c70684df0336384243dc45d1f1e001c0a880531bae11dc70585310c220104129805902ea21ecaa4900b053240346fa8df906220cdc70380871c22082c26f8ded01d6379487e8dfe90f709ec2ee8d8a8c23094c020938d053653f457e83770192381c70890290416179c26f81751f56057a0a8c04104a6016413d85dd08324a5408f81512a8e40a4064920d24d505461298059008209ec94a811d023e108c2ee906b00a611dc7c7845d02ea054487e87570c220ddc6c5927705362bf406b8d1d1c723c7c29895a50e521ef49e78f268e8b39042988f388c235524805830a82a3094c0d186b7071e363208ac25304f6068c2ee887b252a0e3c08f86b680a7094c020805902a1001e7c78053000e04547234151822e02d208acf8f1b0a3cba02ec1d7006e44743a240078082094c13d8d87066e4e541298afd0c16178c30880071a6e117423b811500a60544268804100b210642118d8f10f601746c596671bb2391471a8e1d2cc203bc3da87091b7a365418188f89b7b00dc0ed92469b1f10646c38337272a094c57e860b000e34dc23b805302a2010402c887b252a440c20c8afd0c16178c19b84d100ae11747228e351c6201746c580892cc203bc1898e1d20aa415c0fd906d2b0d361e0038d659f1e1a4a69bc2530082066c69b95490532035c13d8d1d880a347269bc40504a601046c392770536035c13d8d1d88464c3c256419b880a010402c825328ba0cdc9ca8ed51aca108c6c4400784a6010402c927520160ca413d8d870832108c6c7804100a61704805811504a609ec00382e324ea361c305830508ba01640cd90711bb236547228d8b006e38740ed95de833711746f48dab1d0e362c01b957b2bbd05467218d851e45014e08a84771f1e1174129819b02a2552480582992a8e40349c6833702ea014c74190fd1e45014e2f180531a6e134468e8531089641546ea8df71bf636f47044dd5ab3239fc87e8f1a9a6f383c7a08f5d0a6256640aec4df1f55054608a84771f1e1174020825300b20ddc0a88e0f1e9605ec29895a504f61ca420c84230f7a4f3c7aa945d10f634dc6b291d7261e4eac14d415186ee11dc22e8253008201640a8936124ee0a6ca7e8afd0192035c814817504f61064211930f252a12b4083815d1ea63c2c7798f3b09aa03bc10595c482bb057426880530e5241043de8531279e3bd47868f3d1b7b03bcb36415188ba178c0a88dbd1a3b1ca43de8d1c9b7b361c305837703360454020825300b236f46ea913102ea09ec6f085312b4937866c58de09bab37a4084817b02bb14c40ae4dbd8a624afa0a8cd87033611dc020825300b23a0c07c90fd02a209ea6c7c4ef095621ec02e4d8b88324a5408f920c82a31b3c0a8887b074a3e842db8f4e9a3b13446ea419b8b8207fc08a84771f1e094c7078f4b02ee0424298819b2a92402c14c8ef71e220c4419b808701d640fc26f8f5c83373e3c22e84771e9614c408a8e0f1e1e1ca43de93cf1eaa089c0a8804100b20ddc0cd910d2052447c0648dcf24d6469436782e31a3a4b947e4419b84a651741b2840504f6068c2ee8423071e34dc6b286b7261e14748b441159f1e363c6de8d8b022a066c7974115822a0d941298041205203246c8926a9b1717046c54dd58a62112a6dec04104a6016405a4d9b822a3646914827a9b1f3e3c1298d8da0160a6419b86929b1742fc6c5819b1cf1362e23b90bf1d063e3c74584d10082094c02c910d2a8e40a488f8e6f06ee032406d8dab24d6020c05a810706ca043c08881151c4e394c4478531040a3a3c18c90629b0f361c6c443f38a620fca6c4c0412201361e23b91d69b0b06541c695469b073a3c74185f31cd536062948f9e9aff00bc27791c69afb011c13d4d7b8196031c2d84d798bb20b4432b4d779aee08140ff820b1c9935de6bb81fd040e38826bbce171c2935d6169830a9ad31af42c881332665017602e802d05360a6428e92289acb13bc57e92c70a3a223a6a2c4ef262134deaa492770d9e3b5497293df096243740e58d358a3a0482696c01923a9348e101820d1c4d34862dc85b71d150a0e141807c807f016401f958a9a3f010c21e4bc39e6e52bc76849678662569a32ed4930b22163c50c453d8cba14f44b5853b12d114f629e855317a1) (ReplayFast.packedGroup 6 0x10a40164f1188e62852006c6cf00193c3e33b85b09e1b3a3462084ae9e17140c28580d8852319dc2288f050522185a784c6f900493c1633b845109ed1be611b80d91ba21be20cac3a3032a0eaa77bc541151d3bd6a1693149dd316c41109288895f1b3c25783aa9dcb447c04f92b49dab185c306860b090e2d5c7de86929d870f941f380d89bd33a5c6f44ebd8a8a156c4a74ebb9d7614ac20d81449d7710bc6d44e9d8baa3a7275cc5a90b623aae10e857c9d4b08bc4f44e9d8d62174c6be4e9b8a8229ea6bec1450a5508ae094822b1bc5028e0a080a28133132c2bb809900b931be1838d7d061515462a88c6e881310242654e998436014a74bc04d0a553a3e65688068aa318ac2a88a9092c325844af854916d1258629d855312c13a3633b84510c353a1e11180d89d0b441c370434186824be273fc4291bf139de33186009ce31ac430c4e6b882e0512733c295087d39960e08d349cc7150454c4e618a82313271bc7a911a9319e4ec859317590bf60d594de83bf077c17e4a0798ce38dc5034a8187be2e6c2cc81b1150220fa3ecc5830a221f6483d4c6faa3631ba3b1c5990ec5397605381f49ca715045d84e518b3245224eac9d5229d2f7eaa48a0891cf04cc998467b91ce2e7c47383df17bd13ae33d92cd09d6467a726d439075532163138c849c8b36a42954c678b0e164c6334e378b0a28026fec58d0b1628021c0ce371aa63c6478b8dfd1e2600cc1c04e4181923e5a71cc1db1069240e901852b0a32240c0fb4e33a75a4a1c1338123094938c62a48c64894b484c252885c9c5b029ca7f4e238a8231ea644cc891c43150463c48fb8d8a136a0cdc8fb0335205647d8814846b23ec11a4e1f91f64e6a70ec8fb27d502d647d80b480bb23ec02e405391f6014a3aac8fb0ea9051647d814499df23ec6774ae191f62b82408c8fb102124de47d8936937b23ec4de460591f6181223cc8fb08f101a647d8068889323ec224441191f6104270dc8fb26d9058647d81609c3323ec822400591f6001270bc8fb2459385647d94f080cb23ec032400991f60022708c8fb2b6d383e47d95b09c1b23ec9064e0b91f656ba704c8fb23b1381e47d94b29b8323ec6e0484b91f6212a11bc8fb046d37fe47d945c9bf723eca8a4df991f63b5227fc8fb09fd37de47d94409beb23ec79f4ded91f6477a6f4c8fb28bd379647d946e9bc323ec94a4ddf91f64a826ebc8fb247d375647d92569ba323ec86f4dcf91f646d26e4c8fb1f4136fe47d91649b7b23ec88440d991f60362016c8fb005936a647d8f6c9b4723ec7b74da19b0a471a6cac0a70619364e47d85cb0946196c16b8d93086201726c9c8fb0946172c32d82d71b1e10c420e95ae9b2310bc0104d8f91f647bc0e591e509460f1c23c86591f4214246c6c0990995200e1698803005d362e9d394f49b13128c00a918b0af510e647d805d2a4200b2010c8fb087247bc0e580209b0f09149194d8591f6446a631cd1318c52a4e16780a7080e23ec425802d078e2a4a6bbc8fb27464784167805c9207240c0fc428f81ce0a3a6b2c3c703a134de47d80a7061a21741a6834f242607dc9f5850128ca1274276849b1a6e00643e54d37804e0b3c4814ab5852a492a542c2a51c59280e69c81dd19f925ce04480851c3121ee1ea8a851ed52176053830e816302c4036482ba6261ac48f248158d6a0174406c2d7079d1d1e02694808e8b0b4c8f583cd0d660d8411190d3238d1cd628a8f708c232aa4674862919110e5e35986af0d6a1874a6795c286e3195432d833305b10a0e3bc83710d4e481a11ad2050a521d520afc5cf04a61782068c3d51d3501fe1ab878120ea205413385c50bc101f62a68ab480b33a2c6e791a51c1d01067248e8d1ba24694709403f9d1a17047ad40078082001c03e80cb228601640208253000e0a0c03e80c924d6057c3058f9504f603443678275255a00fc8c08361046900fe02c804104a6001c141807d019249ac0af860b1f2a09ec03f86cf033609d44f392ad083a3b54016803f241a047c0d19033079608d2068c41f01a1066e1cb80b52ccd057e020800700fa032493582530506066c020800700fa03249358253218d0576298815d02bd0cde04180891b4108ce2b784ed2a2d033632a80cc841f39dc6e481d91cb907c60d894de82a71aec6654151810e020c0448dbe822b05540a940cda7be0c2a05ac6b700bb147428d802c80a71ac44b940078082094c02c80532a8e40a4064926b0d9e01741078233090601040299029019249ac0a88007016a551c367805904a6017423b820f0196031c8988f8f019a066c39a888e819b170470f40b580a6010481480c924d6094c08a804100a640a4064926b00b2094caa3805d0d9e0cdc10791310d6e146408f851d016a01048148fb51f1e447c0f8885d025605ec06640b58906014caa380412052032402c825300ba49ac3678477041e185c35b811f221a551c0209029019249ac819911f04a619c496e80b4866f551c0209029019249ac367825300b2083c119d205022b172413d40b5861641aa02ec3650169014e2418f8f04a6014c9b08afd0d25014e02982530082016402e8d890832108c94a8ed504ea08cc181919902760cdc3ab8114866f04ec14b86cf066e0e9487e81f2866f40cc0d1821522e908ce241805d1b12016403b80530d9e)) (q (ReplayFast.packedGroup 6 0xca693b83288a3f027c26541f9a366401c13a851f1f4d012e023804b03f1324e11b81f898071724974840323e9272e2c4858d13950b6e20f82da8c930afcac992a90c9127b60b2813b1cc921a602e857686530ca414d47fd8a9a3bda16dc5c908663c9a0cdc8072b76198457940c1a4ee0302039c2db064e21a2006c19b001a109c03984af8a9a150425747f99986197c649432986520c1a3bbc0f524b11b7e14d8afd253d12be65c8627151d01ce039800d03360416213811480e7066c00684270c46172414686cf28fe0ad420c872f084611240398237074e37844de944502be392c97484ad004a11cc02d92290a3e0414257854d0da60f5c73d46d38a82300a1d3c13b22990a363678679052e1862082d63927b615ea039c00d0336109c31186cf28fe0ad421585c90846112403989bd11fa02d408285a91b3615341468ef6856b11dc00392e8851b0034213805b0b92188c4de842b0832383408f914d044e39043b086d30d9e188c00684490b9210ac47e80b504f2109c1468665216650b477a88450f5e0fe41fe83d3056a57fc1e48cff1a12346c0ed89ec868f197c6b4428d8d9e09e447e84270b921ae48eb861908e60e1c34995ff07920cf41fe87a90f4e3dcc2a6942d261627b45fd95bb181104160b286cf074e001c6cd81a480e700340cd842728fe10ac39785c90d9e108c311844908ba4a4413a90a90bee09140af8ab51c964ba4332867908e611dc747816701b2036c0398ae5020a0cf43698313051a016a189c54d16c90a36a4886b90db6201c3d7883f07fa16e436f407382ea1b3c2f183770c460e8c0d4917f0e0e18bc3fa87f90ffa40ac3bb8705051a01cc69d8cfb1a7a0c4c17383469d1f524435c81a12b2a089c1e986d30d3e1b8441f8845100e1ebc1fc890e940302a48279258937726ec3318a008337066c2aa8e7f9d36189c7114e7d96d60062642d4cb1ff12faea4a830a96af1e843494aa7834a279c0d14a9b865255ba543c5090a0203620cdc00d012a51fc5438983009e172436786230336107c8fa82951e4d066e02785c90d9e188ca61843723e6100c974800724523e6c0cd838303492a1e783800c94fb032c06a823e94cf048c1a048118cbe123ca1a460d9cd6480a1a0c3412641182e6bd8bec8c13105c6fd45d380ba15fa1d2c54d074a4de2006c00d05650e963138a908567150454c862719a90a469b984ed02d105b65538c8514f905a628a937082bb354c1598eac80a7145435b400da8962854006815d00a6088c787822302d20a42029c15d142a512c006816d00a60a543058399070e0e9410a8417028a068a029c053142a512c006815d02da19e433b86230ba610a4243843f2712386c03b8165027a3a6406c45d3942a512c006815d02da113c30483a5042a11dca5d81450a521d921d2c053142a0034a25815d02da19dc33886790cca1b0436783ef06c23c2469686b71ee210842148da907a61ae41e782cf074a20fc37043a5a9563a3a029ca15289600340ae816d0cf219dc285860522ee014c1c38f8f034d014e0ae8a15289600340b686791e16086c33b850b22ee188c7888429087e4e2470d813d00a505b636786231d3a10a455a816c8523188c1488f0b0d261b3c74686191baa589435885d50ba610a4408814503410a463678623052e3a7430c415d942a512c006862302ba299c33b86790b6208841d291d108520a543058da90c1a0a42533c6231e1a05a631186cf02d1183678585a9043a14542be9203085204f46ff415d942a512c006862302ba1a143068167074a2d5c8e88417052a182c793460d942a512c006815d0d0a19dc33886790cca188c06c8077090e113caee8609074a10a421084ad10223c9c6fc91d50a1e2fac0c98a670d0e1832533c62301b201dc21086b9079209542a0828719a22a1c93f8a9a8c1b1b0430685410b8216e473d8e7d189918363118d390c1a42cc730460d8a82299a1d2c44f2bba39fcaca415d942a512c00686cf0c4605a40ae416d8c2e113c79341698c1a3a7430b415d8d9e188c30c8c41075610a40b28e1a801b2854a25800d0c4605740b483a502da0a541c98ed5111d05b61d2944b02ba0ed4311843f27161ac410f816d021e14aa1d2c6cf142a512c00686770cf205741da844f2bba18241d28a3f22ee39fc1d343a586c256220aeca15289600340b4815d2bba0a5431183a51dab2d5c6d443a5942a512c006816902ba577430582918c462d5c20b8e0c82d31a14006415d942a512c1da86cf0c460e8c5f59389089e3a5c6fc400d876a2854a2586cf0c4605740b4800d04460a4476a861a852311442d841698d9e188c28196391dd216a42d882950a2a088446283a50c2e0d942278e970059057650a83b528961b3c311815d01ae0354281845109d63c14ae1801907de0e94a94937308420a420aeca15076a1b3c311800d02d2057476a8a1528960ed4306816882bb003450a944b076a05a41c98399052e1b3c1bb86231e16085410d84730c2e4dcc0fd845d0bc6014c82380bb29a638ec790815d1e69014e214805282d31b3c3118e910c32186c62085d5074e54a410f84730d2642646e88cf0801b28541da86cf0c4600340b48ed5142a512c31183b5001a183614a844f0c1a10a4793cda91c1905a631183b5001a0a5414b8a1528961b3c7858f112b86185c1d285d302d2) (q (ReplayFast.packedGroup 6 0x9d40e2820f1baa45dc06690290175238e03580090336109c47184212722003421484af08fa00ac16794951d5e381a471c00d00d60a4c31186930cf22924004819b084e0c3c18382cf084200341d78623233210a405584af1b523abc079802906d2103c1078e0f1dca52fc7da8f5f29a6238a447c6b50d5e4b0c6204293833601ac004800d0c46109c3488685111e2924aa4829318dd24fe1558fb8926f0c547dc488faaba186a317c2cf01421822257c4170059083e735852a819b534c1078f29127e25142478946801318bc257806b111e00240cd944b19de1cbca3f80290ee612b4066834d1ba24224a8c8114819b51fc0cd806b19de188c47e872f001a002434986790b5224dc1f580cd0136036408a81638372058ca3449378052006c4258eaf126d2936aa4829904ba36da524d5490532094c18340239b6e06ec18080231baa07d216ec6230d2601ac6e8834d0bc60b8c00695490532097401582451b6e12b40a883eb1e2e3c5478e8eeb09aa0b72447c06b289600340cd800919de00a43b983af111e12ba49bc029003609d40df8369126e0f3c10a830303e9223e31188fd19de140c285800d28fe11cc7c783971b462924344888f0e0e1ff2524c5a9001a188c30d900d04ea15345f1942d1e31290e83c8c6e945315349e44a0188f6001c30d400980120324035819b0c460d3c00683af289623f414c87fd13bf045403b8706801318bc006800900d6188c0cd84af13bb140c06b86771d1a1a4c14c95d9047127660e485d2937f07244df857b0d6a4b3a4dfc1c90af921f600c84ca8013002408a44bb9ba20bfc6db4009801212ba13ac0290036381c6fa82cb038a0362004d44b28fe099c0cd806b19de00a421184ad003602ac0068623075e23cc25d887d137e0c2caa482cb04ea03643328163038a0f2c1e980090346048c370854d107e1e041ba9410937f37440e28d6e897751fc1338423019a0cf425d40cd8b9226fc33c80cd04e926fe53f830a89770faca4883af0d72016c5f1854d1f0a371478a86d3097657045ae4871803215ea011c623004631041e54023aa92008c84242638d8e098a035c87100d6066c21382b29363072c67849ab8396536a438c06b095d04c60238a0080d7066c438842100d6109c0128cad0a8205444d58131127231324d5c5410d721b6c82c87af0b720fe462641318b1604c2438d44b033601ac012842310e200344d4859f06aa1ff434f935b1c4a016a4d4c58b0b122eda3bcc61b27a61de2438c62f00d60094189800d00b61ff434f833f17c6571a3fbc6932016186a3bcc5770d5a39c2317c19b0846512a300c54d00f9049e2c681268bef16242c689dc891b162c2c689b084eb186c239869282a300345d34131801a2ef2093c58b13b501f65808661199101ae2f1819b00d6109c211872f28fe4ec4215929104ce17dc13a90a9048a0544a48800d024e04c403e8af30d7212345b29208891b26fc489853b0ef2197c5874131958214ec5614127824e04c49e586b906aa32a43c48fcd148614ec2468a4914511236099853b0006341c0478661194104c60068131165214ec59541318d7204c44ee853b13bd04c60988b65176e180419f8ba0826304cc0018375011e1de43308bbe824f066c22e800d0c5e1fdc4d586b913b22de44d488711496293404780b30006123409381310dd1276635c93ad0f123f3452189d9136e292633086ee94872d9436d49d98266000c3bc808f0cc22a2a4d5c9ab1492296453c8a5680d701ac0cd94ab084256ca035c06b195a27640cd84210a9a2c024ecc19b0cc210842a68cc880d701ac4ec86b9157e2bcc52189c1156e2c6c56d95bb06aa1e343d4881d07b23faa55fc19b0842512a4ecc00d158901ae00683af0d7227649488abf1cc601ac5a5833f07b2571a55fc277001a2974abb8bbd13c6023c6d749d983361ae440386ef0f523f3421089d9157e32a45a5883921212afe55f83551fb626d40998a90957f1ae46438b4a93b327640068a5d2aee2cbc6b489e293b300345e348c7845e42422a8c55117ed066e2aa819b1cfd16fe5f583068aa3322c5768c2d057e0d5435c8f6b07aa1e5493887a90b7e0fe2245cae704da29ea0cdc5550aa2122c0cd86231c4223f4219841f1bf5122e2aa8551142a10b46fe819b142a00342aa85510b92188c47e841f0bc2122c1d78433005a099c72988c707a637d4a5f8111154e318a245c555001a188c50a85c90bc2099c2a8842d091619ec463d49906aa4eb43bf87890f0220bc74d878b104e1ea47f548c381e60c2a245cbb3164e2eb45c7865f2509066e2aa8551142a10b4a3f8267012a066c5718dfd1a11066e0068ae30d722ecc55f88c3118e2e7c4ec8b2718ce2eb40cd86c10db64b9c05980750c0220fc3c480ef091a122c32182bd0dc20dd409283dd2c3604bc3754aef82d2480a571cc6915c6197c5774c698cc2198c6344d098d721b6c3c493ad2931321e4168f7327720f642dc910a95d72bac3308c8696af0c145ab4c279aaa355c2348f1e9777164c2c38bba975f071497a4b538b162ffa547c6c10dc129e60478133000515462a8800d28fe099c2a68a8f184e2ebc5a98a791a120d5468d8e94951f18ac5474d1b85561dfc3c58fc69a132ebc9d68b52951f15145474cff80ba071c2be4cfb8f0232a214ac5c90c46107c8fa829505b5) (ReplayFast.packedGroup 6 0x1fee64e8587142114962c58581194d148e4b08c370b0e27d20efc6d921220cfc13681de89e7145447984050af913061b087fb1bf10a469158e1b1c1907968ad882120f503160f280c50a822f3a0a8cbbb13b616144f040c582a2031421681e5024f15045e640c583ca03141488127135105460f28150852300240f282910a822ee2148c65f0a49049e2138f62818b079406282911352049c0a1920328550a460f2829100121492148c65f177909fe2c4827e83cb130429181e516f21b1c00486d5103a1e0441387af10361e2c3ca829115be32a453944c18a4607944bc80250982285c216854d04fd130629181e512f22de436380090daa20743e38781275a009426084f3121e32a417888ff136d243e2a68b05085a109c473c55515c5130656f89fd0a9a1634623842d187a243c0478427098230ba0f2c6c70a46002447386d5104e1ebc40e873916f24c2413383552662244c4bc842d03ca04cc7f288ff07a60f5419e8c09061e022c05287c5035610746fa41e58a4607944898979085a2602473c52312262de40f28979085a0d54363800913fa239c623491392d200242918b792612099c36386d5103a1e044bc897b132e244c47f886128fe0cf41d78a95053a3c0c45b8639255a0c3a4cbc52303ca25ec4c0c54d144525ee4bc8523084e3a220f2c54d0d8e25a400486d510363dcc2918979127e079465d497992d2148c36380090daa206c7b981e519ad25a62918541189d25862c9858513f11be678586f892bf33bc04a474ba96a2a7a291c5230e96238e9e58555084e5262291c74b0aa200243a585230d8e1b5440e87810d72238c0b495bb12265232471c8e3198d148e3a585230aa310b4a1145238d8e255400486d5103a1e04943930904ce0d543a5881b018a148c01280092612099ca3f86c70daa20743ca85510d3e4cd4354c54d0da5154601283550012473c213850f1c7e15542a84523927e2184a3f86c70d724f5431c83e30b8a0ebc3fe83290d524a34291941690c746f4431495d8b1628424a1c143128605123a5c6c712aa002436a881b1ee61d2c36380090daa206c3c5881d0f0225744ee8a9892bb1b1c00486d510363dcc0f244bf891e12fa4aacf651cc22536213805a92870d9c16783ad879e36dc1d648f38a2a2b1c9b940c5818a15642a0899e818b1564062854112d1149647984da89e7002427940c58d8e002436a881d0f02251c06289550cc213cc4a18525250e25824a1c947001203144aa855912c21b1c36a881d0f0232a44a64941932215144bf487b9286151449e40c58ab20ec406286c7001208f436a881d0f02251c4c0894110f61534004822f1cf218e44cb487b92ba244c4bc40c5801221ec2ac8947018a15344af40c58d8e1b5441387af103a1e0471980c511c7197c47149479306109c326487b8ab215044bd4291a75a002443d894719520a4243dca4510f629aa4eec3d9128f1b1c9d6809d054652e24a2cfa3003124fe2138094926f37fca32474b83ca2dda137c74b04dd238e2c584f2890b1214500481786d22eba308c6bd2b7505b60b6861081a31b0c068474f81ba1d3a22ac0e508a91fde20e8dec8ee7175455a467984363592322c4071b0118be08087ee8b4f00a43b94337810a0cda0a9c6b902a50e561ca8816895f1644a3142f58d7a0bd219dc33b0cad0fee2c683fa8167164c059447d843e424a208c3190b4d0e06234955e8647007420842dd81d658720b8c2a502e10ace2c2864485230f5456841698a9a522a0a7c169095a03540a7829085270f6478d427f8b1a288a11ccda9239d066e182921882a31534a3b40cd8b121634510406b8d8a1b1c5e640238352043c0d34009833600242138023056500d60ec8834804701ac14980090336109c2f1800d075e008c33c803502a20fac257403580460024035819b084e00d40068687085209ec0668fc302bb086c86940cd88fa09ec18194bc804700d400480cd00d60a4c00683af0336109c011815107d60c8a01ac009019a01ac149800d075e066c21385e304fe05441f587f7001a01ac311829303360024066827f07d60ebc21381511d5a3c5c2f18f1d02ba186c76382a725ae40ac37d8477006a354a0aec00d00d6188c149819b0012033413f83eb075e109c0a88f171e3a13543498429069e0d342f182e32a920a6411c8d951dd6009c01582450baa0b743b480d508a2190c0b986171e2a1ab42588b6b239e15e481492b102ba0e0213fc0230d0e467431783068047188c349834d111e09fc746861b1ba2113c011427f949a552414c83f1297903360358293001a0ebc004819b084e178c066815107d609fc19187f78cf212be3438f1705c63bec5248a4301de3b1c1228315127d0c8e78b862308ba1a4c3fb8f1d069a0d3c844900b08a2135406c8dc51d8e07ec071916d08ee354a13fc27f0cf200340358293019a0fac004819b084e05441d78ead1e2e178c34382e31df6292452180ef05623b1c122893684ff003406683eb0012066c2138151075e3ab42148421001a01ac3118293019a0fac1d780090336109c0a88f171e3a1354349834f0bc6277416e80ab1ba23b1c6e281fb06460a9c123808301c609fa066c8e30d0e00240cd84210526188c035800d0012238c1a6888f069e0ebc0cd842713ba0b746e8861b1b6e4b3c9e98301059e34b421484af1b52)))) (q (q (ReplayFast.packedGroup 6 0x514016816521fe0adc5d980fa856f0d840b290ff229a205c5d992c5061d01863fd86c1084e29840308261105e1b5440d88271ee61ebc0efc5412b9215545f940618ff61b042138a6100c220bc36a881b104e3dcc3d781df056e1234303953712090ade36a88270f5e20bc2a386632a6e243a0efd5c91595018603887fb0d82109c5308061056e123441781510daa181c40e88271bfa0b643b587af0a8a1fcc0ef895c856f0dc41cf859309b5018603885cb083e10cc6fc86c1084e298436a881d1046209c3c0875d0f5e246c41781510a8e245419f826d21220adc1ba82b9044e0a0409180610b66541a48ac071083e10cc213891b02a21fcc57482d71b5235f23f9c5cb083e10cc6fc86c114c21b5441187f328d6480c01681230b660b5c9988281261e1a9433285f5122a2c3248dc3710cc6255a487ca6513d6243c5f0491590363dcc404490f867e23fa43dcc910cbe32ea3fdc6c114c21ae436a881d27aa0fa42a6854114363244add8cba8f23302432f8bfa86271b0418984da8cd3035c3c845fd909e2edc698455b96ba14ec5af414f95de480c202814e8a930d8c33445478a82155453d42d98b160b621cfc87b0ab6152450243719282156c718436b885610644254071818a172c5ef80708677172c5ef4309890606a4011814c81f7572c07d830e85b31fec2a28a06859313d48f441518aaa5262038c55100e102ae169833a80e303140a8826107d60b8c9c380ab075e27749ea847508fe120c9ad8070815703140a8826107d60b8c9c385cb084e0e7c1d789dd0156480c5778fa528fe1b44029920506d60b446bc82c90d0201c2164d2ad23220c22055c0c5083e054421993870cfe1a348f4830f0956032c0554261ab5601241564151a8fe03149c385cb02a2098433f931284c303149c38151085a18e453086f50d8209820a8c151018a4e1c31c8a610d825244130c91512360b249e0860726120f645f54151818a172c9c38639155e27741d78a610d72107c219854702a2480c360848d0daa2074130802d028a043c5c6823d116e02ec347890f0bf90986062938704c205441b880c482a3151c0628433083e172c53082d9182a0542246c555135d054636084db02a212322a3c0c50866107c2e593870c722abc4ee83af14c21ae451d92030d821b5440e8a3d005a05140878b8d047a02ec2fe890f0d1e151a51ec0c5270e28f4130c2610cfe4c3a51ec0c514760dc62e58370947703149c389dd075e18e4530868d0d821b5440e88270f2a1ebc51d88b72b96032c9638d4a9477172c20f843305b24a441d78a3b17ee4e1c4ee85cb17ba09941f588eb0576453c51e4a3b9496198c51d417383520694109817286e31b4402942d98d6a1abc6fb83710956035c06580d505b22b7a60acbdd17ef36a4a864beb85e202725f2c59318852f8e72683ca80e3354c7638f171d5a243c0384bdf87c602525eed38713ba16ca5e7d27728512b3e5ff8663159d29863119387001128f64758a3d1ff629825e3cd2f1f7a3c0a482c58b120928f6475952714792efe3388e4b2b0255247c8861a873f0e7c2a2867a9777382405a4547916e151a5dcd0bf090d253e90892d30cb1150e4a789510a862a725dbc84f1a820a8c6a64bb3a3321d5c0d04baf987e31842478c5887a3302c29b8c1083370f44a624047808e066a4b7c55912dd27bea178cea8a4b0a1460a45238576122438e41518a4a05444f780d10a452eb6583853716211e4e1178792811f2c440478ca29743337429b8cce929f15642a0894e973f28d41178c5c97271ff454e8537152d2e3e512853714552d965438692965728dc2c98cb092cf1aac356896709792c9e66d8b1b8a6e3332587c6570cb2175c2554b05a1f64d42571c05d09792b7e0b08656897b4f6c25e857888f300b4254847895a31b143618cd4958f33042c1858f194d2b0e2888cb6846308c4561434b86963292561c97d045a27fa560c7e121661ea4332879526524c3a55fc5950cca20aa55ac3c91b6e0fc2557d21122661952526cc6107b22f724faca4d1291060e0c189f51a152a563318a129517071c2bc4a7fa54e503a53cd1870c1529de02e857894e7070c28d84a90af929aea748cce8e271b34370871310810e7e1cf83df17262f9252ccd6d08de42ec6b34a579ac63d042318f3a94ab56a41834a4d845e25f2524c59b19b52916117897694873c4c2308f1694832abc32a4a178b363372508c4a10cb5280e27686588777199c1dd4a01990215e24b0cf5312c235ca4fec08f14a922a674584631d05060e0c188a886f3358c68b8d0b1a0234a41bc91a48307060c0be8dd893f3280c6814139821204e4a8f49f5a576345a4f0c6712b022f7c72549af94ee2a0ca8189ae86f3345c1bc8d4693bb5524223930e935326a469f45578aae318a2a3cebd0a8d155e4c185568303060471749db93b617a42f58f2493b73b242f38ed2932f265c6a085e71a9126de5238541148126a676484631d99267e6c28656932f17a46b542eb9d2636e41758ebe930326046a1845f1a812606233846d1db125ee78c8e3b06f23b3a2fec93d12a617f44bf497985fe32d24b4c0330062000a2a3c9510a8e2a724b0c4631eb9244e7a98f450c863bca479cc2711e5155e2ab853f1341243e996932491e7356c79784631e4520867928ed30bd63cda1b9c3730da9) (q (ReplayFast.packedGroup 6 0x112428584270d6e02d41298255269e2b7c0b3811482e7138caab9387258e101402781ef09ba27e42858427090211cc01a817322c2043c0c780d3005a26f40a6825704a653bc1a8870711d60c520b9d387009e172c0b946a98d5226e20b9c1731bee17fa0b9c6b7023605cca6345ff84ae17fa26ec9f92aae07bc01a84e3258e142c2138481270e13745d5811489bb013c20285cb240a00b43aa814d248a09542ba946915bd0a860279273292a09c44ab41ef93f2142caab938709c64b1c01a86ad03de11cc26e41ef84a60a8470a8e4b151607ba4fcd55713f21a149874b27845e1c9a4fcd5570b96138c9638f490a2a00d49b994451bd11c2e69c89f91a0633f401b870b202d2b265288a7527b229b226ed3570da10c5678c8d531e263bec7638f1b09ba0c524f4c9970d7a418456489e901662fba558c3df12e9271e35b8fa7023a385201ac035230d265e5ad89c716a22ac435c80b2806b138c9638573018e085c11087592996117424084270d221a1401a405b801a50f201ac0d3270e013c13384050b96195c15d94451bea493c171830303ea30cc1d783b523ae52ec0ba829b02462e4c69c8cfd006a356402d83d114220dd4a04877f03b23dcc515849713fd00d600683d114222c9ca048035132d30d653a83d714d930ce0d38114985f015c04484d720ad30b621486089813013c02487ca977f18dc13c86cf177d2ede12a94cc950b0024303484f894656022b4c4890ad120462c28810900732cc1698431091a381c6fb833910050e062e8865705fe09da07dc81d10361f747b980fa862b039c18a8380855f0f1491a42a9950a0aa415782a3176e14c468742af9a6214c468642a9909e0abc1548e28950b30242988e2b150a3442613c46f08c2357a60ec0c922dd305622f8d4e98132edc753422b986228344c6822b16b52ffe6b7909894271ab45094bfb9d9213747674bf7801a0fb25f5d1db21320c2a159caab155a171c1594be1941a2bc45eec33f1ced0e9e3678635123e0ad41d389bc977b0b3c2a34bb3849a0c6c2fc4ba7a4ee53f41e44b61883e05125afc8fd005a09cc3fb405980b2391a5aec4331b51230e46185be961b470c4f74af998ea163c6354aa58946176a159ca9d151a2a941598aac95df199c3308ab28b3f108c213859e95a3199c5bc4acb8b8e472a562c6cf0c6651fc601804f2a792afe54384ca94b329647ec4a9b8d8a2dda54ac5cb26252a4612980c095132a6429b8a9094cb10742188df890870b4c8e183fb07a6500a208c3d70b3210440d88842949728e40998cce947b33340998a36947716344dc49c3960e04cc4e14a3391461b8a513c58319c9286e2c58cb094271ac435a958894234f0c5b942759d8609d2503cc8d0a7e336a4f5c515140127062a6948c89f3162427c49b3849e0092148c361052126be2aa8e22930706341d0495d81a6035433e4173875e05ca250c4a10059093e8f886b1049d255ea82843892834dac32b82d70059093e251931326de26fc1274939a30e132a48dc02b2799245683d861525ed1e4e3c9884a882306c43b3424387fa1044121490f9b7617cc6e649058a82312a442c49d0cb10dc61699363055a12340528df71c0e30ec1b84869855a205c0528df690c350fc55f93b890070b4c55a479385ae381a2fbc5951055147e44289390bed0dfe543851e81f755fc07d9298848f128c01788030d62363a035c06100d62d84123800d00c201ac61c8a13045e1b0439388ff17fe0d841bf8af9067e2a22123c06b00c230e45098bbd0a9a32549f886e7024616649018ca480d7018403594ab0fe6091a324cad109b509be47d8b76848f15040308247295601ac35c8a2724622f320d6c3670b6501ae03586630cbe09bc030800d06c2398483f88270f5e192440b81ad1465192603085bc84df0184035800d1cc241fc097c81b1ee604bca0a82a70b4504be513849713e1043624482bb0cb501ae12380c50cc60184137806b04c219240978ab680d7018403592d90b46505409385410c9a05d408645a38a82303a035c06125b201ac36a88270f5e2e9c7f242a7903a209c3c087950f5e0792137c0612895091e0308e60835b08bc0048727183a0d841bf412f958a4fc437381230b32480c1a5410d821a04bc11783550d8e0f543c992790a0e1e0c0d6951f048e0a9c13787208567168c1594823986614ec61a437f845e1b0483f93f311fe20741e9833d0e720f2c18781ab06fd205e8e1942726c51fee2e88e0c8fe70034303475d8aba3e42354c5411365192654a89c08b6717642d94549803633fa2a3c5d50a9112362eb8a10873f19843244295884e0a52179c6d905e50ad624182b486e303d4708432995360eaa189d0750d510ace28982b285b300bc6bf84aa85734b3c2d842b7894e00620efc5151c190186a3f8060837351c498540719bfe21a2030c1df084e018415b81df00e20f8c4308cef0d621acc15c811507d21f2c1f186ab0d661ac4677863902ca1fc40dc81eb06520e9c1d584812256426c34942b9837e1fc408a42b783be109c15b405b80b60f5c35442b783be10ac0308a6117be0fa443086b30d560adc9828312856f169c5dd41df812a018207dc6652639018603087fb00e2298421386c10daa206c4138f730f5e260c41781df01f6239c26d85551bf903ee21383610866107c52a82cf1b52) (ReplayFast.packedGroup 6 0x99c1398c030542319420e842d14ca2d7c63680b518ee0c545f98e0d240a047c96d83cf070e2a4c50287630b523bfa18ad0750fb21e0409181330f52281490982270fc230a2150c4b5054231fa126c6cf04990a860f086cf001a3ff45f9824d85b60d848c041e583c20b8c56241e197620784338947f04ce2d5463f8009261107860f095811c963e9463c86331412475caa441e194f631e40f086cf0b9218cca3f86170c32099caae82810d260cf463f8009212907860628c7e808f118c02341959a6611b422f8d30831f197c8fc4173804618e404a8633091205cc0308b5b18d632345068593031e2fe40ca8c8f0cbe4f148fc41958046018431c8633191a025450686c918620f5c0e688450dc21b8c3328595261e0aec0ca914f27d231d20cac19503b308bc49941cd8f5e1e243ce81e4832b06ac0d893731905063e011863902e601845ad86bd012a28346358489031e02cc578418f880a098473e41738bbe008a078c2731c1d01de6188c8316b628345fc805b83624f62020cc3107ae2fe2011c035080a008c25884ab270e035c06584ef15d24bc43494023880a00d4020869309de193c25685e10ce22a4401a80410d26193c0118427012a10146a284ef095a19c44a780f126e6016c2f0804f1c0e199403b8d7b0b7d01de9b98595084e099c256863d09124a4403b8195004e1b9441f88450f021ebc0b983ed2406048c0a283750762290c4cb4173a5221e040b994e3169d05cea29878107f205cc403869519ea33cc0ec818e82e71224194907503c2265a03bc67b0aaa2e72011c05b080a00d402086931a8a193c2f0804f1c0e4d6c01a80410d26193c2f084ef080a351425686710cea03c402784370cca18f41338e0700b605cc03b8023015e46cc0cac04f1bfe0ebc1228efb1dd63b1c78b8f1b1b8a0aac173904880ef22e411b81f511f21bc2011c8c30b7e33bc1d78077004505ce1d893ef0a7a1b340b986e11df63bac7638f171e3620fc12682ab0f02412417493ad0b3e201a0c7c9d313e61a8c4ff405b806a0104349864f0bc2013c2028df901e23514703826709de12b43388665029a063c21b86f1032a01dc3568adf0af208842ca83a100b654bc69a887904560c520c7d54504ce122428a9373084e480c8e785951af6572c09185bf04a2265c1ba877f1ee61e62078c0f1029b04142ab40f1880a00d402086931a8a03c418584ef095a19c432785e10aea0534aa293bb009e381c33a8489031e025464991cf05421bc20c7c1ab0bc246cc0e6945b018e1784133818f084e05a418a93ef0d3e02cc4e0418f84ce158c128818f13d10a86a9795831306406a078c03500821a4c20284ef095a19c432785e10aea55149dd8d45009e381c15080c7256203c401a86930c9e14ac905418f831e30a42a08c30831f0f5c7528d3914c5053601a80410d26101427784ad0c9e17842ba89c70d2619c43684041880a05349dd8575031e01042e4804f1c1a402c1a886712a46392c504947d00d10d4625684ef0ef101060c7814d277610140209505038649441159525095a172c343865686532b4c3318c00845709cc138802c808301040c7927504ce05349dd8405292208ac13982711c1e0d3c17f802d27ae465c34392f3023a4c3c19483ab0d7e0d4400484db0daa20743c0831316f2197c2ad4351a9222e8450883d1250a197c12b4329875e03140d1812b1c0908ae0c7814d0456408c8d981cc845701040a693bb006a072400c82b70b9654acb1286f1241507be0849344808f25a40364041831e099c0a68575277606ac19e8405006a1224027804128fa383c016842700320954ae6894f23c2011c29541e1845e14fc5154183915234a2023c12304a2265c6fe86bd06ea1e1c3c4873f0db626ec0f0822f15aa39dc6124041831e49442028687261e12b402082712a490106202818f24a20534343930f095a133406a80cb27a6013c93a80470aea4eec0d58035005a230411f81072b06045c2138f9503de0024062818306ee5494171837900b201044b480e91a4608ac03686fb0e3e05642dd8e26845703a44b08a5708c60c946828fe31c8507be7ca927504ce0cf4a9282e3159207bc1d783770456296452486291b0616ec02c422b98fe30c45fc859b0c6107be0cf88f30455063e0a68575067a101424485e128fe01849c385c50b9e12b406581ef086624fc7048e0b2362514c08b87cb031e4fec194869b0d7a2d3c5bc8b3316822e2c1df83d907750ca640388130f5220141948c6123f2317a194c3f707fa08bc4ca41ef8bc210149c384ad01aa173c0a68575277607bc7e28095003207320f7d387019610ac4608e0b23621f2ca92418f8d561acc19488c4829b063c2f0818f029905a60b48b8e831f172ca9d414d8d0e05320b9c3df12de376c558414d880a013c6fa9251029a4c3c06b80cb09da13cc2bc920b0a3a26f41a8414d895a172c32b804f1bea494201ad557270e138c963803513f205cc0c7814d03de385218ad49107a228445d692850cc6095ea418c9a83df1ab42bc850b0b964e1c02781c71e16058456f929f215105360b9955709c64b1c4fc9387006a142c150818f0d5a172c2138481004e094c12a930f15be1a24439814d03de095c10881a10229095eaab803513f2138c963817328f2063a0f7c3910432084c6d387070d51063e9c3804f0b96))) (q (ReplayFast.packedGroup 6 0x62469f803900f108a62988454807335ec01c81ff9d9a05be2db8ece820711c42338ed102de3b2201cc0390d0a3b4a06dc3c71d7d00e60818ec1063203f469f805101ee36e40188083020239a406d955d1d92137c233905b0df61bf438182dd0fda1c243bd8ec7040607f40ff8ecf1cae38bc11a8e9300720bbc11488b7068908d607e8101046a06a4a944235822e03f408080c726fe0e541ce8e1721f609647d382350ae22dd22e7c15f27c5167631c8094801f003ca2a858b138116260fb82bb0f09152e0e182d30b39003e00785fb28961624665452387aa180a28fc05d1d6a00b227cc00d10750e7e1388273177509fe1109186801f003c28f40cd84ce2982007c00f001a41fc360881b1ee60e7c2ca86e3116656cc1cf83610dea524400786c1001a41fc40d8f730b2a1b8c1e983cb232a364c914827f0fb603321cfd4910a96173c13f839f0cce033429195b2873f173c13f86f5001e003483f881d10021e542a584f90cf656e41cf89ca8cf752440078bf707a609fc006907f10363dcc40e88010a961b641b083c9243a3f2406686cf2b66108c3198c028b9f1bd4a48800f0946479441586b10a36199432d8d8917ee1a1445984cb05ae0124705454bab661bd4a48800f001a41fc40d8f730b3e09fc2a580cd0c66172420e88fd08620174706459f8b96005416891f7086201722a5c00f001a41fc40e88010db2171c3338bf70c8e0f4c90d88b28a47108c56244dd9bd6342c1528df085eb292c5bc42ed9cea1dfc7eb905f2372148c8e0419b98be0bb4610819b146e167c66686bb0b2208bc5c58a3d05ea173a23cd2db07a620c217acb8b19d20bd41768c210a960de4133827104e6137423c454b99da197c658859f19d23334211854a8b9f20c4867812d07a62f6c0d592da89bb0bd42cf8ccd033628dc1768c2118be0b4c1238ce50b321b9c5ed836107f647ac3f284dc8b3f33a4216850b99d2142c0cd8b2b19620bd433d826704e209cc5c584790b3e109c646459f89f6173a23cccb105ea0bb46108c5f0cbe167c676866505a656b4453847917b60d841e145cf98be066c51b822f0b9d19ee2858c5f033628dc1178b2b19620bd41768c2104c2109c6768c8d0cbe13ec2e7ca490fd10bd60cd8a370b1a2e2c58f8c5f033628dc2e78a3d0cf60bc617a81e783ce1cec39f8f2d1f9a1eb41ba82f107f919ee0cd8a37045e317a2e7caab163e066c51b8c5f118e2c7c5c5826d18be0cfc0cd8a370f521dac4fe8cb1085a33a22cec7452745066e5c58a070b3a173c0cd8bb707d233a20cdc19b0b3a33a4327c5fb15d1173e2ce82ed184253ec674419b8b3a0bb461081c303362c7c3a285ce833716741768c21049e32c40e186bd140e193c17186630db61e2467483e904ce4e640cd464f8b3a0bb46108a1b0b02093c67246179b2a4a5c9c88687009e36822a5c54b191916761768c21004a33b42ce8cb11436197c30b8ccd0d7620b47eb8ce9012a33bc2d38abb19c9185e49f8ce88b3b17ec674428b8d7a1b6c3ce928504ce0a2ca44914e85db2e2c17690750f12193a176cc5f07ae0bb48a7879d0c9d0bb613382ed067a0aec1728307163d0bb662f83d707ee1ebc42286bd18be0f5c1fb95c10f52099c3ca914f25ee0aec0d5859d0db60bb458f867b1962197c6748ced1172185a33dcd950c2d167615d826718be0f5c30b859d1b2a2c7c15f8ce919da10b42698a2719991676658858f0b0a33342ce8ce48c9f317c422849719b516762ce8a328c2f317c1eb8b8b146e07344228a49146518461eb8603814e180c3d487810f2a41ec93d92f68c071f848478227067a397442e81ab1051173e5c58cdb0b9e4dcc58d45cf98be06ac0e18c211296125a141c6bb050516ee15d82671179167e32f8ce9196633b22adc2cb061513fe27f8425126d14f60e584788a171af45c544dd83561d9a258c9e502662f2a256c57329ed122e2738e8684bb0cd41c3908504ba2ad41f5446f8d621acc0904461810e45c20c1c18308de11a42308d2688df3a042378d2488c7270c55e43f5976e2f7a1dfc00907d90eee554957916390ec636d880f09b50de62e594fb05a602ac00a826086a31b341be92df1fdd0c56997849683c32d540f08c28845b04a41168e728543003494541e198f2078463d82a117e60c54332866718fa4c3c65982bb15ce31fc04a8a0514f609b4a89833f103a209c3b587810f5e0bdc1ba81dd21210c561508bf3062a229c5d8836103c22f2463c835107a631fc04a800d140a1b5440e878106ea04cc6368379085a31921bcc1e117921b5440e85930c22181c63e866323862b9a1a8cbf718fd0c561508bf303c22f24133831506a21b8497f883f108a0cf440087af07f2122c0f08c7b060e0b4c63e85c70c8e197c632885d045e28121a8c2a117e60f4c1ec8bb106a20fd41b0826718f231fc04a800d00c250f483f8a05103a1ce42ca8c79079606ac3b186031b2634b4636435187b22ec40f08bc918f231fc04a800d11fe281218ac2a117e607845e482bb062a4bfc1e983d9242a2ec218ac2bb04ce0c52150c1e117920d5c1eb82a10d461b84133883f108a1e543d79307211e0aec18ac33d05ca0c1c57342a198f2078463d86650cce31f42e5930f057622f413385e10c463f5463f41e587a6498a0f0cc790c662d540f086cf0b92079457385e111fa) (q (ReplayFast.packedGroup 6 0x192008c6fd0e361bec3af906701ca00c46f7803300a2088c01c84e71bae3afc1e980ad1d9601e489187a11b92122c6df82e303aa3b4c94783111d820b0c23082c5244a00440fe913e82f7117422f8157a2a63b2206ec46902f502fe0188def03ba011a056c0ad1d9e02fc0188445045102fe0568ecf091234fc0c080dd01ce115476640ad817e36e426384ed015a02fc6dc8031007246c484581f281c737dc1e740ad817e36e40568ecf09da15cc96440ad815a08a206ecd3f01d20602056c0bf1b721e8401c80bf1b7202b476781eb0c5d02b62628573043a12b40ab8029003e175c0e980ad20da471a05fc0dd1cd216e476780bf01ba39a40188def03ba105c02340dd806237bc03c81b31a7e038c76484670f76037472b81db032e0e5402340dd891206cc06e85a51d9d038e24481b301ba3b3c69f80e30b4a395a071c40b006237bc0ed822501c507b601c95fc836700c422280311bde3b3402381db1cae16940b740818322020206ecd3f01ba060676582290b2a00c46f78d3f006601e401c84e30986143422e806d0df61ecc38f83a91c5e555c3ac847f1d922fec768852d09be112c0fd821f13b61edc7638651064102e63e6806c809b3a4c177804c80cb1a3c768404d9d821a440234013808e09fc02380311bde00dc03c804d0f7620d425a86630df61bf417187b30e3e1cac38d81811d82004c72b933d0a421efc13e8689006237bc085803903da49444bc8327076e195470c81fb0365004e760804f006237bc03c80650d123b4c0f687251d9202e41ff8013268657520f6ced30c464c3caab8ecb03da3b24239840309ca529c2d641ed880202e2032cec105c6013c13380311bde01e415d937512f2095490f83270bba3b1c6de8ecf03da04d417c876d1f9a4eb40f786dd1c5e019476941ed806237bc08381091bfe38bc32a8065843201920c0c2e3009e0b9c8548ebe808f3b340188def006e00e4023840303da3b2c25c84cf03021174236846b1a7e3b4402187150b6e535476741ed9d9a05bc766839d008e0894201803903da038e0188def006e01e43dd804d096a3e44256855d032e395a023cecd01c600c46f78037011601e4764845f09a2060425a84b91d9610142e08e6903fe12b4119956b16d6395c295855d040e34fc0cb8046840f101402183e11a3e10dc31c8022832f00c46f781db02161bec37e872b0e1206d40188def03b600e410482071d9e3b1c2768ddf1baa065a20bc031082e34fc222c405008612049a34417806237bc2e08ecd0b723b3c9e38f8b1d9215742338452872b15747c542dd81d643c213fcf8f1a7d07b6afe8d3e832f3afc3a78ec0831b11dc8a9414b9da60c6476040bfa776395a026c7bb01ba4282022c707172500d69e58a108063052c022845d006201e4026848108e611fc69f8ec9032e38bc29880351d9606349e78db90f721e847d681ed05b900d669f8ec91c5e14c405f8ed12aae1014271843d006a137c10a8c32832f00c40a584171cd216e413f414b80623b3402685c11cd2052c7178ecd0b8239a41148ecf008a117403c84451d9214c428584831a7e065c829855d1f5a1d4c72b85731d9633e40c684b50729142e22280451d9a17045dc8e68888b3b342e08e69045243647674417809a052e087814a83171ecc38f84450026056a0a5c18b029508a62db8ecc841f170476641e9948a24f205fc0790992130c6dc83451d9501169ea8031817e3b2420180311d9a01142db91511d9d065e03c905304523eb4734875303d2395a05fc0311d9a117c022820f03c1011605f845d00623b342108417090611d469f8ec9032e36e4022839c832f065c107c5311c5e3fc41ce419780f21eec37d871f068a3b2c2e085b71cd23b3c7f884ad05ba38ba05fc0bf00623b341078487032e0e762e08e68841f02fc0a1845d00623b3403c8039084214a420b91b108ee36e469f80e30f761c143e9820f2a8a54e47658ed30972435a107c20f08a21d940b7908b14fd02fe0188ecd007217042db8e690fde3b3a018c03100721d6476480bf08ba120423f84271da20e747c5955709c6142c26f80d30ae23b3c9b98e1d0c5f16e4734457180f2085c11081a71339137e31e8ec9007203640b083111da6276c26f8afa8a1714c42968e2f04ff09fc767439d817e120469f803100721d6476485291d960e7476785a91d56461a22ac6911d810e7603c852d0b720d147348395808a36e205fc03100721d6402694cb183a143470c84e9017e1a2c768861b13b60024285434588ce063216ec7531cad08d62338531031b1f343dd4177970e38ba018c41b006212d4264842109863b2c0bb818d22963b2411a846502f508d67178ec90a6207820bbcdb900f234fc8a58ec908ce100426b87bb0df61ecc3d88445092214b42ae8188806305dc734807b099210842618d3f1b723b2c01882351d9216b4ac0868b0d223b44383847100122a0a11ac4670802135c82d86fb0f66344c22241898b523b3a0bdc68b1da105de282807909863b2c31785290aee3b3c0f48e570ac2261429f899a80f301e4734817b02ed061e3448ec0830b5574764417b80f239a40bd90bf1bdd05ee03c8e6902f61c8c717417782ee34fa0c0c0e30e1a024a0bbc1871bde3fc40c0407982ea00e40c48d3f00f238bc0bb90bd1bdd01e603c81851bdd020601c808080f3) (ReplayFast.packedGroup 6 0x3a403686fd0e3600dc25a84b91b7249cc3b081d500921d5c72b810b026e148421e803d11fa3b3c28f803a807b000400b8473045100ee0088e69006e12d4000801708e63b340568ecb097236e43b0804900f2004c69f845d006237bc01980e900da1bf438d81d50eae395c0858137099e00e410b84f101b23ecc188853702ed00de03c80131a7e005c22e80311bde00cc00084731d9a03a403687050fa602b4aa08eca802f0004201955d1f623b34278816e802707b4000c0111cd2000400b8013032201ea009cec91a7e119c0188def002e004c0568ecb1d9201e49e787bd0e0a30340738454802f005c0088e690002117404089a8802f005c0088e6903aa011c6dc8ecd000200ec0748036807702b476580131d924f3c3de8705002e004473481d5008e36e400080311bde01e46068037a10234fa00bc01300023b240088e69015a3b2c0188def00f2005c766823b1a7e26a401980e90171005e00980111cd200040568ecb1d9201e411d8d3f068a1e846dc4013802239a40008213007208fc0ea8ec90a5a3b3c0098037009236e2009cec9002239a40008213015a004c95992210afa14b40c44013802239a400082130072004c764852d1d9e090469f8467006237bc01981d5015a3b2c2008057011201e40b28017006e36e40f58e570216461c76680e9080e01b46c3802c806f00447348001042600da00bcec90a5a3b3c0ea80111cd2000410980171b7200de8c38046802f00447348ec90a5a3b3c05681eb0afa16a2009c0111cd21c8c000cec91c5e14c400b8001006237bc7178109015a3b2c764840109ae015c0088e69011201349e7803d0e421f0438484910926157431e803b1d9e158472b801303aa07ac6dc80370126038404b86e91d820b8c12282bd283e3afa009c0111cd2084410680311bde04240568ecb09ae022403c81d108be11947668ed123221e840098ec115ea36e201dce2f000200f439087090e5a00ec04881d50162019472b40b183aa004473480311bde07ac6e08db91d8200dc070809280cb004473482170072387c75f80311bde042403c90b122d60edc8958ec680773b240568ecb0802135c7178001009a113401e87210f82124c2e38491279e117400b80311bde042402b8089007233dc76985f10c7e158c749803b0dd2092c032855f1cad02460088e69042e00e411f406580ae02b47658089006237bc084840100761ba40088e69042e00e411f80311bde00ec38d8709002239a403c81d503d604d46dc826b012d01461e3951c807b02b47658ec91c5e000402693cf08ba100426b8017006237bc0848057011201e401c95a526961d4cacc83771d9e395c76385631d2600ec01e84930f861bac12490731d7d00f601c8dc9015a00f2026c0311bde04240568ecb0802135c03c80390f6a1ee43e08fad092656949a587532b320ddc7678e571d8e372401ed073251d005e7178ec9015a3b2c0188def00f234fc019803d009a005c9e7404d9a7e3b2406e89a8807b34fc0008e2f1d92004473485331d9e085c01e9187135100f60188def006602b47658ec909ae01e401e8ecd01d24304036403d802205ac73440178f721ef47d687050162547a000ce2f00023b3425a8ec90072005c6dc804d1a7e12042988eb11d9e08340f0803d08ca038476891911d8100f629880311bde04240568ecb09ae022403c951f207e1ca43de93cf08ca00f2026c0ad1d9601e411a40179c5e000476680ad1d963b2426b80111cd200c46f780790f4207ac72b82050d223b047c78d3f0066039c233853100da062c37d4001896a00c46f78109015a3b2c764840100ae0044734808900f200e425c8db900921d84939875703aa395c102804d01de3b0418083051d7e3a4c29880010492005a026c205006237bc0848ec9002239a40568ecb009a1c84820872d185e06d418885611d9e085c6e784f51da60c6418f8ec106023afa026c205006237bc76480790a62547a01eced10d1e1a040a5401380720c4406c84e91da60c9418f80db1d8d00462dc80ad1d963b3c00884d7099e3b249e38ecc80233b3c008801302f63b32009c0131da60044081827e8023004c76980111d8e08040568ecb011200c46f7803d1a7e00cc072905b00a21c0418b83210e923b040268db90b820c048918ecc807b004c76980111d8e3b3c113803100720194048803d0642387c11081a300f6083a048cecf00ae0634764406581da03ac032403d9d9e004c76984f500223b1c10080ad1d9602240188def00721c5c3f6877b0e8601346dc803d012207540eb80a91cae0b8c10e80d9065a44447604091840202b476580890fda1d0c03c82dd0b82019676086891d99013610080311bde01e40ee80bf05ba061a009c0111d8e08040568ecb011200c46f78325002636e401b80df017e013413f805180a20192026cecf08ba013469f846702ad01360098db9017e00c46f781dd01be0044763832504023b3c0568ecb01124f1c764805708ca1c4476887091f32013480b40139d9e00e4009845d02f63b3427390b6802700447638325040202b47658089006237bc0098d3f00a200cc0728065a022416a009cecf0072170476684e7099212042864011841e09fc107801108ce0612008c0e5006237bc0198ecf044600e410784e71bae3afc82d86fd0e1200446dc81dd01221d3c1758ec10026))))) (q (q (q (ReplayFast.packedGroup 6 0x2d9c0568b82807f198c3774033937202042fe401f83620bb200bc017085e106c0198515085a10846c88df7136634b406f92cf14f1005e0078033007e01f400b81530132007400f804f00861094024809f014a555c00c80730e9a33c41e6836107a6031407040a5813e00cc0a989bf099654b43428a8701ce521c06280a5075e2e441e983350e0e00f2073c15308820cbc695861b02da03b409a409f8946027c4df84cb05aa2a1a04cc03313660264251809f01ce26fc16a8a870c15026600b807d013200ac21d850501ea175406f80331366040a07ac017013200ac21d850500fa00fc2208033136603d473380df0207132c3bb8bec81eb110406f850506ce00cc4d984cb17da03d406480cb0d262ad41dc825b0c3a35ec8e94099806602646ff8071137e00cc4d98a788133009c4d5401780fa00fc22080331b26108c20e84311bee005c19189b10fed005e218841d1bee00cc6c98fc10bba072c01690a902be381c04c85010a121a14761861b018a0ebc00b40a993b62f0a04cc0df006626cc5f6803313663abc21f81311af621f203ec07d0d1602a42658049006626cc5f6867f0c4600fc220800f0216039c04c857700560d9c35686b11c0e096c31093d50846054c0768103033503b600780ec826b066c54e84431505042e019868b136602a45f680cb137e16c2081c153172220b47b987ff243a33aa03ec0330d1626cc0548bed019626fc2d880330d1626cc0548bed1d5e0d841e984cb01e61bcc33f803f0882039c04c857b0aee462c48e807d026e4b8203ec62300f903b636086d5103a180440340a98cfe00fc22080330946127c05480df82060062054c01d0862109431d80190e9a580467886af0d661884a9a929c807f00cc4d980a90d1a19fc34580df003a007c218804f084a012431d84cb170200643a6960119e20d84062803f075e0eec58e8c5d067e3a8a06fc0ed01ce0064076947d00e20d9c07380a901be1a2c33f868d0c4600cc4d9857b0aee132c5f686ad0d624a04065813502160f4c1e38eaf123a04dc132807d8bbe01f209bcbcf073230ca085c02b1c0e3f2412a810a826b11d4209410b8bfa2e4a076c0a90066040c4df868b13660b7c5f640df8d1600cc4d986f31f26132c2518d7b003102a601989b301be1bcc7c784cb094602a400c40df8066037c054c9b31af64ffc05480ed0207128c24d849f0e9a58e46fa40ed937e24e206fc033136651f407380df1f924e840e493ff00e200ac1b3825304be057c21d8e070a0a0cd41f8854707362dc42658bed214e4962073c4a3013e20ac4df82d70d0a02640b0403d807a29d203ec153001e038434f807d001e181a03ec07d0cc25182070cb91163a3174920803c81bf508c01989b304ee037c35886b527aa1414212805d0b66099400c84cb26be34ac5c940dfa3ca565a01fc0c514be2ab45238a510cc200fa06ed57714b9029606283af07763ab474f8a4c813f128c26982c70cb214f40e4867502c22a1c6c6403381c2037406f8033014e029407391951d7100ce07080dd026a0c1405280e703961a343fb833d01be13c427a8501099a035c08580a7232a26fc04f823f048e16542ae84b50206130414883c907a6052c09b95cd08ba10840ab80331076066a019ced70066360c07684fd0f9e1f0424a84911225055e0069446826f0f241e98595026e10849eb8157001a33ac0cd8a890cce0a220abc00f20022a2414484dd1076066c6248ed71f0a18fc17a414b87361d4209bc16d07920f4c0a5813712c220ec0cd86671559052e1e483d3051220ec0cd8a330cce211451c83fb18c104de41d8a8282070fc40818e0e826b037c27a80e10a02035c08580dd014a26fc34983070bbe04d41f8891b1c1d04d607080dd014a039c05380df232a042c28084f50d260c1c04f81cb137e08fc26082910792177c13d891b0c760964570842106120452085c0e101ba029407381cb059e00b4081c41508364f52073c57d0d6a3adc02e40e18936037c2b984a301c21a1c1a68dd10d1a088c96792db079a223c1d79549018a551400bc001002e066a070c0e1093e037c2b980e71f863852073c30f060e0294167802c81c3037c24f849b004e006cb1c8e0a81bf091c00c947d274a26fc2bd857723aa1ab435886b50a360374052809f1c1e00b4979918b01be1a1c6e886910d1a0c14aa584f704ba0c8c23e84771865037e9d2857b0aee146c06e80a51c1e462c1e9809f25e651f401691d50d6a1ab44df8247060e4f5c13880df0812038407386930cca0efca2340e78cfe11d427b40e19d860ebc95981a30229037e8ea850527a903764df84cb2a5a156c54340db94ae309c79c84691ac102fe06f80e11cdd02e621180608163172c017827104e656b4254802c815b20445bc4097850a0002049c0230a3a12f2048cc310c622fe2040ca2b0886283203dc0a70b12365203cc6c306e617d2036c0a1061501963518357117a4f64ae083d70cce19ac3c181fd06862eca02bc3d717ed013600488fa808f0f6497f403f93720d5451d958d219e1f7c54b403d804a20c44dc403b9c1a4b0a01ccd21007d00de06283af0023066c5ce80108027005c00940339dc23d742f98f4a80633b8c2f58f4c802f52bc4104011aafa3c6a000c03900f200c46f780ad1d9600447348001002634fc019801708ba11cc20184751d9a) (ReplayFast.packedGroup 6 0x46e425a87950f021ce41228083273e154c3e8836f06a60a94496827d0a9621aa152c24504e206240fd825f10b627b46f08094854712d43ca87810ed609140a0891900c2099c14a8895115a4eb49cf88cb0312236214ac083010e57420e8c24505a6468c2a581d0852316142b54289848602140448087260e238400b93bd12590a0e0a086c70d8a233212ec7950e720214041939f04b909fe46793ad116909f645a939f11c1097e3ee8795010a0224125827d273e097a13ec7dd0f2a23649cf824a84df021404188590fa2232a135c88d0fba1e043b580850112020c043826705f60dbc36c86610cc61a9c47288d70ad64bbc25188de84bf46e446f424b810a0224125425d8fa2216a129c889112a1f442fd8854849722b48dc88b0848b05440a042438282150447641d198762c3a0a1c8d7021624320a0c8f5028221bc04291bd0e6e3f5c0e88143125d07460a0886f11ea46f439b905f04a623a439e88050e8216340448087002e244449a81d11276197c12e41d192221cdc82f825311d21cf43e4814110de022408581d1113d050645d8141125e090c3f2879d048a4e7c4744245848a24ec12f889f29f624d2122c8bb028224bc2c086bd04861f8c419865f126a17ec4884243810a050e84e892a828322ec35e825f113e0914474824302821ea4403800f127e24d20a0c24b11a20914474932107a6097c44f824311ea22ec1a08fed0246214c0a18141001e35dc2ca939c848b23d445d825f113e0214043939f048a50243ca812304ce1ea425289110b16471432f893b067624d212fc8bb04be24bc47a80850112020c0438887277a0cfc136876e84bf021404388bb04be23a4a04826d110d097e45d86bd11ea0b8c12588d113664c8448883d30cc6162c9208886849722ec125889f010a0224043825f127624d42fd89110cbe1a6449782658b4e257a12fc26511d223d42a5825f125d099647a8377010a021c2918f472812244419e82670b16471432f830f127624d404d85cb270e0f8c4ee95cb075e22dc443424b91ea092c47483d51d52221a125c2e3004a092c2c585811222093c497424b85c60094042808904ca093c497824b0efe3f5c13542658d7a021404489110cc6099449788330fc609ae8dc8935127e2482132c1c31222198c17183551fb6048ca5b425f87b2021404493bd20fa2e6a12ec64b0d2e1b6a12dcd990be655146cf425992022282129d39f1175092e6548886848b47b49cf4243802e244432f893b021624d211dc93f001d08d641f87a92b9108ce2da930a846346f442b422d943208bc61f4229842609ea112ca0d176a1b9c6184195832a260415182a5182a17f210cd0af061d084e01585d905a205fa108c02d1bee3ada072c0e501d63542107cc3f18c22ebca50417f8cae05fc32d41e5990607945ad8bf9045a2832095c12b1bc5081e11889f4828f465474b81470a55061ea808b3e82a30134514944b030e00d49ea820702a1061e9ea865f084627020a8c009030e099c05c404d818a05440268541084e335a026c20f02a2013409182070012084432f85410842327a108c4db13ee2a6a107c42702a30134091800902a2285407682670c3d01362aa854103c2109c2a0855503c210841038009009a099c107404d88420134103800900d60094214860904322ef4324404d840e002402685550a820784210806b04ce109c107cb770426061a026c207042208940268cad08421554575404d801201341078b77153209b45854225842204548e785192406081c35c8e2d1206022c10c8813009a1f2466b8cd1097e327a10cc541042752a466b4211822a473c103800901da109c216826702a2061c47385190a2e08ac0764115928e0452107c18704dd081e10385550a8207840078421084e52aa103c00f0ab2162c2c085550a8207842108c9d0dda2642100c35529ae0f6498082a306a107fe20e891a83fb1cd429541fb92e215044ba41f9a3d20fac01141ed8d4207a600686d4819b1b1c7e6881f275a033436a41e583da262c644898d12ee150c0f28965012a07a41ec8de70c46189c4f0898883cb03844c68c8903ca03b4a5841e592ee26340068543191207b44c58267012a1b047fe893d03d225b447f93f3067e07944a941ed83da07be04a8c8883db03844c68977127a1ae431e800920fe2074add897f104e1ebc41287eb10363dcc4268849054e25b400b898503d23f94abf83dd0485039e0738e7c83bb111c2e741db856a247a0ebc3650fe1074e27682b683a3198c5f241c982264df20dac5d51ccd06ce2c18526832f009c2a4419184360aba0c6c6cd1581062e367829483130d8405883c2830f1ae41d8417b8d8e3a541ec826702f506160b58a8283032fe45068c31045e0c520bdca61013905de006907e82df4e440e7416da56e3df20b5c54103c1055e3ca89d482a7172c0178e15100656b2086cec324c5024e72582cd0ce235e4ac085d1033a18cc9058de101262efa059c65f250501d603a810d0165052e2b491e8826f018409ac423085a4f02098c34d0ab5042e0588378820710745af40f5921e374a047c08f145503b6216806081cf005c4a240e1a89a258a06fc5c9263602040fc40ad957a2c1c2318282814b14548f9409f9d86031204cc9ad06e9024609982828103013c2f0407d8cc22a12039c36117c5012604881e08087)) (q (ReplayFast.packedGroup 6 0x5c4c9810b134e197c07086bd129252941da896b010a11e40a38d2c80f3254407083d706ae38944ad80791326180c4a481cd108a125c4d0407981c20f5c1ab8e2512b60ed403c865f134e26942e58083010a2f7c2dd88b8810b052411e82070255020e49f8207062a268203cc0e107ae0d5c712895b0b160f5c14580e080c7470c16983d307f612ca027c6c9105a2bbc5598fd7134e19940a540479e623b6c0cd402181ca02fc6d5400b8282002c40e8177004221dc005883f0f52090c9dc85b9252500860a082430016207402386c70daa18ac1229513124e1744010883f0f5250fc0318665238e224444e84270d3d011e0a085411199008601082430282002c11a4021808e1e6c39f800b107e090c45f943f0cca20740a0907f237a238442d8623048a172c8f4930f01021014a228020808f002c40e8141048622fc83f8623107e50fc33287a9048a09f42e591e9261e020420294450042529442d4021828237ec2a688d88017002c0a08177048a013c133802100f20ab49b180830282021403580a105060914121854b04260cf416981d10cca0cb455a86b3005e379402388ca810b0dc412240798f2a090c0428079010e0964452408780f2013c133800b0f2a05049cf88bf0d8e1b54530827c80f3002c3ca814103d21b14457939f11b9013e0058141009e021c12280210f02022405880791142093c13f40798f02021c04480b100f2091401093ad116a172c085841f05b102c645693ad119501e603c808900421e04122880304fd02260058177028101e60058141009f013c3ca87810486021403c8901273e2282027c04f03d1021e2a6814081071484010800b048a050412e808304a6097c0bb83708107022404287dd237200843ca824a8043002c3b58021010e020c14a826f054609ac058408784ce008400581410d72021c058826f0b1e0a92058c14114c241fc0a0408784ce050483f8a611231020e0058781028222249d6836f03da222a03cc8a5275a22fa027c7950f02021404386a107820dbc45240218e72020c0058141052203b413387810ed6013c01089270d864eb40f4842d00f1008639c8083052251fc2168020810724fc0a085411249013e1218231127e22d2005c00b02821504457400b809e002c0588795085a09f2027c00b0f2a4e7c05887dd0f020214044804f06ea048c46e92012406237a027c79500160504133806104f9002e005804f028202c401080610f8e0224041889d14a62432010c1410ed6099c0108427016e22442a28896816f1dac39c8243052a24fc8de885e80f3232414a888a8043227414a890c8017013c058800b085a09da005c0b1085e02c420d87810162013c3ee8739048a0214044808305121a9c03c82d71b52002c2168421004202dc001836d1b66365c4968651078e15b46da86dd1b6102de03c842d010a022415784c71bba0db472a400b848a01e416b802d06aa002c05b80850112048c09f8111021e0dd40d6900f0de63e042638e4f12e6346472d817d051d06b612282d7005a04440a2808501060cdc6ce86510ca60ecc6d28f27240a249c1c7825a80f30d543528141035a0a0426387a3022200b40768079119d0a0612280850112021c72c865b022236120d6c1ad098e02240438ea106da37ca0d6c083010e36b41b6800280f305040068245004e06b42ec854712820a04493866500f10a2605887dd0f2a10b414442af848a0b5c01681bf0523090c8de886a8157106c2178df6809f090c05888270f5e1e0412282d3009e12344348245048e090c12782d304ce0dd41b7812306a647ac8e18db707a60fe4113921302dd013e12287810282206c7b980ab0a9601ac133804f06de0d4c8f591c303960f4c6d08665151d02ae12188270f5e09141488267102e1acc0554291848a1e04058824f0fba0dbc353808501122434148892c849f0de4133836f06a610b40a1c10b078502c639c82430162050c48489190bf6218a0a1c81b1ee602c412787dd010a02248dc8143055e022404287dd23721e5439c82450106242c455939f0fa2235c2a5885e855f24b4129c795048a091c13e4143811202143ee91b9049e1e5412982451156242c9cf814284a7022404287dd23721ce404185fb04a622c43e8886484a705042cf8244849f09bc12982670546093c135c089010a1f748dc82670f2a1dac1218083010e0bdc19f887510fe220c9cf801704d50a8e3b582430106021c44a82f7067e2202127c8931112022404287dd237222643ca8739048a020c9cf87d1111a093c42a42538e720504042808300c2094c3b582430106021c12e88ad2866220212ec0850f2a090c04391ff011202143ee91b90282018412285cb0e72090c5ef825d002e46f4432425d84ba2292137c7dd0f2a090c0428089010e246448691b9125a005c8ff88e08163209c3d781410d7212d4151858f016209bc03082a5913a198c403426f811202143ee91b90f2a1e043b587390486020c1338295113222249d6939f0fa20dd4445888d14ce2152058c089010a1f7415191b9096a1e5412582670161092e122814100c201ac496854b04f902c625a87950f021ce412282a501624eb49cf826f119e53ec45f40b18fba1e541228243010e22d4450824b1ed602c445242a5896a0a943ca82450486021404388b5031247fc45242a582820a8c04480850fba) (q (ReplayFast.packedGroup 6 0x16fc0c4817104ea3dfc677824c82e302c433f83b502da0624133867700df01bc0b4c15102d200d49fc8347290505b634283610206059413a842314fa13bc2b184cb06060eb40d040b184e20ed4071805b8cca099c02d8177001a206c7b986c102da55fc058416d801a50f42cc8b4900ae2cea02dc66504ce05b402d89ff145e27cc1eb90750b3254443bf405b80b6331460c881918b1016e133817126ce016c605417184ce04cc1ba87870fae06ca0b6cb7316822e0c4e98411169d05662fd8264828305042a0819a82ab172cad682d30e3a26f49054115a87e4ee427083d906aa1ebc3c486f707ee0fe49d68fc701d6080c08a414199aa066c4d7854d084e32e2037c0b300de20740bb883f0f520d840a0814b837e257a0a0c00f02864d9c0a083d307920aec9f78c9b0336333c535865f159505061fc822f14462fd451040b380de4b6c1e9881d02ee20fc83b8cbc80df0d840a1814100de02cc15d82cf02964b6c1e9815500be1d1c02e4155a7ee4d9c00781590cbe201c34b815482b3325c50786c90cce08bc74241559002201c32386bd0cce2dba0a5c14b00c201bc0e18170829701bc0e583610286052a059c06f06c2050c1e781c3039602cc0a5c2731c1205440aa40b3828601840b6406f86c201bc00d8273016636dc1e7830d0142073a059c0b30b8a01bc139806117be05c2059c2bb00de09cc030836102862004059406f80de056470485c506c2050c4008171037e052a0b8c361028605b664d8ccf27de56ec512406f82820d840a1806e82b305041b0814302aa01be0bb881b1ee61ae40ac816d0db221ec03787f882db2004403921d158d056664c8cbb198616140374155828220040aa86ad1936333c0cd93ef0cbe063c40384890cba53d4320415586c21adc5b986bd1936333c0aa8cc50a3a017428d839f059e08440e18a5482ab197c862414181da2dcc0a0827328fd05061b092290282172436788010f0202d48c08b05123e047c13395a106c20f0c076814b879e0aec059cc9b199e02cc6624065875e01920a4c53f153905061388bbc81db050407693d4828f4ebc076814111c605dc40e878120ea2fc2076c141158a03b413882da828305440a084270846024a0a0c1510c6a172404080b92152392a09fc3b5007500ae1b08e0f005602d2095c27308620182005c00b295904560059322821f002c7f440f980164af2074c00b1fc5037e005903e81b3002c3ba40cf80161c3a061c00b0e3102f600580c2807b3d7c0cf801e80771b3c01d800d123e0ad431a803d0b9210642158df9245206d4087403d8d9e247c15a8419007610ac6fc9229001a18d42e480cf1bc21dcc3388451007618d436785c9001a247c15a8419085637e491480cf1bc21dcc05e83a30672512410f80d907a6000421393ef160a08ac133842308ba178c1bb93b127f618b400785b1147e1fd49d2803d205602b4155816c807717241f1863501be3c8c22e85e3007603e427480e908464ec4795955b0f723eb421584190b9210fc0038d5b036a1b3c6f0812b1c1903e62e4863501be10fc003848681d3037c31a8115270d037e005803b0c6a172436785e306ee113c30980010efa015407c9387084e11cc04081db045638348548f2f1ab6037c2ed8ef101d215bc2ba831b256e3ccc87c8e5e81f318d401d86cf0b92184c3be89bd0c6a178c23b8d5b08ba00ec309800106ee11cc79780e902e23acc21385c9051a05545c991bf0e0e3bc484492b71b9640ac37d87ba807703e431a85c90d9e18648eb8773052e113c23b85c90c6a1864215803b021f3784067c11b240a033c0d2801e81f303e4087412b86ee041c08d811f240a38f472f8e03040a05e40ac41158c6a172421f80071ab60a5c0da842308ba1b3c27580810832112401d8de1016a046c08f9205095605fc71e8e5f1c06176c855817905c638e46e5410f8c6a172421f80b9000e0a5c79181b5084611743678377090e106421584490076378405a81070236047c7c48e3d1cbe0fcc79540f981f21994367861308920e8c1e98bf681f3172431a84230d9e475c3b9815123d210ac22480b51f2102ee05d80e5822a007a032c0650335038e5ae8b610a5503863328f74817f30ecb1c40b18daa20743c09075012f1534602408388464b1a03cd5cb01fa3cbc07c85c11cf101965e880971539013e9f784272001007e4be89a5003e264c2fd842d010d007e03c89a30b02007c4d380e10d7a197c24788330fc63d9c4d0401f80f202c400f95810ce23e444d28f8b2765007e00f81fb0162264c03c819b009e198c4d2895b0b960de40c482130182150c1da809712d5013e00f81fb00f202c44c989a301c21af47738fcd009e0ed44d280e129f6093c042404f8d92038435e8079016253cc4d186db0ee2264c7738fcd0c7a256c4d2854329d6394413693e5067e013c5ee835b06b21cc417c401f934a01e44d180e10106266400f894900ca099c19d4065810601e405894f31326038442892850cc6256c049821303361b7c2a183b50d92019400040b78bf6185a058c0b1133210b44d240b1934a148421194b0810f0ed4042407980f207ec07086bd002e264c4d2858b010e256c33186db0f5e0224103909112a102260e1802514e616742e5808107ea038a043c07903f6005c4c989a50b16038435e810b134e197c36d87af04ca) (ReplayFast.packedGroup 6 0xcc47e85c9010202d43d0955d0d9e0c2c14c933a805716a40018019006623f41118217004200ac2e48081016a1b3c5ce83af1ab900ae00180d5005611648ab802919dd00ae019800312ba1a4c19e80d5033623f400c80d305c20a6c2d482230442087406380210b2a02a41d783ab269e1aac2be85e11a3a158c12880488007008400c803311fa3fdc2d485b1230e035c27884f52766056414d80030d621aac5009197075600da001c033230e16c427a869311fa006406b84f127660a6c2d4815909da01446bd8ff700420b8c2f08081016a422402e86d1099628049b883770356465c1d083b50056109c027815103363b5c02180310006095a018c0310bd2179c76c4003801e12dc25c88070db6000c41f874118921f144f984971455010e02c8d8301ea12e4116402b8ac60682010c14d00a216a46bd80330d6617840408019004200acae581a70bfe01cc6fc402b99de044c08c81a28043008422483ae8043572c01986b3010205641d783851bf2107c4eb4019805600cc00c80650042010c03782b909ea0ed40548151033501be00c85a9005600cc47e86b306c20da42f080c5017e38541158d8b083e021a032c065003100ae00c80510055019603786b306d233bc032406f806623f496782b9230e13c427a93b3174d014610b8d7b0b52056411f402b803216a40158cef06d214740e592cf1401010e9c4861b09ea0ae2015c0190b52005c6bd8eb10066029402181d309ea53d4349857d2b9a072c01580f71c1100ae0e580330bc20204115841f1f36275c0d4922107220e2401540438b5202949d88eb8804300cc27882b90d5e0da46778c032011006601980430bc20084032805118061abc367801908063ec47e8914b01ae1a4c17f8ab480330ebc00080c504ce006430d86650cee12ec03780710e0e0aac4f38f8f1cd901c652f8a51114e29d2037cf3300f23cc438391d517250146021802100a201bc0388073883e4f52038c033010217846fa8df70456047ca86406f80a2031401980212012010c04085e1003223f461d8eaf29f2572c037807107e24e5c09890b70d2501c661d807280df3abc61d8029083e07fcb3b850d0d2602540438dd513ad014601080330086178400c836100e2014420f840721f645641c580951f362a9c5c6809e80a30f9c1b080330102178447e822b00de01441e781bf023e045c0888ae10166054407340b3869e4b2c5ab830a80a300cc2f0822b07ca0f9c1b0808111fa0c0c0288095157e3f145ae915915c204844a192a3013f08f405d407186c200cc01080430102178400c88fd25b60f2404a82cb05fe0c0c0228071045604440e28abf1c8a3f12038c02903fe54cc0e74065806623f4032829d06c22e9a032c033010223f403292392a920f247038403072d019601985e1000e020447e83610d9e03b491482db049a385c902811f023617ec1e59033034a0212010c033008602042f088fd083200840328df51c0e33bc6fb811f24ee48a4aa44065a9fa4034819803a804300cc021808111fa0084022d47d00e100860328033008600843978419084e108c2f082670102027c23b80451c1a33bc08f8169016501161d78df70976011204fc61b087e1a1c06283af1e6200047998f0105562e4a032c043004200cc2f08419010237dc67781bf079e0c0c16588fd06d60194a8c814c80cb1cbc1f886f9027d00860198043083202042f088fd004233bc1b58df7037e0f3c165830303ea07dc85f821502763c2c46d86f0804300cc02184190846020400c88fd0042019461d8eaf08b646c409883f100e727646fb809e80df072c2e940658066010c2f08267084e108c0374047a4b216fa010c033083202042f088fd1bea381c07894bf19de37dc16582ff023e071435b8f0b0da21a4c1d092cb0041010e35585cd008e038c2e486b10d660f2416580650ea204141e58cef039601cc0888117084e108c0cd8f31075e4fbc021897b09623802032c0e30d66011c1e482cb0b92173435586b10ea20194082c0c500e6005c078806080cb00cc47e806501ef10cc9ea40658336115ca5f8e0f07563cc41d780652a120892071c6b3008e052c1e54047808e00cc47e80f70d0e04142ab80e327a904163588c3b019600cc47e842319de1774183830f00a246c40eb810481ef1ac400c8577008e30ec06a83d30d66172401980f7201213942118cef0d260cf40b6826717fe06fc213806e82db1724030819b1e62083c1fb87a71ee628ca07bc0cb09ee1a442818501012a17748d8830e808f1acc2e486ab0d62006401988fd077253442bb809f1ba21a4c0238ec301ee17741874047818a011a04fc3b9018e0f9c04f80478b42011a0b2c55502d505263648ad70d45043e0bb881b1ee6202402b8b468067177c019410793a62d3c5a08ad1108d039e2b1823f0079036e00b80e70032126496785aa81b30d3cace4033806618e478340b1986228340f0822f29b100ce31c86330d161a341838095061e49dc95680612012066c01980b1032a0522058c1851862078445b822f05522b9416040218cca0ddc13882e30cfe02c41db836102da148420f8b5d045648a41da810702ca04f413a8afd2a7205d4213842d024213343398a7d09d2158c2df94950cf2345438581850566060c06d800d01b200842a28e35021e3b120b6c0b10cfe09c413983b502da)))) (q (q (ReplayFast.packedGroup 6 0x26c0488cab00aa306404f865f19ce00cc62c88b90b764e1a04fcc191706026c048886d0056316204dc055013600e4012409b812221b41a48c190136066ca3f8267250a2e0a04dcc5918322c64048886d00aa0f5c49f8cc50d76401467380398b9600e2048c0550bf6338a03ec8270f5e20743ca87e1211e5784983401d9d76009c00e841b12860b3c1088db703f9015602a890518b1015602a949700fa0154213920e80fb338c02aca0b00fa01542a680871809015602a8087884e059202ac151001e01542a68a1c80ab02342e5875b0a9a015402c8bc526f620c202ac7f300aa4dea03ec087139a2e0c1178091013601f4006872681371c9c0c6800d1659024611780090e4d021e043826720ea1e043d4809120ea1e043d4877f1ee65722048c8d5145d021e0438a2f045e0c54669408780d6021c046c42302c9021e03e8a2d054e05da03ec04917a501e631e80090c0e197c57b8bfd0032329203bc63d00f9015693182d305b20f9c1f28029188901260248e60809f176401382d706ce013c00a891680934b643738377018a012402a92d9294a4b64311807706ee27843d38f731c9630ac32693fd10c2183412a806a80ab01241ec8377018a1b1c36a83ed1076206c413878b0f5e0fdc18c84e107b218f4949820301d619bc3d287e7018603e402a837a80930ddc2f186c70092189c03c89b4810b0d541ec86c70a0e16e41a8404987b21b1c06286d51076207440d88270f023dcc3d794a50b3228b44308049139d01e61ec8625008201e40358267045e3b7494987a90f561e9c39c87810f1e3dcc9d686e10bd219b4335850706f64ae41af852f041a15642a6859901be056c390872d036e1f149f0808d027101e621083a480ef1bfc66a4073a9721c4c3c6866502ad01c636092ff2b823d1c98084e104921da2037c63914a21af422e8a4707d2172c21385db084602040078173151a42a41e9866301c24c3a033d5492b21019604d80a124c60d8476191eb1afe06fc6c2405b8e4e089c02d406385a602da02dc3d7122901060b5804080a316440484041986207bc50680651912014402d83610082320c00c819d11461664031406595e230c40f78a0d045e2d6c35e8c89030a09b48488be10f5231ac3c08375026610b463a405b96b62ed40208c83186206142cc820080b300cc47e801102a60de2028cbf90082320c5ad8c3103de28340d881d880832d6c644809518620104578818504da283435e833f17ba5704635801717f101065ad81ef00a22fe41ab8a0d00b232240199387186201041178b5880b3014402c8c6b141a164c5fc86bd191e197c36d81cd1861014602d86bd00b2323c6188065038621c402884f315f101462ca805918d6197c403883f27722ed41b0805080cb323c02c8c6b0cbe1af450685930dde1f542578c751a5a165402883610449016e02c810b19110166618801717f207840c0861116b5014600b8c6b00a2470c1e594ef191e06ac506865f186208bc5ad86bd025a31c4a1b8c7480a30f4c028805f016101462d4851527a9013e1b3880c809b08dc0f9404980d6241c4f1404798e64d9a021c07911e500e61fa864e806f189c3158aec80630fac01192ee8043259c0114007800e006400886b9009a00da003c007084e0082003c019000e00c201bc00f001205dc030881d04ce1e04403803716f2197c4e48b35164e2d0a01bd0750a9a1e42018d3ef001e066c364810704ae00c461188f11dde197c5594031801e00c432f8ba0806328c4624802b87ae0a2a010c007003200cc01095cb01fa573406480c7019600ac33e8b64804301cc003855727aa004401988fd085a10cc0a28021005a32148a640218066402400c88fd00563024019825103c20044001801911fa00b46fc843716ba008453e803900120602015c03311fa03241a782e1008d00860a78021007200240f2813d2299008611e8e41220a4bccac240078022000c00c803311fa1724a3f86cf010200ac1da80070c32300c33b84270042016c22480b4804300cc2e4828d046e0e9a003c03311fa0064001801100560ed436785c9051a0e0c1c3800708461cbc21386b70a1e00840ac8b0502c61be2010d3ef003200440a3947f04ce00cc2e480810d9e23f405a8f3100b650c48eb955d0d260cf401a95c107a1001e015838d070e0e0ca3f8007076a05d42e4828d05c2099c04086cf028e0ddc04a80b51e6201dc01086b70c8a3d0c77c8e491ae2384c61a831d0416042403380e9099a450ca0e8f4f09ae3d5a015c5c901021b3c0a3947f0076300c003802b1e663cc40188f1b072602d2018cd5b1e66010436e8f372bba3bf2015c03b0043062c9ea40118006006401988fd018a0ebc00893df03ba421491c8693173a555c78c8eeb1e3a3c543218a16802300c4139826700320ebc0628003006623f41f58b9d1e323cc40ac805d00220084015845d084605cc2bb402b80660ebc78d80b10056572c2388d5280570ebc78d800101960d3ca538efb0cca00aa010c41f080a10647cd80850afe465c553401187d60044368840d004100c600c83af018a00cc47e947f0bc20a742e680218002066c1f58b9d00223c6ca9c802080570aac03840218bd23c72001c1510b52000c0ac8019006623f406982e10446088406a8021005600c414d8037269e555c75c40378da20ebca6880108063) (q (ReplayFast.packedGroup 6 0x307c5d4835719b21a7436586310dc60cf441f87810f2a41d4983826705760b941838b1c80bf01e41db805f146a24c45cf88ef01160f4c1ec83dd07b62f641b08cd91712024403e8017003a2e8a048c59b0d96157435e94130fd22acc36d87a927fa13543c483fd240604940778123017a56fc638407d80be28d403e8017161a2c7203bc7a900ed022e02f8b9f07f21e9c7b994ec80f3017c60f8cd9173e0c5202fccd918ba2e24033807920ee166c5ec883f06aa3b743c08795044e4a1c09192f9183e017c1de401d946a04cc66581230db224c4117801d0efe1e1c3c08fd70fd61ea41fc83fd062e480c0048cd90b2e3d9c84e853f0b86133c0d780ef096e033a00eca350266332c0919203146a08bc004801d183e06c483a826719b2248c2cb85130fca078c3d7879d01160ff449491c0803b28d400e89ef04c2336413393ed1085007651a8133199604a44d280ab003902165d18421008214fc66c407d8db20bcc0f3407980ce336483b88450f5e01e47f689a480f3019c66c9077108a1ebc41f879517120fe41138079183e017c8ad407980ce336483b88450f5e0fe4113807900123efc03dccd929be06ac7f0944680f3019c66c807907ce070c4f5944680f30d8499083cb00123efc17e406787a62ea41ec8bd906c24c841e583c900123efc0d5806720023364813909d0cca1f943f187af10660ff4a60807b17462e4411389a505ae4dac051884a80cf01e48008067105a3f5c7768cd880cf019c03dcba907b22f641b08073013627ba03cc59b19b101de8488aa880e70f4c1ec926317b101bea368cd880cf539c58e405f983e1e0430a907a80bb03ec0044045808a05946284045989a253462840438092049a01dd26305a604346e48a02804f05dc40e878127fa02e413383128043423c1729306801700240058015802a172c01386550046008420c93870b96009c32b82550caa129c198802d8b96020402e84bd008a37dc15c4027a70e172c548802d067200842138015010219cc34396390076009c10d93db02ba15dc0b0810b078a017c1e389c7015e1afc4ef89b7054201ba01dc579102a0fac8958a1302ce1cca016c021002a172c04093870ce6008c38e825500ba37842be8577038e16c2013d3870d5a1ad428e8575073e176a010c015004e23f42ed8023002a02940108579004e511498788fd02be172c557804104360ce434280950d0e0fc49488001008600340cd85eb0c52371c4db4021804e4e1c47e85db002a02947d385731f860082013c015014a009c2e580811bfe10e401d8eb8804f005405285cb005a15dc9c38579138e1b4400a8027014a00b42bb85cb010201149c38579138e019c08b89670741019e9c385cb152100b69c3802d236500ee25382c8805b0054052802d004e1b7c02a85cb0046259c3be83ea805b47a42be81c71af6058200ac5cb01024e1c20e84a3152a0054199825500ba00b48f791e5032e072c70f837f1481002e004800b0076172c04088fd00ba019c01487fb13c1019e6ff958080ab091c085403b8b960204552803b083e077c4f0403b8b96482cac0400b807610642e58423001202049c3800b26ae1144725825500ba00b402a919f1882019c53b82b903f1019e839802280ab1944207811d0af9002e0ee8066801301540488009018a002c17180391415002e0488a0b001601cc0488009018a01542fd8033127e53ec2e588b9288a0ebc0498b9514d2030429280008017024403980770016282c03b80910012031402a85fb127e293c0498b2d01a22dfa03bc0910012031402a8c53174a17ec49f8a71012649f462a40738122002405480c480170f5c04886c100163ff47ea809d04ce5222005c009076e0fac00580730122189c52d8009076e0fac00580730122189c0628055153e0d5c45c80cd05761e5c98340738122002458a8cdf17aa00cc0bd83af15420214155829280170f5c1ab8091001203142f18e4b05764c1c7ea88bd0f3a1e5413388450f5229849858a8f211e1f845e984e10406002c039400980f60024048805500ee08ec004807b00f20afc048800d18a63f545be407980f6002433082e30c7a024402a87f3004a08ec609400980f6024402a80970012304c2fd948500f1002602a807d00f618f40488177103a1e04050907520f6099c0918d3700c20022050c09102ee206c7b9800d16921c9c2dc930a812f01f403d863d0032025a04dc0db014e04c41b0952d157e4a5c10c81bb07ce57fa03ec07b0c7a015403e8025159901f656c809102ee206c7b9910f261501ee048817700f6026c02a80a1007201f2050c09b00f602440bb88270f5e028204dc07b00aa009402a809b00f602440bb881d0d72003c01c8cbf0152201c1a580b1008214e466840b1812201546298177104e1ebc21284150f260f4c3a540a980aa00e458940a198ae305c58b9537154501f640e87811626314c6098b7d280e41d41ab807c8137015449f80979416024203dc091141602440bb881b1ee620743c080550bf60254030842704ce027c03d809703722cea04bc78120ea025c0484057a0fe209c3d7881b1ee620743ca915b1faa1c9c985908f00ae082418f80eb09c217e203dcb4920ea2f9a004c09100aa0024670907f28863ff440e812304ce1e5403d8ca5130e197c57f409199c6026c02a8091013f53ec00c40919706) (ReplayFast.packedGroup 6 0x2adc44d80528037054400d801529f600e200dc01f0036001403b802704ee0ebc01892771dbe000483f881b104e3dcc2a0805f050a2f32018c165003e009c00d8151075e09dc002807700621ad435786b328ae195c33f8f0280630f2414f88b709063c0a013c1510036007c811802705aa5494b128bb71b8601dc1d7868d1a5d009e00d801f20464e5ca9281511b86005403b83c9079a09dc35981c30cae196c56f85af0d061a2429a80ff050d007e00d801502a20b4c00f834d156a152c03186b31611007e169929726c601b42a58228803705dc40e87dd002a0d840a88165003e009c16b801b038653bc1e984f90b2a1d1c4ab401b803605940bb881d0fba0d8461584f907a60f2c0d5842900f5006e0a88005002a05940bb881d0fba007c00d802705ae49dc1b08c2b09f20f4c1e581ab037601ec11c94a28037054400a801b00521e4c61583d309f1009e0bb88270f5e20743ee815106c2059400a8077079e0f240d581bf03860f4c0048bf70cca19644cf8489085246e458094b526cd007e1b0854b05a601948f58009290e51cc6ba81ab037e37443398d790cb213fc244898723b900560b28031002a010c035826702a2007c03b8033084e05540259513103a1e04013803e809700140a04043811a00c60218057006205dc02580550a76303a02ac177009620743c0801f1cea01544fd4057808605dc40e8781003e00c402b8be920ea099c0358421105d015e097817680ab05dc40e8781001a007c00a82e302a218f403b886713e2014e83a826900ad00c60a88043002a498c1e982d302ee209c3d78bf70cca35e4637833d07ee3982017c00500ee544c5eb401fa82a054400a802f00664e1c018818900aa007a018c151002a00cc9c388fd025600bc0188665253e47a4987840505fe1a4c2618f8915c6008a018c541021e2ce2017c005005e01ac9c6801500ee00c402e805900a5017602e8009000a01dc03489d115022cc202ec031005e0014131801502a201dc02a805d00d2274401981f9169a199441e4069aa2649f441389c50f5e2354592405d802a05440188055000a00bc035938d00ee014e0c38052805f0054002815100ee00bc0468b85165e091c93e8b3c805f00c456e802e80a70ebc000402f802a0544017854d0093001403b8b29166e49f45b7403180922cba00ac031002a5052018c015006204da01bc3d30cca2fda018c15100620594046805c8063054400a800500ee1ae43138165170a2ae44e880b90b960234133807516c50056018801527f900c600a827700e50056046808700d6005403b803704da00c40bb881d0f020c4a018c15102ca18e4018403fa75a41d404c4015806e1ae400a8177104e207c3d7805300d2003c01f806b200e054403b8823296a0f4c040804102e618e42ed408188ba457a034c03700ee09b400a8177103a1e041ba81232406014c035900702a2172c5db817e80a7054401b80150b96005c004807704da05dc40e878106de1a9c07d8150802b0ebc0a88005011a05940358639236601a400a8ae8806f023400280770102189c01b842700a50206035816502a2017622e86390856176c8548173261e0f4c33283ec80a71534581400580ba00140b2815100ee020c029806b075e392c5df86372a9210a43768bc680a7014c0408276810702049fe407b8012003c61585671dda2b0a02ec08102ca10849fe405382a219c4040800502a205946bc8127009230b4a25404ba6ce2db40428a1e800b0204029800502a20d941b19581094210bc9fe400580a60d840bb88270f5e20743ca8781001a020403b86b900ba001413b806b100e020c567400582a2014c002804b06c2392c16688d30ce21b3c006807b09d63cdc78d908b0dba3cca03dc63702c9012e0a895810ce2014c36785d1070601ea002c05306c60d841a98177104e1ebc40e87810102012c36780890009012e133827b06de012c5a58b3d10721f82002c1512b02014c1b28363000a0c3a044c1511c9619c404083810d1a0c0403584eb04f207d40de8dd080f73a4431086371f490176029836102ee206c7b9808100f5014e0a8808100ba512c2e886cf0d6e143c0bb881d0fba014c00489872b021224615856480bb05442e886cf0d6e143c0bb884f00b902060a885d128fe18cc7258081215200b63199581080a51fc72582550ce20b3417f869309c6130c7c5802d004502161538c06810701f402d9537156d01f656d9407169501ee2c58b53046630e203bc0771cc500be2e58d7f005e1554041804080ef021c3fe406f818a05942ce842300dd00ee0ce82d3021a00ec246894f093a19cc28084f6803f05dc40d8f73003e0f4c9318077008210849e5407982c2221203bc0770372151459c40778a8a011200fc17710363dcc0068bf71ffe5094332801e80e72b74035406fa70e00c401cc0890071017e5eb8b85022a316a00fc5f70011007662e8b89003e28d40378ccb0266007458e805f0012161c5cf82f080df007458e805f0012007c51a86bd173e0214a858076803b007c037801d00f201ec1698a3500be002434e8b9f0dce263c8b38bd880df01e403d807300be002400f8a350b0e1af4037407b99b2017c0048ceb0d7a1a742898f83195e14dc665842100cf14fc020401f80be002466c869d0d96019c37188450f5e0fe41138fbf00f63fb400f407980be))) (q (ReplayFast.packedGroup 6 0x260338030800f00a4033808f253500160338068800700d40238007000a4fbc001800f105a417c57f87a906ae4a140048021293d00260078003250a4fbc416905f15fe1ea41ab8537004200c2003c007004a021a003c005008e003c9f7800301220024a479413000d00260288018800b002400580130009002e0018047001e00aa004c013008e01241eb8003001e0a2a003c7a9045e424400a40058a6e01d2001c003000a198c04d4005807e000c03d80830b962bcc0178005004a2f7c046806504ce00e2002c02f007e000c57980370075000e01f800d001202240018007000a257a004c03d0022099c0238009005e0d5c1b787811c6d0026006800b0012010a005c00b0023008c000400b807e099c000802f0b96024c45e81490281002601f800100660254004800b137a0ed41d7805703ad00360098087007e0034288801d00260ddc1f5802d00220222016c6cd07be0d7436b80410dc2013415d94670f2e1e3c405837d0bda05040168000809b0f7c36686e10cca4c3c00040418d9a0f7c1ae883f10821e5426c878f28ce17141be82bb1c96196c0a0875d0bca17bc00080331e75003601f801300e201f432f8001001a00bc0198093270e05041338fdf1645007601f801d005d008e0199386803b144402080010a9e039441b8033003a0f4c1eb802300ca010c32f8095001a33bc1f491e90e3a04ec18186730cea324a00ec54f01ca144436b8033003a0504016947f0b920a340038267012a41843ec872f0356048c026404180261b5c03780810cbe00040068033005a00740a0403fa846000201ec013010d00e645e82e92b81002600489bd23e5006629b801a8027000402c801324c6006201bc0710266018200fc08b003d009601f80250072000200fc037136e007cae786a88013147400440278002009c09a803300da01640c49386804f009c9f78135005e017c0298072804f017402f893f004e08bc02a402f807a00bc3318001026a01aa01ec05f008200f402786e700b6018c009926280c7013c117805d00ab0c540394041809e075400686610cbe00bc035800100da004401980410206026428e836524520502027c001004e24fc01a404180121b6402e805f07ae07c4039403d8b3601ca01dc06b00c200a4032809705e100a60008077085a003a009c06d002600a401e842100fe010401d805900c6013ca104041869e489a01ec03d06c2050c000403d80b2000200bc4fb0081004e009806d000200cc0aa4013802e00a4009803d1cba4a5c0c8869100a900f60368029007a03641b883e700f2043201ed3d50052123400980850d6a1abc359836106d2072432b8d7f1d5e1e7c19c9177075e00f2042c423002e36dc0b783ce80ff036401d837080530b4c0364013842a004c014803f258900a6195801380020854009809f047e03cc6ba8018802700cc0098215013a0404120823f0332064c2fd8605012a0fbc1f5866917d633bc19a929f071607ac01485a708de000c30c845b010a3b6c0a04013842a004c03f809d0066000204ed12b0d2501fe10a803f047e03cc6ba806d8032000202ac06301b6519201fc09f0001004e10a8101047e004c04f803f066204c4183806d03d645f201fc215020208fc009809f0c0a3c2c5438e19086a015416986588027004c10a822707de476c19a830704ce1a2c3838a6f003e256401f4013842a040411f860507de476c3348335252e0c1c85a8f99090a11ec009814080af0704004405580960002029c05d00d61b2c2c5859b11ed012e216893f000d0036000800d00ae014ca0d822f00aa0c5400c804a80a7000449f93f8801b4fe48438b7900ae01fca0d8053045e01ec35e94130f524244006407f80a6015c012804b07ae015c5bc8ea9001900763648b2300fe20fa000c0010039026e0008bac808f000402340998002041a01ec0010079025e000822c811f00040474091800202b2046c0010651022e000860e811300044f7408780020f42042c0011e61020e0008ba2810300045ce407d80024d3203dc00127f501de000945280eb0004608407380022dea038c001193501be0008bc080d700045b340698002328a032c001187d01860008a1880bf00045a7405d80022d0202dc0011665015e0008c6080ab000466e405380022c82025c001184501260008c0a808700044ff403f800229b201bc001151900c60008b10805f000455e40278002274a00fc00114a1006e0008a2a802b000454b400d80022ab2002d5050011000600d854d0002001459b804902ee206c7b98b45092e2da2002c087004d00060138015127e000401380150bf601841338ffd0a9a006c369400180ee00343138151003e009c2e58005002a17ec0308a91075e000445c82ff00360fac03b8b991df60aac2ce8f1a804f009c4aa941507ae01dc1ab80310f1a1ea440e81771fd600ba018c3d7002a007c171800502a218f403b87810f2a41d402d82b1001a189c0388bd6803f00dc018801b000a01dc00f803f18362e141ab83df1c4a316a01fc01f006e00c400d80772a2649f440e8cfb1679007e018801f0036001403b8b2f172e03745eb86271ff900de2de8031803e01bc00a401f802a054400f85cb0b3a17ec1fa865b0cae00dc011401f82ee20743c08077004e007c03e40278036168a00fc177104e1ebc40e8781001a054431e80772a6e) (q (ReplayFast.packedGroup 2 0x140078044800b0054a4d800d0022005435e8017000a00740044005800e001200bc00d002a005c00e8018802f005c579401d801a0054331800480330054004800d002200a435e86db0f5e005400f9091002e025a00ac003084e0002008c003127e0002007c0010006109c033400d8aa20002005c3d700e9) (ReplayFast.packedGroup 1 0x2000c21380050002000c019893f00964e1c133882f000e019c00d4007800a009c0098067001601d4117950e800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39016 : (runProg 6 (evenMask 217) (s39016,get4 s39016 0) p39016).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1_H3_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z312 := (m.upC 6 0 [2, 22] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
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
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z603 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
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
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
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
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z869 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z912 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1092 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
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
  have Z1712 := (m.sepC 33 (by decide))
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
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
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
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2078 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2259 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2260 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2261 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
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
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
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
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2617 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2619 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2623 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2630 := (m.upC 50 0 [54, 58, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2674 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2675 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2676 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2687 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2716 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2722 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2764 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2780 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2781 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2792 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2936 := (m.upC 56 0 [57, 40] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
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
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3188 := (m.upC 61 0 [57, 53] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [60, 63] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3203 := (m.upC 61 1 [63, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z4001 := (m.poolC true [11, 35] [2] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4041 := (m.poolC true [11, 59] [2] 0 0 (by decide))
  have Z4043 := (m.poolC true [11, 59] [4] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4125 := (m.poolC true [19, 25] [2] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4134 := (m.poolC true [19, 28] [2] 1 0 (by decide))
  have Z4138 := (m.poolC true [19, 31] [2] 1 0 (by decide))
  have Z4142 := (m.poolC true [19, 35] [2] 1 0 (by decide))
  have Z4147 := (m.poolC true [19, 37] [4] 0 0 (by decide))
  have Z4151 := (m.poolC true [19, 41] [4] 0 0 (by decide))
  have Z4159 := (m.poolC true [19, 44] [4] 0 0 (by decide))
  have Z4170 := (m.poolC true [19, 50] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4258 := (m.poolC true [25, 28] [2] 1 0 (by decide))
  have Z4259 := (m.poolC true [25, 28] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4370 := (m.poolC true [28, 31] [2] 1 0 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4379 := (m.poolC true [28, 37] [4] 0 0 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4435 := (m.poolC true [31, 42] [4] 0 0 (by decide))
  have Z4446 := (m.poolC true [31, 49] [2] 1 0 (by decide))
  have Z4450 := (m.poolC true [31, 50] [2] 1 0 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4474 := (m.poolC true [35, 41] [2] 1 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4514 := (m.poolC true [37, 41] [2] 1 0 (by decide))
  have Z4515 := (m.poolC true [37, 41] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4565 := (m.poolC true [41, 49] [2] 0 0 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4685 := (m.poolC true [49, 59] [2] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [19, 21, 52] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [19, 25, 44] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [19, 26, 44] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [19, 28, 44] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [19, 31, 44] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [19, 31, 52] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [19, 35, 42] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [19, 35, 49] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [19, 35, 50] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [19, 35, 52] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [19, 37, 49] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [19, 44, 49] [] 0 0 (by decide))
  have Z5167 := (m.poolC true [19, 44, 50] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [19, 44, 52] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [21, 28, 42] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [21, 41, 44] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5332 := (m.poolC true [25, 28, 44] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [26, 28, 44] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [28, 35, 50] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [28, 41, 42] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [28, 41, 44] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [28, 49, 52] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [31, 41, 50] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [35, 41, 49] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [35, 41, 50] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [37, 41, 44] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [41, 44, 49] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [41, 44, 50] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [41, 44, 52] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6257 := (m.poolC false [12, 30] [57] 0 0 (by decide))
  have Z6409 := (m.poolC false [18, 27] [57] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 17, 46] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6881 := (m.poolC false [3, 46, 51] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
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
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [9, 12, 36] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [10, 12, 51] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [10, 20, 51] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [12, 15, 51] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [12, 23, 36] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [17, 18, 46] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7528 := (m.poolC false [17, 27, 46] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7564 := (m.poolC false [17, 46, 51] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7615 := (m.poolC false [18, 34, 46] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [18, 36, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [18, 46, 54] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [20, 46, 51] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [30, 36, 51] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [30, 46, 51] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [36, 46, 51] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [36, 51, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h44 h48 h50 h63 h64 h69 h84 h90 h98 h107 h120 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u98 := posOk (f:=f) (i:=98) ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mpr h98)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u34 := (R u98 Z1712 98)
  have u108 := (R u44 Z2242 44)
  have u112 := (R u48 Z2454 48)
  have u56 := (R u120 Z2878 120)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u125 := (R u128 (R u126 Z3195 126) 128)
  have u122 := (R u128 (R u126 Z3200 126) 128)
  have u118 := (R u128 (R u126 Z3201 126) 128)
  have u110 := (R u128 (R u126 Z3202 126) 128)
  have u94 := (R u128 (R u126 Z3203 126) 128)
  have u127 := (R u63 Z3211 63)
  have u124 := (R u128 (R u126 (R u120 Z3301 120) 126) 128)
  have u96 := (R u128 (R u126 (R u120 Z3305 120) 126) 128)
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have good : Claims4 f s39016 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3803,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u7 Z713 7),Z4991,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R u1 Z1672 1),(R Z5540 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2646,(R Z7134 u28 28),Z2646,Z2646⟩⟩,⟨⟨(R Z192 u84 84),(R Z4151 u84 84),(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z917,(R Z5134 u84 84),Z917,Z917⟩,⟨(R u98 Z1857 98),(R Z5681 u50 50),(R u98 Z1857 98),(R u98 Z1857 98)⟩,⟨(R u120 Z2910 120),Z7469,(R u120 Z2910 120),(R u120 Z2910 120)⟩⟩,⟨⟨(R u71 Z369 71),Z4494,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1105,(R Z5271 u50 50),Z1105,Z1105⟩,⟨(R u120 Z2059 120),Z6729,(R u120 Z2059 120),(R u120 Z2059 120)⟩,⟨Z3355,(R Z7694 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u44 Z555 44),Z4839,(R u44 Z555 44),(R u44 Z555 44)⟩,⟨(R Z1366 u28 28),(R Z5393 u90 90),(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R u62 (R u48 Z2351 48) 62),Z6890,(R u62 (R u48 Z2351 48) 62),(R u62 (R u48 Z2351 48) 62)⟩,Z3564⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3861,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u71 Z749 71),Z5016,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u98 Z1749 98),(R Z5579 u124 124),(R u98 Z1749 98),(R u98 Z1749 98)⟩,⟨Z2665,Z7193,Z2665,Z2665⟩⟩,⟨⟨Z290,(R Z4255 u90 90),Z290,Z290⟩,⟨Z969,(R Z5167 u84 84),Z969,Z969⟩,⟨Z1903,(R Z5721 u107 107),Z1903,Z1903⟩,⟨(R u57 Z2941 57),Z7506,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z436,(R Z4583 u124 124),Z436,Z436⟩,⟨(R u7 Z1146 7),(R Z5308 u124 124),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2136,Z6782,Z2136,Z2136⟩,⟨Z3424,(R Z7751 u28 28),Z3424,Z3424⟩⟩,⟨⟨(R Z594 u108 108),(R (R Z4874 u107 107) u124 124),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1388,(R Z5433 u96 96),Z1388,Z1388⟩,⟨(R u63 (R u48 Z2411 48) 63),Z6926,(R u63 (R u48 Z2411 48) 63),(R u63 (R u48 Z2411 48) 63)⟩,Z3610⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3883,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R (R Z809 u96 96) u112 112),(R (R Z5064 u84 84) u107 107),(R (R Z809 u96 96) u112 112),(R (R Z809 u96 96) u112 112)⟩,⟨Z1765,(R (R Z5608 u96 96) u107 107),Z1765,Z1765⟩,⟨Z2731,Z7260,Z2731,Z2731⟩⟩,⟨⟨(R u7 Z316 7),(R Z4318 u96 96),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1044,Z5212,Z1044,Z1044⟩,⟨(R Z1950 u34 34),Z5763,(R Z1950 u34 34),(R Z1950 u34 34)⟩,⟨(R u63 (R u57 Z3019 57) 63),(R Z7578 u28 28),(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩,⟨⟨Z477,Z4741,Z477,Z477⟩,⟨Z1196,(R (R Z5338 u90 90) u124 124),Z1196,Z1196⟩,⟨(R u48 (R u44 Z2248 44) 48),Z6811,(R u48 (R u44 Z2248 44) 48),(R u48 (R u44 Z2248 44) 48)⟩,⟨Z3458,Z7789,Z3458,Z3458⟩⟩,⟨⟨Z632,(R Z4931 u50 50),Z632,Z632⟩,⟨(R (R Z1472 u30 30) u61 61),(R Z5462 u124 124),(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u48 (R u44 Z2472 44) 48),Z6983,(R u48 (R u44 Z2472 44) 48),(R u48 (R u44 Z2472 44) 48)⟩,Z3663⟩⟩,⟨⟨⟨Z141,Z4082,Z141,Z141⟩,⟨(R u65 Z854 65),(R (R Z5102 u84 84) u96 96),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1824,(R (R Z5648 u96 96) u124 124),Z1824,Z1824⟩,⟨(R u62 Z2781 62),Z7398,(R u62 Z2781 62),(R u62 Z2781 62)⟩⟩,⟨⟨(R u7 Z337 7),(R Z4399 u50 50),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R Z1075 u69 69),(R (R Z5245 u96 96) u124 124),(R Z1075 u69 69),(R Z1075 u69 69)⟩,⟨(R u7 Z1997 7),(R Z5824 u50 50),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7625,(R (R u63 (R Z3233 u61 61) 63) u64 64),(R (R u63 (R Z3233 u61 61) 63) u64 64)⟩⟩,⟨⟨Z519,(R (R Z4790 u90 90) u107 107),Z519,Z519⟩,⟨(R u121 Z1274 121),(R (R Z5367 u50 50) u90 90),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2310,Z6851,Z2310,Z2310⟩,Z3519⟩,⟨⟨(R Z675 u30 30),Z4958,(R Z675 u30 30),(R Z675 u30 30)⟩,⟨(R u63 Z1569 63),(R Z5510 u96 96),(R u63 Z1569 63),(R u63 Z1569 63)⟩,⟨(R (R Z2608 u118 118) u122 122),Z7066,(R (R Z2608 u118 118) u122 122),(R (R Z2608 u118 118) u122 122)⟩,Z3738⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3821,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u7 Z720 7),(R Z4996 u50 50),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u98 (R u65 Z1695 65) 98),Z5547,(R u98 (R u65 Z1695 65) 98),(R u98 (R u65 Z1695 65) 98)⟩,⟨Z2651,Z7143,Z2651,Z2651⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z4191 u90 90),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨Z938,(R (R Z5142 u50 50) u84 84),Z938,Z938⟩,⟨Z1871,(R (R Z5696 u50 50) u124 124),Z1871,Z1871⟩,⟨(R u120 Z2914 120),Z7480,(R u120 Z2914 120),(R u120 Z2914 120)⟩⟩,⟨⟨(R u1 Z389 1),Z4515,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1125 u118 118),(R Z5277 u107 107),(R Z1125 u118 118),(R Z1125 u118 118)⟩,⟨(R u120 Z2072 120),Z6745,(R u120 Z2072 120),(R u120 Z2072 120)⟩,⟨Z3373,Z7713,Z3373,Z3373⟩⟩,⟨⟨(R u44 Z564 44),Z4844,(R u44 Z564 44),(R u44 Z564 44)⟩,⟨Z1373,(R (R (R Z5406 u50 50) u90 90) u124 124),Z1373,Z1373⟩,⟨(R u62 (R u48 Z2360 48) 62),Z6895,(R u62 (R u48 Z2360 48) 62),(R u62 (R u48 Z2360 48) 62)⟩,Z3570⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3866,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z761,(R Z5025 u107 107),Z761,Z761⟩,⟨(R u98 Z1753 98),(R (R Z5589 u96 96) u107 107),(R u98 Z1753 98),(R u98 Z1753 98)⟩,⟨Z2676,Z7202,Z2676,Z2676⟩⟩,⟨⟨(R Z294 u69 69),(R Z4266 u90 90),(R Z294 u69 69),(R Z294 u69 69)⟩,⟨Z976,(R (R (R Z5181 u50 50) u84 84) u124 124),Z976,Z976⟩,⟨Z1914,Z5728,Z1914,Z1914⟩,⟨(R (R u57 Z2948 57) u61 61),Z7517,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩,⟨⟨Z452,(R (R Z4614 u107 107) u124 124),Z452,Z452⟩,⟨(R u71 Z1161 71),(R Z5317 u90 90),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u98 Z2171 98),Z6791,(R u98 Z2171 98),(R u98 Z2171 98)⟩,⟨Z3430,(R Z7756 u28 28),Z3430,Z3430⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4905 u84 84) u90 90),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1392,(R Z5438 u96 96),Z1392,Z1392⟩,⟨(R (R (R Z2448 u107 107) u112 112) u127 127),Z6941,(R (R (R Z2448 u107 107) u112 112) u127 127),(R (R (R Z2448 u107 107) u112 112) u127 127)⟩,Z3615⟩⟩,⟨⟨⟨(R u98 (R u65 Z68 65) 98),Z4001,(R u98 (R u65 Z68 65) 98),(R u98 (R u65 Z68 65) 98)⟩,⟨(R u1 Z817 1),(R (R Z5073 u84 84) u90 90),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1789,(R (R Z5615 u96 96) u124 124),Z1789,Z1789⟩,⟨(R Z2743 u61 61),Z7290,(R Z2743 u61 61),(R Z2743 u61 61)⟩⟩,⟨⟨(R u71 Z321 71),Z4327,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1050,Z5223,Z1050,Z1050⟩,⟨(R u98 Z1963 98),(R Z5775 u50 50),(R u98 Z1963 98),(R u98 Z1963 98)⟩,⟨(R u63 (R u57 Z3029 57) 63),(R Z7590 u28 28),(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩,⟨⟨(R Z489 u90 90),(R Z4749 u124 124),(R Z489 u90 90),(R Z489 u90 90)⟩,⟨(R Z1206 u56 56),(R (R Z5344 u90 90) u96 96),(R Z1206 u56 56),(R Z1206 u56 56)⟩,⟨(R u44 Z2252 44),Z6817,(R u44 Z2252 44),(R u44 Z2252 44)⟩,⟨Z3472,Z7824,Z3472,Z3472⟩⟩,⟨⟨Z641,(R Z4941 u90 90),Z641,Z641⟩,⟨(R (R Z1495 u94 94) u125 125),Z5469,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R u121 Z2535 121),(R Z6998 u28 28),(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3675⟩⟩,⟨⟨⟨Z161,(R Z4098 u50 50),Z161,Z161⟩,⟨Z866,(R Z5107 u84 84),Z866,Z866⟩,⟨Z1828,Z5659,Z1828,Z1828⟩,⟨(R u63 Z2839 63),(R Z7413 u28 28),(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R u7 Z341 7),(R Z4415 u124 124),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1080,Z5250,Z1080,Z1080⟩,⟨(R u71 Z2013 71),(R (R Z5855 u50 50) u124 124),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3319,Z7632,Z3319,Z3319⟩⟩,⟨⟨Z531,(R Z4804 u107 107),Z531,Z531⟩,⟨(R u121 Z1280 121),(R (R Z5373 u90 90) u107 107),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨(R Z2319 u61 61),Z6867,(R Z2319 u61 61),(R Z2319 u61 61)⟩,Z3525⟩,⟨⟨Z679,Z4967,Z679,Z679⟩,⟨(R Z1600 u96 96),(R (R Z5515 u50 50) u96 96),(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨Z2620,Z7080,Z2620,Z2620⟩,Z3759⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3830,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u71 Z733 71),(R Z5003 u107 107),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u65 Z1703 65),(R (R Z5557 u107 107) u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2657,Z7166,Z2657,Z2657⟩⟩,⟨⟨Z268,Z4207,Z268,Z268⟩,⟨Z943,(R (R Z5151 u50 50) u84 84),Z943,Z943⟩,⟨Z1893,(R Z5708 u107 107),Z1893,Z1893⟩,⟨(R u128 (R u120 Z2924 120) 128),Z7490,(R u128 (R u120 Z2924 120) 128),(R u128 (R u120 Z2924 120) 128)⟩⟩,⟨⟨(R u65 Z418 65),(R Z4547 u124 124),(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,(R (R Z5283 u107 107) u124 124),Z1129,Z1129⟩,⟨(R u57 Z2089 57),Z6753,(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z3384,Z7725,Z3384,Z3384⟩⟩,⟨⟨Z577,(R Z4850 u107 107),Z577,Z577⟩,⟨Z1377,Z5421,Z1377,Z1377⟩,⟨(R u62 Z2367 62),Z6900,(R u62 Z2367 62),(R u62 Z2367 62)⟩,Z3579⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3875,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u48 Z777 48),(R Z5042 u50 50),(R u48 Z777 48),(R u48 Z777 48)⟩,⟨(R u98 Z1757 98),(R (R Z5596 u96 96) u124 124),(R u98 Z1757 98),(R u98 Z1757 98)⟩,⟨(R Z2691 u56 56),Z7236,(R Z2691 u56 56),(R Z2691 u56 56)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4283 u90 90),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z983,(R Z5196 u90 90),Z983,Z983⟩,⟨(R Z1922 u69 69),(R Z5745 u124 124),(R Z1922 u69 69),(R Z1922 u69 69)⟩,⟨(R u121 Z2961 121),(R Z7528 u28 28),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z458,(R (R Z4685 u50 50) u124 124),Z458,Z458⟩,⟨(R u71 Z1169 71),(R Z5322 u90 90),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u44 Z2198 44),Z6799,(R u44 Z2198 44),(R u44 Z2198 44)⟩,⟨Z3446,(R Z7762 u28 28),Z3446,Z3446⟩⟩,⟨⟨Z609,(R Z4910 u84 84),Z609,Z609⟩,⟨(R (R (R Z1443 u90 90) u96 96) u124 124),(R Z5445 u107 107),(R (R (R Z1443 u90 90) u96 96) u124 124),(R (R (R Z1443 u90 90) u96 96) u124 124)⟩,⟨(R (R (R Z2452 u107 107) u112 112) u127 127),Z6950,(R (R (R Z2452 u107 107) u112 112) u127 127),(R (R (R Z2452 u107 107) u112 112) u127 127)⟩,Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4041 u124 124),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u1 Z827 1),(R (R (R Z5086 u84 84) u90 90) u124 124),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨Z1797,(R (R (R Z5623 u96 96) u107 107) u124 124),Z1797,Z1797⟩,⟨Z2761,Z7302,Z2761,Z2761⟩⟩,⟨⟨(R u71 Z329 71),(R Z4363 u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1056,Z5231,Z1056,Z1056⟩,⟨(R u7 Z1984 7),(R (R Z5790 u50 50) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R (R (R Z3069 u107 107) u124 124) u127 127),(R Z7595 u28 28),(R (R (R Z3069 u107 107) u124 124) u127 127),(R (R (R Z3069 u107 107) u124 124) u127 127)⟩⟩,⟨⟨Z493,(R (R Z4766 u84 84) u124 124),Z493,Z493⟩,⟨(R (R Z1229 u84 84) u96 96),(R Z5352 u90 90),(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R u44 Z2256 44),Z6837,(R u44 Z2256 44),(R u44 Z2256 44)⟩,⟨Z3500,Z7831,Z3500,Z3500⟩⟩,⟨⟨(R Z649 u69 69),(R Z4947 u90 90),(R Z649 u69 69),(R Z649 u69 69)⟩,⟨(R Z1499 u125 125),(R (R Z5479 u107 107) u124 124),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u121 Z2544 121),Z7034,(R u121 Z2544 121),(R u121 Z2544 121)⟩,Z3691⟩⟩,⟨⟨⟨Z165,(R (R Z4125 u84 84) u90 90),Z165,Z165⟩,⟨Z897,(R (R Z5119 u84 84) u96 96),Z897,Z897⟩,⟨(R u44 Z1838 44),Z5667,(R u44 Z1838 44),(R u44 Z1838 44)⟩,⟨(R u120 Z2852 120),(R Z7444 u28 28),(R u120 Z2852 120),(R u120 Z2852 120)⟩⟩,⟨⟨(R u71 Z361 71),(R Z4450 u96 96),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1089,(R Z5256 u124 124),Z1089,Z1089⟩,⟨(R u71 Z2021 71),Z6041,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z3326,(R Z7650 u28 28),Z3326,Z3326⟩⟩,⟨⟨(R Z544 u107 107),(R Z4817 u107 107),(R Z544 u107 107),(R Z544 u107 107)⟩,⟨(R (R Z1311 u28 28) u30 30),(R Z5378 u90 90),(R (R Z1311 u28 28) u30 30),(R (R Z1311 u28 28) u30 30)⟩,⟨Z2334,Z6881,Z2334,Z2334⟩,Z3534⟩,⟨⟨(R Z700 u110 110),(R Z4973 u50 50),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨(R (R Z1604 u96 96) u127 127),Z5522,(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2630,Z7105,Z2630,Z2630⟩,Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3854,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u71 Z742 71),(R Z5010 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u98 Z1741 98),(R Z5564 u124 124),(R u98 Z1741 98),(R u98 Z1741 98)⟩,⟨Z2661,Z7182,Z2661,Z2661⟩⟩,⟨⟨Z286,Z4223,Z286,Z286⟩,⟨(R Z964 u84 84),(R (R (R Z5159 u50 50) u84 84) u107 107),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨Z1898,Z5713,Z1898,Z1898⟩,⟨(R u57 Z2936 57),Z7498,(R u57 Z2936 57),(R u57 Z2936 57)⟩⟩,⟨⟨(R u65 Z427 65),(R Z4567 u50 50),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),(R Z5290 u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u121 Z2119 121),Z6773,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨Z3390,(R Z7738 u28 28),Z3390,Z3390⟩⟩,⟨⟨Z584,(R Z4866 u124 124),Z584,Z584⟩,⟨Z1384,Z5426,Z1384,Z1384⟩,⟨(R u63 (R u48 Z2404 48) 63),Z6919,(R u63 (R u48 Z2404 48) 63),(R u63 (R u48 Z2404 48) 63)⟩,Z3594⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3879,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R Z805 u96 96),(R Z5052 u124 124),(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R u98 Z1761 98),(R (R Z5602 u50 50) u96 96),(R u98 Z1761 98),(R u98 Z1761 98)⟩,⟨(R u120 Z2704 120),(R Z7252 u28 28),(R u120 Z2704 120),(R u120 Z2704 120)⟩⟩,⟨⟨(R u7 Z309 7),(R (R Z4306 u90 90) u124 124),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R Z996 u28 28),(R Z5203 u90 90),(R Z996 u28 28),(R Z996 u28 28)⟩,⟨Z1928,(R Z5756 u107 107),Z1928,Z1928⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7559,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩,⟨⟨Z464,(R Z4714 u124 124),Z464,Z464⟩,⟨(R u71 Z1175 71),(R (R Z5331 u90 90) u107 107),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u44 Z2244 44),Z6805,(R u44 Z2244 44),(R u44 Z2244 44)⟩,⟨Z3452,Z7777,Z3452,Z3452⟩⟩,⟨⟨Z626,(R (R Z4919 u84 84) u124 124),Z626,Z626⟩,⟨Z1461,(R Z5455 u107 107),Z1461,Z1461⟩,⟨(R u48 (R u44 Z2461 44) 48),(R Z6961 u28 28),(R u48 (R u44 Z2461 44) 48),(R u48 (R u44 Z2461 44) 48)⟩,Z3647⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4063,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u65 Z847 65),(R Z5092 u84 84),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R Z1816 u107 107),(R (R Z5630 u96 96) u124 124),(R Z1816 u107 107),(R Z1816 u107 107)⟩,⟨(R (R Z2769 u118 118) u125 125),Z7337,(R (R Z2769 u118 118) u125 125),(R (R Z2769 u118 118) u125 125)⟩⟩,⟨⟨(R u71 (R Z333 u69 69) 71),Z4383,(R u71 (R Z333 u69 69) 71),(R u71 (R Z333 u69 69) 71)⟩,⟨(R Z1070 u69 69),(R Z5239 u96 96),(R Z1070 u69 69),(R Z1070 u69 69)⟩,⟨(R u7 Z1992 7),(R (R (R Z5805 u50 50) u107 107) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u62 Z3191 62),Z7613,(R u62 Z3191 62),(R u62 Z3191 62)⟩⟩,⟨⟨Z514,Z4776,Z514,Z514⟩,⟨(R u57 Z1244 57),(R Z5359 u90 90),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u48 (R u44 Z2261 44) 48),(R Z6845 u28 28),(R u48 (R u44 Z2261 44) 48),(R u48 (R u44 Z2261 44) 48)⟩,⟨Z3506,Z7842,Z3506,Z3506⟩⟩,⟨⟨Z654,Z4954,Z654,Z654⟩,⟨(R u63 Z1560 63),(R (R Z5497 u50 50) u124 124),(R u63 Z1560 63),(R u63 Z1560 63)⟩,⟨(R u121 Z2551 121),Z7051,(R u121 Z2551 121),(R u121 Z2551 121)⟩,Z3715⟩⟩,⟨⟨⟨(R Z188 u84 84),(R Z4134 u84 84),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨(R Z913 u84 84),(R Z5128 u84 84),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1850,(R (R Z5674 u50 50) u107 107),Z1850,Z1850⟩,⟨(R u120 Z2858 120),(R Z7451 u28 28),(R u120 Z2858 120),(R u120 Z2858 120)⟩⟩,⟨⟨(R u71 Z365 71),Z4474,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1098 u30 30),(R Z5262 u50 50),(R Z1098 u30 30),(R Z1098 u30 30)⟩,⟨Z2030,Z6713,Z2030,Z2030⟩,⟨Z3341,Z7685,Z3341,Z3341⟩⟩,⟨⟨Z548,(R Z4828 u96 96),Z548,Z548⟩,⟨Z1358,(R (R Z5386 u90 90) u107 107),Z1358,Z1358⟩,⟨(R (R Z2344 u110 110) u125 125),Z6886,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,Z3548⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4983 u96 96),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R Z5530 u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2642,Z7123,Z2642,Z2642⟩,Z3795⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3805,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u7 Z714 7),Z4992,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R u98 (R u65 Z1689 65) 98),(R Z5542 u107 107),(R u98 (R u65 Z1689 65) 98),(R u98 (R u65 Z1689 65) 98)⟩,⟨Z2647,(R Z7135 u28 28),Z2647,Z2647⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z4159 u84 84),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨Z924,(R (R Z5136 u84 84) u124 124),Z924,Z924⟩,⟨(R u98 Z1860 98),(R Z5685 u124 124),(R u98 Z1860 98),(R u98 Z1860 98)⟩,⟨(R u120 Z2911 120),Z7472,(R u120 Z2911 120),(R u120 Z2911 120)⟩⟩,⟨⟨(R u71 Z370 71),Z4498,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1108,Z5272,Z1108,Z1108⟩,⟨(R u120 Z2062 120),Z6735,(R u120 Z2062 120),(R u120 Z2062 120)⟩,⟨Z3357,(R Z7695 u28 28),Z3357,Z3357⟩⟩,⟨⟨Z557,(R Z4840 u107 107),Z557,Z557⟩,⟨Z1369,(R (R Z5395 u90 90) u124 124),Z1369,Z1369⟩,⟨(R u62 Z2354 62),(R Z6891 u28 28),(R u62 Z2354 62),(R u62 Z2354 62)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3862,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u71 Z751 71),Z5017,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u98 Z1750 98),(R Z5582 u124 124),(R u98 Z1750 98),(R u98 Z1750 98)⟩,⟨Z2666,Z7197,Z2666,Z2666⟩⟩,⟨⟨Z291,(R Z4258 u90 90),Z291,Z291⟩,⟨Z971,(R Z5168 u84 84),Z971,Z971⟩,⟨Z1905,(R (R Z5723 u107 107) u124 124),Z1905,Z1905⟩,⟨(R u57 Z2945 57),(R Z7512 u28 28),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z440,(R (R Z4598 u50 50) u107 107),Z440,Z440⟩,⟨(R u7 Z1148 7),(R Z5313 u90 90),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u44 Z2140 44),(R Z6783 u28 28),(R u44 Z2140 44),(R u44 Z2140 44)⟩,⟨Z3425,(R Z7752 u28 28),Z3425,Z3425⟩⟩,⟨⟨(R Z595 u108 108),(R Z4881 u124 124),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1389,(R (R Z5434 u96 96) u107 107),Z1389,Z1389⟩,⟨(R u63 Z2413 63),Z6927,(R u63 Z2413 63),(R u63 Z2413 63)⟩,Z3611⟩⟩,⟨⟨⟨(R u98 (R u65 Z65 65) 98),Z3885,(R u98 (R u65 Z65 65) 98),(R u98 (R u65 Z65 65) 98)⟩,⟨(R (R Z810 u96 96) u112 112),(R (R Z5067 u50 50) u84 84),(R (R Z810 u96 96) u112 112),(R (R Z810 u96 96) u112 112)⟩,⟨Z1773,(R (R Z5611 u50 50) u96 96),Z1773,Z1773⟩,⟨Z2735,Z7276,Z2735,Z2735⟩⟩,⟨⟨(R u7 Z317 7),Z4321,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1046,(R Z5213 u107 107),Z1046,Z1046⟩,⟨(R u98 Z1951 98),Z5764,(R u98 Z1951 98),(R u98 Z1951 98)⟩,⟨(R u57 Z3020 57),Z7581,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z479,(R Z4742 u107 107),Z479,Z479⟩,⟨Z1199,(R (R Z5341 u90 90) u96 96),Z1199,Z1199⟩,⟨(R u48 (R u44 Z2249 44) 48),Z6813,(R u48 (R u44 Z2249 44) 48),(R u48 (R u44 Z2249 44) 48)⟩,⟨Z3469,Z7794,Z3469,Z3469⟩⟩,⟨⟨Z635,(R Z4935 u124 124),Z635,Z635⟩,⟨Z1484,(R Z5464 u107 107),Z1484,Z1484⟩,⟨(R (R u48 Z2478 48) u64 64),Z6990,(R (R u48 Z2478 48) u64 64),(R (R u48 Z2478 48) u64 64)⟩,Z3665⟩⟩,⟨⟨⟨Z156,Z4083,Z156,Z156⟩,⟨(R u65 Z856 65),(R Z5103 u84 84),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1825,Z5653,Z1825,Z1825⟩,⟨(R u62 Z2792 62),Z7400,(R u62 Z2792 62),(R u62 Z2792 62)⟩⟩,⟨⟨(R u7 Z338 7),Z4402,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1076,Z5247,Z1076,Z1076⟩,⟨(R u71 Z2007 71),(R (R Z5826 u50 50) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7626,(R (R u63 (R Z3234 u61 61) 63) u64 64),(R (R u63 (R Z3234 u61 61) 63) u64 64)⟩⟩,⟨⟨Z520,(R (R Z4797 u90 90) u124 124),Z520,Z520⟩,⟨(R u121 Z1276 121),(R Z5368 u90 90),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2313,Z6854,Z2313,Z2313⟩,Z3521⟩,⟨⟨(R Z676 u30 30),(R Z4960 u50 50),(R Z676 u30 30),(R Z676 u30 30)⟩,⟨Z1574,(R Z5511 u96 96),Z1574,Z1574⟩,⟨Z2613,(R Z7072 u28 28),Z2613,Z2613⟩,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3823,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u7 Z722 7),Z4998,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u65 Z1698 65),(R Z5549 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2652,Z7153,Z2652,Z2652⟩⟩,⟨⟨Z247,Z4195,Z247,Z247⟩,⟨Z940,(R Z5144 u84 84),Z940,Z940⟩,⟨Z1874,Z5698,Z1874,Z1874⟩,⟨(R u128 (R u120 Z2921 120) 128),Z7481,(R u128 (R u120 Z2921 120) 128),(R u128 (R u120 Z2921 120) 128)⟩⟩,⟨⟨(R u1 Z392 1),Z4523,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R (R Z1126 u94 94) u118 118),(R (R Z5279 u50 50) u107 107),(R (R Z1126 u94 94) u118 118),(R (R Z1126 u94 94) u118 118)⟩,⟨(R u120 Z2075 120),Z6746,(R u120 Z2075 120),(R u120 Z2075 120)⟩,⟨Z3375,Z7716,Z3375,Z3375⟩⟩,⟨⟨Z573,Z4845,Z573,Z573⟩,⟨Z1374,(R (R Z5410 u90 90) u124 124),Z1374,Z1374⟩,⟨(R u62 (R u48 Z2362 48) 62),Z6896,(R u62 (R u48 Z2362 48) 62),(R u62 (R u48 Z2362 48) 62)⟩,Z3572⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3868,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z770,(R (R Z5027 u107 107) u124 124),Z770,Z770⟩,⟨(R u98 Z1754 98),(R (R Z5592 u50 50) u96 96),(R u98 Z1754 98),(R u98 Z1754 98)⟩,⟨Z2686,Z7204,Z2686,Z2686⟩⟩,⟨⟨(R Z295 u69 69),(R Z4271 u90 90),(R Z295 u69 69),(R Z295 u69 69)⟩,⟨Z977,(R (R Z5185 u84 84) u124 124),Z977,Z977⟩,⟨(R Z1919 u69 69),(R Z5730 u124 124),(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R u121 Z2955 121),Z7520,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z453,(R (R Z4615 u107 107) u124 124),Z453,Z453⟩,⟨(R u71 Z1163 71),(R (R Z5318 u90 90) u107 107),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R (R (R Z2185 u108 108) u110 110) u122 122),Z6793,(R (R (R Z2185 u108 108) u110 110) u122 122),(R (R (R Z2185 u108 108) u110 110) u122 122)⟩,⟨Z3441,(R Z7757 u28 28),Z3441,Z3441⟩⟩,⟨⟨Z599,(R Z4906 u84 84),Z599,Z599⟩,⟨Z1393,(R (R Z5441 u96 96) u124 124),Z1393,Z1393⟩,⟨(R (R Z2449 u107 107) u112 112),Z6944,(R (R Z2449 u107 107) u112 112),(R (R Z2449 u107 107) u112 112)⟩,Z3616⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4002,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u1 Z819 1),(R (R Z5077 u84 84) u90 90),(R u1 Z819 1),(R u1 Z819 1)⟩,⟨Z1790,(R (R Z5617 u96 96) u107 107),Z1790,Z1790⟩,⟨(R Z2744 u61 61),(R Z7297 u28 28),(R Z2744 u61 61),(R Z2744 u61 61)⟩⟩,⟨⟨(R u71 Z322 71),Z4331,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1051,(R Z5226 u107 107),Z1051,Z1051⟩,⟨(R (R Z1974 u110 110) u118 118),(R (R Z5777 u50 50) u124 124),(R (R Z1974 u110 110) u118 118),(R (R Z1974 u110 110) u118 118)⟩,⟨(R u63 (R u57 Z3030 57) 63),(R Z7591 u28 28),(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩,⟨⟨(R Z490 u90 90),(R Z4754 u84 84),(R Z490 u90 90),(R Z490 u90 90)⟩,⟨(R Z1207 u56 56),(R (R (R Z5346 u50 50) u90 90) u96 96),(R Z1207 u56 56),(R Z1207 u56 56)⟩,⟨(R u48 (R u44 Z2253 44) 48),(R Z6829 u28 28),(R u48 (R u44 Z2253 44) 48),(R u48 (R u44 Z2253 44) 48)⟩,⟨Z3489,Z7825,Z3489,Z3489⟩⟩,⟨⟨Z644,(R Z4942 u90 90),Z644,Z644⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5471 u124 124),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R u121 Z2538 121),(R Z6999 u28 28),(R u121 Z2538 121),(R u121 Z2538 121)⟩,Z3677⟩⟩,⟨⟨⟨Z162,(R Z4099 u50 50),Z162,Z162⟩,⟨Z869,(R Z5111 u84 84),Z869,Z869⟩,⟨(R u44 Z1835 44),(R Z5661 u124 124),(R u44 Z1835 44),(R u44 Z1835 44)⟩,⟨(R u63 Z2842 63),Z7421,(R u63 Z2842 63),(R u63 Z2842 63)⟩⟩,⟨⟨(R u7 Z342 7),(R Z4422 u96 96),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1082,(R Z5252 u50 50),Z1082,Z1082⟩,⟨(R u71 Z2016 71),(R (R Z5858 u50 50) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z3321,(R Z7643 u28 28),Z3321,Z3321⟩⟩,⟨⟨Z540,(R Z4811 u124 124),Z540,Z540⟩,⟨(R Z1282 u90 90),(R Z5374 u90 90),(R Z1282 u90 90),(R Z1282 u90 90)⟩,⟨(R Z2320 u61 61),Z6868,(R Z2320 u61 61),(R Z2320 u61 61)⟩,Z3528⟩,⟨⟨Z680,Z4968,Z680,Z680⟩,⟨(R (R Z1601 u96 96) u127 127),(R Z5516 u96 96),(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨Z2623,Z7093,Z2623,Z2623⟩,Z3762⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3833,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u71 Z736 71),(R Z5006 u50 50),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u65 Z1704 65),(R Z5560 u50 50),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2658,Z7170,Z2658,Z2658⟩⟩,⟨⟨Z269,Z4211,Z269,Z269⟩,⟨Z956,(R Z5152 u84 84),Z956,Z956⟩,⟨Z1894,Z5709,Z1894,Z1894⟩,⟨(R u120 (R Z2927 u118 118) 120),(R Z7491 u28 28),(R u120 (R Z2927 u118 118) 120),(R u120 (R Z2927 u118 118) 120)⟩⟩,⟨⟨(R u65 Z421 65),(R Z4554 u107 107),(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),(R Z5286 u50 50),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u57 Z2095 57),(R Z6754 u28 28),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z3385,(R Z7734 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z578,(R Z4857 u124 124),Z578,Z578⟩,⟨Z1378,(R Z5422 u107 107),Z1378,Z1378⟩,⟨(R u62 Z2368 62),Z6912,(R u62 Z2368 62),(R u62 Z2368 62)⟩,Z3589⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3876,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z779,(R Z5043 u50 50),Z779,Z779⟩,⟨(R u98 Z1758 98),(R Z5598 u96 96),(R u98 Z1758 98),(R u98 Z1758 98)⟩,⟨(R u120 Z2693 120),Z7243,(R u120 Z2693 120),(R u120 Z2693 120)⟩⟩,⟨⟨(R u7 Z305 7),(R (R Z4290 u50 50) u90 90),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z986,(R Z5197 u90 90),Z986,Z986⟩,⟨(R Z1923 u69 69),(R Z5748 u124 124),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨(R u121 Z2962 121),(R Z7529 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z459,(R (R Z4686 u50 50) u124 124),Z459,Z459⟩,⟨(R u71 Z1171 71),(R (R Z5325 u90 90) u124 124),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2207,Z6801,Z2207,Z2207⟩,⟨Z3447,(R Z7766 u28 28),Z3447,Z3447⟩⟩,⟨⟨Z620,(R (R Z4912 u84 84) u107 107),Z620,Z620⟩,⟨(R (R (R Z1445 u84 84) u96 96) u124 124),Z5450,(R (R (R Z1445 u84 84) u96 96) u124 124),(R (R (R Z1445 u84 84) u96 96) u124 124)⟩,⟨(R (R Z2453 u107 107) u127 127),Z6953,(R (R Z2453 u107 107) u127 127),(R (R Z2453 u107 107) u127 127)⟩,Z3642⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4043 u124 124),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u65 Z840 65),(R Z5088 u84 84),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1813 u107 107),(R (R Z5626 u50 50) u96 96),(R Z1813 u107 107),(R Z1813 u107 107)⟩,⟨Z2764,Z7305,Z2764,Z2764⟩⟩,⟨⟨(R u71 Z330 71),(R Z4370 u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨Z1058,(R Z5233 u124 124),Z1058,Z1058⟩,⟨(R u7 Z1986 7),(R (R Z5794 u107 107) u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u44 Z3079 44),(R Z7596 u28 28),(R u44 Z3079 44),(R u44 Z3079 44)⟩⟩,⟨⟨Z499,Z4772,Z499,Z499⟩,⟨Z1235,(R Z5353 u90 90),Z1235,Z1235⟩,⟨(R u44 Z2258 44),(R Z6839 u28 28),(R u44 Z2258 44),(R u44 Z2258 44)⟩,⟨Z3501,Z7832,Z3501,Z3501⟩⟩,⟨⟨(R Z651 u69 69),(R (R Z4950 u90 90) u124 124),(R Z651 u69 69),(R Z651 u69 69)⟩,⟨Z1553,(R Z5482 u50 50),Z1553,Z1553⟩,⟨(R u121 Z2547 121),Z7036,(R u121 Z2547 121),(R u121 Z2547 121)⟩,Z3696⟩⟩,⟨⟨⟨Z166,(R (R Z4126 u84 84) u90 90),Z166,Z166⟩,⟨Z909,(R (R Z5123 u84 84) u96 96),Z909,Z909⟩,⟨(R u98 Z1845 98),Z5668,(R u98 Z1845 98),(R u98 Z1845 98)⟩,⟨(R u120 Z2854 120),(R Z7447 u28 28),(R u120 Z2854 120),(R u120 Z2854 120)⟩⟩,⟨⟨(R u71 Z362 71),(R (R Z4462 u96 96) u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1092,Z5258,Z1092,Z1092⟩,⟨(R u71 Z2022 71),Z6065,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨Z3328,Z7671,Z3328,Z3328⟩⟩,⟨⟨(R Z545 u107 107),Z4821,(R Z545 u107 107),(R Z545 u107 107)⟩,⟨(R Z1312 u28 28),(R (R Z5380 u90 90) u124 124),(R Z1312 u28 28),(R Z1312 u28 28)⟩,⟨Z2336,Z6883,Z2336,Z2336⟩,Z3545⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4977 u124 124),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R Z1605 u127 127),(R Z5523 u107 107),(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2632,Z7112,Z2632,Z2632⟩,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3858,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u71 Z745 71),(R Z5012 u107 107),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u98 Z1743 98),(R Z5572 u50 50),(R u98 Z1743 98),(R u98 Z1743 98)⟩,⟨Z2662,Z7183,Z2662,Z2662⟩⟩,⟨⟨Z287,(R Z4229 u50 50),Z287,Z287⟩,⟨(R Z966 u84 84),(R (R Z5161 u84 84) u107 107),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨Z1899,(R Z5715 u124 124),Z1899,Z1899⟩,⟨(R u57 Z2937 57),Z7499,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩,⟨⟨(R u65 Z428 65),Z4570,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),(R Z5299 u50 50),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u121 Z2126 121),Z6776,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3413,(R Z7739 u28 28),Z3413,Z3413⟩⟩,⟨⟨Z586,(R Z4868 u107 107),Z586,Z586⟩,⟨Z1385,Z5427,Z1385,Z1385⟩,⟨(R u63 (R u48 Z2407 48) 63),Z6920,(R u63 (R u48 Z2407 48) 63),(R u63 (R u48 Z2407 48) 63)⟩,Z3595⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3880,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z806 u112 112),(R (R Z5057 u84 84) u90 90),(R Z806 u112 112),(R Z806 u112 112)⟩,⟨(R u98 Z1762 98),(R Z5603 u96 96),(R u98 Z1762 98),(R u98 Z1762 98)⟩,⟨(R (R Z2716 u84 84) u124 124),(R Z7254 u28 28),(R (R Z2716 u84 84) u124 124),(R (R Z2716 u84 84) u124 124)⟩⟩,⟨⟨(R u7 Z312 7),(R (R Z4307 u90 90) u124 124),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1023,(R Z5204 u90 90),Z1023,Z1023⟩,⟨Z1934,(R Z5757 u107 107),Z1934,Z1934⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7564,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩,⟨⟨Z467,(R Z4715 u124 124),Z467,Z467⟩,⟨Z1177,(R Z5332 u90 90),Z1177,Z1177⟩,⟨(R u44 Z2245 44),Z6806,(R u44 Z2245 44),(R u44 Z2245 44)⟩,⟨Z3454,Z7780,Z3454,Z3454⟩⟩,⟨⟨Z628,Z4925,Z628,Z628⟩,⟨(R (R Z1469 u30 30) u61 61),Z5456,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u48 Z2463 48),Z6969,(R u48 Z2463 48),(R u48 Z2463 48)⟩,Z3649⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4067,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u65 Z849 65),(R Z5094 u84 84),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R Z1817 u107 107),(R (R Z5638 u50 50) u96 96),(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨(R (R Z2770 u118 118) u125 125),Z7347,(R (R Z2770 u118 118) u125 125),(R (R Z2770 u118 118) u125 125)⟩⟩,⟨⟨Z334,(R Z4386 u107 107),Z334,Z334⟩,⟨(R Z1072 u69 69),(R (R Z5241 u50 50) u96 96),(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1993 7),(R (R Z5809 u107 107) u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),Z7615,(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64),(R (R u62 (R (R Z3194 u30 30) u61 61) 62) u64 64)⟩⟩,⟨⟨Z515,(R Z4782 u124 124),Z515,Z515⟩,⟨(R u57 Z1245 57),(R (R Z5361 u90 90) u124 124),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R u44 Z2262 44),(R Z6846 u28 28),(R u44 Z2262 44),(R u44 Z2262 44)⟩,⟨Z3508,Z7846,Z3508,Z3508⟩⟩,⟨⟨Z657,Z4955,Z657,Z657⟩,⟨(R u63 Z1562 63),(R Z5501 u124 124),(R u63 Z1562 63),(R u63 Z1562 63)⟩,⟨(R u98 Z2589 98),(R Z7058 u28 28),(R u98 Z2589 98),(R u98 Z2589 98)⟩,Z3733⟩⟩,⟨⟨⟨Z189,(R (R Z4138 u84 84) u96 96),Z189,Z189⟩,⟨(R (R Z914 u84 84) u90 90),(R (R Z5129 u84 84) u107 107),(R (R Z914 u84 84) u90 90),(R (R Z914 u84 84) u90 90)⟩,⟨Z1851,(R Z5675 u107 107),Z1851,Z1851⟩,⟨Z2863,Z7456,Z2863,Z2863⟩⟩,⟨⟨(R u71 Z366 71),(R Z4478 u107 107),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R Z1101 u30 30),(R Z5266 u124 124),(R Z1101 u30 30),(R Z1101 u30 30)⟩,⟨(R u48 Z2041 48),Z6718,(R u48 Z2041 48),(R u48 Z2041 48)⟩,⟨Z3351,(R Z7688 u28 28),Z3351,Z3351⟩⟩,⟨⟨(R u44 Z550 44),(R (R Z4829 u96 96) u107 107),(R u44 Z550 44),(R u44 Z550 44)⟩,⟨(R Z1362 u28 28),(R (R (R Z5388 u90 90) u107 107) u124 124),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨(R (R Z2345 u110 110) u125 125),Z6887,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,Z3550⟩,⟨⟨Z705,(R (R Z4985 u50 50) u96 96),Z705,Z705⟩,⟨(R (R Z1630 u30 30) u64 64),Z5532,(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2643,Z7126,Z2643,Z2643⟩,Z3799⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3806,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u7 Z716 7),(R Z4993 u107 107),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R u98 (R u65 Z1692 65) 98),Z5543,(R u98 (R u65 Z1692 65) 98),(R u98 (R u65 Z1692 65) 98)⟩,⟨Z2648,(R Z7136 u28 28),Z2648,Z2648⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4170 u84 84),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z926,(R Z5138 u84 84),Z926,Z926⟩,⟨Z1863,(R Z5693 u50 50),Z1863,Z1863⟩,⟨(R u128 (R u120 Z2912 120) 128),Z7474,(R u128 (R u120 Z2912 120) 128),(R u128 (R u120 Z2912 120) 128)⟩⟩,⟨⟨Z386,(R Z4506 u124 124),Z386,Z386⟩,⟨Z1114,Z5273,Z1114,Z1114⟩,⟨(R u120 Z2068 120),Z6737,(R u120 Z2068 120),(R u120 Z2068 120)⟩,⟨Z3359,(R Z7696 u28 28),Z3359,Z3359⟩⟩,⟨⟨(R u44 Z559 44),Z4841,(R u44 Z559 44),(R u44 Z559 44)⟩,⟨Z1370,(R (R Z5403 u50 50) u90 90),Z1370,Z1370⟩,⟨(R u62 Z2356 62),Z6892,(R u62 Z2356 62),(R u62 Z2356 62)⟩,Z3568⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3863,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z754,(R Z5019 u124 124),Z754,Z754⟩,⟨(R u98 Z1751 98),(R Z5587 u96 96),(R u98 Z1751 98),(R u98 Z1751 98)⟩,⟨Z2674,Z7199,Z2674,Z2674⟩⟩,⟨⟨Z292,(R Z4259 u90 90),Z292,Z292⟩,⟨Z973,(R (R Z5170 u84 84) u124 124),Z973,Z973⟩,⟨Z1908,(R Z5726 u50 50),Z1908,Z1908⟩,⟨(R u57 Z2946 57),Z7513,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z446,(R (R Z4599 u50 50) u107 107),Z446,Z446⟩,⟨(R u7 Z1149 7),(R (R Z5314 u90 90) u96 96),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u44 Z2149 44),Z6786,(R u44 Z2149 44),(R u44 Z2149 44)⟩,⟨Z3427,(R Z7753 u28 28),Z3427,Z3427⟩⟩,⟨⟨(R Z596 u108 108),(R (R Z4892 u50 50) u124 124),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1390,(R Z5435 u96 96),Z1390,Z1390⟩,⟨(R u63 Z2415 63),Z6931,(R u63 Z2415 63),(R u63 Z2415 63)⟩,Z3613⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3886,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z811,(R Z5069 u84 84),Z811,Z811⟩,⟨Z1787,(R Z5612 u96 96),Z1787,Z1787⟩,⟨(R Z2740 u61 61),Z7281,(R Z2740 u61 61),(R Z2740 u61 61)⟩⟩,⟨⟨(R u71 Z319 71),Z4322,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1047,(R Z5216 u50 50),Z1047,Z1047⟩,⟨Z1954,(R Z5766 u124 124),Z1954,Z1954⟩,⟨(R u57 Z3021 57),Z7586,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z481,Z4743,Z481,Z481⟩,⟨Z1203,(R (R Z5342 u90 90) u96 96),Z1203,Z1203⟩,⟨(R u44 Z2250 44),Z6815,(R u44 Z2250 44),(R u44 Z2250 44)⟩,⟨Z3470,Z7821,Z3470,Z3470⟩⟩,⟨⟨Z637,(R Z4937 u90 90),Z637,Z637⟩,⟨Z1485,Z5465,Z1485,Z1485⟩,⟨Z2507,(R Z6992 u28 28),Z2507,Z2507⟩,Z3670⟩⟩,⟨⟨⟨Z158,Z4091,Z158,Z158⟩,⟨Z859,(R Z5104 u84 84),Z859,Z859⟩,⟨(R u44 Z1826 44),(R Z5654 u107 107),(R u44 Z1826 44),(R u44 Z1826 44)⟩,⟨Z2825,Z7409,Z2825,Z2825⟩⟩,⟨⟨(R u7 Z339 7),Z4407,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1077,Z5248,Z1077,Z1077⟩,⟨(R u71 Z2010 71),(R Z5830 u124 124),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7630,(R (R u63 (R Z3235 u61 61) 63) u64 64),(R (R u63 (R Z3235 u61 61) 63) u64 64)⟩⟩,⟨⟨Z522,Z4801,Z522,Z522⟩,⟨(R u121 Z1277 121),(R Z5369 u90 90),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R Z2316 u61 61),Z6864,(R Z2316 u61 61),(R Z2316 u61 61)⟩,Z3522⟩,⟨⟨(R Z677 u30 30),(R Z4964 u124 124),(R Z677 u30 30),(R Z677 u30 30)⟩,⟨Z1590,(R (R Z5512 u96 96) u107 107),Z1590,Z1590⟩,⟨Z2617,Z7077,Z2617,Z2617⟩,Z3741⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3824,(R u1 Z13 1),(R u1 Z13 1)⟩,⟨(R u7 Z723 7),(R Z5000 u124 124),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u65 Z1700 65),(R Z5551 u107 107),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2655,Z7158,Z2655,Z2655⟩⟩,⟨⟨Z258,Z4199,Z258,Z258⟩,⟨Z941,(R (R Z5146 u84 84) u124 124),Z941,Z941⟩,⟨Z1877,(R Z5700 u124 124),Z1877,Z1877⟩,⟨(R u128 (R u120 Z2922 120) 128),Z7486,(R u128 (R u120 Z2922 120) 128),(R u128 (R u120 Z2922 120) 128)⟩⟩,⟨⟨(R u1 Z398 1),(R Z4531 u50 50),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R (R Z1127 u94 94) u118 118),(R Z5280 u107 107),(R (R Z1127 u94 94) u118 118),(R (R Z1127 u94 94) u118 118)⟩,⟨(R Z2078 u112 112),Z6750,(R Z2078 u112 112),(R Z2078 u112 112)⟩,⟨Z3380,Z7721,Z3380,Z3380⟩⟩,⟨⟨Z574,(R Z4847 u124 124),Z574,Z574⟩,⟨Z1375,(R (R Z5413 u90 90) u124 124),Z1375,Z1375⟩,⟨(R u62 (R u48 Z2364 48) 62),Z6898,(R u62 (R u48 Z2364 48) 62),(R u62 (R u48 Z2364 48) 62)⟩,Z3574⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3873,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u48 Z771 48),(R Z5030 u50 50),(R u48 Z771 48),(R u48 Z771 48)⟩,⟨(R u98 Z1755 98),(R Z5593 u96 96),(R u98 Z1755 98),(R u98 Z1755 98)⟩,⟨(R (R Z2687 u50 50) u56 56),Z7216,(R (R Z2687 u50 50) u56 56),(R (R Z2687 u50 50) u56 56)⟩⟩,⟨⟨(R Z296 u69 69),(R Z4275 u90 90),(R Z296 u69 69),(R Z296 u69 69)⟩,⟨Z980,(R (R Z5188 u84 84) u124 124),Z980,Z980⟩,⟨(R Z1920 u69 69),(R Z5739 u50 50),(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R u121 Z2956 121),(R Z7522 u28 28),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z456,(R Z4627 u50 50),Z456,Z456⟩,⟨(R u71 Z1165 71),(R Z5319 u90 90),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u44 Z2194 44),Z6795,(R u44 Z2194 44),(R u44 Z2194 44)⟩,⟨Z3443,(R Z7760 u28 28),Z3443,Z3443⟩⟩,⟨⟨Z602,(R Z4907 u84 84),Z602,Z602⟩,⟨(R (R (R Z1441 u84 84) u90 90) u96 96),Z5443,(R (R (R Z1441 u84 84) u90 90) u96 96),(R (R (R Z1441 u84 84) u90 90) u96 96)⟩,⟨(R (R (R Z2450 u107 107) u112 112) u127 127),Z6947,(R (R (R Z2450 u107 107) u112 112) u127 127),(R (R (R Z2450 u107 107) u112 112) u127 127)⟩,Z3618⟩⟩,⟨⟨⟨(R u98 (R u65 Z70 65) 98),Z4003,(R u98 (R u65 Z70 65) 98),(R u98 (R u65 Z70 65) 98)⟩,⟨(R u1 Z823 1),(R (R Z5078 u84 84) u90 90),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1791,(R (R (R Z5619 u50 50) u96 96) u107 107),Z1791,Z1791⟩,⟨(R Z2745 u61 61),Z7298,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u71 Z327 71),(R Z4335 u107 107),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1053,Z5227,Z1053,Z1053⟩,⟨Z1977,(R Z5781 u124 124),Z1977,Z1977⟩,⟨(R u63 (R u57 Z3031 57) 63),(R Z7592 u28 28),(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩,⟨⟨(R Z491 u90 90),(R Z4758 u84 84),(R Z491 u90 90),(R Z491 u90 90)⟩,⟨(R u120 Z1212 120),(R (R Z5347 u90 90) u96 96),(R u120 Z1212 120),(R u120 Z1212 120)⟩,⟨(R u48 (R u44 Z2254 44) 48),Z6832,(R u48 (R u44 Z2254 44) 48),(R u48 (R u44 Z2254 44) 48)⟩,⟨Z3495,Z7826,Z3495,Z3495⟩⟩,⟨⟨(R Z646 u69 69),(R Z4944 u90 90),(R Z646 u69 69),(R Z646 u69 69)⟩,⟨(R (R Z1497 u94 94) u125 125),(R (R Z5475 u50 50) u107 107),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R u121 Z2541 121),Z7020,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3689⟩⟩,⟨⟨⟨Z163,(R Z4114 u124 124),Z163,Z163⟩,⟨Z875,(R (R Z5113 u84 84) u124 124),Z875,Z875⟩,⟨(R u44 Z1836 44),(R Z5663 u107 107),(R u44 Z1836 44),(R u44 Z1836 44)⟩,⟨(R u63 Z2843 63),(R Z7434 u28 28),(R u63 Z2843 63),(R u63 Z2843 63)⟩⟩,⟨⟨(R u7 Z343 7),(R (R Z4435 u96 96) u107 107),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨Z1083,Z5253,Z1083,Z1083⟩,⟨(R u71 Z2018 71),(R Z5864 u124 124),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z3322,(R Z7645 u28 28),Z3322,Z3322⟩⟩,⟨⟨(R Z541 u107 107),Z4814,(R Z541 u107 107),(R Z541 u107 107)⟩,⟨Z1296,(R (R Z5376 u50 50) u90 90),Z1296,Z1296⟩,⟨(R Z2321 u61 61),Z6875,(R Z2321 u61 61),(R Z2321 u61 61)⟩,Z3530⟩,⟨⟨Z683,Z4969,Z683,Z683⟩,⟨(R (R Z1602 u96 96) u127 127),(R (R Z5519 u96 96) u124 124),(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨Z2626,Z7096,Z2626,Z2626⟩,Z3763⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3835,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u71 Z739 71),Z5007,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u98 Z1739 98),Z5561,(R u98 Z1739 98),(R u98 Z1739 98)⟩,⟨Z2659,Z7173,Z2659,Z2659⟩⟩,⟨⟨Z271,Z4215,Z271,Z271⟩,⟨Z958,(R Z5153 u84 84),Z958,Z958⟩,⟨Z1895,(R Z5711 u50 50),Z1895,Z1895⟩,⟨(R u57 Z2933 57),Z7494,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩,⟨⟨(R u65 Z422 65),(R Z4565 u50 50),(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),Z5287,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u121 Z2115 121),Z6757,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z3386,(R Z7735 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z580,(R Z4859 u107 107),Z580,Z580⟩,⟨Z1379,Z5423,Z1379,Z1379⟩,⟨Z2401,Z6915,Z2401,Z2401⟩,Z3591⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3877,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z785,(R (R Z5045 u50 50) u124 124),Z785,Z785⟩,⟨(R u98 Z1759 98),(R (R Z5599 u96 96) u107 107),(R u98 Z1759 98),(R u98 Z1759 98)⟩,⟨Z2695,Z7246,Z2695,Z2695⟩⟩,⟨⟨(R u7 Z306 7),(R (R Z4291 u50 50) u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z989,(R Z5198 u90 90),Z989,Z989⟩,⟨Z1924,(R Z5753 u107 107),Z1924,Z1924⟩,⟨(R u121 Z2963 121),(R Z7530 u28 28),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z461,(R (R Z4687 u50 50) u124 124),Z461,Z461⟩,⟨(R u71 Z1172 71),(R Z5329 u90 90),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2209,Z6803,Z2209,Z2209⟩,⟨Z3449,(R Z7767 u28 28),Z3449,Z3449⟩⟩,⟨⟨Z621,(R (R Z4915 u50 50) u84 84),Z621,Z621⟩,⟨(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R Z5452 u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1446 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R u48 (R u44 Z2455 44) 48),Z6958,(R u48 (R u44 Z2455 44) 48),(R u48 (R u44 Z2455 44) 48)⟩,Z3644⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4055,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u65 Z843 65),(R (R Z5089 u84 84) u96 96),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1814,(R Z5627 u96 96),Z1814,Z1814⟩,⟨(R (R Z2766 u118 118) u125 125),Z7314,(R (R Z2766 u118 118) u125 125),(R (R Z2766 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z331 71),Z4374,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1064,(R Z5235 u96 96),Z1064,Z1064⟩,⟨(R u7 Z1987 7),(R (R Z5802 u50 50) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R (R Z3093 u28 28) u64 64),Z7603,(R (R Z3093 u28 28) u64 64),(R (R Z3093 u28 28) u64 64)⟩⟩,⟨⟨Z500,Z4774,Z500,Z500⟩,⟨(R u57 Z1239 57),(R (R Z5354 u90 90) u107 107),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u48 (R u44 Z2259 44) 48),(R Z6841 u28 28),(R u48 (R u44 Z2259 44) 48),(R u48 (R u44 Z2259 44) 48)⟩,⟨Z3503,Z7835,Z3503,Z3503⟩⟩,⟨⟨Z652,Z4952,Z652,Z652⟩,⟨Z1554,Z5483,Z1554,Z1554⟩,⟨(R u121 Z2548 121),(R Z7043 u28 28),(R u121 Z2548 121),(R u121 Z2548 121)⟩,Z3710⟩⟩,⟨⟨⟨Z182,(R (R Z4127 u84 84) u90 90),Z182,Z182⟩,⟨(R (R Z911 u84 84) u90 90),(R (R (R Z5125 u84 84) u96 96) u124 124),(R (R Z911 u84 84) u90 90),(R (R Z911 u84 84) u90 90)⟩,⟨(R u98 Z1847 98),(R Z5670 u124 124),(R u98 Z1847 98),(R u98 Z1847 98)⟩,⟨(R u120 Z2855 120),(R Z7448 u28 28),(R u120 Z2855 120),(R u120 Z2855 120)⟩⟩,⟨⟨(R u71 Z363 71),(R (R Z4463 u96 96) u124 124),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1095,(R Z5259 u107 107),Z1095,Z1095⟩,⟨(R u71 Z2023 71),Z6257,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z3333,Z7676,Z3333,Z3333⟩⟩,⟨⟨Z546,(R Z4824 u124 124),Z546,Z546⟩,⟨(R (R Z1314 u28 28) u30 30),(R (R Z5382 u90 90) u107 107),(R (R Z1314 u28 28) u30 30),(R (R Z1314 u28 28) u30 30)⟩,⟨Z2339,Z6884,Z2339,Z2339⟩,Z3546⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4980 u96 96),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1614,(R Z5526 u50 50),Z1614,Z1614⟩,⟨Z2635,Z7113,Z2635,Z2635⟩,Z3793⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3859,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u71 Z746 71),Z5013,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u98 Z1744 98),(R Z5573 u50 50),(R u98 Z1744 98),(R u98 Z1744 98)⟩,⟨Z2663,Z7186,Z2663,Z2663⟩⟩,⟨⟨Z288,(R Z4231 u50 50),Z288,Z288⟩,⟨(R Z967 u84 84),(R (R (R Z5163 u84 84) u107 107) u124 124),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨Z1900,(R Z5717 u107 107),Z1900,Z1900⟩,⟨(R u57 Z2939 57),Z7500,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R u65 Z430 65),Z4574,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),(R (R Z5301 u50 50) u124 124),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u121 Z2128 121),Z6779,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3415,(R Z7740 u28 28),Z3415,Z3415⟩⟩,⟨⟨Z589,(R (R Z4870 u50 50) u107 107),Z589,Z589⟩,⟨Z1386,(R Z5429 u124 124),Z1386,Z1386⟩,⟨(R u48 Z2408 48),(R Z6922 u28 28),(R u48 Z2408 48),(R u48 Z2408 48)⟩,Z3596⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3881,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z807 u96 96) u112 112),(R Z5059 u84 84),(R (R Z807 u96 96) u112 112),(R (R Z807 u96 96) u112 112)⟩,⟨(R u98 Z1763 98),(R Z5604 u96 96),(R u98 Z1763 98),(R u98 Z1763 98)⟩,⟨Z2719,(R Z7255 u28 28),Z2719,Z2719⟩⟩,⟨⟨(R u7 Z314 7),Z4314,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1030,(R (R Z5206 u90 90) u124 124),Z1030,Z1030⟩,⟨(R Z1945 u34 34),(R (R Z5759 u107 107) u124 124),(R Z1945 u34 34),(R Z1945 u34 34)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7566,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩,⟨⟨Z470,Z4739,Z470,Z470⟩,⟨Z1182,(R (R Z5334 u50 50) u90 90),Z1182,Z1182⟩,⟨(R u44 Z2246 44),Z6807,(R u44 Z2246 44),(R u44 Z2246 44)⟩,⟨Z3455,Z7785,Z3455,Z3455⟩⟩,⟨⟨Z629,Z4927,Z629,Z629⟩,⟨(R (R Z1470 u30 30) u61 61),(R Z5458 u50 50),(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u48 (R u44 Z2465 44) 48),Z6975,(R u48 (R u44 Z2465 44) 48),(R u48 (R u44 Z2465 44) 48)⟩,Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4074,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u65 Z851 65),(R (R Z5096 u50 50) u84 84),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1818,(R (R (R Z5641 u50 50) u96 96) u124 124),Z1818,Z1818⟩,⟨(R Z2771 u125 125),(R Z7359 u28 28),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u7 Z335 7),(R Z4387 u107 107),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1073 u69 69),(R Z5242 u96 96),(R Z1073 u69 69),(R Z1073 u69 69)⟩,⟨(R u7 Z1995 7),(R (R Z5812 u107 107) u124 124),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z3231 63),Z7621,(R u63 Z3231 63),(R u63 Z3231 63)⟩⟩,⟨⟨Z517,(R (R Z4786 u90 90) u96 96),Z517,Z517⟩,⟨(R u57 Z1248 57),(R Z5363 u90 90),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2295,(R Z6847 u28 28),Z2295,Z2295⟩,⟨Z3512,Z7848,Z3512,Z3512⟩⟩,⟨⟨Z663,Z4956,Z663,Z663⟩,⟨(R u63 Z1563 63),(R Z5504 u124 124),(R u63 Z1563 63),(R u63 Z1563 63)⟩,⟨(R u98 Z2596 98),Z7062,(R u98 Z2596 98),(R u98 Z2596 98)⟩,Z3735⟩⟩,⟨⟨⟨(R Z190 u84 84),(R Z4142 u84 84),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z915 u90 90),(R (R Z5132 u50 50) u84 84),(R Z915 u90 90),(R Z915 u90 90)⟩,⟨Z1854,(R Z5676 u107 107),Z1854,Z1854⟩,⟨(R Z2877 u127 127),Z7458,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨(R u71 Z367 71),Z4482,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R Z1102 u30 30),(R Z5268 u107 107),(R Z1102 u30 30),(R Z1102 u30 30)⟩,⟨(R Z2053 u56 56),Z6720,(R Z2053 u56 56),(R Z2053 u56 56)⟩,⟨Z3352,(R Z7690 u28 28),Z3352,Z3352⟩⟩,⟨⟨Z551,(R (R Z4836 u96 96) u124 124),Z551,Z551⟩,⟨(R Z1363 u28 28),(R (R Z5391 u50 50) u90 90),(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6888,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,Z3551⟩,⟨⟨(R u7 Z707 7),(R Z4987 u96 96),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z5534,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2644,(R Z7128 u28 28),Z2644,Z2644⟩,Z3800⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3818,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u7 Z719 7),Z4994,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z5545 u50 50),(R u98 (R u65 Z1694 65) 98),(R u98 (R u65 Z1694 65) 98)⟩,⟨Z2649,Z7140,Z2649,Z2649⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R (R Z4183 u84 84) u124 124),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨Z935,(R (R Z5139 u84 84) u107 107),Z935,Z935⟩,⟨(R Z1869 u108 108),(R Z5694 u50 50),(R Z1869 u108 108),(R Z1869 u108 108)⟩,⟨(R u128 (R u120 Z2913 120) 128),Z7477,(R u128 (R u120 Z2913 120) 128),(R u128 (R u120 Z2913 120) 128)⟩⟩,⟨⟨Z387,Z4514,Z387,Z387⟩,⟨(R (R Z1124 u94 94) u118 118),(R Z5275 u124 124),(R (R Z1124 u94 94) u118 118),(R (R Z1124 u94 94) u118 118)⟩,⟨Z2069,(R Z6738 u28 28),Z2069,Z2069⟩,⟨Z3372,Z7703,Z3372,Z3372⟩⟩,⟨⟨(R u44 Z561 44),(R Z4843 u50 50),(R u44 Z561 44),(R u44 Z561 44)⟩,⟨Z1372,(R (R Z5404 u50 50) u90 90),Z1372,Z1372⟩,⟨(R u62 Z2358 62),Z6894,(R u62 Z2358 62),(R u62 Z2358 62)⟩,Z3569⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3864,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z758,(R (R Z5023 u50 50) u107 107),Z758,Z758⟩,⟨(R u98 Z1752 98),(R Z5588 u96 96),(R u98 Z1752 98),(R u98 Z1752 98)⟩,⟨Z2675,Z7200,Z2675,Z2675⟩⟩,⟨⟨Z293,(R (R Z4262 u90 90) u96 96),Z293,Z293⟩,⟨Z974,(R (R Z5178 u50 50) u84 84),Z974,Z974⟩,⟨Z1911,Z5727,Z1911,Z1911⟩,⟨(R u57 Z2947 57),Z7515,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z447,(R Z4603 u107 107),Z447,Z447⟩,⟨(R u71 Z1158 71),(R Z5315 u90 90),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R Z2161 u34 34),Z6788,(R Z2161 u34 34),(R Z2161 u34 34)⟩,⟨Z3428,(R Z7754 u28 28),Z3428,Z3428⟩⟩,⟨⟨(R Z597 u108 108),(R Z4899 u124 124),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1391,(R (R Z5437 u50 50) u96 96),Z1391,Z1391⟩,⟨(R u63 Z2418 63),(R Z6936 u28 28),(R u63 Z2418 63),(R u63 Z2418 63)⟩,Z3614⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z3978 u84 84),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u1 Z814 1),(R (R Z5071 u84 84) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1788,(R Z5613 u96 96),Z1788,Z1788⟩,⟨(R Z2741 u61 61),Z7285,(R Z2741 u61 61),(R Z2741 u61 61)⟩⟩,⟨⟨(R u71 Z320 71),Z4323,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1049,(R Z5220 u124 124),Z1049,Z1049⟩,⟨(R u98 Z1957 98),(R Z5774 u50 50),(R u98 Z1957 98),(R u98 Z1957 98)⟩,⟨(R u57 Z3022 57),(R Z7588 u28 28),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R Z487 u90 90),Z4747,(R Z487 u90 90),(R Z487 u90 90)⟩,⟨(R Z1205 u56 56),(R (R (R Z5343 u90 90) u96 96) u107 107),(R Z1205 u56 56),(R Z1205 u56 56)⟩,⟨(R u44 Z2251 44),Z6816,(R u44 Z2251 44),(R u44 Z2251 44)⟩,⟨Z3471,Z7822,Z3471,Z3471⟩⟩,⟨⟨Z638,(R Z4940 u90 90),Z638,Z638⟩,⟨Z1487,(R Z5467 u50 50),Z1487,Z1487⟩,⟨(R u57 Z2518 57),(R Z6994 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩,Z3672⟩⟩,⟨⟨⟨Z160,(R Z4097 u50 50),Z160,Z160⟩,⟨Z864,(R (R Z5106 u84 84) u107 107),Z864,Z864⟩,⟨(R u44 Z1827 44),Z5655,(R u44 Z1827 44),(R u44 Z1827 44)⟩,⟨(R u63 Z2836 63),Z7412,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨(R u7 Z340 7),(R Z4414 u124 124),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1079,(R Z5249 u107 107),Z1079,Z1079⟩,⟨(R u71 Z2012 71),(R Z5833 u124 124),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z3318,Z7631,Z3318,Z3318⟩⟩,⟨⟨Z525,Z4803,Z525,Z525⟩,⟨(R u121 Z1279 121),(R (R Z5371 u90 90) u124 124),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2318 u61 61),Z6866,(R Z2318 u61 61),(R Z2318 u61 61)⟩,Z3524⟩,⟨⟨(R Z678 u30 30),(R Z4966 u96 96),(R Z678 u30 30),(R Z678 u30 30)⟩,⟨Z1591,(R Z5513 u96 96),Z1591,Z1591⟩,⟨Z2619,Z7079,Z2619,Z2619⟩,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3825,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨(R u7 Z725 7),Z5002,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u65 Z1701 65),(R (R Z5553 u50 50) u107 107),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2656,Z7165,Z2656,Z2656⟩⟩,⟨⟨Z267,Z4206,Z267,Z267⟩,⟨Z942,(R (R Z5148 u84 84) u107 107),Z942,Z942⟩,⟨Z1879,(R Z5703 u124 124),Z1879,Z1879⟩,⟨(R u120 Z2923 120),Z7488,(R u120 Z2923 120),(R u120 Z2923 120)⟩⟩,⟨⟨(R u65 Z415 65),(R Z4546 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1128 u94 94) u118 118),(R Z5281 u107 107),(R (R Z1128 u94 94) u118 118),(R (R Z1128 u94 94) u118 118)⟩,⟨Z2083,Z6751,Z2083,Z2083⟩,⟨Z3382,Z7724,Z3382,Z3382⟩⟩,⟨⟨Z575,Z4849,Z575,Z575⟩,⟨Z1376,Z5419,Z1376,Z1376⟩,⟨(R u62 Z2365 62),Z6899,(R u62 Z2365 62),(R u62 Z2365 62)⟩,Z3575⟩⟩,⟨⟨⟨Z35,Z3874,Z35,Z35⟩,⟨(R u48 Z774 48),(R Z5034 u124 124),(R u48 Z774 48),(R u48 Z774 48)⟩,⟨(R u98 Z1756 98),(R Z5594 u96 96),(R u98 Z1756 98),(R u98 Z1756 98)⟩,⟨(R (R Z2689 u50 50) u56 56),(R Z7217 u28 28),(R (R Z2689 u50 50) u56 56),(R (R Z2689 u50 50) u56 56)⟩⟩,⟨⟨(R Z298 u69 69),(R (R Z4279 u90 90) u107 107),(R Z298 u69 69),(R Z298 u69 69)⟩,⟨Z982,(R (R Z5195 u90 90) u96 96),Z982,Z982⟩,⟨(R Z1921 u69 69),(R (R Z5741 u50 50) u124 124),(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨(R u121 Z2957 121),(R Z7525 u28 28),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z457,(R Z4643 u124 124),Z457,Z457⟩,⟨(R u71 Z1167 71),(R (R Z5321 u50 50) u90 90),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u44 Z2196 44),(R Z6796 u28 28),(R u44 Z2196 44),(R u44 Z2196 44)⟩,⟨Z3445,(R Z7761 u28 28),Z3445,Z3445⟩⟩,⟨⟨Z603,(R Z4909 u84 84),Z603,Z603⟩,⟨(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),Z5444,(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124),(R (R (R (R Z1442 u84 84) u90 90) u96 96) u124 124)⟩,⟨(R (R Z2451 u112 112) u127 127),(R Z6949 u28 28),(R (R Z2451 u112 112) u127 127),(R (R Z2451 u112 112) u127 127)⟩,Z3619⟩⟩,⟨⟨⟨(R u98 (R u65 Z71 65) 98),(R Z4014 u107 107),(R u98 (R u65 Z71 65) 98),(R u98 (R u65 Z71 65) 98)⟩,⟨(R u1 Z825 1),(R (R Z5080 u84 84) u90 90),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1794,(R (R Z5621 u96 96) u107 107),Z1794,Z1794⟩,⟨Z2757,Z7301,Z2757,Z2757⟩⟩,⟨⟨(R u71 Z328 71),(R Z4347 u50 50),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1054,(R Z5229 u50 50),Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5784 u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z3059 121),(R Z7594 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R Z492 u90 90),(R (R Z4759 u84 84) u107 107),(R Z492 u90 90),(R Z492 u90 90)⟩,⟨(R u120 Z1224 120),(R (R (R Z5350 u90 90) u96 96) u124 124),(R u120 Z1224 120),(R u120 Z1224 120)⟩,⟨(R u48 (R u44 Z2255 44) 48),Z6834,(R u48 (R u44 Z2255 44) 48),(R u48 (R u44 Z2255 44) 48)⟩,⟨Z3498,Z7830,Z3498,Z3498⟩⟩,⟨⟨(R Z647 u69 69),(R (R Z4946 u50 50) u90 90),(R Z647 u69 69),(R Z647 u69 69)⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z5477 u107 107),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨(R u121 Z2542 121),Z7029,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3690⟩⟩,⟨⟨⟨Z164,(R Z4115 u124 124),Z164,Z164⟩,⟨(R Z887 u50 50),(R (R (R Z5118 u84 84) u96 96) u107 107),(R Z887 u50 50),(R Z887 u50 50)⟩,⟨Z1837,(R Z5666 u50 50),Z1837,Z1837⟩,⟨(R Z2848 u56 56),Z7442,(R Z2848 u56 56),(R Z2848 u56 56)⟩⟩,⟨⟨(R u7 Z344 7),(R (R Z4446 u50 50) u96 96),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1088,Z5254,Z1088,Z1088⟩,⟨(R u71 Z2019 71),Z6029,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z3323,(R Z7649 u28 28),Z3323,Z3323⟩⟩,⟨⟨(R Z543 u107 107),Z4816,(R Z543 u107 107),(R Z543 u107 107)⟩,⟨(R (R Z1310 u28 28) u30 30),(R Z5377 u90 90),(R (R Z1310 u28 28) u30 30),(R (R Z1310 u28 28) u30 30)⟩,⟨Z2332,Z6876,Z2332,Z2332⟩,Z3531⟩,⟨⟨Z689,Z4971,Z689,Z689⟩,⟨(R (R Z1603 u96 96) u127 127),Z5521,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨Z2629,(R Z7097 u28 28),Z2629,Z2629⟩,Z3784⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3837,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u71 Z740 71),Z5008,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u98 Z1740 98),Z5562,(R u98 Z1740 98),(R u98 Z1740 98)⟩,⟨Z2660,Z7179,Z2660,Z2660⟩⟩,⟨⟨Z272,(R Z4219 u107 107),Z272,Z272⟩,⟨Z961,(R (R Z5155 u84 84) u124 124),Z961,Z961⟩,⟨Z1897,Z5712,Z1897,Z1897⟩,⟨(R u57 Z2935 57),Z7496,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4566 u50 50),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5288,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u121 Z2117 121),Z6762,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨Z3388,(R Z7736 u28 28),Z3388,Z3388⟩⟩,⟨⟨Z583,(R Z4862 u50 50),Z583,Z583⟩,⟨Z1381,(R Z5425 u50 50),Z1381,Z1381⟩,⟨(R u48 Z2402 48),Z6918,(R u48 Z2402 48),(R u48 Z2402 48)⟩,Z3593⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3878,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z795,(R Z5049 u124 124),Z795,Z795⟩,⟨(R u98 Z1760 98),(R Z5600 u96 96),(R u98 Z1760 98),(R u98 Z1760 98)⟩,⟨(R u120 Z2698 120),(R Z7248 u28 28),(R u120 Z2698 120),(R u120 Z2698 120)⟩⟩,⟨⟨(R u7 Z308 7),(R Z4294 u90 90),(R u7 Z308 7),(R u7 Z308 7)⟩,⟨(R Z992 u28 28),(R (R Z5202 u50 50) u90 90),(R Z992 u28 28),(R Z992 u28 28)⟩,⟨Z1927,(R (R Z5755 u50 50) u107 107),Z1927,Z1927⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7547,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z462,(R Z4703 u124 124),Z462,Z462⟩,⟨(R u71 Z1174 71),(R Z5330 u90 90),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u48 (R u44 Z2243 44) 48),Z6804,(R u48 (R u44 Z2243 44) 48),(R u48 (R u44 Z2243 44) 48)⟩,⟨Z3451,(R Z7768 u28 28),Z3451,Z3451⟩⟩,⟨⟨Z625,(R Z4917 u84 84),Z625,Z625⟩,⟨Z1447,Z5454,Z1447,Z1447⟩,⟨(R u48 (R u44 Z2459 44) 48),Z6960,(R u48 (R u44 Z2459 44) 48),(R u48 (R u44 Z2459 44) 48)⟩,Z3645⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4059 u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u65 Z845 65),(R Z5091 u84 84),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R Z1815 u107 107),(R Z5628 u96 96),(R Z1815 u107 107),(R Z1815 u107 107)⟩,⟨(R (R Z2767 u118 118) u125 125),(R Z7322 u28 28),(R (R Z2767 u118 118) u125 125),(R (R Z2767 u118 118) u125 125)⟩⟩,⟨⟨(R u71 Z332 71),Z4379,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1067,(R (R Z5238 u96 96) u107 107),Z1067,Z1067⟩,⟨(R u7 Z1990 7),(R (R Z5803 u50 50) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u62 Z3188 62),Z7612,(R u62 Z3188 62),(R u62 Z3188 62)⟩⟩,⟨⟨Z503,(R Z4775 u107 107),Z503,Z503⟩,⟨(R u57 Z1242 57),(R (R Z5357 u50 50) u90 90),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u48 (R u44 Z2260 44) 48),(R Z6843 u28 28),(R u48 (R u44 Z2260 44) 48),(R u48 (R u44 Z2260 44) 48)⟩,⟨Z3505,Z7840,Z3505,Z3505⟩⟩,⟨⟨Z653,(R Z4953 u96 96),Z653,Z653⟩,⟨(R u63 Z1557 63),(R Z5494 u50 50),(R u63 Z1557 63),(R u63 Z1557 63)⟩,⟨(R u121 Z2550 121),Z7048,(R u121 Z2550 121),(R u121 Z2550 121)⟩,Z3713⟩⟩,⟨⟨⟨Z185,(R Z4131 u84 84),Z185,Z185⟩,⟨(R (R Z912 u84 84) u90 90),(R Z5127 u84 84),(R (R Z912 u84 84) u90 90),(R (R Z912 u84 84) u90 90)⟩,⟨(R u98 Z1848 98),(R Z5672 u107 107),(R u98 Z1848 98),(R u98 Z1848 98)⟩,⟨(R u120 Z2857 120),(R Z7450 u28 28),(R u120 Z2857 120),(R u120 Z2857 120)⟩⟩,⟨⟨(R u71 Z364 71),Z4470,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R Z1097 u30 30),Z5260,(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨Z2024,(R Z6409 u28 28),Z2024,Z2024⟩,⟨Z3339,Z7680,Z3339,Z3339⟩⟩,⟨⟨Z547,(R Z4826 u96 96),Z547,Z547⟩,⟨Z1341,(R (R (R Z5384 u50 50) u90 90) u107 107),Z1341,Z1341⟩,⟨(R (R Z2342 u110 110) u125 125),Z6885,(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,Z3547⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4981 u96 96),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),Z5527,(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2640,Z7116,Z2640,Z2640⟩,Z3794⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3860,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u71 Z748 71),(R Z5015 u50 50),(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u98 Z1746 98),(R (R Z5575 u50 50) u124 124),(R u98 Z1746 98),(R u98 Z1746 98)⟩,⟨Z2664,(R Z7192 u28 28),Z2664,Z2664⟩⟩,⟨⟨Z289,(R Z4247 u124 124),Z289,Z289⟩,⟨(R Z968 u84 84),(R (R Z5166 u50 50) u84 84),(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1902,(R (R Z5719 u50 50) u107 107),Z1902,Z1902⟩,⟨(R u57 Z2940 57),(R Z7502 u28 28),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨(R u65 Z431 65),(R Z4582 u124 124),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),(R Z5305 u124 124),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2131 u107 107),Z6780,(R Z2131 u107 107),(R Z2131 u107 107)⟩,⟨Z3422,(R Z7749 u28 28),Z3422,Z3422⟩⟩,⟨⟨Z593,(R Z4872 u107 107),Z593,Z593⟩,⟨Z1387,(R Z5431 u96 96),Z1387,Z1387⟩,⟨(R u63 (R u48 Z2409 48) 63),Z6925,(R u63 (R u48 Z2409 48) 63),(R u63 (R u48 Z2409 48) 63)⟩,Z3609⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3882,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R (R Z808 u96 96) u112 112),(R Z5061 u84 84),(R (R Z808 u96 96) u112 112),(R (R Z808 u96 96) u112 112)⟩,⟨(R u98 Z1764 98),(R (R Z5606 u96 96) u124 124),(R u98 Z1764 98),(R u98 Z1764 98)⟩,⟨Z2722,(R Z7256 u28 28),Z2722,Z2722⟩⟩,⟨⟨(R u7 Z315 7),Z4315,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨Z1032,Z5210,Z1032,Z1032⟩,⟨(R Z1949 u34 34),(R Z5762 u50 50),(R Z1949 u34 34),(R Z1949 u34 34)⟩,⟨Z3018,(R Z7568 u28 28),Z3018,Z3018⟩⟩,⟨⟨Z473,Z4740,Z473,Z473⟩,⟨Z1193,(R Z5335 u90 90),Z1193,Z1193⟩,⟨(R u48 (R u44 Z2247 44) 48),(R Z6808 u28 28),(R u48 (R u44 Z2247 44) 48),(R u48 (R u44 Z2247 44) 48)⟩,⟨Z3456,Z7788,Z3456,Z3456⟩⟩,⟨⟨Z631,(R Z4928 u107 107),Z631,Z631⟩,⟨(R (R Z1471 u30 30) u61 61),Z5460,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u48 (R u44 Z2467 44) 48),Z6976,(R u48 (R u44 Z2467 44) 48),(R u48 (R u44 Z2467 44) 48)⟩,Z3661⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4079,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u65 Z853 65),(R (R Z5100 u84 84) u124 124),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u44 Z1823 44),(R (R Z5645 u96 96) u124 124),(R u44 Z1823 44),(R u44 Z1823 44)⟩,⟨(R u62 Z2780 62),(R Z7360 u28 28),(R u62 Z2780 62),(R u62 Z2780 62)⟩⟩,⟨⟨(R u7 Z336 7),Z4391,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R Z1074 u69 69),(R Z5243 u96 96),(R Z1074 u69 69),(R Z1074 u69 69)⟩,⟨(R u7 Z1996 7),(R Z5823 u50 50),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7622,(R (R u63 (R Z3232 u61 61) 63) u64 64),(R (R u63 (R Z3232 u61 61) 63) u64 64)⟩⟩,⟨⟨Z518,(R Z4789 u90 90),Z518,Z518⟩,⟨(R u57 Z1251 57),(R (R Z5364 u90 90) u107 107),(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2304,Z6849,Z2304,Z2304⟩,⟨Z3517,Z7852,Z3517,Z3517⟩⟩,⟨⟨Z667,(R Z4957 u107 107),Z667,Z667⟩,⟨(R u63 Z1566 63),(R Z5509 u96 96),(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R u98 Z2602 98),Z7063,(R u98 Z2602 98),(R u98 Z2602 98)⟩,Z3737⟩⟩,⟨⟨⟨(R Z191 u84 84),(R Z4147 u84 84),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R (R Z916 u84 84) u90 90),(R Z5133 u84 84),(R (R Z916 u84 84) u90 90),(R (R Z916 u84 84) u90 90)⟩,⟨(R u98 Z1856 98),(R (R Z5678 u107 107) u124 124),(R u98 Z1856 98),(R u98 Z1856 98)⟩,⟨(R u128 (R u120 Z2909 120) 128),Z7459,(R u128 (R u120 Z2909 120) 128),(R u128 (R u120 Z2909 120) 128)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4490 u50 50),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1103,Z5269,Z1103,Z1103⟩,⟨Z2057,Z6728,Z2057,Z2057⟩,⟨Z3353,(R Z7692 u28 28),Z3353,Z3353⟩⟩,⟨⟨(R u44 Z553 44),Z4838,(R u44 Z553 44),(R u44 Z553 44)⟩,⟨(R Z1364 u28 28),(R Z5392 u90 90),(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R Z2347 u125 125),Z6889,(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3563⟩,⟨⟨(R u7 Z710 7),(R (R Z4989 u96 96) u124 124),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1659,(R Z5536 u50 50),Z1659,Z1659⟩,⟨Z2645,(R Z7132 u28 28),Z2645,Z2645⟩,Z3801⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39016 ok39016)
