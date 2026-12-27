import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1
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
private def s17827 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1117015860944044096) (lf 155659) (lf 155659)) (lf 532509) (lf 62129856929839) (lf 123151745089564)) (node (node (lf 14429642899) (lf 1103464382010146836) (lf 14429642899) (lf 14429642899)) (lf 1695823) (lf 16712130743) (lf 1080989262411497500)) (node (node (lf 11476983971) (lf 6125039689778361270292) (lf 11476983971) (lf 11476983971)) (lf 1558297154224275482) (lf 3227943) (lf 1080958476085526572)) (node (node (lf 4228243495) (lf 999900283755282474) (lf 4228243495) (lf 4228243495)) (lf 15369789635) (lf 3359079) (lf 1053962166686400564))) (node (node (node (lf 319495) (lf 8412679184486756958292) (lf 319495) (lf 319495)) (lf 1144019320927797406) (lf 140203773452495) (lf 119852807651356)) (node (node (lf 10671579283) (lf 134700241453078) (lf 10671579283) (lf 10671579283)) (lf 1513271053890756686) (lf 1941725) (lf 1035922479140667432)) (node (node (lf 56628540203047) (lf 81369766690836) (lf 56628540203047) (lf 56628540203047)) (lf 15101305045) (lf 3473719) (lf 8486529189186280128556)) (node (node (lf 62125695672361) (lf 12348686404) (lf 62125695672361) (lf 62125695672361)) (lf 61029808136231) (lf 3391859) (lf 1117019159478976564))) (node (node (node (lf 112161729912970) (lf 9150566962934502342742) (lf 112161729912970) (lf 112161729912970)) (lf 12027736546106338197510) (lf 974947) (lf 125351036977180)) (node (node (lf 6375612447) (lf 134701315194918) (lf 6375612447) (lf 6375612447)) (lf 46734814781461) (lf 3260675) (lf 131948912050216)) (node (node (lf 10994466657705893576714) (lf 828750302701420570) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 140202833862863) (lf 3490125) (lf 117653516058676)) (node (node (lf 1466515) (lf 104458973904958) (lf 1466515) (lf 1466515)) (lf 2040037) (lf 3408255) (lf 8634040096878999814198))) (node (node (node (lf 7748434236364146507923) (lf 9150666047623862812768) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 8634058123378647646346) (lf 1108019663920054450) (lf 1008923970718318620)) (node (node (lf 8191210140627843104918) (lf 134705073340486) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103367511432038939215151174) (lf 3211535) (lf 1117018059967332392)) (node (node (lf 97318390243469) (lf 828759099465662500) (lf 97318390243469) (lf 97318390243469)) (lf 1585320401457315920) (lf 3391835) (lf 1008922871206674484)) (node (lf 9076653869361651925142) (lf 1071986469458493610) (lf 117657073008692) (lf 963886874261880896)))) (node (node (node (node (lf 77978150488493595035746308) (lf 1117018059967332416) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 1564735) (lf 61030076833839) (lf 954857684640038940)) (node (node (lf 963870386419851410) (lf 134702523645972) (lf 963870386419851410) (lf 963870386419851410)) (lf 7449747535) (lf 16577781975) (lf 1144040757645852700)) (node (node (lf 1351717) (lf 738671708118220820) (lf 1351717) (lf 1351717)) (lf 121510733373595) (lf 3457321) (lf 963864884029161516)) (node (node (lf 11879702695) (lf 909828291610361904) (lf 11879702695) (lf 11879702695)) (lf 15504007331) (lf 3539303) (lf 1026943867054456884))) (node (node (node (lf 352267) (lf 9150566961834990714964) (lf 352267) (lf 352267)) (lf 5033730115) (lf 8855513644349823500462) (lf 128649974415388)) (node (node (lf 18143888236565) (lf 134702523744288) (lf 18143888236565) (lf 18143888236565)) (lf 6107619411) (lf 1720444884563640382) (lf 100059182432296)) (node (node (lf 100617059360931) (lf 720658409120333846) (lf 100617059360931) (lf 100617059360931)) (lf 1826911) (lf 3227973) (lf 8855473077860397006892)) (node (node (lf 132503030849709) (lf 12348751942) (lf 132503030849709) (lf 132503030849709)) (lf 15504007335) (lf 3375481) (lf 1144042956669141044))) (node (node (node (lf 1695883) (lf 9371954913417183887446) (lf 1695883) (lf 1695883)) (lf 99739700883462732043010058) (lf 679987) (lf 136347495432220)) (node (node (lf 6375596055) (lf 134702523875376) (lf 6375596055) (lf 6375596055)) (lf 1531272257522401300) (lf 3449251) (lf 1117004865827602472)) (node (node (lf 11611234467) (lf 999900282681540634) (lf 11611234467) (lf 11611234467)) (lf 140202699579551) (lf 3375445) (lf 126450682822708)) (node (node (lf 1387137825643986964) (lf 1071967769371164742) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 61030076801099) (lf 3539327) (lf 8855473083357955145782))) (node (node (node (lf 46732801187861) (lf 9371981942711529554020) (lf 46732801187861) (lf 46732801187861)) (lf 44535388921869) (lf 2023543) (lf 1026940568519524380)) (node (node (lf 1297071879269629980) (lf 134706147213400) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 1108007568553951382) (lf 3227925) (lf 1080992560946429992)) (node (node (lf 1062946280693907620) (lf 792724799788285990) (lf 1062946280693907620) (lf 1062946280693907620)) (lf 123709958095008) (lf 3318163) (lf 1117009263874179124)) (node (lf 16711622839) (lf 15906726093) (lf 100059853537287) (lf 1026938369496236096)))) (node (node (node (node (lf 1597587) (lf 1144040757645852736) (lf 1597587) (lf 1597587)) (lf 69823216672799) (lf 132507192090799) (lf 1035922479140667420)) (node (node (lf 1319061) (lf 134700107235348) (lf 1319061) (lf 1319061)) (lf 7449731143) (lf 206716307161176) (lf 1117024657037197340)) (node (node (lf 55528894308389) (lf 792714903646765076) (lf 55528894308389) (lf 55528894308389)) (lf 120410684874907) (lf 3309867) (lf 1035922479140831276)) (node (node (lf 12819226795) (lf 1071957878195994672) (lf 12819226795) (lf 12819226795)) (lf 195719848542276) (lf 3506539) (lf 1117015860944044084))) (node (node (node (lf 1400971) (lf 9150611997831264501844) (lf 1400971) (lf 1400971)) (lf 124258908455107) (lf 1974385) (lf 100059853537308)) (node (node (lf 1946378261) (lf 134700912541728) (lf 1946378261) (lf 1946378261)) (lf 14295916739) (lf 140203773386943) (lf 125351036878888)) (node (node (lf 126456052433063) (lf 747680006884605974) (lf 126456052433063) (lf 126456052433063)) (lf 53332690001951) (lf 3227975) (lf 1026920777309929524)) (node (node (lf 1466419) (lf 999910180299456586) (lf 1466419) (lf 1466419)) (lf 1108016365720846502) (lf 3473785) (lf 918834384642506806))) (node (node (node (lf 113261375897738) (lf 9150666042126304673878) (lf 113261375897738) (lf 113261375897738)) (lf 129206509478091) (lf 2007251) (lf 1008922871206674460)) (node (node (lf 12819112095) (lf 16443179088) (lf 12819112095) (lf 12819112095)) (lf 134155184283796) (lf 3383707) (lf 1008923970718318632)) (node (node (lf 8633859947400709554314) (lf 101165807747104) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 9371954918371161129118) (lf 3490133) (lf 139646432968756)) (node (lf 11437512784544503578662) (lf 1630363545428901930) (lf 4295196679) (lf 9372026953419035902006))) (node (node (node (lf 14228299922) (lf 9372026979807314968678) (lf 14228299922) (lf 14228299922)) (lf 1495239061920104460) (lf 8121147447) (lf 1117012562409111580)) (node (node (lf 1335331) (lf 828750301761896460) (lf 1335331) (lf 1335331)) (lf 53332287348821) (lf 3227927) (lf 918828887084269612)) (node (node (lf 1433647) (lf 909828290939273254) (lf 1433647) (lf 1433647)) (lf 1859683) (lf 3490145) (lf 1026938369496236084)) (node (lf 12819194011) (lf 16175177901) (lf 963886874261880839) (lf 1144031961552699456)))) (node (node (node (node (lf 4630618117) (lf 8855473095452583051340) (lf 4630618117) (lf 4630618117)) (lf 17114325167) (lf 140203773485287) (lf 4295393308)) (node (node (lf 1269787) (lf 134702523662358) (lf 1269787) (lf 1269787)) (lf 16040845519) (lf 16712130745) (lf 94562295316520)) (node (node (lf 11544076450) (lf 855765298430066708) (lf 11544076450) (lf 11544076450)) (lf 990912328639266970) (lf 3391797) (lf 8412679162496524402732)) (node (node (lf 16040583343) (lf 104465953390654) (lf 16040583343) (lf 16040583343)) (lf 195719848296484) (lf 3441009) (lf 1117018059967332404))) (node (node (node (lf 9887797112474035109892) (lf 8855491114249139077204) (lf 9887797112474035109892) (lf 9887797112474035109892)) (lf 55530505150469) (lf 1657386792661942320) (lf 116553870213148)) (node (node (lf 1946329101) (lf 134701180911652) (lf 1946329101) (lf 1946329101)) (lf 14430134419) (lf 140203706269886) (lf 963870381587218472)) (node (node (lf 162730472685604) (lf 999900282413105174) (lf 162730472685604) (lf 162730472685604)) (lf 140202833862875) (lf 3195211) (lf 1116992771199516724)) (node (node (lf 1499315) (lf 130854232637520) (lf 1499315) (lf 1499315)) (lf 1974503) (lf 3219847) (lf 1116992771199598646))) (node (node (node (lf 10403094675) (lf 9150612004428334268512) (lf 10403094675) (lf 10403094675)) (lf 129207314768067) (lf 2023603) (lf 1080980466318344220)) (node (node (lf 14966579355) (lf 16442327108) (lf 14966579355) (lf 14966579355)) (lf 52232775720983) (lf 3260685) (lf 1026943867054456872)) (node (node (lf 3020201997) (lf 8191210140623480274976) (lf 3020201997) (lf 3020201997)) (lf 53332690018385) (lf 3178841) (lf 1026932871938015284)) (node (lf 105015777091751) (lf 131407411962059) (lf 136348770959388) (lf 1026932871938015296))) (node (node (node (lf 10256777031044682629126) (lf 134702523580428) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 120960038027404) (lf 7986798647) (lf 1053965465221333020)) (node (node (lf 11208532131) (lf 909828289194442764) (lf 11208532131) (lf 11208532131)) (lf 1549291054346977364) (lf 3178785) (lf 1008900880973856812)) (node (node (lf 7449485359) (lf 1071957877524906022) (lf 7449485359) (lf 7449485359)) (lf 6778806307) (lf 3424613) (lf 1144031961552699444)) (node (lf 12752076954) (lf 1957999) (lf 3489988636) (lf 1144034160575987776))))) (node (node (node (node (node (lf 548875) (lf 1035953265466703936) (lf 548875) (lf 548875)) (lf 434221) (lf 69826572574823) (lf 139646432772124)) (node (node (lf 14429708439) (lf 1103469879568367636) (lf 14429708439) (lf 14429708439)) (lf 5436465227) (lf 17114783975) (lf 1117018059967332380)) (node (node (lf 12013854883) (lf 828750302298767380) (lf 12013854883) (lf 12013854883)) (lf 1558297154224209946) (lf 3309863) (lf 1116987273641361452)) (node (node (lf 7449468967) (lf 1071957877793341482) (lf 7449468967) (lf 7449468967)) (lf 15369789603) (lf 3408231) (lf 1080983764853276724))) (node (node (node (lf 581639) (lf 8855401042256591503444) (lf 581639) (lf 581639)) (lf 35738356162593) (lf 140203773452463) (lf 123151745187868)) (node (node (lf 14698143899) (lf 1103503964563554326) (lf 14698143899) (lf 14698143899)) (lf 1728595) (lf 16376496348) (lf 1080958476085461032)) (node (node (lf 88858040197222780681601030) (lf 999880487445594132) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 15101305037) (lf 3522871) (lf 8855464070661142249516)) (node (node (lf 62126769446957) (lf 12348751940) (lf 62126769446957) (lf 62126769446957)) (lf 13208400242012121219142) (lf 3424627) (lf 1144040757645852724))) (node (node (node (lf 9961593105864873558022) (lf 8412724221582542372950) (lf 9961593105864873558022) (lf 9961593105864873558022)) (lf 12027736550504384708614) (lf 974931) (lf 126450682822684)) (node (node (lf 2080595991) (lf 134702523826218) (lf 2080595991) (lf 2080595991)) (lf 48933972254741) (lf 3285391) (lf 136347495432232)) (node (node (lf 90068884478223274941366282) (lf 720660608143589402) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 140202833862815) (lf 3178833) (lf 119852807749684)) (node (node (lf 3557187621) (lf 104459510874174) (lf 3557187621) (lf 3557187621)) (lf 2040049) (lf 3441023) (lf 9150548930943806783542))) (node (node (node (lf 1220629) (lf 9372026976508780085344) (lf 1220629) (lf 1220629)) (lf 8634058124478159274122) (lf 2040053) (lf 1117010363385823260)) (node (node (lf 1318945) (lf 16442392656) (lf 1318945) (lf 1318945)) (lf 103367511432038939215151126) (lf 3244303) (lf 1144039658134208552)) (node (node (lf 130304007577765) (lf 101166076182564) (lf 130304007577765) (lf 130304007577765)) (lf 1585320401457315872) (lf 3440987) (lf 1026937269984591924)) (node (lf 9076626847213796245654) (lf 1062978719843958954) (lf 125353654517812) (lf 1008922871206674496)))) (node (node (node (node (lf 1204363) (lf 1144039658134208576) (lf 1204363) (lf 1204363)) (lf 69823350956087) (lf 132507192090855) (lf 963864884028997660)) (node (node (lf 1237141) (lf 134700107071508) (lf 1237141) (lf 1237141)) (lf 5302214727) (lf 16577781943) (lf 1080992560946429980)) (node (node (lf 55528088969251) (lf 828753600833699860) (lf 55528088969251) (lf 55528088969251)) (lf 122610245066955) (lf 3522857) (lf 981879282807078956)) (node (node (lf 12819243183) (lf 101166881570864) (lf 12819243183) (lf 12819243183)) (lf 15772442819) (lf 3391851) (lf 1035951066443415604))) (node (node (node (lf 614411) (lf 8412724220483030745172) (lf 614411) (lf 614411)) (lf 5033746499) (lf 9372026984762365821102) (lf 131948911951900)) (node (node (lf 18143888236557) (lf 134700912377888) (lf 18143888236557) (lf 18143888236557)) (lf 6107586579) (lf 1720444884563509310) (lf 4295393320)) (node (node (lf 100067236438178) (lf 720658409657204758) (lf 100067236438178) (lf 100067236438178)) (lf 53332690034775) (lf 3342661) (lf 9150638997438796218412)) (node (node (lf 11879694508) (lf 122058139484230) (lf 11879694508) (lf 11879694508)) (lf 16040911015) (lf 3408249) (lf 1117024657037197364))) (node (node (node (lf 1433759) (lf 8486529212276024311894) (lf 1433759) (lf 1433759)) (lf 99740291179273090748661770) (lf 1666396739890462770) (lf 139646432968732)) (node (node (lf 6375858207) (lf 134701986283568) (lf 6375858207) (lf 6375858207)) (lf 134155184283858) (lf 3482023) (lf 963886874261880872)) (node (node (lf 129204227498147) (lf 828753601639006240) (lf 129204227498147) (lf 129204227498147)) (lf 9371954918371161194702) (lf 3391829) (lf 128649974513716)) (node (lf 1499191) (lf 61030076604459) (lf 3489890311) (lf 9371981917422762115126))) (node (node (node (lf 10182836931262867980292) (lf 8855491123045232099428) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 42336231399437) (lf 8523817079) (lf 1035947767908483100)) (node (node (lf 1297089471455674396) (lf 828743704692031500) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 135254360342678) (lf 3277077) (lf 1144042956669141032)) (node (node (lf 1062946280693907596) (lf 855785095410728998) (lf 1062946280693907596) (lf 1062946280693907596)) (lf 123709958095008) (lf 3408225) (lf 1144030862041055284)) (node (lf 16644513974) (lf 15906726061) (lf 119856096297024) (lf 1035945568885194816)))) (node (node (node (node (lf 1597603) (lf 1080992560946430016) (lf 1597603) (lf 1597603)) (lf 12819292335) (lf 140203907735783) (lf 1053936877918584860)) (node (node (lf 1515669) (lf 1103469879702585366) (lf 1515669) (lf 1515669)) (lf 7449862223) (lf 25233924214) (lf 1144046255204073500)) (node (node (lf 55528088969221) (lf 101165002522644) (lf 55528088969221) (lf 55528088969221)) (lf 999920078253867210) (lf 3178801) (lf 1080958476085624876)) (node (node (lf 16040452267) (lf 104465953226814) (lf 16040452267) (lf 16040452267)) (lf 195719848542244) (lf 3285391) (lf 1144037459110920244))) (node (node (node (lf 1663115) (lf 8634112170965712289876) (lf 1663115) (lf 1663115)) (lf 55530505150531) (lf 62129856716849) (lf 1008906378532012060)) (node (node (lf 1946378253) (lf 1103503965234642976) (lf 1946378253) (lf 1946378253)) (lf 14295916691) (lf 140204243271902) (lf 131948911951912)) (node (node (lf 1035927981531652258) (lf 828759098526138390) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69825498701903) (lf 3260743) (lf 1035927976698888244)) (node (node (lf 3691421747) (lf 1071967774337515594) (lf 3691421747) (lf 3691421747)) (lf 16175128805) (lf 3506553) (lf 963870381587300406))) (node (node (node (lf 1204243) (lf 9372026971011221946454) (lf 1204243) (lf 1204243)) (lf 120410282221763) (lf 2007219) (lf 1026937269984591900)) (node (node (lf 14966595743) (lf 16443179096) (lf 14966595743) (lf 14966595743)) (lf 1761367) (lf 3178765) (lf 1080981565829988392)) (node (node (lf 1417261) (lf 909828290536620064) (lf 1417261) (lf 1417261)) (lf 9371954918370892693662) (lf 3359063) (lf 963882476215304244)) (node (lf 11437512784544503578646) (lf 1630361895557480490) (lf 4295196683) (lf 963882476215304256))) (node (node (node (lf 1237015) (lf 9150666053121420951658) (lf 1237015) (lf 1237015)) (lf 1495237412451287052) (lf 8523800679) (lf 1144034160575987740)) (node (node (lf 2617548835) (lf 828753600296828940) (lf 2617548835) (lf 2617548835)) (lf 66526426882133) (lf 3277079) (lf 954857684640104492)) (node (node (lf 3288719403) (lf 101166210482214) (lf 3288719403) (lf 3288719403)) (lf 6913040483) (lf 3514795) (lf 1035945568885194804)) (node (lf 12013887643) (lf 15906676941) (lf 963886874261880843) (lf 1008926169741606976)))) (node (node (node (node (lf 4630683653) (lf 8855491109851092566092) (lf 4630683653) (lf 4630683653)) (lf 17114325151) (lf 131407411994799) (lf 112155286732828)) (node (node (lf 50029725442067) (lf 134700241289238) (lf 50029725442067) (lf 50029725442067)) (lf 62128917192783) (lf 136905708437688) (lf 963864884028997672)) (node (node (lf 15302172834) (lf 81369229721620) (lf 15302172834) (lf 15302172834)) (lf 15101305051) (lf 3473717) (lf 8855401020266358947884)) (node (node (lf 1450033) (lf 999903583229689918) (lf 1450033) (lf 1450033)) (lf 1099008066820260004) (lf 3457393) (lf 1144039658134208564))) (node (node (node (lf 9887797121270128132100) (lf 9371999948313946046548) (lf 9887797121270128132100) (lf 9887797121270128132100)) (lf 11953868503918561476612) (lf 202317723467824) (lf 117653516058652)) (node (node (lf 1302559) (lf 134701180977188) (lf 1302559) (lf 1302559)) (lf 8043744303020015894674) (lf 1148553160883421374) (lf 117653516058664)) (node (node (lf 162730942472230) (lf 1071957876451164182) (lf 162730942472230) (lf 162730942472230)) (lf 123710025162959) (lf 3244363) (lf 1144014369366392884)) (node (node (lf 12282388643) (lf 122058139484248) (lf 12282388643) (lf 12282388643)) (lf 2040039) (lf 3416479) (lf 1144014369366474806))) (node (node (node (lf 10403111059) (lf 8855473106447699329120) (lf 10403111059) (lf 10403111059)) (lf 8043708269824413548682) (lf 1859795) (lf 1117009263874179100)) (node (node (lf 12819095703) (lf 16442392644) (lf 12819095703) (lf 12819095703)) (lf 48934106488855) (lf 3293453) (lf 1117015860944044072)) (node (node (lf 97318390292645) (lf 87966299488288) (lf 97318390292645) (lf 97318390292645)) (lf 53332690018337) (lf 3277145) (lf 1117004865827602484)) (node (lf 101717107859607) (lf 131407411765419) (lf 4295393287) (lf 1080976068271767616))) (node (node (node (lf 10256777044239291965446) (lf 134699570216972) (lf 10256777044239291965446) (lf 10256777044239291965446)) (lf 129756131049612) (lf 17114800375) (lf 1080987063388209180)) (node (node (lf 11476967587) (lf 101164465651724) (lf 11476967587) (lf 11476967587)) (lf 1549304248956297302) (lf 3244321) (lf 1026915279751774252)) (node (node (lf 3154468903) (lf 828759099868315690) (lf 3154468903) (lf 3154468903)) (lf 7181492323) (lf 3457381) (lf 1008926169741606964)) (node (lf 11946770586) (lf 62129856929895) (lf 4295295004) (lf 1026943867054456896))))) (node (node (node (node (node (lf 286739) (lf 1053967664244621376) (lf 286739) (lf 286739)) (lf 434205) (lf 62129856897103) (lf 94561490010140)) (node (node (lf 14429905047) (lf 1103472078591655956) (lf 14429905047) (lf 14429905047)) (lf 5436465223) (lf 17114783959) (lf 1144039658134208540)) (node (node (lf 15235080355) (lf 720657309608706068) (lf 15235080355) (lf 15235080355)) (lf 1558295504352788506) (lf 3408169) (lf 1144008871808237612)) (node (node (lf 7449600047) (lf 855785096081817648) (lf 7449600047) (lf 7449600047)) (lf 15772475619) (lf 3424615) (lf 1117012562409111604))) (node (node (node (lf 106507) (lf 9150548947436481200212) (lf 106507) (lf 106507)) (lf 4362477601) (lf 9372026984762366017742) (lf 125351036878876)) (node (node (lf 14698111123) (lf 1103472079396962336) (lf 14698111123) (lf 14698111123)) (lf 5839167571) (lf 2089087) (lf 1116987273641295912)) (node (node (lf 88859811084653856798556166) (lf 1071938082557263892) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 14832804045) (lf 3350935) (lf 9150611975841031946284)) (node (node (lf 62126769446953) (lf 111063023042630) (lf 62126769446953) (lf 62126769446953)) (lf 13208400242012121219110) (lf 3506547) (lf 1080992560946430004))) (node (node (node (lf 1302667) (lf 8855446079352376918102) (lf 1302667) (lf 1302667)) (lf 1663051) (lf 811091) (lf 128649974513692)) (node (node (lf 4228112411) (lf 134701583630378) (lf 4228112411) (lf 4228112411)) (lf 1531272257522516036) (lf 3318163) (lf 139646432968744)) (node (node (lf 10994736874783047434250) (lf 828753601236353050) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 140202699612375) (lf 3211601) (lf 123151745286196)) (node (node (lf 3557187605) (lf 122052099571780) (lf 3557187605) (lf 3557187605)) (lf 136355549855972) (lf 3473791) (lf 9150593966940080570422))) (node (node (node (lf 46731190509587) (lf 8634112179761805312100) (lf 46731190509587) (lf 46731190509587)) (lf 1679437) (lf 2007269) (lf 1144031961552699420)) (node (node (lf 53330676293663) (lf 134705073340496) (lf 53330676293663) (lf 53330676293663)) (lf 135254830145746) (lf 3260687) (lf 1053968763756265512)) (node (node (lf 130303739076749) (lf 101166076264484) (lf 130303739076749) (lf 130303739076749)) (lf 1585320401054597152) (lf 3473755) (lf 1053958868151468084)) (node (lf 9076653869361651826838) (lf 16175177963) (lf 126450682724363) (lf 1026937269984591936)))) (node (node (node (node (lf 1335435) (lf 1080990361923141696) (lf 1335435) (lf 1335435)) (lf 69823350956063) (lf 140203907735787) (lf 981879282806915100)) (node (node (lf 1319063) (lf 134700107087892) (lf 1319063) (lf 1319063)) (lf 6375989323) (lf 16577650871) (lf 1117021358502264860)) (node (node (lf 29140078370853) (lf 747678907372978196) (lf 29140078370853) (lf 29140078370853)) (lf 122610245066907) (lf 3195179) (lf 1008900880973955116)) (node (node (lf 16040468655) (lf 101166881636400) (lf 16040468655) (lf 16040468655)) (lf 15772442787) (lf 3441003) (lf 1053965465221333044))) (node (node (node (lf 1155211) (lf 8855446078252865290324) (lf 1155211) (lf 1155211)) (lf 14161633475) (lf 9372026984762097385646) (lf 136347495333916)) (node (node (lf 2214830107) (lf 134700912394272) (lf 2214830107) (lf 2214830107)) (lf 14430150867) (lf 140204310388959) (lf 117653515960360)) (node (node (lf 126455515504802) (lf 8191075027137100775446) (lf 126455515504802) (lf 126455515504802)) (lf 69825498701915) (lf 3162439) (lf 100059853537332)) (node (node (lf 16107577518) (lf 130854232637510) (lf 16107577518) (lf 16107577518)) (lf 131407143526567) (lf 3424633) (lf 1144046255204073524))) (node (node (node (lf 1695903) (lf 9150611998930776129622) (lf 1695903) (lf 1695903)) (lf 113813212455107) (lf 2023669) (lf 963886874261880860)) (node (node (lf 10805829787) (lf 16443179076) (lf 10805829787) (lf 10805829787)) (lf 134154714497172) (lf 3514795) (lf 1008922871206674472)) (node (node (lf 15772000427) (lf 828759099197227040) (lf 15772000427) (lf 15772000427)) (lf 8265145767599913156766) (lf 3424597) (lf 131948912050228)) (node (lf 34638307680279) (lf 1630363545429098570) (lf 3489890315) (lf 9371999931821271629878))) (node (node (node (lf 10182981046450943836164) (lf 9371999957110039068772) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 44535388872717) (lf 8121147495) (lf 1053962166686400540)) (node (node (lf 15100813471) (lf 666609715228344332) (lf 15100813471) (lf 15100813471)) (lf 135254830145686) (lf 3162391) (lf 1144046255204073512)) (node (node (lf 1062944631225090188) (lf 101166210383910) (lf 1062944631225090188) (lf 1062944631225090188)) (lf 15101313184) (lf 3440993) (lf 981902372551442484)) (node (lf 12819259563) (lf 16175177957) (lf 125353654517824) (lf 1080981565829988416)))) (node (node (node (node (lf 106663500726410) (lf 1144050653250650176) (lf 106663500726410) (lf 106663500726410)) (lf 12819292319) (lf 140203907735759) (lf 1080958476085461020)) (node (node (lf 1515681) (lf 1103472078725873686) (lf 1515681) (lf 1515681)) (lf 14966972619) (lf 206716307161176) (lf 1144050653250650140)) (node (node (lf 55528894341157) (lf 101165002588180) (lf 55528894341157) (lf 55528894341157)) (lf 999920078253867162) (lf 3211569) (lf 1116987273641459756)) (node (node (lf 12819226791) (lf 104465953243198) (lf 12819226791) (lf 12819226791)) (lf 1603336999258325028) (lf 3375473) (lf 1035953265466703924))) (node (node (node (lf 1155085) (lf 8855473099850629562452) (lf 1155085) (lf 1155085)) (lf 55531042021443) (lf 202317723713616) (lf 1026920777309929500)) (node (node (lf 18143888187405) (lf 134702523777060) (lf 18143888187405) (lf 18143888187405)) (lf 14698602707) (lf 140204243271870) (lf 136347495333928)) (node (node (lf 26940786663461) (lf 855785094336987158) (lf 26940786663461) (lf 26940786663461)) (lf 69825364451415) (lf 3293511) (lf 1053942375476805684)) (node (node (lf 3691405347) (lf 12348751952) (lf 3691405347) (lf 3691405347)) (lf 1892581) (lf 3539321) (lf 1008906378532094006))) (node (node (node (lf 1543675923) (lf 8855464095949909688410) (lf 1543675923) (lf 1543675923)) (lf 129206375243971) (lf 2023651) (lf 1035944469373550620)) (node (node (lf 10671579287) (lf 134706147819630) (lf 10671579287) (lf 10671579287)) (lf 48934106587207) (lf 3195149) (lf 1117010363385823272)) (node (node (lf 3020251173) (lf 101165807894560) (lf 3020251173) (lf 3020251173)) (lf 9371950412022486253726) (lf 3424599) (lf 981896874993221684)) (node (lf 11437512780695877238806) (lf 13355938164155175485482) (lf 9328656412) (lf 981896874993221696))) (node (node (node (lf 47832446984211) (lf 9372026982006338224234) (lf 47832446984211) (lf 47832446984211)) (lf 121509793849485) (lf 8523800663) (lf 1026943867054456860)) (node (node (lf 2885984291) (lf 855785093665898508) (lf 2885984291) (lf 2885984291)) (lf 66526963769431) (lf 3326231) (lf 963864884029063212)) (node (node (lf 3288719399) (lf 101166210547750) (lf 3288719399) (lf 3288719399)) (lf 7181475939) (lf 3375461) (lf 1080981565829988404)) (node (lf 12752142506) (lf 15906676909) (lf 1117009265149542484) (lf 1026940568519524416)))) (node (node (node (node (lf 4630814725) (lf 9372026965513663807564) (lf 4630814725) (lf 4630814725)) (lf 140200551833775) (lf 140203773485263) (lf 116553870114844)) (node (node (lf 10404098780955983101962) (lf 134700241305622) (lf 10404098780955983101962) (lf 10404098780955983101962)) (lf 62128917192781) (lf 2007277) (lf 1008900880973791272)) (node (node (lf 15302230181) (lf 81369229738004) (lf 15302230181) (lf 15302230181)) (lf 14832853205) (lf 3359031) (lf 8412724198492798189612)) (node (node (lf 35737416622121) (lf 12348604484) (lf 35737416622121) (lf 35737416622121)) (lf 1892455) (lf 3482023) (lf 1053968763756265524))) (node (node (node (lf 11543879818) (lf 9150666041026793046100) (lf 11543879818) (lf 11543879818)) (lf 11953940561512599404548) (lf 16175194289) (lf 119852807749660)) (node (node (lf 2214846487) (lf 134702523793446) (lf 2214846487) (lf 2214846487)) (lf 48933972369477) (lf 3195139) (lf 123151745286184)) (node (node (lf 162730942472228) (lf 82469278318614) (lf 162730942472228) (lf 162730942472228)) (lf 140202833862871) (lf 3391821) (lf 112155286831156)) (node (node (lf 12282388627) (lf 130854232637528) (lf 12282388627) (lf 12282388627)) (lf 16712081637) (lf 3359103) (lf 9150539923744552026166))) (node (node (node (lf 12013756563) (lf 9371981940512506298464) (lf 12013756563) (lf 12013756563)) (lf 8634004080183119200394) (lf 1859763) (lf 1144030862041055260)) (node (node (lf 14966579351) (lf 16442327110) (lf 14966579351) (lf 14966579351)) (lf 47834326425623) (lf 3326221) (lf 1035953265466703912)) (node (node (lf 97318390292621) (lf 87966836359200) (lf 97318390292621) (lf 97318390292621)) (lf 53332689952801) (lf 3342681) (lf 963886874261880884)) (node (lf 7010591510958326464662) (lf 1071986469458690250) (lf 4295393291) (lf 1117004865827602496))) (node (node (node (lf 84023517546408279781031942) (lf 134699570298892) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 1062970472097464460) (lf 16712130791) (lf 1117015860944044060)) (node (node (lf 12013838499) (lf 675621313334919188) (lf 12013838499) (lf 12013838499)) (lf 1794139) (lf 3277089) (lf 1035922479140732972)) (node (node (lf 4228243499) (lf 101166478835754) (lf 4228243499) (lf 4228243499)) (lf 15504023779) (lf 3506533) (lf 1026940568519524404)) (node (lf 532533) (lf 69826572574827) (lf 117653515862044) (lf 1035951066443415616))))) (node (node (node (node (node (lf 548883) (lf 1080989262411497536) (lf 548883) (lf 548883)) (lf 368669) (lf 69826438324327) (lf 94562295316508)) (node (node (lf 118209782145171) (lf 1103473178103300116) (lf 118209782145171) (lf 118209782145171)) (lf 6376005711) (lf 17114783927) (lf 1080990361923141660)) (node (node (lf 8338730055520019054755) (lf 8191075026037589147668) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 121510733439179) (lf 3424553) (lf 918828887084367916)) (node (node (lf 11879702699) (lf 101166881488944) (lf 11879702699) (lf 11879702699)) (lf 15504007363) (lf 3457383) (lf 1144034160575987764))) (node (node (node (lf 221195) (lf 9371909876321398472788) (lf 221195) (lf 221195)) (lf 4765294659) (lf 9372026984762366017710) (lf 126450682724380)) (node (node (lf 981871590588432522) (lf 1103475377931894816) (lf 981871590588432522) (lf 981871590588432522)) (lf 6107603027) (lf 1720444884563640414) (lf 1144008871808172072)) (node (node (lf 88859811120685952352403462) (lf 828750302432985110) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1008927827197329612) (lf 3547567) (lf 9371972904725949218860)) (node (node (lf 11215908654132681343016) (lf 12348686406) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 13208400238163494748198) (lf 3252619) (lf 1117021358502264884))) (node (node (node (lf 1433739) (lf 9150593984532266614870) (lf 1433739) (lf 1433739)) (lf 58829979623499) (lf 811059) (lf 131948912050204)) (node (node (lf 4228112407) (lf 1103512761998884906) (lf 4228112407) (lf 4228112407)) (lf 1531272257522515988) (lf 3326211) (lf 1008918473160097832)) (node (node (lf 11745468587) (lf 747682205907861530) (lf 11745468587) (lf 11745468587)) (lf 140202699579599) (lf 3244369) (lf 125351036977204)) (node (node (lf 3557072917) (lf 122052099637316) (lf 3557072917) (lf 3557072917)) (lf 1925227) (lf 3506559) (lf 8855464076158700388406))) (node (node (node (lf 46731190509573) (lf 8855473108646722584676) (lf 46731190509573) (lf 46731190509573)) (lf 44535388921925) (lf 2007253) (lf 1008926169741606940)) (node (node (lf 53330676293661) (lf 134705073340504) (lf 53330676293661) (lf 53330676293661)) (lf 122060220809366) (lf 3293455) (lf 1080990361923141672)) (node (node (lf 792728653582860428) (lf 828755801064947750) (lf 792728653582860428) (lf 792728653582860428)) (lf 15101313244) (lf 3490139) (lf 1080980466318344244)) (node (lf 9076653868811560468630) (lf 15906726117) (lf 136348770959412) (lf 1008923970718318656)))) (node (node (node (node (lf 1335443) (lf 1117019159478976576) (lf 1335443) (lf 1335443)) (lf 69823216672815) (lf 132507192090831) (lf 1008900880973791260)) (node (node (lf 1515671) (lf 134700107169812) (lf 1515671) (lf 1515671)) (lf 6375989319) (lf 2039929) (lf 1144042956669141020)) (node (node (lf 55528357437477) (lf 765693305882492948) (lf 55528357437477) (lf 55528357437477)) (lf 122610245001371) (lf 3244331) (lf 1026915279751872556)) (node (node (lf 11745452199) (lf 999900284157935664) (lf 11745452199) (lf 11745452199)) (lf 1876069) (lf 3457387) (lf 1080987063388209204))) (node (node (node (lf 1269899) (lf 9371954912317672259668) (lf 1269899) (lf 1269899)) (lf 15235375299) (lf 9372022478413690945710) (lf 139646432870428)) (node (node (lf 15944730714125) (lf 134700912476192) (lf 15944730714125) (lf 15944730714125)) (lf 14698586323) (lf 140204310388927) (lf 123151745187880)) (node (node (lf 126456052375714) (lf 828753600967917590) (lf 126456052375714) (lf 126456052375714)) (lf 69825498701911) (lf 3211591) (lf 963870381587218484)) (node (node (lf 16107577516) (lf 111063023091786) (lf 16107577516) (lf 16107577516)) (lf 135805726941351) (lf 3449251) (lf 1144050653250650164))) (node (node (node (lf 1695919) (lf 8855491115348650704982) (lf 1695919) (lf 1695919)) (lf 120410416455883) (lf 2007267) (lf 981901273039798300)) (node (node (lf 10805829783) (lf 16443179078) (lf 10805829783) (lf 10805829783)) (lf 1098999269653364884) (lf 3547567) (lf 1117009263874179112)) (node (node (lf 15771984035) (lf 855785095008075808) (lf 15771984035) (lf 15771984035)) (lf 9371954918371161194654) (lf 3473749) (lf 136347495432244)) (node (lf 34638307581975) (lf 1630363545429098538) (lf 9328558108) (lf 9150666024534118629430))) (node (node (node (lf 14295408787) (lf 9372026978707803340900) (lf 14295408787) (lf 14295408787)) (lf 1495239061920104516) (lf 8121147479) (lf 1080983764853276700)) (node (node (lf 15033704606) (lf 828747003226963980) (lf 15033704606) (lf 15033704606)) (lf 1108007568553951382) (lf 3211543) (lf 94562295382060)) (node (node (lf 1062946280693858444) (lf 101166210400294) (lf 1062946280693858444) (lf 1062946280693858444)) (lf 15101296800) (lf 3473761) (lf 1008923970718318644)) (node (lf 12819259547) (lf 16175177933) (lf 126450682822667) (lf 1117010363385823296)))) (node (node (node (node (lf 1409392645) (lf 8855446073854818779212) (lf 1409392645) (lf 1409392645)) (lf 17114325175) (lf 140203907735727) (lf 100059182432284)) (node (node (lf 101165808402580) (lf 1103473178237517846) (lf 101165808402580) (lf 101165808402580)) (lf 16040714443) (lf 25233924184) (lf 94561490010152)) (node (node (lf 125905692565667) (lf 999900282278887444) (lf 125905692565667) (lf 125905692565667)) (lf 999920078253801626) (lf 3244337) (lf 1144008871808335916)) (node (node (lf 16040452263) (lf 104465953325118) (lf 16040452263) (lf 16040452263)) (lf 1603336999258325028) (lf 3408241) (lf 1080989262411497524))) (node (node (node (lf 9887652997285959254020) (lf 9371981933915436531796) (lf 9887652997285959254020) (lf 9887652997285959254020)) (lf 55531042086981) (lf 202317723713584) (lf 112155286831132)) (node (node (lf 2214830101) (lf 134701180829732) (lf 2214830101) (lf 2214830101)) (lf 14430134467) (lf 140204243140798) (lf 139646432870440)) (node (node (lf 1333091880732508196) (lf 101165136740374) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 123710025195735) (lf 3342663) (lf 1080963973643681844)) (node (node (lf 3691405331) (lf 122058139484240) (lf 3691405331) (lf 3691405331)) (lf 16712081639) (lf 3187075) (lf 1080963973643763766))) (node (node (node (lf 1812127763) (lf 8855491117547673960538) (lf 1812127763) (lf 1812127763)) (lf 129207314784459) (lf 2023635) (lf 1053958868151468060)) (node (node (lf 12819095707) (lf 134702925807678) (lf 12819095707) (lf 12819095707)) (lf 52232775721031) (lf 3244301) (lf 1117012562409111592)) (node (node (lf 3020251149) (lf 999900283084193824) (lf 3020251149) (lf 3020251149)) (lf 1843297) (lf 3490135) (lf 1008918473160097844)) (node (lf 101717107957927) (lf 131407546245323) (lf 123151744991239) (lf 1008918473160097856))) (node (node (node (lf 10256632915856606773254) (lf 1103464381473275916) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 129757137707210) (lf 8523800631) (lf 1035951066443415580)) (node (node (lf 2886000675) (lf 101164465553420) (lf 2886000675) (lf 2886000675)) (lf 66526963769429) (lf 3244315) (lf 981879282806980652)) (node (node (lf 4228259887) (lf 999900283486847014) (lf 4228259887) (lf 4228259887)) (lf 6778806339) (lf 3391845) (lf 1117010363385823284)) (node (lf 12752142490) (lf 15906480301) (lf 94560953106460) (lf 1117012562409111616)))) (node (node (node (node (lf 188423) (lf 8265105231896812109908) (lf 188423) (lf 188423)) (lf 140200551833759) (lf 140203773485231) (lf 117653515960348)) (node (node (lf 10404368998033136959498) (lf 134700241387542) (lf 10404368998033136959498) (lf 10404368998033136959498)) (lf 1513262256791076940) (lf 2007261) (lf 1026915279751708712)) (node (node (lf 56628540153895) (lf 909808493958610964) (lf 56628540153895) (lf 56628540153895)) (lf 14832853197) (lf 3424567) (lf 8855446056262632734764)) (node (node (lf 35737416605737) (lf 111063023042628) (lf 35737416605737) (lf 35737416605737)) (lf 61029808365639) (lf 3359091) (lf 1080990361923141684))) (node (node (node (lf 13691363466) (lf 9372026969911710318676) (lf 13691363466) (lf 13691363466)) (lf 12027664488512300269574) (lf 132507124990128) (lf 123151745286172)) (node (node (lf 4228128799) (lf 134701315047462) (lf 4228128799) (lf 4228128799)) (lf 48933972369429) (lf 3227907) (lf 125351036977192)) (node (node (lf 1400875) (lf 999881586957221910) (lf 1400875) (lf 1400875)) (lf 123710025162911) (lf 3457357) (lf 116553870213172)) (node (node (lf 1466531) (lf 1071978769453793374) (lf 1466531) (lf 1466531)) (lf 1974501) (lf 3383707) (lf 8486466144289054965814))) (node (node (node (lf 14161240211) (lf 8855491120846208843872) (lf 14161240211) (lf 14161240211)) (lf 8634058124478226456714) (lf 1728691) (lf 981902372551442460)) (node (node (lf 14966841503) (lf 16442392646) (lf 14966841503) (lf 14966841503)) (lf 52232641372183) (lf 3162383) (lf 1080989262411497512)) (node (node (lf 95119232770189) (lf 999887084515262496) (lf 95119232770189) (lf 95119232770189)) (lf 53332287299617) (lf 3359067) (lf 981901273039798324)) (node (lf 9076653869361651925158) (lf 1071986469458690218) (lf 9328656436) (lf 1144026463994478656))) (node (node (node (lf 10671546515) (lf 134699570364428) (lf 10671546515) (lf 10671546515)) (lf 129757137707148) (lf 16712130775) (lf 1144037459110920220)) (node (node (lf 15235063971) (lf 828747003763834900) (lf 15235063971) (lf 15235063971)) (lf 1558297154224275530) (lf 3211559) (lf 1053936877918650412)) (node (node (lf 7449468971) (lf 101166478917674) (lf 7449468971) (lf 7449468971)) (lf 15772459235) (lf 3539301) (lf 1035947767908483124)) (node (lf 532525) (lf 62129856929871) (lf 119852807553052) (lf 1080987063388209216))))))
set_option maxRecDepth 524288 in
private def p17827 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x2abe2a58577072211141624aad855e0b3a555c46509452aa624682ee954f0ab41664aa5865e0bd41b14aa38a9a0b12550c58707a52a7e0a681fa953b0ff41e84a9b86fe0f7254cc45309452a5e18f825706252a5617b8a129527123404282e886070cb41814a918b661252505ca0b0ac52a3e2d5849487030e0c1c08014951b0abc1894a8b83520142544c44d09452a1e20b8050950b16b44e64a8385e61252540c14d07bd17be0a681f48bcb17940fe85ee804b00ac012827094ff00ac0148a7294fb0f4c53dc49114f316b42c64271853a09c253bca4714eb158c2d6849494e70dd41e94305854e0c12538c485097529be18f8318944f289c1d249df93be097a276c4d50a5d134e00b801f006e027427684d2806f02d401b430d861a20b203bc0c7039e01da26dc17b01ee136a01dc01904da00ea2d7c3e70b5d295e1c68a5694db0c94535c467094529a619e8366828b00a40be814494cf10542594a65854e0bfa531c485067a12da530c3e907c5103e20783e094bf0f9452ec40d07c1296e1f784a294b30884525c1b903f516de06f85b6947310b4215838507c5278615685228b7f0d7c14f45bb844e08fa2dcc40f00a112c614c84b08b6f06644f045af86fe0f8a2d3c3e507c512c6258859e8b4b09b401c40eb86be03aa260c9e70981168e23184a28b3f0664216406d858601b2275c4eb098105960b284a28b3b1214259459387d2128a2c7c4b10332088226dc03709b6050a281c485067a12ca0f2c57106c107760ee845903c90906281824080fb060403e4585804628e204ec0bd1495009e013809c82470084091403b804a00ea0a1c0290285027e013809e8487008c12142418046090201bc025006d092e015824a847f008c11f41278042049a092c021024901e600f807880f7007c03d4077803e01da124c02b049100e6012803884df0a7413745798b5e168a2b9c5af0b0915562d785548a3f16bc28f45078b5e141a29ec5af0af1149e2dd853c897f169c25f44e98b4e13a226fc5b709bd142e293850a8ae315cc2b845678ae6159a2abc5730aad15462b985508a8315cc2a045878b3a163a2c0c59d0b0d14fe2ce853e8af716742bd44c78b7e131a2aec5bf0b011496292855c8a571494295455b8b26156a27ec59309f912f62dc84bc8897169422544c78b3e112a004c4c7001113062608008897f12fc00444bd897a0022512c0211449096e019825a84bb00cc12e4261806609820a8c03102a100fe016803e808300b4020439b88ca0e6a168c46705a10b3623382cc8597119c16542cf88ce0b3a24dc463093520b6017882c814f00bc0534a578716005252ac3f702d114560bb8223034d143628a850c94a70fdc13b4a5181a60d52527c35106a60ad418c4a4d87d605aa525c05500ed292608889da9463065c5184a3b81f2046a272c08305d5051651d81448087139402144eb8b2613aa074c22301d128c61d5812c944f16842c14a2582f6289a29cc5b90a711bb6018818700a1097e019825e8dd3010c518807884c700cc13146e78dce1ba420386ec80fb03140138057039e01f226fc4df008516862dd85a1089513de27884f68ad300240218a25097914462b485108a53169c29445378a4a14da270c4e10085291e154832b06010506014814089b714442b484da948b05840d545098b3a1422266c4cd0aa1290e4f88362948317042b0c5bb0ac116b62d785ac89cf139c021454b8b76152a51fc475065e12aa2dec5bf0b7a285a51ec1431477010c512850c947303dc1d081268a03169c280407d803e010c518807c89ab16e426a4a37872628ae2258a2b0ae913fe27f8a358b721432271c4e3008514d6021824109c614c62d385308a07140c2b4853494670a541aa45158b721452261c4c3008513c62d384f0946313c42d384e28987130c2724a2f880e1bf201ec02d007913b62db84ec89e7044442144c3898613cc03b4a2d876a046a296c5b70a5928962dc84e089f303a40218a2509f128ae2df859e93c700cc4f14a298b82162e2dd858a898b140c02184c509cd289e07b81228a27069c0218513144b16dc26f4a23832a288607c812c8b37171421b84cb8996166a50fc46b09a212a24e8c46b13a1287623584928a47119c19282ca899f133c2914a1b8206041423044cd899a16ca268c4d10b7928662368490942f11ac25545198b761462268c4d10b52125250ac04f06a5284e23584949423069421b4a0f93ca0052506c363054a15b4505c54d058d28260d28722940f11dc255451d8b7e1472502c1fd0df5280e15382c694030c7c25145a38b46112a2a6c5af0a9927fe23d84b48abf16fc2af49fd8abe16fc2d444c98992147c0e949fb8896158c2d785a28aa716fc2a949f9894e10d44fbc5bd0b7e16524fac49113e70d844f8c5ad0b5e15b24f7c477041607424f6c2a5058927ae07e80fb03f527a60fb81fb006203ec0c8815093cf164c27949e581fa03fc23049e3852a098a4f0c29900a1277e191827e93bb118c23d849a869f06b402580ee85db063421642e785da115c173434b869e01341a549db89260e4c4ecc5ab0aef16ec2bb49d787ee275619184a293a7091c18249d1892612a42d489cf8b7e16f2416c05f014d208e411882d05e62112411c2f505ee208a4e6c47109290ace15882b3002904ce080818f0265272e19582a905fd) (ReplayFast.packedGroup 6 0x2e5c100862d03e6185a5d2c745028a2d320f9c20b03a503362d18275165605ba020c95d04c60044117822d027e02640f980a7019a01040ae815b13be0e6c1e18ba5073609fc24f84610c8a11a40fe82050c9219042fd837514912e960088071045e08b4122827f093e11842348ba706060804310861d0c462e943164ba78eca1e043c687a7174b0c140a28a749743081431f4041829201040b783bf0235256619680e704162562550c0e712bd0c0e5d0873e808325741318011014e03340f88099045e04fc122815f04ea01045508b8906d6191410281fd171a18f432586410aca0c0a5d1c9fd09252a8609f8b7516fe2e841008621154218925d0c7430e8e2a86182856586ea2a842b24b9f88a607da5cec297087d27c61b289f1092d2ad655a83d2906f0fec41b43d586f6101c1ea495d92ba0c7c18a8b9b88a2128a5ccc62b04021d32565c5c5095129f63a3874f0e820dd42378a7c95931d1430c8741159202dc5654b978c5e08043a84b958b5a28725c9c69100d220f25c8c40315e12e3e5c58b8d840a07f431f4b8b8c4608043a24b89951212da5c3c2050cc52e1653c8a189707081432b4917830e06b2489ca8f0a96162c162844507a5240e489890306ba245a5c0c747040218925bfcb7d040a07f431c4b7d8c3a080439f4b758c5208043a544b9897212dc2418b5096e711ec25b442f887e064c1d9842e95472a8c2c6495d849e25724e2c2050cf122ce5ba835906be22ca322c1fd040a19124aec033028e028c028442b832610aa4adc43f03262dca0a2c14506b20d7c4ae82c3120d05160a289c506b6256a5bdc46b08e21cea5bcc2f705e21dda5bbc0cd01dd2dd6458835d11cd2dce1dc842e96e307ac4694b4d8e9e1d2c3a3875114260dd453c83d2828b0b0c491835b120903160628144849308a41244b4b87d62d2a56cc3fd15b12c5e2338b16804f015c0134037802e00da0bec17d028116160bf858483af040c0eb4a9b81b22d32288c0d90a21163e06f858e813b007c04e44f787ce2a6a1d4c3a909ed0c3606c830c96df0c5422f81fa96db0a640c9805096d70a741b04b6988b207d25b3c58d16cb16b424941df8372077a5b1c11107252d862378b5f94ea272a5aec10f15a52d6e0c481308a0b15dc2824b59801e046a0ebc1d7025d2d5e07c812e96ab10ec571849696a7117c0f14243844e090a5a8c29703260f6c214412781ee049a1a2c485056a0d141724397846e0e5a5a7c321059d27a60fd815b13d10a861af82a089a311ac2684b4d852a0c3c1a8442781b60882212c425009e109a5a5c14d02d12d2620184a90b86147c2b981d1088e0e92567c37315a6100c56744f788aa113c22d8a1b031204b204fc4f7013d2c6e23683731636124a284c509092504961d08124968f0fcc23289d489a313442534511861e029a08cc1190735139e0a0851109cd2a4606482df00f11336152846f099a124213ec31f04f9155e17085571521296e1918a5a968b100c1058af0968711641774b4188de1252266c4cd058916f62de8a1c967f0fc4251451b8922142626385a8800314cc29889e709c6000403c41398a36142409c4b3d83de118259dc46b094d2ce612b83dc966f0c742514b3586e60e42598c1b316612cce1e181ac96630dcc569847914552cbe1e0811a965b26ac1d089be8b8f12ac0f2c1e50b8d2cae1de811a94030fdc500410788b6117c0834b29837207da092c183024909261418267049208ec29dc5290a752c9e24384b4964b286c0954b23845e1182093c17b024d2c861ec8460963f1edc0fe873687b30a5c1ec822f04b92c762c38564963716ac2bb83908827104c58cc48309652c5e156848d08c12c561ba8390962703440c84ad9865a2b642228443079a28a42534ad9865a2b645874b118a8215f255bcab707992c3e19682fe92f30fec1bd83cc92cf259c4b883cb12f12c3629e85988bcf154c17145d98bce01a42ec4b0b845615a2582c323160916d61f285b4961315441624b07848e272a47fc485069923ae1fc84a88157240c47f80ab11d52c161f78afc801b00b4018800d023605b2581c02d006205ac0b383f514b92c06250816a95ff12241754afd806600b413e4afb86ea0e4a52ec00d023516d6019803114b9074e23881d2899313242e141d383a6125426785b495f30cb41804af7899a0b1a57ac5790b852bce23f849a938f063c080812c92bf272c17a832b0ac215ac1b144e7805205cc273495d92ba0d641af895e92bb271c1ae895c95e311cc2544aef81a20142576c0d300a116f62de85a895d70a9c1804ae993b2124a1cbc375072d2b9e0c88051005e07ea572c43715c7132c2d84ae194820c02036c01b00d90646018819100a11ba600f86e8804f030c01384f700f10e1e1c3850d891611820d3c173034e14340a0404187360fcc1fa804095bf035402d808895bb0f3c1048adb827e07d256cc5670b8e15942c383fd079a11042534ad7837207d256ac403086d28361788a0c95a70dcc1c94ad1854a0bc41634acf874a2b362ae857495930a945644a3786e628da565c2f1065e28fc1b185710b8d2b261788a3f058e15342e14ac78642128a562c32105952b0e1578522958306441104abf855e0b2a55ec3e509452aee14c842c95730fd42514ab787222ad629e858c95670fac2514ab1865a0d8a556c31d1559)) (q (ReplayFast.packedGroup 6 0x2862340c7870c5e1e4c15382f714160f4c220868087a311944ea83d08ce31a1c102868d0ce2275433e46878f4e1ea44ea87908cdf11943488783040a1e3c349866f07aa0ed4343478393aa1e0a348c6910f55257e5ca85c28f4b0bdc3c0478f8f4a275442f43d588e6101c1ea85ff0b0e082456545ff854e0dec23983d50b1a16442bc8567036217fc18247838f5a1e3c1b587828ecf16b4509467b83c212ee06a805b80b6029a1e8c3b50ecd074e232824513aa191433d820503fa2e345bf86490c7a0a9c1e881d3097629c42348487090618ec3188643139606cc1bd89fa83a70bdc10482170c6206cc23881d3092a16ac2b083051396009a1e8c2f7027e09141fc895f07a1112622482c68cf719144ad8b7f08ca27540a48147027e09145cc8a7b0c42188c17b867b090a121c30f8617139627f44e6467b827e091453e84bb042e185c4e685ab0b1625e41e9867b0c4d29f6232813f048a0fe414b8b5107a2098c1be858d045a16b423089cd0372185a53dc2010e8a1d0c17b8a0b12f20f441e9874907f219ee1b8867a94170a9c2c685910a9a159c58c467b89060ec425d8217025512e6181804112ba091425c867a938b08140fe864892b718b4100874e90af2e7c5cc476b844207da33dc13f0cf61a5619183668d2308143484681892216ac2a58561163119ee3b588570cf6081432ec65d0ca119ee34082050cfe19f4554867a8d031a04102867105ee1a5456c8a7d0d091a563398a9d08d629ea338c67115b21a52340c2050d262a8434048579706215c4e248758b56124a42bc2050cda1a3c1b5868c8f4b21d442b8b4d10e62a2415382f714151dae4ad87a50ebe193e327876a8f4b1e943c987910f1e2aa654e846b16cd1e963d287a905ee2e845c28aa90c5d2e863be8ad90f352e161ba83d30b1a16442d6854d0ace284c248878708862c6618280b1058d1ea63c28ad90f5d1e963c187ad0f2e15962b28a8889731ea419184a30972113410d87a5096529f61ba83d312bf16342d684968f532dfc4af86450972085c12287a9096611a4242820503fa18c431d863d0c8206cc15283750896159c4e58b8c92bf191409f824517162dfc3d48b19096612145bc8a7d040218ac316862710ab2e144bc47a98972086c3d2c29703211e7657b8b968f1b08242ffc09903ed0c0e4ae830308c6010412284a306460f0409f864517420eec2ff8af68f03081433f47678f1a1e943d487650f021e741968a89148219a62398403094d193e3b38ad90ec117fe33485ff040a257c3274669906a0f44102858d0cea180429e837516c517fe42a8a9d15b21634102853d0cd217fc3358ba382222b4a42acaa110aa219c5448b1d07a92a861ba83d3040a1644550866e90732b4c21b8135074920ce419883897432e2c5cb8b9915522b645bac2010e8519163228b74962708145894b9f840a07f43234833880620ca5a6c68b00d220e2589c1fd0c792bde10281fd0c952aa63108ad90c551976327865d12bf2b6432c483587fa101c42d47e587fa101c41a442f87fa101c3cf430388c611ec259829704c608b4117895e8083257409f824500820a5c2178323087e056c1e1830315520efc32281fd171a2c4c5948af70fc92ca61ba83d3040a16345ca864895ef202432087f505ee2bdc50e4b13840a192a57bc2a700d22bda55ac491054e2e7a554c95b077e29d45bf8ba715521df43cd836b0f312aa61ba83d3172e08042c886211543159c544c2a7161d29d63a1873f0e8a1d3c1b5875092b71d943c0878d0f4e1ea41b5c2a7161e11ac5d14303827e299c2098455090a121c4e3839b12b607ac1b58b7517160c0c10086210bf2187c31386170656047c4bb43038c3202b4181495b974219124acc47b14cd10be14b842f087d033610081f30c4218b40668304920f0dd455a839085732a2453341f38f0e18bc3bc8aa10f5d021e15c80871551038655785aa819b11ac53a404192ba00cc1228263045e0104066815d02b62a2c4ef839b07860384483821b042a07ca483c24503ee2ca422c84b703e719140fe895881c3098c0088071027e0914070821b042a2c4c48340e184c60044038822d027e00cc12281f7165206c422c84b701c2038c4ad8b4c81c3038403981f2974307f45d08b8906ea0f4c10285910c7a18ec2b389ca97130814320495f88f6257a217c15d04fd0336020895d04c608bc11680cd08ca10fc217895f08b212bc0fb40cd8292046c066495f88c207b425b495b828e014458980cf168607da481c21b17110dae5c5895b0e861d3c4af8740819b09144ae8263045a00440388041029203340b782750066051c028836b120525664ac81b3174b0814318490796ea241c5d382010c4218b431786170c3a05160a282a7139a2e7e4fe8b0e92b32e345bf82050c7a19243258641054e11ac1ba89fb161d241e3a186190e8a1d44181832d015a02c448347358f0218a43a5878d0e6a25643d4436b86d6128c5898b9e920704fc48180e31626033c0fb8b8908b20bbc5a68b8d03fa081431e864912be18ea5a6cb8b16fe2de45a6895b84021884316895f0c3d240e48180e10436256a542c32d0b79240e09f807301b607dc5948b89036207ac0f98b7f0c8a07f45c6814512060dd41e982050b1a1924542863092071904034890283e72dfc5d281f3028a2e9e100862283e7) (ReplayFast.packedGroup 6 0x18ba01ac237058a153c2bd853f0b0e0e5c1398a73021200d409f816c87a316741e8825e816702cc322454188b21daa182c1190b3a098a059c20501c205642a0824504be0984027804d002200fc03880b3027e0552059ca730b221a1c1008567060a1cf405880b3046e23b20aac0a702a91506020862882b30efc5c041558efe07e2070c61301c205540ac83f10a81184e07083f102aa1bcc103861c82ab03841f781550942127430981590c5a080c1f886a703fa1c52353c41307de0fc435381fd0e0e0c1c38846a787da0fc40fe870e8c5b128424e83ef0c26104c1f683f114162154381461388f62dcc4ac84b304ba0f641168b3d06290566070820507e218a20aac0e107e2055430983f10c5905560aa820302aa056407083f110110566102815482af0444353415581c20fb412286f10df62a6411b815914e6055c0aa87f682b308dc0ac4a9987de07fc39e46f18de20382483c32f094d1bee10386248de30fbc1f683f1048a1bec378823707720fc41f686fb06ea241c55b4a9586e611b44ed47a7836611e4263431186221182395c72b04061e9a53ec1fd0c4929c6101870e945f064c0fa49fd93fa1d42483ca2f0e09210e23d84b281c3038448388430c09181e10186068c0b1814505c1ff0c31241e07082c8920711b424948558df61bc418386fc9087080c404c1fd0c0d18b6102862c8f5f08b459146ff85e60bdc4214119802604622cec04f0b3918c61bd8407079918a610081ec8a83080c30441598b1a164429e8541072e056413946138c52080c309462d840e1bfa2cec1ab17390b26100820503db081c3774119845e0462070c04103da03842d1830903f606fc01f8b2b02d903860708b7e8573044436140e18c8a01040f68a710592036c10d82b90f1e104c12280e10c5a192430c863f0c8618c417b837b08da06cc24a85ab0b1616841e682a507f2167431d462d808207b453882c901b6086c15c80e108260efc0fe87af0c590ae6019831b05720142070c2c90826010410083bf040a1d3c3a287470e7a1d2417b823701c22862164c645120601040f68a0b120e215432586490c6e18fc164844d08ca19041ba823710120bcc172863a90ab27ec164844d08ca07f4316885505e60b9430f4a7b95260332483c04103da29c4505820114f60c6c1648b6f08a6119405181f5044208143a7890705e62a4c3a04a7b8402240c48940cd819a0b941108b6892070d5c4814a718352296601f816a9417117c18881fa92070efc48147678ece170a4fec4070e91240e4818b8e93f718fc4aec1fd0c45244e10287449207191433c804105ee244c48188558c4a18bc42a861a92270bdc1008205120f1d443a388550e79240e0fe86410c9618dc42ac375102b08dc404c39113b2284a3fbc397162209ca3d7c6250c360c1c31347ab840a196a3d4c1fd0c851e9630d82010e790b2618d84a283db0efc09f8041048a0b2420981ed0f262dfc0fe82050c8218dc32183070c911e4e5bf8645170229cc2c6854d0a7a080458a82370e790c1e11b8b1a83db118c23d8b730b4612cc0f6830716411e3e10b8487096d0b265bf82c9027e0104122864503fa0814320863714e6163429e83970f0f04442fd476590b20bc442642c987860b22347c23713d90b261228041027e2dfc4ad82c90636128c228844d05ca19143b282010e7a1d1c34787408ecb186c312861f0d1f08dc53982a505e62a8a2a6c61b0c4a08dc48342c9848a010409f895b16fe1a3c39e87470e8a18643a5823714e60bdc2c685910a9a150416480b904e51a3e4ad8645172e0804235861b0c4a188c11b82f712251a260dc8386810f2ca43204041877e01043478033010e09d40b5816d03522d6434487650efe035c3c1c9eb02351dfe0538a588ecb07d43afc1bf02351a2606d821b0d12029c533873588b207ea06dcb69096d021e1b3808716fd033606680d701b62d0c0fd40cd83ea07e422c80d505dd021e043868f1206168c12280cd03fa1d945c641f385e619820a2c1b9042a07d2066c68f010e0134131801100e208b448185a300820914066820901a2035c06d821503f611641778b8b0ebe07cc4ad86870402051430b40cd9206168c12281f503f206c40dc8b770e6a2e2c066837512b61a1c5cb846b054e27ec54440cd8efa1e643cd81450e61021e0208087153207ea043c5a300821a3c04c80a70022070413181f5009e0ae41048221010e2dfc12280cd171a091406681fd0ecb081457b864906d618f2066cb8b16f203343afcac90ea11a4e0fd869183ea035c053468995161a24028468f80660104129824f063e2dbc05180a51516014400a816901fa07d4344c199087d1a0619a82fe8cf327144ad4671809a0882337c1fd0fe919b60fe880a8cbb07f4404465783660722327c08505cd15960fe88148a1307f43fb44b988ee082c25443d58f321ebc2b2879087a30c8c2d1430386f611b428441d38aa215f2020c95d027e09140208303097211940e983d113aa0f54102865d0cad0f563af864f0ec90f46232866f0ce20f4433689d5040a19e454e858d0b5a1a0456c83d5076a19da340ca950ccd19e610287a510aa0ed4344466d840a1a3c336836b13aa19e21e8c4650ce20f444ea86808d1b189c10087488d0f2dd431046818d020ed454e858d0b5a1a1c56c83d50f151a1e3bd877f05ee))) (q (q (ReplayFast.packedGroup 6 0x9ec2508278824b0e841208124949f02f44f44a4988f612cc0cc8b728847120c21184b48e2b1c542494a41896a064c2ff81f900ba029a20ac415150d28a61968a06875f0ebc2304a0b88220f7a502c02f006207ea1a8c351153627f606f81f693e7293c18b49ef830e06341ef45a5803216924f4c05500f10f2e1e58142906b08b412d4829832a04b229fc8350a7e20a20dec48b08c206ec0de801493bf07f43bc49d9832e04b23a5c9fd0e951b0e0fe86c293ab034c1a949c58ea206943d6495f823e27ba4adc1fd0d8125664af8b3a91db12bc230485d8416287a42ac375079919260c582208a0b1924282484988ea0cd41548ae1094d210610c8417096920d615382a9104917fe10c85ff03e9205617a882090230fbc13b480985e62122400c33506011fe60fe870887a30a9c180c5ab0b5215844e783d106011d9e3b38a3e8bcf179c2d4475585ea1d523fbc24505fd1fce1f7827e870f0adc1c347df865a09cc5208a068fbb157c57547d581322baa273c17309cd0b1623882c48f6704fc1fc83ce8c0f16ac3034793838e1e3624889d915f51c1623a82a9066a2b8425546d9906a1b644314591855606dc2d0415782ae080c2c8415782ae1c123c5c2f10d1d19260fe86488a0b14143a6478188ea11dc397477f86ea0f3a3bec1fd101914161018712827b141409e477b86f611e41fd876b823e0e921a6c29506991d5e58e83cc8577004c15d41ff83fe29c43a341ff83fe28123aac46f14ed1c5e0d28b548e2b2b8c21d425f852a097a385c58b139e153a383c4d5006d1bee1fe84b88def07640fa46f383f62b040fb46f18aba165236cc3fb10b91af60d181a10d79097614a825c89d70ca41b0406b836e06d4275806a8d4f03d425f850d8a1e05021bec46506fa1432139c2a715f108be139822e8d4306841f6469d88ee2d2234cc61303e91a2614a8297108519be1bd83fb079d19b637a81ff0e81192638081ff0e9918b60fb81f90062184a314c02f006207e2309c1bf03820052303c49508e211bc3d945ff832612d22a7c37b080e2b74578454185460b2a209cb650b310fb65728a1c872f0fb45554389865e0bd426843278372085c0fb43078372085c0fa42618c8a00d61e1803482330454088869c806b00d408c895a845f0e5c3a7415189160e242304119806a2712020c11502221a9201ac3070082181c12f80350826299c22c82610022097c08c804d048a029c0fd813f14e61a342c685ad120504661178011009a029c19383f103f62e740ad839b170100d602083070c0e00d42338261045e08b4008801304be0a5c026804f048a029c5cb81510d1a1a242a08118810f04443504041860e00d4102860704be01042ff8a67090a11a412281fd0c7e18f4043863a808300d42ff82050a9e0c1c102824503fa18fc320864b0c7a0ecc19680410c85153e1ba81fd0a9e192a303c0350c0b0fbc53645ff86420d9a0aacb5902a9167622e81f48b23043c35b457d93b212422b3c48908c10f5608686d8860f0f5418383d5064d153e235854e8acb06e410981f48a9f29242fd43d5806a119c1f88b3687a31e3450b430588c606e4240846082a311ac5b3863081c327cc50940b395d22c52043c2f516bd00d601a8b7e808318c451483d4806b191401a80e102a202cc04383ed060a010412f8261009a299c5ce8011045e116405389e9073502ce070895904be0fbc02083d0810f03840a8808707de0104059454d961215f229fc2a51081021e01a80e104be0a5c1308a6708d211640a885030022013412280a703f604fc3c981fd010e29cc102858d0c9218ec2d68a82810f0814043430587da0c120a8c1510082146e18383268a1304540888698864f18a4302430783fa0814303404187de01020a8c03501c2097c130804f009a299c009801108b20c1c1f88151014e07ea183c0e1006a097c533844d05730c9c251403581c200d41f883ef04be013c130801302a200440268154823304ac1d840358c8a0f0c01a408783fa190201ac0e1006a021c23282b90232275413042b988ca128c191825f04c2013c0268b9d002208bc0aa815b0735021e0708035010e02ca139c1fd057102ce2ce803d13bd021e05980e104e60c1c020824504be0984027804d0022055409f81fd010d0c1e05980e10082091412f8261009e01340088155027e1532139c273008215941dc81fd0fbe202c183881087ab101c23984a6806b0efc01a42c58366146a066c237155d00d601a80e101990ae61018714819b091406682b9058a07f4101870d06d61c52162c1fd04061c2a15cc2b914ea0b141b5839783fe1c0a162c1ff0df10ae63a181ff0ded033606681fd04061c5a066c70503fe1d4201ac0e1058a0334020824504be0984027822d006a0ae40fe8800857319742848a890ac614f40fe87dd05720e5a01ac3d50a7e0a9c2a781fd0fae00d417987e705ce2a4c53d8427077204fc2ff87fc8a9f07f43fd453f83fa1fca1eac46b05ee2ad4337837503fa20543ea40cd858a0384020824504be0984027822d019a1e643ad87850f220a9c1ea8035027e29ec5bc40cd8a7e1e243ab877b054e00d4179876f05ce2a4c0668427077204fc2ff878a8a7f11ac17b853f06ea2ad440a87548a7f0bdc2358ab50ef90b160708273008209142b287810cda0bdc0fe87f90fbe0a9c01a42738166) (ReplayFast.packedGroup 6 0x10c40f18585087a0a8443d889d09a62232150c2a10a8e151427884d509f602f416d807a8b0b119c03841e3889a114c18084c50126078a150c2850541131643f88a109a6224221ec87d111e134c44f418382c20574071843d1102060c21e81610772212a0c1c18301c6127c226845106de024c175807f098909e602a8278898b008446288df11c622840148585050a02f42624881887a058424f844d08a20ee41b782eb11d2212c049807e830705ec0c188c690ef0d0453345e585b6007a27dc881006e21da180c46316e10a0645a888901030be400f406188ca2d64005800f093e06a421e83b9025a018454582810602212c0458081011a0dbc45488d1116a234c444835f05f22afa180c46516b2014c24f844d08c611440f58093012a023c0e5836f05d601fc46f88a111d2230445883a1030602f42f2827880ff01fc17c889505b622da17cc46308ce0be418082f105ea1da2180c2f908c622e456542f988ca118c17c8acb05e6216408886da85f31194231846705e20bd4180407f88ca007c27d8885111e220c1af82f880c311945ac844d08a6118c228807f109607ac049806103cd212e226845105d6119445a88cd11aa234c44c88cf117a089c16d83a114ee1dcc088884a81af0b6c16b88a280c3035c03048d9913a237c44688e1003d22e617987908dd31ba40008007047d22be0fd80d703e922ae0768368914f04245a548a58d56142435f4567855a159a006c3f1001905ae023802d006206b40b54365853a0d9244dc2a505e60b1a410c3f3064a2bf23abc2470eae0bfa40fc049008a00cc01789f28e3b28e41f046f985162c2a357c031005e292a09cc13903911a1630c8b630bf515f62be8b148ca705740c581fb01ae0142301c37f002205340e08a750b5e07ec14b80a504b517ce01880330b5d17c60a68559807e05b2279c383022e29b21d4c9c707520f7a067c2371629016e14b859e803f016c00f84f3019e03ba27dc46308ce13ec3ae44f380b62afc233865309830bdc5bf42bf938e07d2042c08d003d016e00f80ed057e13cc042805a857f0afc2338b7e860320c408886ce857f13cc226845105d20cdc194833d09820afc03483008a4b1a1408886028603114c23181fd0cf21e74180863c89e713cc260c525098214b2180c3011439149629280850a591496292852d8e82080430f4525803e03b402dca2b08a62b2419b805b0de513ee5bc876e87ab1abc3c4810f0df1046608c83d50e3913ce0fe8ab685f313cc368401f803e0b0c455849f089a114446688d906de023c1af889b05d6293c05e876f09e201a427d80ea803f1134228801f05f21494454808f05d51496567801f15960d7c292808f11a1149617c84c1889a114417542f988ca119c365882102221d7200fcacf003e130445a808f112a293c27a852505f20d7c45c44c188ca046c07884c1011e233446888cf06be0a1417c85bb0a5a1562260c44d08ce114417585f10be6207c1af88d911ba227c00d822700aa1304535401f88ca22a4452808f112622bc08d801f00aa03c407d88a7005222b4455801b1512089c0044acf893e0dba565c46508ce20ac36681110ec12b26226845105c928ae24f8a6891cb28ac1c84683916622bc1ad835f11c917d623284630bea1a0a4f4c0c713d1282e3b781fd0fcd194e2318652867f127c076833f06d1209624f833b06cd19d6227849d1415194e3bb846308ce20940348662868f0d1c53340cf889a114406980cf05d117d623284670ca60bdc33a45d988c6119c2ec85f49583114c502442b803610aa55fc4670cc21dbc034881e956f119c3f0874100d218ea470c2db05b223823b5c4790ed5098e0cd84e6845b08b41858262955f2abc5474ab5832a07645924aa98832210a1a4c485069212da4fec0d913f927d6156848d010a0baa352c467166d14ee1968b3a847b11bc19589f4845308a4125853b04790c4618881fa80bb0fac0a681f903ea117402e851107c502be55480af0d492aae15682ca93f3100c23989f8955302d43524a6b85b6293a478c42508520a6425b48ef864a0b42092c291044e0492352c8f1015223ba057c0af128119de37086b5022a1a92319c10d021e1e6203cc05700f118061908a6a8a570bf405344df8302137a26ec52b09b9063e5ac8088825718cc300811f0ced0406080818f0255166e2018b91034a166a551c18d03590a4e149828906c12a0e1f38a829543007c01081d4953b095c537431586360ce418a4767832e04c2350c32b06c5161e17a876689572bd4255457b886a2c341c845138b0217121d1c0cb041e144a146c3fd08d60dec50e89d112b21a842d585b10196162c2c083a300460a32289c2870a25139e1ba857b0b0e139c1c944c988ee132450340098a6e002254cca1b025d2a4e14785ba95130a1416d85ba950f0a2c115823e8857089c161823a87b70f6c2154a8386fe0f7a540c40d07bd29ee1c28a74824304841d24a77852203cc09242e1854a0b822f3c5e716810f4619683d08827104c21b4839837217ba3bfc5770b162b4c273c77f021204fc0b443ed86e617042e185c50aee15cc2658838879f29d40a6859c851b100c236897906f60f3c1f6828d074a03dc2734a7587d62a02538c473159d2046192881094db0fcc1cd44c3863a2afa13dc48103d2126a13cc01f0985000600f80008483)) (q (ReplayFast.packedGroup 6 0x5341f5845d070a07d4457805f04422e640cc81a9087d086628d814d07d6173c0dc814503ea084c1778051052e0e1402f8b99079608641f04297831e0a5c53a42ef8a3605340dc81f504121e741778a750f4a0fe418842ef871a0dfc08d42ed8c4e19e402f8b990a3605341f585cf07c22a0c53a862508ba22bc26e821987d62d2c1848a8a80bf189c28d814d07d6173c218805f08ba0dfc0fa88af0c4a0bb433c82ef07f2100c1f0879d04322a540848051061309442f842ef8cf2146c2368413152a066c45342ed8c32146c0a684310c4e017c22e81f504120dc42fc81a505da10dc2cc85950ae6273c3b58af10c2e0c1c3ce42ed8a36053445781f507d60fe420183e10f3a1a240e0c21915cd017e30c851b031e29d414b83f90c4e05341f58b990b9e017c31282ef086e165c2cc85770b5a2b4c0848b4b13de0bb4028821b115e240c0fc867901460702177c51b031e066c5a58109152a19e418482ef04b2184a1bec6190a3629ec20c879d07f20df40dc8617097217142658619112e10da1bec51b14f610643ce83f9070a05340fa830904120c464e8867880bf146c30c814d173211941bf88b707f217e40d284370b2a017c4e784190f3a12e430b81b9028a122c54f837d062220b202fc6191732146c07185f9034a22dc14b83f906fe00cc313805f04b20bbc33c846d0825017e45b837f08ca053408b86130d32005454f859f00be23b2177c51b061211640d8845f040207f43d2861714ea0fe40c7814d07d607040fc82090b1e06641778aa910f2189c5cc84790bf2047c0d281d1086e132c29042ef840207f43108617048a1e7421384b90b82158417786231396208a177c20103fa188412285a306422dfc17782a70d02187a0e0c20103fa18840e0845908be02640f7851109762dcc3ce884910470ba430f43098f4a118c53a818f029a0fac54f81f5115e06642518221061211ec41684608f4b118c0c7814d060a12040dc8145062220b454f45178f4a07f444745159046218442882f1107900160e7851502ee001428b487d81ee05ec0a1485f87d60e340a583de8db3053452644ed8db2217a01dc87d09da00ea45cc03116d90e561b98111072919be13383cc89c7286453c866e82e7184c3794029805205cc27148b7829a2a0a211c21d084522d614e843a915b0bdc50148a381c61912116c1090459227e31f82f70c71025e0f5809684b70a5c12d489d805a059a44bc1a50bf122561568ac4912706b40b3488f840a18da446c7890c4a039c3a34887866e1a52441c3d906251a2e102868a8aaf11bc154832b0aad2206037801490ff11d4483456788ce159a43ec2850b750f6e14b83da90f70b5c549487987ca2a02425c31d15190d1e242834686a3086452041bb852a0d420a8c1bb02a100d61e380348a03047408d80fb16010c06187830080f3030c03c407786460dba002c4f10a02001403b480181ca25523f0c45716a51e2e0ca8130875f08dc17b8aae844b08944f841d386e61e2c0e983ae8b8f0cbc2e3479794862d023c7c1b10b411d5e239840307da19a2044c27b01111be625d81f68cf7121c19381b9042e19ea349c40313a110e625489f708711a3e1b98039086917d61b9876a8bcb2e6c18945b9821a043c3cb442d87c60f740c9842c8503100c14045a7805228f22c2c1010af704c40ca81f48ad70dcc1d743638ac215ac05b836289bb042454a40e387ce038a11dc2b5152d00e62cc85730ed5006600c823b09ba00e227dc371088223ac1ef44ef94ae169a26dc3ab0ecd10862418341084212ca015c02b0df1011602280ee89b30534301869289ab0fa459c44d385ea2d82262c3eb029a05b221ec29d0869102e2058a7a879710442dc43af846e0e4215bc2b705d50eb619e878e869b00cc14a8aec860303641a641e188ae117c0f042a193b20f7a140c3730af508fe43b8050845b0fd41cd41e3855220020edc2f30d1d076606f8352831f0fac0a683e28307095c530417d83322bba02cc059014d0586212842d052e0f8a09ec2f505ee1f82091ca1b025903d614280bd05b603ac00186e881d702f416d800081c70dfc1cd40bb87d605ba05ac3ad075d02be0bf83ca8003000411f4005800a048a055c2950459027620a843e810b02bc055408192520d64496407f86e60e9a01bc2a90ead005e01b801700fe025404788831162224c00f82db115901fe46980371112005c454801f011a226416d88ce80c322ec44a88b70bca221201bc01701260244454401780c2119c0388463002e072c0f5888902a601fc43c803709b213f405a80e3093e1194468808111320c041b78085050203ac16980bb031d020601b84d909fa02d405e80eb060101fe2318017039607ac44480e3093e058445a836f01020c0200bc0e3093e0dbc03f8017013a022c469813d05010276071807f00c2119c038809680ff024c00b846303d6076c04e889101c6113422882eb00fd02760498463002e07ac0ec81db01c6054c0c188a1098a235c04e815d02c213bc46288bb146a03d40be41838126118c0f581db003e0b4c03fc49f06de01fc09ec4651475005e00b88c1117a024c0478887112e007c16d88be802f060c045808f1112038c0c18acf011e06a4469819b02a6020445a8a4502b621e446180b5006e005c26d85f509ae1404512813d15f5060e0c1806102a6) (q (ReplayFast.packedGroup 6 0xa9410384e308261dec18181b5034d02de0d98b7f0d1a081431c8302816317ec323877b0c8502b601a8067015a0fcc2918821064a0acc13f84f3007902b6261848f0a2e0ed434681eb059a0dec23884930b62132c2d5858b015a268c1ea874c80cf11c424985ab0a9616c405887f50a36071c30c87450e8217742ed87470e7e208c3a68067099a01941ba82a507ee08d42d080b7036a098c29084bd08020ffc19884e0816302c43fdc8ef1586148c192851b07ee2bf428fc849056502c623884930b6615c428b80b1059b1fec1028b8d05ea18ea058c69706ea130c05687450e822e6428f8742815b0b14102863b055218f201ac3bf08e202b41f782cd027a12442d587f5038e18643a287410e7e02c405b87430a420c7c194803504ed071e0e38b888feb152c32983750f26209c3a24793836608142d08b7f0c730a9431d42cd9586148c40882b113c600d2056c471015a0b3409e84910b56152c41187930c72194a3c9c471171204f43c947e98b56071e2bb81c715f50b36238848f03d60b343f488150ff50b365568471092224542d585b30ac215c43fa82cd036618643a287410e8602dc3504815836621d4166c3750b420a8c16640ad88e2018c056813d092216ac2a5865303b618e640a82050c7102b642e8091015921763f4885d0ff71d1417a87408fd31fec17a87e890bb11c41ba876f13b521260df8149106b07ec4578058815b11c424784910b5615dc3298afb098607ac3b789550c321d143a08743015a1d52417c30f01b228ca415c6ab0ef61d22413c73f15a21d02411c1db0e8d205624885ab0a96033444d87d28feb1f643fd87e9160e1fd2404c20112b918fe489863e8fbb07f43b04797892616ac1ba87970b411efe5d2872c8f6707f42fc47a983fa189a38dc19f0e351e960d087088f2f0a8c562478993c609823c3cb5b0ece10fa3bec11f0e911dd60fe8b808edf08143c345098a12229408786ee83b71d0439e81db0e7d1d2e355874b0ed51bfe10081fd0c2d1a6632382050e99194e5c4874688131d04102863a82430dec2048120820f0acc0a481068023002c008439185ee0e422abc2f50aad0c5622c83148057008c015464d805a194a1a8c04b06a117c61f585f08b7f0a142df46298c521a6219cc6810f3907ce0f982f705ea193218ac45f06720c5237cca1d0d0216c20e0c21b03811bae3b881fd0fd11b463fd81fd0f111b36203885c8d970bdc179876e8ca319443f646c587fa21a2346c68d040a1ea2354c8af086a07ea34bc6d114fa1902328c1fd0ee917de15982ca89df082c35444e589de0bdc40440a38146139418b845f13f91396051831881432a2c0ad88ae8023004434c862d028e0284028408389ca117c04189fd05cd12de37f86c48693086c1a4446d88da12da2d6c5ad0bee080c2fc45ad840a081c34b44e58912139225bc46f08e21efa20bc31b08aa105a19cc33903de12da20bc45b0672220c2d6412d938e04b210ec21d082e2c9a2a7c1b90a9d112624a85ab0a96146422481c88313256c359412d831204b2144c77d0f3d085614482148543271c1504189831205a212ec25d03fa1e8a277c82f05ea209a09ec13d0fce0bcc3f141f383e6194212ec64b040a1d42077c25d04c1013602680ee843f121c10f84ee83c3271c51081688247078409146c5902a20aa10ac6cb05ea1b32109c213042a014235bc6b703fa1b122a4c35301b20c62211c11b02d1108621084230a9201422e1c31b0b851ba637c81e68da30804102874685df0bbc4da469d846e02ca340c3fd04c515364f2811a8a930d0c455450391e212d2135c4a102dd06a624381a884d309ac281826904ce23da281c99f04da23e2135c8fb135e09ac4d044ef868612da221c1ad02d111062c1876a882b162c2c143af94c6140c10d8414872308dc1d78441088615341c840cd819a2a3a1b1c111166102c619580b1140628342a480ad0fb902c6058836315d5098e2658263086d0aee00782ba814b2a74052825703e213ba2cec14d0b3a063a258c4b103e22a72258c3e904ae060c1f08385096119be54b845b063e095c0c181f1062d170e19c83668833106453d45ad867212ca2c9c31f0b25168e4d48975074226f217fc26705fd08f617a823c8b3f047c34e459587d60f7a29ac31b1579104e23683fb0825148617a87968a3f0cac5b544cd85e61332288c4d508b62a5a245c14f03f510d6157882c884f09144e544118ef61bc421b43d587f619bc21a411982320f52001c6670cc20cd433f40018dd2000c000430b86160a5441a42ed85da03e44e38b5710522b5a1bec32105a100ee16d803a86bb0fec375429180460a4429a431190520afa184c88105990206194830906b60202184c93d06ba24aa177c9bd08662632176c0f914590a5e25a835485130bcc17b86d081a303440774283850a0a2414189c881a70dbc06983668433120424d41a9842e0c1c3d984b480bf173c28d814d0352086422e845506fe0e1454f88af00be2e6452f840d05da12cc344851115162d645a542198352146c0a68a7510f2106417741a98a3618640a6879d0432185c1058477035229d41fc84a90b86147c14b88af03620c24205862712be17e2184c51b029a06a453a830907d62e641be8160852f146c0d48a7506120a5c2e780508613106c20882ef80be2e620d4c2190a36) (ReplayFast.packedGroup 6 0x91e12382b0858b0dcc51342b192f210543bd42ab86ea1dfc220426384c61ef2148c7651061098e3e182f10f89085610a86db0daa0bc436742558cfa196c17886628487053441a423f949210a211ac299085908ce149833309a108860fa88af044108c60278670838f071c3f28832845b115c22a8230838f20fc41b883a836f095453041a787f61b120bfc3e9014d048612a85ae81db24dc4cb81cf12e5033e1c28566819b040426d8a8281630ff421c40a782c20f7a04ec99b1272073c4bb409b8d92091c36b4077927624dc2198932807300e421e406f843e121c582821d047d00d61fe84070f9100ae3dd81fd0e75007637f87be8013002437f87bf001300243224011853a10f41b28b6b08760a4c0bc80c109f1002e17980cc8013146c008800b001211c424985b10b0208040fe82b11731004600e803507ee002c004802b00de004423884930b52273c0fe8b990df61e72037c471092616c4247820103fa2e6440486250b9a098c20083fb05ee02cc1fc823503d626a41778291069e200200ec035003a00aa008c32314d1002e28d802b006a0044005800880cb00c4016816c80170074100846514b620240fe82f70b9e0ecc34686cd00161e7200ec9e116fd004628d802b006a0fbc00e8323167e026c443869508a60cfc00b8825087e163c3798011014d00760158035001227845bf800d0402202417b800b0f3a1b341dc87a880170d1c1a4809c8013146c00581c7006a00ac005800906460fdc23884930b62194c53483390d310026238863f0ca60dd434c83f705a6123c24980b313b616ac2d8801d0aee152c2c5868104c629fc3ce83fb13c22dfc17b8235068a07ac342876f00e226a42ed86ab115a090c08580650011002e28d803500de119452d806f005600d423889e10c7e2dfc17b84910b5616a44e7807700161e74038836b054e14ec1e883c90f1d01c63a18045840a18f2005c48f13c20d1c1a481eb013a00bc005802d0baa01140388084813b0fbc545809c80ef0c7c1cb406f805600d41f78471001a01bc03b809b0d2a03b4194833b151610fc1fc86530f3a129c27385c480df01bc0158471091e18fc3298b7f05ee0dd4248878d0b6216040f5876f0d560ee4116868d090a210408f813112e901be01589e1006901ae1bd84070ed500d6058847100de124c2d489cf0b56162c03580cf040207f428b8b990df61e742e18034819f0efc058c06f00d600ac44a8b7f0a2e11c424985ab0aee033c3ba409b801a0eba037c06f0a2e026c32983b5077e11c424985b10b0202c204dcb7f08e21a72037c06b112a00aa035c51b02a601ac238851700de08040fe880909260bdc2d88b7f0b02026c31283b50d1a0efc2fc877b1731026e23884930b56162c2bb85cb06ea02cc1818afa80df145c035802b08e2123c31f82f716fe119c156809b0ca62a9c1da82c500c601bc34681eb06f6124c2d585190b1606dc12383cd12f218c41fc879d090a12cc54c825f12e2047c1df86c0813701ac31f82f716fe11c424985ab0166130c28b82330aee2bec00e81530ede162c2b086190bb61d0c12381210556026c4e9406b8a3605fc23881a703fa202428b806b077e2e620d3c15302fe27342d5858b08e208040fe85170d2e172c1ba81a70afa1e34181c01d0466130c31082470b220482166c3f50d4905fe23884910b6216040bf83b5077e02c2162c31d155508b63a58748836f1d0c2f58657070208b20bfc51b08e205fc32981a796fe033428b417f82a6145c34b84c308e215f4119878d003a12442d5858b06ea16a40bf82050bb61d0c1238121055606dc263417f88e215f4119878d003a12442d5858b06ea174430c863d058a091c155812194fe2154539817f0d4d00d63108247076a25e4313402b805600d40d3812108e2124c2d8858117320804158c3b50c4e1dec2fc41a7877e00aa05bc4651572146a035c29d016d00ae01a802b034e07f4035877105e61d8a035c47106ea276c059801d092616ac2c58a7f00d5076e365875d05ea1d820d3c02b006a07f45c08471092616ac2c583750afa1e3453f801d00d711c424985ab0a9616a41008b7f0b96187c1528235113601ac263402b806a1dd401a802b03b6069a015c02b0eea00d2015c02b03b70c8423884930b5202b40d88ac505a2130c158851b01cb281442488808057146c01580e5006904860fe803481cb07f45cc8201101217e42e78717053a145c26188ef0a3e148a05bc2250e2900ae28d8467016e00d40d38467016e00d43ba803508e21e342be801d092616ac0fe85b30ae216a42a985b10b0215842618201101218842fc861f07720aa4350832b13961d542ab810b0d1a03941718057024200aa0d3c1fd0402202417a861e806b069c01a81c788e2124c2d88581076a02c20dac31508c102c6058820510561d320d3c3bf006902de1908b3e80cf0c8c03b82770d2a0a54528403580ce00d4329851b02a611c424985ab0b16152c2bb85a906ea29fc0598afb003a02dc0d386190e82176c0ed873f00ca0c8c1fb82a5046a09dc2638245036a29cc42a84bf02fe14320d3c4710fd2124a05bc54b08e21e4c3a0889b0e7d019e0338034815b0dd42a084c680cf0c84168851b08e20c8432987970366130c16585df0a3d00d62388035092616c42c08067015a04f41da80b70c321d0439f874d0e92))))) (q (q (q (ReplayFast.packedGroup 6 0x25ba136c26504da00fc47943858122252a00cc26d00310e0e45e84a286f3022c4974297832222e414b437793de2962053c3eb0bde053422e80a685f70b5c17d41e5865e079443f42fb90f614cc2ad82fa82430bf41a540418cee048431980410e05048637086330e49037e06f819080eb0dfc23280a5029a29d40c781210c52184c02d8a9f115e01d441681bc86d7083c07042558592201c35f81a10e1d07ce0f9825486931ecc2fd434583f222943a3810d0e1d05b6250816d122e05ba19dca9f08ba063a070c465014a0dfc45b814d036e18a43098199153e22bc070882d11d90a860fe87b88253271c09482a085770aec4f24339809606b2183c3070d361aec0d186d2860f0c1c3d287ec862b013c0d6430d82022d6c0b34309831627fa183c1a50e350c0e3c5876713fd05ee010817a85930b240cf8a0885931a7c0d186de85630ac4139417b81ee05ec2d3423f847e210a038c32d00e10ac61fa8383022e0e6a139c3210bed016621a8059169d095e1bf80a68493288c510819713fd08e6201886c810f021c37e41dd834a067c3804115822a0ecc3514115821e045435941238902118c09181dc846b06e4107836a8467203c0fe87a084371e445bc8768841f06e410b85ee815302a452341f9871e14220f1c42f0c89058e1fb816300150726018889c838308d41ee404594061db2012c013023500462d985710b62132c2d58527004a004201bc009006e011428d841901b6137434640db87d2053426281b7005a184c31488af03820ac412883e0808b00dc004804501b506d60a68b4b098a06dc01686130c5208c432640db8f3a146c42b814d036e05444e8820901b5054628d83f9080629ec34640cf8e5a01761008616808b00dc00483e90a3601142da814d00ba297c10d82510629011628d8151019e06d40fe851b02a2033c01b81b5171a00240e482090f3a16f41968044839305340db80db8bde036c0fc41b596f6124c2d489cf0f3a00240da805f00121d0c1e6872c836b002402f8744819f05440048037019e146a0a8c0370012146c191814d167e19d4229822081c3053411040d986521442067c31f103e029205ac31f04ae164c228844f062629bc26a80d90795029612b818f0b3a116c05240b3915a09cc0548ab0806f0e3c01b4075829a29ec20d822080e30cbc32f40378a2e00dc0fe80370012017e100805e806f00dc102800900e200dc00581090ea22a5416484190e9101c601b800b021200242528205143a2a543a485ab0b620b242bb84cb081629ec0a6839910ae0fe420d8237087a08845bf874508be2b1201bc03700160424004864b152a190c20c851a806f11ac0058109006e276c1ba8644806f002c0848a9508d6129450e89db0b5616c42d48371088a111c2bb85190ac2132c4e78399046e00dc10181c900c601c4556837d154e01d405983b9094a28742d5856100ea0c0c0c78a75048a0fe458783890cbd02ce308866b031e091458740758c1e199c00187f7031d01c610183710c1219541f5814d14ea102c27d83f90cb2082421b81f5033603f42114037821228742d58577073208dc11c85b30ae211ac4ed837906ee111454a86170b9a172c313861d006e188c038861f05ea161c19783390466084410780750ad101c63af80ce806f08dc30e83c90239002e005833f0eea0cfc329800b8a2e10040dc807103fa080402f86450166187c237800b006e202417a857d092208e42d580e10ac21e741938099148e0ffa01bc00b16fe119c02f81b90a360c8459f8037090e087c0da8217064e17fc59386e90a0610d405a403780162dfc233851b06422cfc42b805f0c8a0dd43ce83fd006e130c31040b380e207f41008401016620244fa83f280e310040dc851b02a21024237800b16fe17c43228375061218fc17a857d092208e42d585b30ac2162c2b880e10f3a0c9c1838099027e291c1e98071048a0924275884a81c316a44e785ab0b160bd419781e3147e0384124820915b629ca184c00b16fe119c28d81b906422cfc184879d090e06d410b832706ce17fc3748b270a060c3405a430980162dfc233851b06422cfc42b864506ea0ff401b84c300e100de19a8036801711bc00541518a361004059863f07222dfc15685f102a21e741938345067612ec57f4151837218fc1c88b7f055a119c3578349070e054418440b38a3610042f883ad0c8a1e7423580b3046e22545bf43038c1e0c0c14e8614836b119c1578417036906f61c281bc881b100c2fa4401801217c428d43ff8c42130c30e43f38c3a0e4430d41b7871606da052c0a5096219ba1eac4750b8d036e017861280bb053402e80da8793119c1e443cd945214ec10483f9079d0f261f58ac68767044438043af834222d21a7c23707310c5e0178033062d0cfe1da833e8677085c0dc848706750cfe1a7833e8703121c0dc836b842e2c9c517850286771ba419d867a869328742d585a90c8a1c2c346433f8f3a0cfc071834886130ab4184434f8a360cfc07183bf090e085c18381470a050d2650e85ab0b52162c4e786450f3a153c34641298252029a137c5b1099616ac293826e868f11942c9433f81c60022137c26f087a09141fc84f68677271c37b433988de179a18aca8b06290cce018802d008e224a198c4ff10f90c56206843e8607183c306823d0c150ac620f841d00a1) (ReplayFast.packedGroup 6 0x1d6c0eb85630b3210dc1fc81f507d213541ee84270f09075e35a81a1046614f4283857316ba04dc3bd81d70f31074e0d081d3075e1e642cc85070ae604dc3bd81d78212228a09ec10108aa116409e864502c717bc2578a74827b11ec35a84830466121c39c822b0e9d040613e810108f6121c09e409b836615e42d0858d0b0625e43bd809a827b0a8409e86c28203040423d8163077e20f20b1c10108f6120c1198001090e121423481630f9e21440d982a503ae21cc1bd844b0aa22e4c16341d788f6121c3e78189090608cc066835c82c70efc080413d88620bd2080c10108f61972080c13d020211ec2418233090a0d8c3d582a5170d04f623d84870541040623d86c28003121c241848508f6076c0b18515027a08cc13181010522000410a410188f61214243813d04c6120c11981d70202045c097835d042904060eb83f508f61214243813d04c6120c119821503d6040416f41d788f608bc09ec48508f604f40ed4163890a121c0b18037077e12da0b1c22d02c6121423d81d6845b121423d81fd03b5075e5bf82f10fdd058e23d8163077e21620b1c24b08f6121442382a5090e1f14241823303b60d8c36d40718742269a022c89b08920112032cb0314ba058c0324003845a000c0388664837702fc35541778e72047c35a40ef814603bc13087af049a27f447f81ba824f0cc409340e98fd607f43b94001836611e408f800102222e8c51b824f0aea0b7417f40bf8efa1cb2037c72f023e1dca021c0bf02ee03a427e804280b30e5c249846f03ae125c02c839100dd0e5e037849703ae0164249846f040607f410787088723083c336406f89262874237806f03af27d424b81d7072213045c54391840a07f444f41d7875a28743ce40338066075a13cc03304f1010e0198042871700cc2704389806612fa193c32711a50a5e1a08296870b08c40ec4381855619121bec38f00190cee5898686864f007c44442f5890611ec119848708aa07ac16f830d16ae00fc53683c484fb11ec11741f3840a07ca0fac3fb0e55061e0c381f4849f2b4c08f827c836b00cc12740db81b606d2169c0e309b1095e0a6807504ad00ce01985d3040a1772019c1fd0065011e3aa8047139501260fe8752808f0264122833a806708042e64031806200cc02380490e390ab60a5811a84bf15340b4425b8cf2090e01b8696815b0ab44f08aa70986090c12d808b015a0baa12dc25f01160b9a0a5c0130295090e55382ad0986022c17584590485052e1f5838d0296096a139c1b904e5096e1ef825b07c509ce5538b1707160e34502888084b32224251422d85a6000c1978384820304045ad816883e305240fa406780ce1ab20ebc02109bd070e12c879e826704cc0eb857a82df0ad441640e581ca07c43b840e582220e4203fc1b308f214743d381d5054601cc1754001823e06cc23c837316c615d428e855d03a207541d2807f018e06142028000817314040b740ad88b208b40724067840a17f202cc38905ea002403385c3043e01641934067815a146c1c482f500ce0efc19f811707ea05ac139406788de124c2d585770d2e191457d810900cd02b61c482f5064201bc2358a1d0b5616a42bb864501721bac0568afb0386130c562837d0bc2147c33640b98712002417a8321067e0e5c08b86af0bed01be4ef87f080cf002435782f50172002c033806f0701019e1fb864505ea1e7437c88570146019a1c4c399071214b41ccc2f316fd0e062108380827b07f409e43978cda080c3fc4391821a1c6217ac2f50a5a0e26102838783fa18ea17ac2f5171d0e161958672861306341844377834a067c38f425786fe0ddc12b436b95f61912054c0a90d410bfe2ae807e80eb0dac03a42a985520cd44fc86690b8215dc2b082ff166907de10286aa81c717cc07140ef83ee03ba074c0bf01d10c365ab830c80cf0fbc033438383fa1dba1bcc1fd0ff9093e0c8824e8427084c41c4375841220e21aec1eb05bd038e00a80e2862f1b9c00c835c84fb075428e8574849f2cd42bb85970aea273c2018b91050219a45a283a3086d07de0518788832317d45668b3480d7101c03585130971057e0dc86e882af055c3718727021a1e6a051c51b07de0c7c18b81910146128c00b815f02d222e421f415f83220fbc18f84a3072e0c5c0fb815f04f907de00b8453001a0fbc0fa85b7087d064618b83ef063e0c3c12784a308a627f40c881f6869727f40c8c19103f50c5e18f8317014a098418f83ef0bc9096639b811f0d6500561bf818f022e180c12c801483530dd40d442df823e001a136c7d10f960fec3e6401980321b9a125c7dd0fc508ae1fd81a50821068e0d181a10d55086e0d285ac83e31ab408786f481730c8c005401988060ff437240078032252c046896f125e001c16d8974800f02e4497800712e225bc543826d12160154003897104560a2c29785330a72279c1258a9100f227a44bb894512d600bc2db81f112cd02e64b9800712e2099c4b6401992ea25cc003897104da242c4b7896d04ce0064133842a80db15241a5403d850a2a4416f84f50a6e16ea00cc5290a8e16fa003c00711e600fc13a803d07ee0e0a003c26d121602e44b9896d04da242c4ba85a509ae13a4161806d000e00620edc1db043509b64b6838506f225cc4ba826d070e151c2df896e870f25cc4ba85311512)) (q (ReplayFast.packedGroup 6 0x2bec34540038fe61fec0008017006e01642d5856106460c7c19d8241048a2dfc1028a6500060ca432740658706005e01b851b071e005c051806481b3297419940a3802e051405a803702a2146c00b80a304e600045c580d90f39028e01b801702a2146c051833b171601642d5856102d203661ba80d882d3011c3bc41518082005c09ec0370a360e3c032c0650279005e322851b07ee005c42b86f9172e028e3fd8000802f005c3028000802f054401b851b01462e2c02c833b0372005c3ce83d116fe0c945294151807a146a0a2c37d0a3504f642b80590b62132c2d585770a3605340dc8565028a07ec052820f036e20b409e817f06e20e4c0848a55033610dc0a8879c81b301642d489cf13a2285c54283f901b10596189833a81b3036419d41638a4a18ba0afc091023501a6034833a8037121c00d414f8aca110a077c51b01de27742e1847b012a0dbc1b68321067a053c59740ef81de0c2459940ef88f603bc0b3826b14d20d9c2e18343052d03be0778323007d03be0e485c308f60d9c1a1834106a2014200bc01701dd056600b825e829f005c15d413d802e06f2080c0171565038600b853481af005c2c940cd802e2ad2058c017141d025e00b81648123005c4f24069802e2802030c0170945015618f833a80870bc41ea4041802e296a01ec01713ad00461c6800f029e06fc00881830d21007e0e58242802f010401e801f002e127c232844f089a118c24e8451027a0254049843f06de0f1417583b101620bb40304041893e023c046836f012100f600f8017093a10fc00f88e9002e232c07088e2803f04f40478093003e236402080691142238c46d88e700aa00f2020c13d0126023c00f88d908a211341748095093e0da402184630d06035c423401f827a007c2328093011e297404a82ed089a114c2db81e7012d007e0808041003e018c09e849f012a023c030836f05f1010602181010bb2018c09e801708ca118c24e88bb11c6237c46d804102d2025404781931162228405e8055007a239c2db80cd07560782080c13d00d204f42268451012a023c0498acf05d602c44424043827a025456080430202018c04b813d011e0a6422684530b6e079c0cb89fd00a1025e09e808f08c6025a080c13d011e04f4049889100860ca4233800107f2127c226845112b20dbc17584e480d3024c4484043827a024c0ac846700020fe400b810102be058c46588b111ce238c14388b304962e2c03485d70cfe010c50f416388ce0b0c341824a82bf024c233844d08c6114444886831716023c17481f28203119c46d8683049604044454159893e0da209ec13d0123233446988cf11a2005c464849f089a118c233849d08a20244454835f04960b0c12c808b05d6226410a80f505b606743f3413d893e02441b7412b86b22022080c2f3003d03862198856819b228447188c111ae237c44881cf03020a1413c4017802e114c0c58186812302340488899119e234c16d832681631194231846703b6085417c8111096e213200bc1ab002e06b204dc09b080e0fec43740a990ca069c433409b847221aa018c1a501610036018825680030034000838f015100060008696802b08040fb40018a36000400683bf0012026c11a400d891e0334022851b067e0f9c2f98465001a038400a82b881370ed404d40cd808a096a04dc09b0153002402c85ab0b1619140d486968137090c022c20f0a3500460df848a801b146c008820f001a00442e18001042e0d4425a88f10756057a006c3bf001a004410e800110ee087c028401b842e057a008c24300121064066801100121064066848f03d6001c02f81ba802307f424781eb174a081434682df0bf5000600081630a35000623d84870012096c0228011168e0002008c64508f600042e184850a7e120c119848708d2004439c87850eb6091c35a401186f6170c04d82a080032dfc2438101006e0004234801b015212542d98571025600445c58759111a0d92008c101090e00dc09586d10202121c01b812b040a02a42348001092a006c09e86350b5214740d98aa103fa004209ec1fd0fb104ae2348001020202a424a801b090e12140958b8b0012145c2d9857116d60d94060829d0b62132c2d5854b0a4e10f445a83f9052605e411284f70bb61d04122838b15a209c40d187068257006c0808469000202a424a85a90a3a16ac2a584870012121422c812b058e01a40fe8203038a18dc09e8aa100220b4c386413d83fa17a400887b482570cfc08482a508920b0450581fd04de1f4a054c487020200dc242812b01520a9409e83bf0ca104f624282a50dd504ae0ac8856815300040808487006e07f424384850c0e152c16380690c820efc323401b890e040401b8697003601161df88568037121c08080370d2e04ac243810100120fa409e8265078e00dc000848508d211541cd8491021216ac2a58561008a02a444d89ed00360cec11e89cb053608a2054c3870c3d01162d985710b5615842a580090be610c41028045067602a410380750de904ae0808487171605dc102847b0202121c0048483019a07ac095800682ef00dc368416388aa11640b1413d88aa115c26a84ad152d0406080813d10ae09f41f8847b090e120c11981770f0e07ac003413d88f6121c2418233020205dc35a8769090a1ddc39c8b8b08aa04f438181a103a6) (ReplayFast.packedGroup 6 0x1641e18aff00a617e431386190b3618aa029c00b003207a402f80531286015c4a3405f925224c402bc0e70375014e061807900ae027a01bc4ef0d5500d604980188063002c00c8b8b03d200dc01a800b019e11dc10080470bf219140188857076e01ac3464037819e082c01ac00b16fa0eec0dd874907820f0c3a3874d14e20a040fc8237007a145a017c05f06cd006600583c10776006c01a896513ba019c00c8157005e26e4029811110d221bc4058009034a00da029c00b005e26e41e0803512ca277400c815700ce0eec00d87a30f5a1d441fd81a50c8a00de4c583eb075200da017c00b0032019c4ee801b006a25945518089131604444e240198016019c4ee83bb003600d44b280c9022200bc00c89b9084a2a8c1f5898b026a01ec003402f80160f0400d803512ca06bc1a281dd13150066005801b077600d44b280670192044421781e307f2044c085810f003200bc1f5885f01aa001c010816f12fe0f7c43e8a571342269c2878053044e0e2206ac00b077600d409640c98016019c4ee83c10776006c01a8965011226e400480c90b721c8c5a5800b0782006c064803512ca16e439183eb0776219c1d4800705be05bc0a787c68193002c4dc83c10776006c01a896508061e54401810d034a1c844c58315098a29d41e7845d0c990226005806713ba0f041dd801b006a25942128aa3131604d412a800707d601ee5188767020a04a2033c00b0432002c57989b500322b7c49b89a705b6019a01ac00b0786045c00589dd006a01c6579800a806b002c1e08b59003200d406a8088806f01c4003403580160f0408a8b57000e24dc08e8019136a046c07d80ff006e26dc41789a705b600d421283eb038100de4bf8007126e054c06482d9006a10941e383eb10fa0584287819909e203b403d403581d226e42ca8035023e00da01ac26d006a1f0208ac00b0902057c08d80f90fc1006600583c3078205b44b28019035e0d144c582c90436045200cc00b02da27741dd83c3027e25fc4e3800702de00644dc814d08490066005897f13ba1adc1e183bb029a00620b7c965026a245c4c5413f801604fc39a849a82db002c1e087828027004c30981f08073002c30983050441000e08b868d0016006c00180ef171609ec100874d0e5a002c2ef86ab00ca1fec1e0873d0e8e0dcc01c83f907f619142fb885f03d9000e001879c82d71cc439b82810e6505a620181b48007080400d800302bb045c3a4400380161d343fd873d07821d1c056840900ca0aa400182ca82ab11cc23a80e882a30cd4196866082970cac17881c7137d05163dd81a50fa1028e0d080a2827b0b9c17589fd02de1bca08bc3bb00150196032851a80030d6c000406580160f0c19284a102d6045c24c8065007e05b405a82b2822f002c24d845700c9038e1e0800a80cb002c165806501c60f04007811a81c7148c01f800b07860b2c25085230ab2245c13540298a6200a2070c45f0d51035e025834c816b003c00180908097012c50a401786520cb400b400f801e06fc4f580fb115e14aa056c0ad0a3502a617e8354814b0c6419d409b84a60cea03ac30f067501be19b833a80cb0c7419d405f86360cea02cc2b5067500361f3800c808f07f402f4045803608fa020c489056d00de1ce83168033129400c401f853a2e2a00dc3c30015000600082fa8017000433c4009813602a2001c2af0675000603283bf0012146c1f5801b00ca17cc00182b10001000e00580650006002428d801b003e02b401b85ab0ac2038c19d81fd040a2e34023863a806f01642368492803f0194004851b07d6006c000c0010019002e00480650be601d428d40038a360024001801f008a01bc31285e301ae215c01b800b16b200940208771091a029415a80b0814b002428d801f008a01bc001862501ae215c01b82ad00150106001806f0a36035c42b8009003e01143cd8041067601642d9857101c2000c5c5888d154900de001879b0bc600dc3b88041014a0cea020c33506ea16f201bc0030f36178c13980b50ec6010401b833a81af000c022806f0f36006c3ca801f0a3600241ba869280df0efc02280090a360fac00d800c808b007c0228008803f000c00f800906fe035c28d83eb0036038c0c7833b048a0efc006801b01ae002c5ab80090a360fac00a848f000202b40f58601000e2e2c269806e803f007c39840d78a36002400180d7022e178c0524117868e002206bc0090a360cec06b85f300eb0efc03a40d7800618943fd80010ec600f43cd8037806e2e2a059c0b30e52069438840b3833e068440640a3833e1eda00dc003076a1a5a004c009077e0192004c00900ca005442b83b50f3a1914146868c8013019400480010a360ed400d87fb0015006e08b81b9059a0c4400d406580061a5a01bc2f7142616cc2b885ab0ac2152c059401784760cea00ac0150691000e01b800300160194001851b071e042400b811b0986052a024c0490fa5019601b80590b5615dc032810900062dfc1a7851680cb002c001c003027a0192001c0650a36000c01b838f014600461fb814d0022108a051c02d07ee05741098251081d01960328037002f01642d5857706d5000e00180a3002e1fec000851b07ee1e7437c86448147035c28d80370ff600041c781b9029a13142b288af02a9005e00b803700b216ac2bb81890222))) (q (q (ReplayFast.packedGroup 6 0xee4cc803b132900e622b801b01b200c401c400f800a115c071811b01f603fc012801b01b200c40078039809e00e201dc8f5132600ec49a400f81c6046c07d804b001e128452c404b800a115c071811b01f603f401280710062025c01b8023048a01b41348165006e01c401581fb0c5202641048705009100de1fb827e805b002401b8041005a04bc3c58012806f0104004830c806b06240e181fd0f6e047c406402b801200c412e80310d6e00ac01a8195008204bc08182be806b01ac01886b70057001c08f80410055009e40d881d080e2062011c03100ce006c08b804d00f6020400c828500fa020c00381750046009c01a89b301ae0a5401b835301ea037449d4027937e26c421283d707b20f6c0b040238062019c00d81170102020c00381750046012c4df89b1084a0f6c02d83c71302266c07b80c51292009c56f8939013a031c16d86b90146169a041c0310106012c0cb89be8107045c035407d803200c4033801b022e013403d808100fa020c003806b009606544cd408388660e84144407d822e00641428083006e006c21980670062082403e82db011e2034438808904161f24013c02703bd023e08b8019050a020c01b83a1000e022608b803100d6012c046893880fb08241fc80e9060e214c20383cf109d00de033803112ae254c0258295153607641a98941129e037401b892702620b6c03e80068107006c219818907f2045c018806706be218c42287ff10b613b40aa82d504460ddc1cf83a110be12ac00381b1105217ba040c989131e0a5406b803503b20d4c00c894d1322261406e818501ea24ca03dc04d00ce0b5c00c812b081101ae0208130809b00644c3801b00ce00c40268433135a045c0358035000e26ac143835900f61af404180811349020e21283c707b6016c4be8995019605ea040c26713390136033803101020d7c1ac8951135601344ea40819716006c0fe87fe80f7205c36381a50fad01e616b830680cf019c004c0090009019e00d803100ce26ec02581ad006a0bbc42b406780ce03a4018807906f22e2a03cc32f04b9019e033806b000e00c4551898d000a009c03c86b7023e051203cc067006201e42048047084901e61978b8e80d7010426d40678b46001422c80270b09017e001862a80b30d7c4ab403580962aea007c00f00a9000601a800080af00fc0b3400b81de002a029c309001501161de800a80870c0c00540418432002a01bc123001500c64ee800a8053126400540278902002a010c47f0015002623e800a800b126c0054001801600145978000800b002c004891f000a24440008041078200644908499012203e407d890d121e008404a8031123a246c482892310f6030414780288013002c00083c10236002c48e828b004e28d4002891100020bb44868175001201040a983bb078603c407d890f028602bc1e384251249009e002891100020bb4486817500320254482891d00460e2c05e80368013002c002800100820f0400c8921093229740128b590162247448d80090a5e21ec4918031004e247a018c0ab06160fac080827501710026005800107820eec004890d023603ec48780f1004a2d6400c849914ba02c4002891102ea01040a98a3502860f1c013891f0d1202ac022402780160014488801900020eec004890d012a241448e891b044e05d4490828b011e03ac47e40098492002a002c00b000201040ad83c1078600940d6818b0c51000600583c3121200044888043000a002c48880270782002408887510402058a004c00b07860eec5518925004e01041e0886900120fac1d4890d07422472013c00b07860c5419c804102a60eec1e08031094a009c5518111124a00241e383eb075224340d6891d0dda062c1d0890f1232200c10581268087002c000891107860eec1e0818900a61adc5518043124a100c36e405380160f0c4888005861206b2000c0570002014c35b40018016015c1e18041066624240a983bb0032248448e891b00b224340798125124a023c04a88fd120a001448c85b70002248a02ec1e90015016600581e90605015e00589090776015c00c40538016066c48483bb0032014c02bc135121a07a40994053801601041dd83c10786062402186dd080624945a58424808700c401383831211010600583c1078606bc488811d121216b412a811103ba0d1201bc08f11f900c603282d0804f002c00c81e9004e00c42b6856f0ae6132c020820b006e002c1e181170e6e1ccc2018a108083002c39683c30e9a0f0401b81170e8e10343a440318016014c23f8031006a01040138b7f00860d84194832d00b20ba2029c00b006200d4020802716fe010c3c080530e5a102419781e5054a0d842b6855505c20b8c0e68579073e0eec3a4405380ae009a021c00b006e0f041e1811700860b0c15e88fd00ae014c3a4405784160172029c4730e5a1d3405f8747039a100c162404382d6082c3a6874905021d1a013c027006a24644e18b7f05862702013c0270083023c00c4027804e08240188b7d008614b400584a5003207a40f7847f0279009e104803116fa010c0058357094a00640f480d10462082402082010c2e187c02980270102132449f81b10695014e005847f041200643ef8059019a014a020c00b094a00640f482090bbe1aac396840907861d342cf8749010601040b940538016) (ReplayFast.packedGroup 5 0xfec322885f029a0fac21140138de217d2003c1a10dde002c5c5800f0e5a0e3c218819b086600241fb82ab00221912001c39d034a000c007872c800727140d287490342066c00380e30005001e000811f0dde00342ed8b7f02d229c411b81090e7a2d2c1fb838080071ac40d287468003019405b80190ff6006c28d80d90bee004c0a480b5000e002c03280b70032006c28d80d90bee004c0a487fb016a038416780630002001c0018b8d10ae0a7428b4007801e001c02b400d801a100c007801b163d003600b800d0806008e00d874c802f101c0238644801b07f40068403002e0d8c01240178546005c5bf80650595005e1518019040600341b981b3080e100c23983f9054a0a9c204802707420b94175807f00de01cc2ba81d5099e172459a801b0046005a013c373036611cc01383a70b12133c0e8801b0045009e08f80258036062200bc0ad16fe08dc00d87db10261ffc00b8a068047082440983cf0e250036101840708060fe40fe839d094a008c0228813001a1c4a011c1cb094a201c2f688050e1e0f941e78a75029a008c118845b08ba1154050815880472d2c1e78a75029a192422e88ae800b024c002401f812a001200cc0290009003e02e80048013002439e40038016006c02f801f0006186a004c29d0e99001600480050056006c00780e3004a009c00c8022804f001408e81af00e203941838960804b00142d6401986520cd4017400f8032038c002801b001e16b400280238a0a001408e81ff000a06bc0158757016625840878086801f001408e807100ce06bc1ac811912c601e44b0400580820012003c3390c9100160028007003600c419c8649062a1bb45b44007804600f401183570032003c0a98031007e09ac0b3836f01a60d9c45c8027000e023401d4007803200b4003802b028e0d341418269053e00942a140278462037a012c033041a08443d84023804a00fc0158009005a001c00d8031004a00d40388023048a009c0338019001e09ac01b808b15be02340528085024227ec0a88058806f01c4011824504d2013400d8009006200dc05d8424806f01c4033807705b60122012c3f7004a01c403380190036003c0168007001200c401b8b4b007201a45c7807100620d640a58b2d01d100e6090838500aa09dc180809b0c5900de00d80090062036c212402788ae0012012c01b001e0ccc0168065020e0b2a007c0e3023603ec007802509420c8c52c4025801e0d5c00280e3023603ec07f80fd01e20064012801b01b200240a980710062025c1b780d306ce00dc01c8051015205c40fd86290db201d40be826905060a7c2a28a350282260c4bd8433004d)) (q (ReplayFast.packedGroup 3 0x10c3a4872d06be00241ac83f700c2015400882c3000a007c4804011854e11e41b98191166a23941fd8575036219142af87d5153d003635580e30e8e001c00d874d022e1d24001800f0376010c4b480530359001e071801b0002004c3a387510d562dfc3a68007046e045c39e874908e600341f684a90412029c008818d079d001e3a3874d000e1d4408b8749166a2c3456a40138c8a1d1c00386ab001e1cb400d87510e9a045c1fe8749002610da003c75101c60574000874703361aac5bf800d00061d341f8800f0e5a17d42c185770ad61cf4008877f0c89000e2188003001e1cb41c781a10dde066c003868f07f2) (q (ReplayFast.packedGroup 2 0xe00a81170006003c0028645000e1a3411586fe800f006c42b4005808e000e08b80230d561d2400186ef01c61d1c5ae857f0a160d140d08137001e02fa001c6ab01c61d1c00d874d022e1d24001800f0376001421d85990a0e04ea002c001000e002c5c58b7f001a003c00d86ab0e9a038c3a381170376) (ReplayFast.packedGroup 1 0x408b868c8003038c34b800116fe000c007801c8007000c00a837306c6047c1528005072a15d40fe8409004201fa002c363023e04440d982c10271))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17827 : (runProg 6 (evenMask 217) (s17827,get4 s17827 0) p17827).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1_H4_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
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
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z324 := (m.upC 6 1 [4, 14] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z520 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z637 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z658 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z660 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z914 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z916 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1123 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1353 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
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
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2254 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2264 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2326 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2330 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2377 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2380 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2382 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2409 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2439 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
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
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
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
  have Z2872 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2873 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2875 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2877 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3020 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3033 := (m.upC 58 0 [56, 50, 26] (by decide))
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
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3183 := (m.upC 61 0 [60, 29] (by decide))
  have Z3190 := (m.upC 61 0 [57, 29] (by decide))
  have Z3192 := (m.upC 61 0 [53, 29] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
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
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4317 := (m.poolC true [26, 31] [2] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4553 := (m.poolC true [41, 42] [2] 0 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [13, 19, 44] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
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
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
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
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5068 := (m.poolC true [19, 21, 50] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5118 := (m.poolC true [19, 31, 42] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [19, 31, 49] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [19, 44, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [19, 49, 50] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [19, 49, 55] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [19, 49, 62] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [19, 52, 62] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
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
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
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
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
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
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [47, 52, 55] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [49, 50, 52] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [12, 18, 39] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [23, 27, 46] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  intro h8 h28 h30 h64 h68 h76 h78 h84 h90 h93 h96 h100 h116 h128
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u68 := posOk (f:=f) (i:=68) ((cell (p:=z) (x:=3) (s:=1) (by decide) (by decide)).mpr h68)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u4 := (R u68 Z141 68)
  have u66 := (R u100 (R u76 (R u68 Z182 68) 76) 100)
  have u72 := (R u100 (R u76 (R u68 Z185 68) 76) 100)
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u36 := (R u100 Z1818 100)
  have u99 := (R u116 (R u100 (R u68 Z1854 68) 100) 116)
  have u98 := (R u116 (R u100 (R u68 Z1860 68) 100) 116)
  have u104 := (R u116 (R u100 (R u68 Z1863 68) 100) 116)
  have u108 := (R u116 (R u100 (R u68 Z1864 68) 100) 116)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u71 (R u68 (R u65 Z115 65) 68) 71)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s17827 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z5636 u96 96),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u62 (R u30 Z1516 30) 62),Z2829,(R (R Z4914 u78 78) u84 84)⟩,⟨⟨(R u76 Z523 76),Z6102,(R u76 Z523 76),(R u76 Z523 76)⟩,Z1977,(R u121 Z3048 121),(R Z5044 u78 78)⟩,⟨⟨(R u65 Z849 65),Z7069,(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z2318 u46 46) u61 61),Z3501,(R Z5205 u90 90)⟩,⟨⟨(R u7 Z1146 7),(R Z7649 u28 28),(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u121 Z2541 121),Z3784,(R Z5393 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z5755,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1604 u96 96),Z2868,(R (R Z4944 u78 78) u90 90)⟩,⟨⟨(R u93 Z637 93),(R Z6218 u108 108),(R u93 Z637 93),(R u93 Z637 93)⟩,(R (R Z2055 u8 8) u36 36),(R u126 Z3207 126),(R Z5068 u84 84)⟩,⟨⟨Z935,(R (R Z7163 u104 104) u108 108),Z935,Z935⟩,(R u126 Z2386 126),Z3577,Z5298⟩,⟨⟨Z1195,(R (R (R Z7743 u28 28) u98 98) u104 104),Z1195,Z1195⟩,Z2632,Z3835,(R Z5410 u90 90)⟩⟩,⟨⟨⟨(R (R Z297 u72 72) u78 78),Z5794,(R (R Z297 u72 72) u78 78),(R (R Z297 u72 72) u78 78)⟩,(R Z1788 u36 36),(R u57 Z2939 57),(R (R Z4985 u78 78) u96 96)⟩,⟨⟨(R u7 Z714 7),(R Z6434 u108 108),(R u7 Z714 7),(R u7 Z714 7)⟩,Z2145,Z3323,(R (R Z5124 u84 84) u96 96)⟩,⟨⟨(R Z1044 u29 29),(R Z7297 u28 28),(R Z1044 u29 29),(R Z1044 u29 29)⟩,Z2435,Z3677,(R (R Z5343 u90 90) u96 96)⟩,⟨⟨(R u121 (R u93 Z1280 93) 121),(R (R Z7771 u98 98) u104 104),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u116 (R u100 Z2706 100) 116),Z3882,Z5477⟩⟩,⟨⟨⟨Z436,Z5850,Z436,Z436⟩,Z1922,(R (R u121 Z2964 121) u125 125),(R Z5022 u78 78)⟩,⟨⟨Z754,(R Z6642 u99 99),Z754,Z754⟩,Z2210,Z3384,(R Z5181 u84 84)⟩,⟨⟨Z1114,(R Z7512 u28 28),Z1114,Z1114⟩,(R (R Z2475 u46 46) u64 64),Z3735,(R Z5375 u90 90)⟩,⟨Z1390,(R Z2769 u125 125),(R Z4280 u90 90),(R Z5608 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z5641 u96 96),(R u1 Z18 1),(R u1 Z18 1)⟩,Z1553,Z2838,(R Z4927 u78 78)⟩,⟨⟨(R Z545 u67 67),(R Z6130 u28 28),(R Z545 u67 67),(R Z545 u67 67)⟩,(R u7 Z1987 7),(R u121 Z3058 121),(R Z5050 u78 78)⟩,⟨⟨Z864,(R Z7090 u104 104),Z864,Z864⟩,Z2330,Z3512,(R Z5238 u96 96)⟩,⟨⟨(R u71 Z1161 71),(R Z7691 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u121 Z2548 121),Z3792,(R Z5397 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z5766,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,(R u1 Z1666 1),Z2874,(R (R Z4948 u78 78) u90 90)⟩,⟨⟨Z653,(R Z6310 u28 28),Z653,Z653⟩,(R u57 Z2095 57),(R (R Z3233 u61 61) u64 64),(R (R Z5073 u84 84) u90 90)⟩,⟨⟨Z954,(R Z7197 u104 104),Z954,Z954⟩,Z2401,Z3635,Z5304⟩,⟨⟨Z1212,(R (R (R Z7750 u28 28) u99 99) u108 108),Z1212,Z1212⟩,(R u116 Z2643 116),Z3858,(R Z5414 u90 90)⟩⟩,⟨⟨⟨(R u71 Z326 71),Z5801,(R u71 Z326 71),(R u71 Z326 71)⟩,Z1893,(R u57 Z2947 57),(R (R Z4989 u78 78) u96 96)⟩,⟨⟨(R u7 Z723 7),(R Z6494 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R (R Z2162 u46 46) u58 58),Z3333,(R Z5146 u84 84)⟩,⟨⟨(R u93 Z1054 93),(R Z7359 u28 28),(R u93 Z1054 93),(R u93 Z1054 93)⟩,Z2446,Z3707,(R (R Z5347 u90 90) u96 96)⟩,⟨⟨(R (R Z1312 u28 28) u58 58),(R Z7822 u99 99),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,Z2731,Z3886,Z5500⟩⟩,⟨⟨⟨Z459,Z5856,Z459,Z459⟩,Z1928,Z3018,(R Z5030 u78 78)⟩,⟨⟨(R (R Z779 u8 8) u12 12),(R Z6698 u108 108),(R (R Z779 u8 8) u12 12),(R (R Z779 u8 8) u12 12)⟩,(R Z2238 u108 108),Z3415,(R Z5187 u84 84)⟩,⟨⟨(R Z1124 u94 94),(R Z7584 u108 108),(R Z1124 u94 94),(R Z1124 u94 94)⟩,(R (R Z2503 u108 108) u128 128),Z3756,(R Z5380 u90 90)⟩,⟨(R u76 Z1430 76),(R u126 Z2806 126),(R Z4317 u96 96),(R Z5619 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R Z5646 u96 96),(R u65 Z32 65),(R u65 Z32 65)⟩,Z1572,Z2855,(R Z4932 u78 78)⟩,⟨⟨(R u76 (R u68 Z583 68) 76),(R Z6154 u108 108),(R u76 (R u68 Z583 68) 76),(R u76 (R u68 Z583 68) 76)⟩,(R u7 Z1996 7),(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5054 u78 78)⟩,⟨⟨Z879,(R Z7123 u104 104),Z879,Z879⟩,Z2339,Z3524,(R Z5242 u96 96)⟩,⟨⟨(R u71 Z1169 71),(R Z7696 u28 28),(R u71 Z1169 71),(R u71 Z1169 71)⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3808,(R Z5401 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z5777,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,(R (R Z1706 u98 98) u99 99),Z2878,(R (R Z4953 u78 78) u96 96)⟩,⟨⟨(R u30 Z658 30),(R Z6334 u108 108),(R u30 Z658 30),(R u30 Z658 30)⟩,(R u121 Z2117 121),Z3257,(R (R Z5082 u84 84) u90 90)⟩,⟨⟨(R (R Z968 u67 67) u84 84),(R Z7222 u104 104),(R (R Z968 u67 67) u84 84),(R (R Z968 u67 67) u84 84)⟩,Z2408,Z3645,(R Z5321 u90 90)⟩,⟨⟨Z1235,(R Z7756 u28 28),Z1235,Z1235⟩,(R Z2665 u99 99),Z3862,(R Z5432 u96 96)⟩⟩,⟨⟨⟨(R (R u71 (R Z333 u67 67) 71) u72 72),Z5814,(R (R u71 (R Z333 u67 67) 71) u72 72),(R (R u71 (R Z333 u67 67) 71) u72 72)⟩,Z1900,(R u121 Z2952 121),(R Z5014 u78 78)⟩,⟨⟨(R u71 Z739 71),(R (R Z6550 u28 28) u104 104),(R u71 Z739 71),(R u71 Z739 71)⟩,(R (R Z2188 u98 98) u108 108),Z3341,(R Z5158 u84 84)⟩,⟨⟨Z1072,(R (R Z7446 u28 28) u99 99),Z1072,Z1072⟩,Z2451,Z3713,(R (R Z5351 u90 90) u96 96)⟩,⟨(R Z1363 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z4069 u78 78) u96 96),Z5507⟩⟩,⟨⟨⟨(R (R (R Z491 u66 66) u78 78) u90 90),Z5867,(R (R (R Z491 u66 66) u78 78) u90 90),(R (R (R Z491 u66 66) u78 78) u90 90)⟩,(R (R Z1948 u46 46) u54 54),(R u57 Z3022 57),(R Z5034 u78 78)⟩,⟨⟨Z811,(R Z6936 u28 28),Z811,Z811⟩,Z2243,Z3425,(R Z5197 u90 90)⟩,⟨⟨Z1129,(R Z7591 u28 28),Z1129,Z1129⟩,Z2507,Z3762,(R Z5384 u90 90)⟩,⟨(R u93 Z1487 93),(R u126 Z2813 126),Z4553,(R Z5624 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z5744,(R u1 Z42 1),(R u1 Z42 1)⟩,(R u93 Z1594 93),Z2862,(R (R (R Z4939 u78 78) u90 90) u96 96)⟩,⟨⟨Z599,(R Z6194 u28 28),Z599,Z599⟩,(R u71 Z2023 71),(R u116 Z3106 116),(R (R Z5060 u84 84) u96 96)⟩,⟨⟨(R (R (R Z911 u66 66) u84 84) u90 90),(R Z7140 u104 104),(R (R (R Z911 u66 66) u84 84) u90 90),(R (R (R Z911 u66 66) u84 84) u90 90)⟩,(R Z2346 u125 125),Z3564,Z5279⟩,⟨⟨(R u71 Z1175 71),(R (R Z7737 u28 28) u108 108),(R u71 Z1175 71),(R u71 Z1175 71)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3828,(R Z5406 u90 90)⟩⟩,⟨⟨⟨(R Z269 u8 8),Z5783,(R Z269 u8 8),(R Z269 u8 8)⟩,Z1731,(R (R Z2902 u54 54) u64 64),(R (R Z4981 u78 78) u96 96)⟩,⟨⟨(R u30 Z669 30),(R Z6382 u104 104),(R u30 Z669 30),(R u30 Z669 30)⟩,(R u121 Z2125 121),(R (R Z3261 u125 125) u128 128),(R Z5093 u84 84)⟩,⟨⟨(R (R (R Z994 u4 4) u28 28) u52 52),(R Z7254 u28 28),(R (R (R Z994 u4 4) u28 28) u52 52),(R (R (R Z994 u4 4) u28 28) u52 52)⟩,Z2430,Z3663,(R Z5325 u90 90)⟩,⟨⟨(R u121 (R u93 Z1274 93) 121),(R (R Z7762 u28 28) u104 104),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u116 (R u100 Z2698 100) 116),Z3868,(R Z5441 u96 96)⟩⟩,⟨⟨⟨(R u65 Z418 65),Z5841,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1914,(R u121 Z2957 121),(R Z5018 u78 78)⟩,⟨⟨(R u71 Z746 71),(R (R Z6610 u98 98) u104 104),(R u71 Z746 71),(R u71 Z746 71)⟩,Z2196,Z3376,(R Z5172 u84 84)⟩,⟨⟨(R u30 Z1093 30),Z7458,(R u30 Z1093 30),(R u30 Z1093 30)⟩,Z2459,Z3725,(R Z5367 u90 90)⟩,⟨Z1372,Z2757,(R Z4116 u78 78),(R Z5602 u96 96)⟩⟩,⟨⟨⟨(R Z515 u12 12),(R Z6062 u28 28),(R Z515 u12 12),(R Z515 u12 12)⟩,(R (R Z1972 u98 98) u104 104),(R u57 Z3033 57),(R Z5038 u78 78)⟩,⟨⟨(R u65 Z840 65),(R Z6995 u28 28),(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z2264 u12 12) u36 36),Z3469,(R Z5201 u90 90)⟩,⟨⟨(R u7 Z1139 7),(R Z7596 u28 28),(R u7 Z1139 7),(R u7 Z1139 7)⟩,(R u57 Z2516 57),Z3778,(R Z5389 u90 90)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),Z2825,(R (R (R Z4905 u78 78) u84 84) u90 90),(R Z5631 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z5638 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u62 (R u30 Z1518 30) 62),Z2830,(R (R Z4920 u78 78) u84 84)⟩,⟨⟨(R u76 Z526 76),Z6110,(R u76 Z526 76),(R u76 Z526 76)⟩,(R u7 Z1981 7),(R u121 Z3055 121),(R Z5045 u78 78)⟩,⟨⟨(R u65 Z851 65),(R Z7072 u28 28),(R u65 Z851 65),(R u65 Z851 65)⟩,(R (R Z2319 u46 46) u61 61),Z3505,(R Z5206 u90 90)⟩,⟨⟨(R u7 Z1148 7),(R Z7651 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u121 Z2542 121),Z3786,(R Z5394 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z5758,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1614,Z2869,(R (R Z4945 u78 78) u90 90)⟩,⟨⟨(R u93 Z641 93),Z6222,(R u93 Z641 93),(R u93 Z641 93)⟩,Z2083,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128),(R Z5070 u84 84)⟩,⟨⟨Z938,(R Z7164 u104 104),Z938,Z938⟩,(R u126 Z2388 126),Z3579,Z5300⟩,⟨⟨Z1197,(R (R (R Z7744 u28 28) u98 98) u108 108),Z1197,Z1197⟩,(R Z2634 u52 52),Z3837,(R Z5411 u90 90)⟩⟩,⟨⟨⟨(R (R u7 Z317 7) u8 8),Z5796,(R (R u7 Z317 7) u8 8),(R (R u7 Z317 7) u8 8)⟩,(R Z1789 u36 36),(R u57 Z2940 57),(R (R Z4986 u78 78) u96 96)⟩,⟨⟨(R u7 Z716 7),(R Z6454 u28 28),(R u7 Z716 7),(R u7 Z716 7)⟩,Z2151,Z3324,(R (R Z5125 u84 84) u96 96)⟩,⟨⟨Z1046,(R Z7302 u104 104),Z1046,Z1046⟩,Z2437,Z3689,(R (R Z5344 u90 90) u96 96)⟩,⟨⟨(R u30 Z1293 30),(R (R Z7787 u104 104) u108 108),(R u30 Z1293 30),(R u30 Z1293 30)⟩,(R u116 (R u100 Z2709 100) 116),Z3883,Z5479⟩⟩,⟨⟨⟨Z440,Z5851,Z440,Z440⟩,Z1923,(R u126 (R u121 Z2992 121) 126),(R Z5027 u78 78)⟩,⟨⟨Z758,(R (R Z6674 u104 104) u108 108),Z758,Z758⟩,Z2212,Z3385,(R Z5182 u84 84)⟩,⟨⟨Z1115,(R (R Z7524 u28 28) u99 99),Z1115,Z1115⟩,(R (R Z2477 u46 46) u64 64),Z3737,(R Z5376 u90 90)⟩,⟨Z1391,(R Z2770 u125 125),(R Z4292 u90 90),(R Z5610 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5642 u96 96),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1560,Z2852,(R Z4928 u78 78)⟩,⟨⟨(R u76 (R u68 Z574 68) 76),(R Z6138 u98 98),(R u76 (R u68 Z574 68) 76),(R u76 (R u68 Z574 68) 76)⟩,(R u7 Z1990 7),(R u121 Z3059 121),(R Z5051 u78 78)⟩,⟨⟨Z868,(R Z7097 u28 28),Z868,Z868⟩,Z2332,Z3515,(R Z5239 u96 96)⟩,⟨⟨(R u71 Z1163 71),(R (R Z7692 u28 28) u104 104),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u121 Z2550 121),Z3803,(R Z5398 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z5768,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u1 Z1672 1),Z2875,(R (R Z4949 u78 78) u90 90)⟩,⟨⟨Z654,(R Z6318 u98 98),Z654,Z654⟩,(R u57 Z2102 57),(R (R Z3234 u61 61) u64 64),(R (R (R Z5075 u84 84) u90 90) u96 96)⟩,⟨⟨(R (R Z964 u67 67) u84 84),(R Z7198 u108 108),(R (R Z964 u67 67) u84 84),(R (R Z964 u67 67) u84 84)⟩,Z2402,Z3641,Z5308⟩,⟨⟨(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R Z7751 u28 28) u99 99),(R (R (R Z1229 u72 72) u84 84) u96 96),(R (R (R Z1229 u72 72) u84 84) u96 96)⟩,(R u116 Z2646 116),Z3859,(R Z5415 u90 90)⟩⟩,⟨⟨⟨(R u71 Z330 71),Z5802,(R u71 Z330 71),(R u71 Z330 71)⟩,Z1894,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z4990 u78 78) u96 96)⟩,⟨⟨(R u7 Z725 7),(R Z6518 u108 108),(R u7 Z725 7),(R u7 Z725 7)⟩,(R (R Z2183 u98 98) u108 108),Z3335,(R Z5148 u84 84)⟩,⟨⟨Z1056,(R Z7413 u28 28),Z1056,Z1056⟩,Z2448,Z3708,(R (R Z5348 u90 90) u96 96)⟩,⟨Z1341,Z2735,(R (R Z4057 u78 78) u90 90),Z5502⟩⟩,⟨⟨⟨(R Z461 u12 12),Z5857,(R Z461 u12 12),(R Z461 u12 12)⟩,Z1931,(R u57 Z3019 57),(R Z5031 u78 78)⟩,⟨⟨(R (R Z780 u8 8) u12 12),(R Z6891 u28 28),(R (R Z780 u8 8) u12 12),(R (R Z780 u8 8) u12 12)⟩,(R (R Z2239 u99 99) u108 108),Z3417,(R Z5189 u84 84)⟩,⟨⟨(R Z1126 u94 94),(R Z7588 u28 28),(R Z1126 u94 94),(R Z1126 u94 94)⟩,(R (R Z2504 u104 104) u128 128),Z3759,(R Z5381 u90 90)⟩,⟨(R (R (R Z1442 u84 84) u90 90) u96 96),(R u126 Z2807 126),(R Z4440 u96 96),(R Z5620 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z5647 u96 96),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u93 Z1590 93),Z2856,(R Z4933 u78 78)⟩,⟨⟨(R u76 (R u68 Z586 68) 76),Z6174,(R u76 (R u68 Z586 68) 76),(R u76 (R u68 Z586 68) 76)⟩,(R u7 Z1997 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5055 u78 78)⟩,⟨⟨Z880,(R (R Z7132 u28 28) u104 104),Z880,Z880⟩,(R Z2342 u125 125),Z3545,(R Z5244 u96 96)⟩,⟨⟨(R u71 Z1171 71),(R (R Z7733 u28 28) u98 98),(R u71 Z1171 71),(R u71 Z1171 71)⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3823,(R Z5402 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z5779,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,Z1718,Z2888,(R Z4959 u78 78)⟩,⟨⟨(R u30 Z660 30),Z6338,(R u30 Z660 30),(R u30 Z660 30)⟩,(R u121 Z2119 121),(R (R Z3258 u125 125) u128 128),(R (R Z5085 u84 84) u90 90)⟩,⟨⟨(R Z969 u67 67),(R Z7238 u28 28),(R Z969 u67 67),(R Z969 u67 67)⟩,Z2409,Z3647,(R Z5322 u90 90)⟩,⟨⟨(R u57 Z1239 57),(R Z7758 u28 28),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u116 Z2693 116),Z3863,(R Z5434 u96 96)⟩⟩,⟨⟨⟨Z387,Z5815,Z387,Z387⟩,Z1902,(R u121 Z2953 121),(R Z5015 u78 78)⟩,⟨⟨(R u71 Z740 71),(R (R Z6554 u28 28) u108 108),(R u71 Z740 71),(R u71 Z740 71)⟩,Z2189,Z3372,(R Z5162 u84 84)⟩,⟨⟨Z1076,(R Z7447 u28 28),Z1076,Z1076⟩,Z2452,Z3716,(R Z5364 u90 90)⟩,⟨(R Z1364 u28 28),(R (R Z2744 u54 54) u61 61),(R (R Z4071 u78 78) u96 96),(R Z5599 u96 96)⟩⟩,⟨⟨⟨Z493,Z5869,Z493,Z493⟩,(R (R Z1949 u46 46) u54 54),(R u57 Z3029 57),(R Z5035 u78 78)⟩,⟨⟨(R u1 Z814 1),(R Z6961 u28 28),(R u1 Z814 1),(R u1 Z814 1)⟩,Z2245,Z3427,(R Z5198 u90 90)⟩,⟨⟨(R u7 Z1132 7),(R (R Z7592 u28 28) u104 104),(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R u57 Z2509 57),Z3763,(R Z5385 u90 90)⟩,⟨(R u93 Z1490 93),(R u126 Z2815 126),Z4555,(R Z5625 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z5747,(R u1 Z44 1),(R u1 Z44 1)⟩,(R u93 Z1595 93),Z2864,(R (R Z4941 u78 78) u90 90)⟩,⟨⟨Z606,(R Z6202 u98 98),Z606,Z606⟩,Z2038,(R (R Z3120 u108 108) u128 128),(R Z5064 u84 84)⟩,⟨⟨(R (R (R Z914 u66 66) u84 84) u90 90),(R (R Z7147 u98 98) u104 104),(R (R (R Z914 u66 66) u84 84) u90 90),(R (R (R Z914 u66 66) u84 84) u90 90)⟩,(R u126 Z2377 126),Z3568,Z5282⟩,⟨⟨Z1182,(R Z7738 u28 28),Z1182,Z1182⟩,(R Z2611 u98 98),Z3829,(R Z5407 u90 90)⟩⟩,⟨⟨⟨(R Z270 u8 8),Z5785,(R Z270 u8 8),(R Z270 u8 8)⟩,(R Z1734 u36 36),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z4982 u78 78) u96 96)⟩,⟨⟨Z705,(R Z6386 u108 108),Z705,Z705⟩,Z2131,(R Z3263 u125 125),(R (R Z5118 u84 84) u96 96)⟩,⟨⟨(R (R (R Z995 u4 4) u28 28) u52 52),(R Z7256 u28 28),(R (R (R Z995 u4 4) u28 28) u52 52),(R (R (R Z995 u4 4) u28 28) u52 52)⟩,Z2432,Z3665,(R Z5326 u90 90)⟩,⟨⟨(R u121 Z1276 121),(R (R Z7763 u28 28) u108 108),(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u116 (R u100 Z2700 100) 116),Z3875,(R Z5442 u96 96)⟩⟩,⟨⟨⟨(R u65 Z424 65),Z5844,(R u65 Z424 65),(R u65 Z424 65)⟩,Z1919,(R u121 Z2961 121),(R Z5019 u78 78)⟩,⟨⟨(R u71 Z748 71),(R (R Z6614 u98 98) u108 108),(R u71 Z748 71),(R u71 Z748 71)⟩,Z2198,Z3378,(R Z5176 u84 84)⟩,⟨⟨Z1103,(R (R Z7463 u98 98) u104 104),Z1103,Z1103⟩,Z2461,Z3729,(R Z5371 u90 90)⟩,⟨Z1375,Z2761,(R (R Z4261 u90 90) u96 96),(R Z5605 u96 96)⟩⟩,⟨⟨⟨(R Z518 u12 12),(R Z6074 u99 99),(R Z518 u12 12),(R Z518 u12 12)⟩,(R (R Z1973 u98 98) u104 104),(R u121 Z3045 121),(R Z5039 u78 78)⟩,⟨⟨(R u65 Z843 65),(R (R Z6996 u28 28) u104 104),(R u65 Z843 65),(R u65 Z843 65)⟩,(R (R Z2267 u12 12) u36 36),Z3471,(R Z5202 u90 90)⟩,⟨⟨(R u7 Z1141 7),(R Z7633 u28 28),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R u57 Z2518 57),Z3780,(R Z5390 u90 90)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z2826,(R (R (R Z4908 u78 78) u84 84) u96 96),(R Z5632 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z5639 u96 96),(R u1 Z15 1),(R u1 Z15 1)⟩,(R u62 (R u30 Z1519 30) 62),Z2831,(R (R Z4921 u78 78) u90 90)⟩,⟨⟨(R u76 Z529 76),Z6114,(R u76 Z529 76),(R u76 Z529 76)⟩,(R u7 Z1984 7),(R u121 Z3056 121),(R Z5046 u78 78)⟩,⟨⟨(R u65 Z853 65),(R Z7077 u104 104),(R u65 Z853 65),(R u65 Z853 65)⟩,(R (R Z2320 u46 46) u61 61),Z3509,(R Z5207 u90 90)⟩,⟨⟨(R u7 Z1149 7),(R Z7688 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u121 Z2544 121),Z3787,(R Z5395 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z5759,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R u30 Z1620 30),Z2872,(R (R Z4946 u78 78) u90 90)⟩,⟨⟨(R u93 Z644 93),Z6294,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u57 Z2086 57),Z3211,(R Z5071 u84 84)⟩,⟨⟨Z940,(R Z7166 u104 104),Z940,Z940⟩,(R u126 Z2391 126),Z3613,Z5301⟩,⟨⟨Z1200,(R (R Z7748 u28 28) u99 99),Z1200,Z1200⟩,(R Z2635 u52 52),Z3840,(R Z5412 u90 90)⟩⟩,⟨⟨⟨(R u71 Z324 71),Z5799,(R u71 Z324 71),(R u71 Z324 71)⟩,Z1871,(R u57 Z2945 57),(R (R Z4987 u78 78) u96 96)⟩,⟨⟨(R u7 Z719 7),(R Z6478 u108 108),(R u7 Z719 7),(R u7 Z719 7)⟩,(R (R Z2157 u46 46) u58 58),Z3326,(R (R Z5126 u84 84) u96 96)⟩,⟨⟨(R Z1049 u29 29),(R Z7322 u28 28),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2439,Z3690,(R (R Z5345 u90 90) u96 96)⟩,⟨⟨(R u30 Z1294 30),(R (R Z7809 u98 98) u104 104),(R u30 Z1294 30),(R u30 Z1294 30)⟩,(R u116 (R Z2714 u84 84) 116),Z3884,Z5492⟩⟩,⟨⟨⟨Z447,Z5853,Z447,Z447⟩,Z1924,(R u126 (R u121 Z2996 121) 126),(R Z5028 u78 78)⟩,⟨⟨Z768,(R Z6678 u104 104),Z768,Z768⟩,(R (R Z2236 u99 99) u108 108),Z3386,(R Z5183 u84 84)⟩,⟨⟨Z1121,(R (R Z7526 u28 28) u104 104),Z1121,Z1121⟩,(R (R Z2480 u46 46) u64 64),Z3738,(R Z5378 u90 90)⟩,⟨Z1392,(R u126 Z2800 126),(R Z4295 u90 90),(R Z5611 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z5644 u96 96),(R u65 Z29 65),(R u65 Z29 65)⟩,Z1563,Z2853,(R Z4929 u78 78)⟩,⟨⟨(R u76 (R u68 Z577 68) 76),(R Z6142 u99 99),(R u76 (R u68 Z577 68) 76),(R u76 (R u68 Z577 68) 76)⟩,(R u7 Z1992 7),(R u121 Z3060 121),(R Z5052 u78 78)⟩,⟨⟨Z875,(R Z7102 u104 104),Z875,Z875⟩,Z2334,Z3519,(R Z5240 u96 96)⟩,⟨⟨(R u71 Z1165 71),(R (R Z7693 u28 28) u108 108),(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u121 Z2551 121),Z3805,(R Z5399 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z5771,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,(R u65 Z1703 65),Z2876,(R (R Z4950 u78 78) u90 90)⟩,⟨⟨(R u30 Z655 30),(R Z6322 u99 99),(R u30 Z655 30),(R u30 Z655 30)⟩,(R u121 Z2112 121),Z3254,(R (R Z5079 u84 84) u90 90)⟩,⟨⟨(R (R Z966 u67 67) u84 84),Z7199,(R (R Z966 u67 67) u84 84),(R (R Z966 u67 67) u84 84)⟩,Z2404,Z3642,(R (R Z5314 u90 90) u96 96)⟩,⟨⟨(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R Z7753 u28 28) u99 99),(R (R (R Z1233 u72 72) u84 84) u96 96),(R (R (R Z1233 u72 72) u84 84) u96 96)⟩,Z2652,Z3860,(R Z5416 u90 90)⟩⟩,⟨⟨⟨(R u71 Z331 71),Z5805,(R u71 Z331 71),(R u71 Z331 71)⟩,Z1898,(R u121 Z2949 121),(R Z5012 u78 78)⟩,⟨⟨(R u71 Z733 71),(R (R Z6538 u28 28) u98 98),(R u71 Z733 71),(R u71 Z733 71)⟩,(R (R Z2186 u98 98) u108 108),Z3337,(R Z5150 u84 84)⟩,⟨⟨(R u93 Z1058 93),(R Z7434 u28 28),(R u93 Z1058 93),(R u93 Z1058 93)⟩,Z2449,Z3710,(R (R Z5349 u90 90) u96 96)⟩,⟨Z1353,(R (R Z2740 u54 54) u61 61),(R (R Z4059 u78 78) u90 90),Z5505⟩⟩,⟨⟨⟨(R Z462 u12 12),Z5859,(R Z462 u12 12),(R Z462 u12 12)⟩,Z1937,(R u57 Z3020 57),(R Z5032 u78 78)⟩,⟨⟨(R u76 Z791 76),(R Z6893 u98 98),(R u76 Z791 76),(R u76 Z791 76)⟩,(R (R Z2240 u99 99) u108 108),Z3422,(R Z5191 u84 84)⟩,⟨⟨(R Z1127 u94 94),(R (R Z7589 u28 28) u98 98),(R Z1127 u94 94),(R Z1127 u94 94)⟩,(R (R (R Z2505 u104 104) u108 108) u128 128),Z3760,(R Z5382 u90 90)⟩,⟨(R u93 Z1484 93),(R u126 Z2809 126),(R Z4448 u96 96),(R Z5622 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u67 67),(R Z5652 u96 96),(R (R (R u65 Z34 65) u66 66) u67 67),(R (R (R u65 Z34 65) u66 66) u67 67)⟩,(R u93 Z1591 93),Z2859,(R Z4934 u78 78)⟩,⟨⟨(R u76 (R u68 Z589 68) 76),Z6178,(R u76 (R u68 Z589 68) 76),(R u76 (R u68 Z589 68) 76)⟩,(R u71 Z2018 71),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5056 u78 78)⟩,⟨⟨Z882,(R (R Z7133 u28 28) u108 108),Z882,Z882⟩,(R Z2344 u125 125),Z3546,(R Z5245 u96 96)⟩,⟨⟨(R u71 Z1172 71),(R (R Z7734 u28 28) u99 99),(R u71 Z1172 71),(R u71 Z1172 71)⟩,(R (R Z2584 u52 52) u58 58),Z3826,(R Z5403 u90 90)⟩⟩,⟨⟨⟨Z247,Z5780,Z247,Z247⟩,Z1720,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4960 u78 78)⟩,⟨⟨Z663,(R Z6362 u28 28),Z663,Z663⟩,(R u121 Z2121 121),(R (R Z3259 u125 125) u128 128),(R (R Z5086 u84 84) u90 90)⟩,⟨⟨Z971,(R Z7248 u28 28),Z971,Z971⟩,Z2413,Z3649,(R Z5323 u90 90)⟩,⟨⟨(R u57 Z1250 57),(R (R (R Z7759 u28 28) u104 104) u108 108),(R u57 Z1250 57),(R u57 Z1250 57)⟩,(R u116 (R u100 Z2695 100) 116),Z3864,(R Z5436 u96 96)⟩⟩,⟨⟨⟨(R u1 Z389 1),Z5825,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1903,(R u121 Z2955 121),(R Z5016 u78 78)⟩,⟨⟨(R u71 Z742 71),(R Z6566 u28 28),(R u71 Z742 71),(R u71 Z742 71)⟩,Z2191,Z3373,(R Z5163 u84 84)⟩,⟨⟨(R u30 Z1081 30),(R (R Z7449 u28 28) u108 108),(R u30 Z1081 30),(R u30 Z1081 30)⟩,Z2453,Z3719,(R Z5365 u90 90)⟩,⟨(R Z1365 u28 28),(R Z2745 u61 61),(R (R Z4072 u78 78) u96 96),(R Z5600 u96 96)⟩⟩,⟨⟨⟨Z509,Z5870,Z509,Z509⟩,Z1959,(R u57 Z3030 57),(R Z5036 u78 78)⟩,⟨⟨(R u1 Z817 1),(R Z6992 u28 28),(R u1 Z817 1),(R u1 Z817 1)⟩,Z2248,Z3430,(R Z5199 u90 90)⟩,⟨⟨(R u7 Z1135 7),(R (R Z7593 u28 28) u108 108),(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R u57 Z2512 57),Z3775,(R Z5387 u90 90)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R u126 Z2816 126),Z4584,(R Z5626 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z45 1),Z5751,(R u1 Z45 1),(R u1 Z45 1)⟩,Z1597,Z2865,(R (R Z4942 u78 78) u90 90)⟩,⟨⟨(R Z620 u29 29),(R Z6206 u99 99),(R Z620 u29 29),(R Z620 u29 29)⟩,Z2044,(R u126 Z3204 126),(R Z5066 u84 84)⟩,⟨⟨(R (R (R Z916 u66 66) u84 84) u90 90),(R (R Z7153 u99 99) u104 104),(R (R (R Z916 u66 66) u84 84) u90 90),(R (R (R Z916 u66 66) u84 84) u90 90)⟩,(R u126 Z2380 126),Z3572,Z5292⟩,⟨⟨Z1187,(R (R (R Z7741 u28 28) u98 98) u99 99),Z1187,Z1187⟩,Z2613,Z3830,(R Z5408 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z294 u66 66) u72 72) u78 78),Z5786,(R (R (R Z294 u66 66) u72 72) u78 78),(R (R (R Z294 u66 66) u72 72) u78 78)⟩,(R Z1735 u36 36),(R u116 Z2911 116),(R (R Z4983 u78 78) u96 96)⟩,⟨⟨(R u7 Z710 7),(R Z6410 u28 28),(R u7 Z710 7),(R u7 Z710 7)⟩,Z2138,Z3319,(R (R Z5120 u84 84) u96 96)⟩,⟨⟨(R (R (R Z996 u4 4) u28 28) u52 52),(R (R Z7283 u104 104) u108 108),(R (R (R Z996 u4 4) u28 28) u52 52),(R (R (R Z996 u4 4) u28 28) u52 52)⟩,Z2433,Z3672,(R (R Z5341 u90 90) u96 96)⟩,⟨⟨(R u121 Z1277 121),(R (R Z7765 u28 28) u108 108),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u116 Z2703 116),Z3880,Z5471⟩⟩,⟨⟨⟨(R u65 Z430 65),Z5846,(R u65 Z430 65),(R u65 Z430 65)⟩,Z1920,(R u121 Z2962 121),(R Z5020 u78 78)⟩,⟨⟨(R u71 Z749 71),(R (R Z6634 u99 99) u104 104),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2204,Z3380,(R Z5178 u84 84)⟩,⟨⟨Z1105,(R (R Z7464 u98 98) u108 108),Z1105,Z1105⟩,Z2463,Z3732,(R Z5373 u90 90)⟩,⟨Z1388,(R Z2766 u125 125),(R (R Z4263 u90 90) u96 96),(R Z5606 u96 96)⟩⟩,⟨⟨⟨Z519,(R Z6082 u104 104),Z519,Z519⟩,(R Z1974 u104 104),(R u121 Z3046 121),(R Z5040 u78 78)⟩,⟨⟨(R u65 Z845 65),(R Z7048 u104 104),(R u65 Z845 65),(R u65 Z845 65)⟩,Z2295,Z3472,(R Z5203 u90 90)⟩,⟨⟨(R u7 Z1143 7),(R (R Z7645 u28 28) u99 99),(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R u121 Z2535 121),Z3782,(R Z5391 u90 90)⟩,⟨(R u62 (R u30 Z1513 30) 62),Z2827,(R (R Z4912 u78 78) u84 84),(R Z5633 u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z5640 u96 96),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u62 (R u30 Z1520 30) 62),Z2836,(R (R Z4924 u78 78) u96 96)⟩,⟨⟨Z535,Z6118,Z535,Z535⟩,(R u7 Z1986 7),(R u121 Z3057 121),(R Z5048 u78 78)⟩,⟨⟨Z859,Z7079,Z859,Z859⟩,Z2326,Z3510,(R Z5236 u96 96)⟩,⟨⟨(R u71 Z1158 71),(R (R Z7690 u28 28) u99 99),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u121 Z2547 121),Z3789,(R Z5396 u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z5760,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,(R u1 Z1663 1),Z2873,(R (R Z4947 u78 78) u90 90)⟩,⟨⟨(R Z647 u78 78),Z6302,(R Z647 u78 78),(R Z647 u78 78)⟩,(R u57 Z2089 57),(R (R Z3232 u61 61) u64 64),(R Z5072 u84 84)⟩,⟨⟨Z943,(R Z7192 u28 28),Z943,Z943⟩,(R Z2396 u78 78),Z3620,Z5302⟩,⟨⟨(R Z1203 u8 8),(R (R (R Z7749 u28 28) u99 99) u104 104),(R Z1203 u8 8),(R Z1203 u8 8)⟩,(R Z2637 u52 52),Z3854,(R Z5413 u90 90)⟩⟩,⟨⟨⟨(R u71 Z325 71),Z5800,(R u71 Z325 71),(R u71 Z325 71)⟩,Z1879,(R u57 Z2946 57),(R (R Z4988 u78 78) u96 96)⟩,⟨⟨(R u7 Z722 7),Z6490,(R u7 Z722 7),(R u7 Z722 7)⟩,(R (R Z2159 u46 46) u58 58),Z3327,(R Z5141 u84 84)⟩,⟨⟨(R u93 Z1051 93),(R Z7327 u104 104),(R u93 Z1051 93),(R u93 Z1051 93)⟩,Z2444,Z3691,(R (R Z5346 u90 90) u96 96)⟩,⟨⟨(R u30 Z1305 30),(R (R Z7812 u98 98) u108 108),(R u30 Z1305 30),(R u30 Z1305 30)⟩,Z2719,Z3885,Z5496⟩⟩,⟨⟨⟨Z458,Z5854,Z458,Z458⟩,Z1925,(R u126 (R u121 Z2997 121) 126),(R Z5029 u78 78)⟩,⟨⟨Z774,(R Z6690 u108 108),Z774,Z774⟩,(R (R Z2237 u99 99) u108 108),Z3388,(R Z5184 u84 84)⟩,⟨⟨(R Z1123 u94 94),(R Z7568 u28 28),(R Z1123 u94 94),(R Z1123 u94 94)⟩,(R (R (R Z2501 u104 104) u108 108) u128 128),Z3739,(R Z5379 u90 90)⟩,⟨Z1393,(R u126 Z2803 126),(R Z4308 u90 90),(R Z5618 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R Z5645 u96 96),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1571,Z2854,(R Z4930 u78 78)⟩,⟨⟨(R u76 (R u68 Z580 68) 76),(R Z6150 u104 104),(R u76 (R u68 Z580 68) 76),(R u76 (R u68 Z580 68) 76)⟩,(R u7 Z1995 7),Z3071,(R Z5053 u78 78)⟩,⟨⟨Z877,(R Z7113 u104 104),Z877,Z877⟩,Z2336,Z3521,(R Z5241 u96 96)⟩,⟨⟨(R u71 Z1167 71),(R Z7694 u28 28),(R u71 Z1167 71),(R u71 Z1167 71)⟩,Z2560,Z3806,(R Z5400 u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z5773,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u65 Z1704 65),Z2877,(R (R Z4951 u78 78) u90 90)⟩,⟨⟨Z657,(R Z6330 u104 104),Z657,Z657⟩,(R u121 Z2115 121),Z3255,(R (R Z5081 u84 84) u90 90)⟩,⟨⟨(R (R Z967 u67 67) u84 84),(R Z7217 u28 28),(R (R Z967 u67 67) u84 84),(R (R Z967 u67 67) u84 84)⟩,Z2407,Z3644,(R Z5318 u90 90)⟩,⟨⟨(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R Z7754 u28 28) u104 104),(R (R (R Z1234 u72 72) u84 84) u96 96),(R (R (R Z1234 u72 72) u84 84) u96 96)⟩,Z2657,Z3861,(R Z5417 u90 90)⟩⟩,⟨⟨⟨(R u71 Z332 71),Z5811,(R u71 Z332 71),(R u71 Z332 71)⟩,Z1899,(R u121 Z2951 121),(R Z5013 u78 78)⟩,⟨⟨(R u71 Z736 71),(R (R Z6542 u28 28) u99 99),(R u71 Z736 71),(R u71 Z736 71)⟩,(R Z2187 u98 98),Z3339,(R Z5155 u84 84)⟩,⟨⟨(R u93 Z1067 93),(R Z7444 u28 28),(R u93 Z1067 93),(R u93 Z1067 93)⟩,Z2450,Z3712,(R (R Z5350 u90 90) u96 96)⟩,⟨Z1358,(R (R Z2741 u54 54) u61 61),(R (R Z4060 u78 78) u90 90),Z5506⟩⟩,⟨⟨⟨(R u76 Z470 76),Z5861,(R u76 Z470 76),(R u76 Z470 76)⟩,(R (R Z1945 u46 46) u54 54),(R u57 Z3021 57),(R Z5033 u78 78)⟩,⟨⟨(R (R (R Z808 u72 72) u78 78) u96 96),(R Z6922 u28 28),(R (R (R Z808 u72 72) u78 78) u96 96),(R (R (R Z808 u72 72) u78 78) u96 96)⟩,(R Z2241 u99 99),Z3424,(R (R Z5195 u90 90) u96 96)⟩,⟨⟨(R Z1128 u94 94),(R (R Z7590 u28 28) u99 99),(R Z1128 u94 94),(R Z1128 u94 94)⟩,(R (R (R Z2506 u104 104) u108 108) u128 128),Z3761,(R Z5383 u90 90)⟩,⟨(R u93 Z1485 93),(R u126 Z2812 126),(R Z4451 u96 96),(R Z5623 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z5735,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u93 Z1592 93),Z2860,(R (R Z4937 u78 78) u90 90)⟩,⟨⟨(R (R u76 Z595 76) u108 108),Z6182,(R (R u76 Z595 76) u108 108),(R (R u76 Z595 76) u108 108)⟩,(R u71 Z2019 71),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R Z5057 u84 84) u90 90)⟩,⟨⟨Z897,(R Z7134 u28 28),Z897,Z897⟩,(R Z2345 u125 125),Z3547,(R Z5246 u96 96)⟩,⟨⟨(R u71 Z1174 71),(R (R Z7736 u28 28) u104 104),(R u71 Z1174 71),(R u71 Z1174 71)⟩,(R (R Z2585 u54 54) u58 58),Z3827,(R Z5405 u90 90)⟩⟩,⟨⟨⟨(R Z268 u8 8),Z5782,(R Z268 u8 8),(R Z268 u8 8)⟩,Z1729,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z4980 u78 78) u96 96)⟩,⟨⟨(R u30 Z664 30),(R Z6374 u99 99),(R u30 Z664 30),(R u30 Z664 30)⟩,(R u121 Z2123 121),(R (R Z3260 u125 125) u128 128),(R (R Z5087 u84 84) u90 90)⟩,⟨⟨(R (R Z992 u28 28) u52 52),(R (R Z7252 u28 28) u104 104),(R (R Z992 u28 28) u52 52),(R (R Z992 u28 28) u52 52)⟩,Z2428,Z3651,(R Z5324 u90 90)⟩,⟨⟨(R u57 Z1251 57),(R (R Z7760 u28 28) u104 104),(R u57 Z1251 57),(R u57 Z1251 57)⟩,(R u116 Z2697 116),Z3866,(R Z5440 u96 96)⟩⟩,⟨⟨⟨(R u1 Z398 1),Z5832,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1905,(R u121 Z2956 121),(R Z5017 u78 78)⟩,⟨⟨(R u71 Z745 71),(R Z6586 u108 108),(R u71 Z745 71),(R u71 Z745 71)⟩,Z2194,Z3375,(R Z5170 u84 84)⟩,⟨⟨(R u30 Z1084 30),(R Z7450 u28 28),(R u30 Z1084 30),(R u30 Z1084 30)⟩,Z2454,Z3722,(R Z5366 u90 90)⟩,⟨Z1369,Z2748,(R Z4093 u78 78),(R Z5601 u96 96)⟩⟩,⟨⟨⟨(R Z514 u12 12),Z6034,(R Z514 u12 12),(R Z514 u12 12)⟩,(R (R Z1971 u98 98) u104 104),(R u57 Z3031 57),(R Z5037 u78 78)⟩,⟨⟨(R u1 Z823 1),(R (R Z6993 u28 28) u98 98),(R u1 Z823 1),(R u1 Z823 1)⟩,Z2254,Z3445,(R Z5200 u90 90)⟩,⟨⟨(R u7 Z1137 7),(R Z7594 u28 28),(R u7 Z1137 7),(R u7 Z1137 7)⟩,(R u57 Z2515 57),Z3776,(R Z5388 u90 90)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R u126 Z2818 126),(R (R Z4904 u78 78) u84 84),(R Z5630 u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z5754,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1598,Z2866,(R (R Z4943 u78 78) u90 90)⟩,⟨⟨(R Z625 u29 29),(R Z6214 u104 104),(R Z625 u29 29),(R Z625 u29 29)⟩,(R (R Z2052 u8 8) u36 36),(R u126 Z3205 126),(R Z5067 u84 84)⟩,⟨⟨Z926,(R Z7158 u104 104),Z926,Z926⟩,(R u126 Z2382 126),Z3575,Z5295⟩,⟨⟨Z1193,(R (R Z7742 u28 28) u98 98),Z1193,Z1193⟩,Z2625,Z3833,(R Z5409 u90 90)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),Z5787,(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,(R Z1787 u36 36),(R (R Z2928 u104 104) u128 128),(R (R Z4984 u78 78) u96 96)⟩,⟨⟨(R u7 Z713 7),(R Z6422 u99 99),(R u7 Z713 7),(R u7 Z713 7)⟩,Z2140,Z3321,(R (R Z5121 u84 84) u96 96)⟩,⟨⟨Z1023,(R Z7284 u104 104),Z1023,Z1023⟩,Z2434,Z3675,(R (R Z5342 u90 90) u96 96)⟩,⟨⟨(R u121 (R u93 Z1279 93) 121),(R Z7767 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u116 (R u100 Z2704 100) 116),Z3881,Z5476⟩⟩,⟨⟨⟨(R u65 Z431 65),Z5847,(R u65 Z431 65),(R u65 Z431 65)⟩,Z1921,(R u121 Z2963 121),(R Z5021 u78 78)⟩,⟨⟨(R u71 Z751 71),(R (R Z6638 u99 99) u108 108),(R u71 Z751 71),(R u71 Z751 71)⟩,Z2207,Z3382,(R Z5180 u84 84)⟩,⟨⟨Z1108,(R Z7465 u98 98),Z1108,Z1108⟩,Z2472,Z3733,(R Z5374 u90 90)⟩,⟨Z1389,(R Z2767 u125 125),(R (R Z4264 u90 90) u96 96),(R Z5607 u96 96)⟩⟩,⟨⟨⟨(R u76 Z520 76),(R Z6086 u108 108),(R u76 Z520 76),(R u76 Z520 76)⟩,(R (R Z1976 u98 98) u104 104),(R u121 Z3047 121),(R Z5041 u78 78)⟩,⟨⟨(R u65 Z847 65),(R Z7058 u28 28),(R u65 Z847 65),(R u65 Z847 65)⟩,(R (R Z2316 u46 46) u61 61),Z3500,(R Z5204 u90 90)⟩,⟨⟨(R u7 Z1145 7),(R (R Z7647 u28 28) u104 104),(R u7 Z1145 7),(R u7 Z1145 7)⟩,(R u121 Z2538 121),Z3783,(R Z5392 u90 90)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z2828,(R (R Z4913 u78 78) u84 84),(R Z5635 u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17827 ok17827)
