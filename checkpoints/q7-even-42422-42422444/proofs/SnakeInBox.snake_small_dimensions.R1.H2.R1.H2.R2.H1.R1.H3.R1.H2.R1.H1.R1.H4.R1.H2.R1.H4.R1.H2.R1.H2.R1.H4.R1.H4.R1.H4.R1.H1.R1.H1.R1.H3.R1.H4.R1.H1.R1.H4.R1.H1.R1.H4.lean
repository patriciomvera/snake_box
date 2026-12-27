import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1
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
private def s17667 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16643981376) (lf 57349) (lf 57349)) (node (lf 101166211170440) (lf 936849887495585812) (lf 101166211170440) (lf 101166211170440)) (lf 5973401625) (lf 3391797)) (node (node (lf 1155085) (lf 136354072559660) (lf 1155085) (lf 1155085)) (node (lf 11437512784544503578662) (lf 108862791794726) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1603336999258325028) (lf 3539315)) (node (node (lf 10201768082) (lf 8412679177889687191624) (lf 10201768082) (lf 10201768082)) (lf 56630687899719) (lf 9372026984762366017710) (lf 117657073008684)) (node (node (lf 10805829787) (lf 8191075019440519381000) (lf 10805829787) (lf 10805829787)) (lf 16040730831) (lf 1720444884563640382) (lf 963853888912883736))) (node (node (node (lf 1335443) (lf 139652339056726) (lf 1335443) (lf 1335443)) (node (lf 1351104630041640972) (lf 7674566193072293806102) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 122060489244874) (lf 3440961)) (node (node (lf 1433735) (lf 131948912050228) (lf 1433735) (lf 1433735)) (node (lf 1564843) (lf 12752191550) (lf 1564843) (lf 1564843)) (lf 131407143297191) (lf 3473791)) (node (node (lf 7895918115861830975622) (lf 1144034166481862742) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 44535120453641) (lf 974947) (lf 126450682822663)) (node (node (lf 2885984291) (lf 8191237149027105013768) (lf 2885984291) (lf 2885984291)) (lf 1974481) (lf 3547567) (lf 8486529178191163850776))) (node (node (node (lf 11074117765) (lf 131957099724906) (lf 11074117765) (lf 11074117765)) (node (lf 16040452267) (lf 104463671476246) (lf 16040452267) (lf 16040452267)) (lf 140202699612375) (lf 3408215)) (node (node (lf 9731940489) (lf 1080990361923141684) (lf 9731940489) (lf 9731940489)) (node (lf 17114325167) (lf 111063962566726) (lf 17114325167) (lf 17114325167)) (lf 130857656139978) (lf 1143997876691730443)) (node (node (lf 88520954929289) (lf 9150639029324633423974) (lf 88520954929289) (lf 88520954929289)) (lf 936859236700815496) (lf 8121147495) (lf 1053967664244621323)) (node (node (lf 55528894341157) (lf 828752500785184780) (lf 55528894341157) (lf 55528894341157)) (lf 981902380672499858) (lf 3162391) (lf 15704342572))) (node (node (node (lf 9739988966106397196292) (lf 109955995140140) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 1466419) (lf 108862389141536) (lf 1466419) (lf 1466419)) (lf 7181492323) (lf 3457383)) (node (node (lf 10403094675) (lf 9372062982216054931510) (lf 10403094675) (lf 10403094675)) (lf 14161600707) (lf 69826438291535) (lf 13422362631)) (node (node (lf 7969822186296669536392) (lf 828743704423596040) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 13960298692) (lf 16577781975) (lf 139648178307096)) (node (node (lf 12282355879) (lf 7674521155976508391444) (lf 12282355879) (lf 12282355879)) (lf 103367511405016791359471638) (lf 3162407) (lf 109963377180726)))) (node (node (node (node (lf 286727) (lf 125357748158536) (lf 286727) (lf 286727)) (node (lf 58827026571307) (lf 7674701299961603538964) (lf 58827026571307) (lf 58827026571307)) (lf 5973286937) (lf 3522869)) (node (node (lf 79174300680324) (lf 1144042956669141036) (lf 79174300680324) (lf 79174300680324)) (node (lf 135802102669463) (lf 828759099868315690) (lf 135802102669463) (lf 135802102669463)) (lf 15369781412) (lf 3424633)) (node (node (lf 1237015) (lf 9371909869724328706120) (lf 1237015) (lf 1237015)) (lf 127008023060679) (lf 9372022478413690945710) (lf 131948911886343)) (node (node (lf 10671579287) (lf 90169080578056) (lf 10671579287) (lf 10671579287)) (lf 14966972615) (lf 140204243271902) (lf 1080947480969347096))) (node (node (node (lf 872488965) (lf 16107913328) (lf 872488965) (lf 872488965)) (node (lf 4228259887) (lf 7674584207470803320854) (lf 4228259887) (lf 4228259887)) (lf 1826911) (lf 3227975)) (node (node (lf 7600842271574581133446) (lf 1144024264971190324) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 12819194011) (lf 13557497930) (lf 12819194011) (lf 12819194011)) (lf 1108012517094375590) (lf 126452897726475)) (node (node (lf 1253401) (lf 9150639020528540401750) (lf 1253401) (lf 1253401)) (lf 48933166948361) (lf 811059) (lf 119860190339144)) (node (node (lf 11208532131) (lf 114358336749576) (lf 11208532131) (lf 11208532131)) (lf 14027399313) (lf 3227913) (lf 9371981900930087698456))) (node (node (node (lf 13221798021) (lf 139654083887216) (lf 13221798021) (lf 13221798021)) (node (lf 1450033) (lf 7969930271034297679894) (lf 1450033) (lf 1450033)) (lf 14967054545) (lf 3318163)) (node (node (lf 10805715081) (lf 119858981765174) (lf 10805715081) (lf 10805715081)) (node (lf 1144019320927797406) (lf 130855172161606) (lf 1144019320927797406) (lf 1144019320927797406)) (lf 1957999) (lf 425991)) (node (node (lf 119309428007063) (lf 9372063010803357253738) (lf 119309428007063) (lf 119309428007063)) (lf 1663051) (lf 8523800663) (lf 10200907800)) (node (node (lf 15369281699) (lf 7010528436916257636364) (lf 15369281699) (lf 15369281699)) (lf 729157) (lf 3293463) (lf 12214255668))) (node (node (node (lf 13490069641) (lf 139646432968748) (lf 13490069641) (lf 13490069641)) (node (lf 1499315) (lf 828755800930730020) (lf 1499315) (lf 1499315)) (lf 15504023779) (lf 3457387)) (node (node (lf 12013723795) (lf 119861129429056) (lf 12013723795) (lf 12013723795)) (lf 1613893) (lf 132507192090831) (lf 1785863)) (node (node (lf 120407194820755) (lf 81372987424776) (lf 120407194820755) (lf 120407194820755)) (lf 13960249484) (lf 206716307161176) (lf 119856968335384)) (node (node (lf 8486322024707295297670) (lf 828750302298767380) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 119311441649815) (lf 3195179) (lf 126456051843126)))) (node (node (node (node (lf 1138821) (lf 136352864600136) (lf 1138821) (lf 1138821)) (node (lf 1053937981793255562) (lf 108861583835156) (lf 1053937981793255562) (lf 1053937981793255562)) (lf 16711885015) (lf 3473719)) (node (node (lf 647215) (lf 1026920777309929524) (lf 647215) (lf 647215)) (node (lf 9076653869361651925142) (lf 12349472816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 1892455) (lf 3539321)) (node (node (lf 84022336846697872777953286) (lf 8634112164368642523208) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 8486466154191170060422) (lf 202317723713584) (lf 119858981683211)) (node (node (lf 14966579351) (lf 91268592222216) (lf 14966579351) (lf 14966579351)) (lf 62127843434569) (lf 3162371) (lf 8633977029991542095896))) (node (node (node (lf 1409392645) (lf 128658162139236) (lf 1409392645) (lf 1409392645)) (node (lf 4228243495) (lf 7674638250666331865110) (lf 4228243495) (lf 4228243495)) (lf 14967070935) (lf 3178833)) (node (node (lf 3288473613) (lf 1144031961552699444) (lf 3288473613) (lf 3288473613)) (node (lf 35738356211743) (lf 108864402407486) (lf 35738356211743) (lf 35738356211743)) (lf 1630363545429098570) (lf 83572212203544)) (node (node (lf 18143619768329) (lf 1144039664308437092) (lf 18143619768329) (lf 18143619768329)) (lf 114912455614661) (lf 2023635) (lf 1144024264971190283)) (node (node (lf 11476983971) (lf 81373255860236) (lf 11476983971) (lf 11476983971)) (lf 712787) (lf 3244301) (lf 426028))) (node (node (node (lf 319495) (lf 117653515960364) (lf 319495) (lf 319495)) (node (lf 35737416605713) (lf 130851950936086) (lf 35737416605713) (lf 35737416605713)) (lf 14899937488) (lf 3391845)) (node (node (lf 14027071633) (lf 1080963973643763766) (lf 14027071633) (lf 14027071633)) (node (lf 4765294659) (lf 122060286967896) (lf 4765294659) (lf 4765294659)) (lf 62129856929839) (lf 12214255623)) (node (node (lf 119307280490633) (lf 6124949611188743929864) (lf 119307280490633) (lf 119307280490633)) (lf 14698504387) (lf 7986667575) (lf 109961363914776)) (node (node (lf 30239724199971) (lf 96766418878476) (lf 30239724199971) (lf 30239724199971)) (lf 1531272257321074708) (lf 3195163) (lf 1785908))) (node (node (node (lf 106507) (lf 119861129429036) (lf 106507) (lf 106507)) (node (lf 1466515) (lf 7010555471708161441828) (lf 1466515) (lf 1466515)) (lf 15772475619) (lf 3408241)) (node (node (lf 7748434236364146507923) (lf 136354072559680) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 15369576645) (lf 140203907735759) (lf 15436177510)) (node (node (lf 1302559) (lf 7305586267904576503816) (lf 1302559) (lf 1302559)) (lf 7449747535) (lf 136905775325369) (lf 1143997876691894296)) (node (node (lf 12416589991) (lf 6493992585651732906004) (lf 12416589991) (lf 12416589991)) (lf 8191327264458147414166) (lf 3391789) (lf 139650191573046)))) (node (node (node (node (lf 1204359) (lf 126458199326806) (lf 1204359) (lf 1204359)) (node (lf 26941055082509) (lf 122055723565076) (lf 26941055082509) (lf 26941055082509)) (lf 14564270233) (lf 3309887)) (node (node (lf 1302673) (lf 117653516058676) (lf 1302673) (lf 1302673)) (node (lf 12416639129) (lf 130853695766576) (lf 12416639129) (lf 12416639129)) (lf 13208400242012121219142) (lf 3359103)) (node (node (lf 100615985504407) (lf 9150639012831959007304) (lf 100615985504407) (lf 100615985504407)) (lf 44535120453701) (lf 16175186128) (lf 109960223064128)) (node (node (lf 10805829785) (lf 891813890416492552) (lf 10805829785) (lf 10805829785)) (lf 16174948559) (lf 3318163) (lf 8634040080386325397528))) (node (node (node (lf 9463472261) (lf 128658296356966) (lf 9463472261) (lf 9463472261)) (node (lf 11879702695) (lf 972878684648833046) (lf 11879702695) (lf 11879702695)) (lf 14967038159) (lf 3473749)) (node (node (lf 5435957257) (lf 136354072559668) (lf 5435957257) (lf 5435957257)) (node (lf 69823216672799) (lf 114362363281476) (lf 69823216672799) (lf 69823216672799)) (lf 13355938164155175485482) (lf 1053925882802143243)) (node (node (lf 10330573011789929414664) (lf 1117024663613931632) (lf 10330573011789929414664) (lf 10330573011789929414664)) (lf 114912455598217) (lf 1728691) (lf 128657491050507)) (node (node (lf 8338730055520019054755) (lf 7674521151578461880332) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 14430134467) (lf 3244303) (lf 14362001452))) (node (node (node (lf 1368199) (lf 963870381587218476) (lf 1368199) (lf 1368199)) (node (lf 11216124826914795126800) (lf 91270202834976) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 14497218720) (lf 3539301)) (node (node (lf 5570207763) (lf 1117012566570106934) (lf 5570207763) (lf 5570207763)) (lf 13624713411) (lf 69826438324327) (lf 524295)) (node (node (lf 119309428072601) (lf 8190984947447971807240) (lf 119309428072601) (lf 119309428072601)) (lf 14027415749) (lf 16712130743) (lf 126454038577176)) (node (node (lf 10847144907794593103878) (lf 122055186694156) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 52232641470487) (lf 3277089) (lf 16107044916))) (node (node (node (lf 1155211) (lf 1144031961552699436) (lf 1155211) (lf 1155211)) (node (lf 169328347742228) (lf 114360215797796) (lf 169328347742228) (lf 169328347742228)) (lf 15772442787) (lf 3539313)) (node (node (lf 3556974613) (lf 1144040757645852736) (lf 3556974613) (lf 3556974613)) (lf 1630279) (lf 140203773485231) (lf 16107044875)) (node (node (lf 2080595991) (lf 6125039683181291503624) (lf 2080595991) (lf 2080595991)) (lf 7449862223) (lf 16711876792) (lf 7379517368183718068248)) (node (node (lf 12416491657) (lf 828759098391920660) (lf 12416491657) (lf 12416491657)) (lf 9076798001593970114710) (lf 3178801) (lf 15301640256))))) (node (node (node (node (node (lf 155653) (lf 17046683712) (lf 155653) (lf 155653)) (node (lf 101166882275464) (lf 999900282278887444) (lf 101166882275464) (lf 101166882275464)) (lf 48934106505241) (lf 3424565)) (node (node (lf 9887652990688889487364) (lf 139652607492140) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 11437512784544503578646) (lf 114360350015526) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 195719848296484) (lf 3252619)) (node (node (lf 83572884127876) (lf 8486466154184659615816) (lf 83572884127876) (lf 83572884127876)) (lf 56630687948871) (lf 8855513644349823500462) (lf 14630871084)) (node (node (lf 10805829783) (lf 87970057289736) (lf 10805829783) (lf 10805829783)) (lf 13893198023) (lf 1720444884563509310) (lf 1026904284635594776))) (node (node (node (lf 1597587) (lf 15302606948) (lf 1597587) (lf 1597587)) (node (lf 1351106279510409228) (lf 87970996813846) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 122060489244826) (lf 3473729)) (node (node (lf 1433759) (lf 139646432968756) (lf 1433759) (lf 1433759)) (node (lf 1564827) (lf 13154844740) (lf 1564827) (lf 1564827)) (lf 1108016365720846534) (lf 3506559)) (node (node (lf 7896026202252887867526) (lf 9150611998930776129622) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 48933166964745) (lf 974931) (lf 131950724382784)) (node (node (lf 2886000675) (lf 107761266884616) (lf 2886000675) (lf 2886000675)) (lf 1712273) (lf 3383707) (lf 8855464059666025971736))) (node (node (node (lf 13221601413) (lf 136355146301546) (lf 13221601413) (lf 13221601413)) (node (lf 12819226791) (lf 7674728322658879438870) (lf 12819226791) (lf 12819226791)) (lf 122610245099679) (lf 3424599)) (node (node (lf 10805715085) (lf 1144040757645852724) (lf 10805715085) (lf 10805715085)) (node (lf 17114325151) (lf 114362497499206) (lf 17114325151) (lf 17114325151)) (lf 130857656139946) (lf 1105964)) (node (node (lf 101715631349911) (lf 9150666050922397696102) (lf 101715631349911) (lf 101715631349911)) (lf 972888033719779464) (lf 8121147479) (lf 1144039658134208523)) (node (node (lf 55528894275589) (lf 7010501415318493364236) (lf 55528894275589) (lf 55528894275589)) (lf 729171) (lf 3211543) (lf 16107044908))) (node (node (node (lf 9740205138888510980100) (lf 125351036977196) (lf 9740205138888510980100) (lf 9740205138888510980100)) (node (lf 3691421747) (lf 114359947362336) (lf 3691421747) (lf 3691421747)) (lf 6913024067) (lf 3359083)) (node (node (lf 12013707411) (lf 119860189790272) (lf 12013707411) (lf 12013707411)) (lf 15235342531) (lf 69826438291503) (lf 13422878792)) (node (node (lf 7969822190145161576584) (lf 7010429355525432049672) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 114362766885004) (lf 16577781943) (lf 819738698689380376)) (node (node (lf 15503581351) (lf 82473304375316) (lf 15503581351) (lf 15503581351)) (lf 119311441748119) (lf 3211559) (lf 117659958689846)))) (node (node (node (node (lf 286739) (lf 126457259802696) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 7969849205141493235732) (lf 10994466657705893576714) (lf 10994466657705893576714)) (lf 8120901657) (lf 3359031)) (node (node (lf 139271) (lf 100059853537332) (lf 139271) (lf 139271)) (node (lf 105015642742935) (lf 7010555475006696325162) (lf 105015642742935) (lf 105015642742935)) (lf 125909249589412) (lf 3449251)) (node (node (lf 30238650343447) (lf 1035947774485250120) (lf 30238650343447) (lf 30238650343447)) (lf 127008023044291) (lf 1974385) (lf 14630158343)) (node (node (lf 12819095707) (lf 6494001586253917896712) (lf 12819095707) (lf 12819095707)) (lf 16040714439) (lf 140204243271870) (lf 981894680130682904))) (node (node (node (lf 1409359877) (lf 16644784248) (lf 1409359877) (lf 1409359877)) (node (lf 7449485359) (lf 7674593214670058078230) (lf 7449485359) (lf 7449485359)) (lf 69825364418639) (lf 3424585)) (node (node (lf 1187857) (lf 119861129429044) (lf 1187857) (lf 1187857)) (node (lf 104465551409306) (lf 13960151120) (lf 104465551409306) (lf 104465551409306)) (lf 1108016365720617126) (lf 10201653272)) (node (node (lf 18143619768341) (lf 9372062999808240975958) (lf 18143619768341) (lf 18143619768341)) (lf 48933703852041) (lf 679987) (lf 1117002667811340360)) (node (node (lf 11476967587) (lf 118756383326216) (lf 11476967587) (lf 11476967587)) (lf 132505178546321) (lf 3293449) (lf 8855491081263790243864))) (node (node (node (lf 1105927) (lf 139654620758136) (lf 1105927) (lf 1105927)) (node (lf 35737416622125) (lf 114359276273686) (lf 35737416622125) (lf 35737416622125)) (lf 14967054497) (lf 3342687)) (node (node (lf 11879456905) (lf 1026920777310011446) (lf 11879456905) (lf 11879456905)) (node (lf 175926223028272) (lf 118760812511306) (lf 175926223028272) (lf 175926223028272)) (lf 62129856929895) (lf 1105972)) (node (node (lf 88520954912905) (lf 9372063014101892137072) (lf 88520954912905) (lf 88520954912905)) (lf 12175328513094792527882) (lf 8523800631) (lf 10200973336)) (node (node (lf 15369281669) (lf 93467883945996) (lf 15369281669) (lf 15369281669)) (lf 729109) (lf 3326231) (lf 524340))) (node (node (node (lf 13490135177) (lf 119860189790252) (lf 13490135177) (lf 13490135177)) (node (lf 12282388643) (lf 7010528450110397169700) (lf 12282388643) (lf 12282388643)) (lf 15772459235) (lf 3539307)) (node (node (lf 14161207443) (lf 1035945568885194816) (lf 14161207443) (lf 14161207443)) (lf 6778593349) (lf 132507192090799) (lf 1785867)) (node (node (lf 14698143899) (lf 8781316786604770230280) (lf 14698143899) (lf 14698143899)) (lf 5436465227) (lf 25233924214) (lf 1026904284635430936)) (node (node (lf 11879637157) (lf 7674566191972782178324) (lf 11879637157) (lf 11879637157)) (lf 122609976631447) (lf 3244331) (lf 128655075131446)))) (node (node (node (node (lf 1204357) (lf 139651399532616) (lf 1204357) (lf 1204357)) (node (lf 26941055131685) (lf 7969930269934786052116) (lf 26941055131685) (lf 26941055131685)) (lf 14564384921) (lf 3522871)) (node (node (lf 81605370723245044590002182) (lf 1035927976698888244) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 9076626847213796245654) (lf 7969876242132420296752) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 61029808365607) (lf 3187075)) (node (node (lf 84023517438318590189256710) (lf 8855473093253559795784) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 8486466157489772093574) (lf 1657386792661942320) (lf 119858982379574)) (node (node (lf 14966841503) (lf 6494019600652427411464) (lf 14966841503) (lf 14966841503)) (lf 62127843385361) (lf 3195139) (lf 9371846792941266337816))) (node (node (node (lf 2483134469) (lf 131956697071716) (lf 2483134469) (lf 2483134469)) (node (lf 7449468967) (lf 855785094336987158) (lf 7449468967) (lf 7449468967)) (lf 14967070927) (lf 3244369)) (node (node (lf 5435957261) (lf 125358956118068) (lf 5435957261) (lf 5435957261)) (node (lf 69823350956087) (lf 7969930293024530235454) (lf 69823350956087) (lf 69823350956087)) (lf 1630363545429098538) (lf 963853892201398296)) (node (node (lf 48930482233367) (lf 1144040763820064870) (lf 48930482233367) (lf 48930482233367)) (lf 119310502125765) (lf 2023603) (lf 119861129830486)) (node (node (lf 12013854883) (lf 6051207673089068548108) (lf 12013854883) (lf 12013854883)) (lf 679955) (lf 3293453) (lf 12214255660))) (node (node (node (lf 581639) (lf 14630158380) (lf 581639) (lf 581639)) (node (lf 62126769446957) (lf 12349292570) (lf 62126769446957) (lf 62126769446957)) (lf 122060287901856) (lf 3424613)) (node (node (lf 14027202705) (lf 981894682143948854) (lf 14027202705) (lf 14027202705)) (node (lf 5570601027) (lf 130856782774366) (lf 5570601027) (lf 5570601027)) (lf 69826572574823) (lf 12214919222)) (node (node (lf 119309428007061) (lf 6272523563778688778248) (lf 119309428007061) (lf 119309428007061)) (lf 15772377291) (lf 17114800375) (lf 117657945423896)) (node (node (lf 56628540137507) (lf 891813890684928012) (lf 56628540137507) (lf 56628540137507)) (lf 1761367) (lf 3178785) (lf 15301640244))) (node (node (node (lf 221195) (lf 1026938369496236076) (lf 221195) (lf 221195)) (node (lf 169328347856932) (lf 96768029491236) (lf 169328347856932) (lf 169328347856932)) (lf 15504007363) (lf 3441009)) (node (node (lf 1220629) (lf 1053967664244621376) (lf 1220629) (lf 1220629)) (lf 125907571875973) (lf 140203907735727) (lf 15704580202)) (node (node (lf 2214846487) (lf 7674521149379438624776) (lf 2214846487) (lf 2214846487)) (lf 5302214727) (lf 16712122584) (lf 83567179104280)) (node (node (lf 11879637129) (lf 7969741118750436147220) (lf 11879637129) (lf 11879637129)) (lf 9076798002144061571222) (lf 3440941) (lf 13422362688)))) (node (node (node (node (lf 1335431) (lf 128657222615126) (lf 1335431) (lf 1335431)) (node (lf 11068262641749675245580) (lf 130851816718356) (lf 11068262641749675245580) (lf 11068262641749675245580)) (lf 16711884953) (lf 3350935)) (node (node (lf 1433745) (lf 14630256692) (lf 1433745) (lf 1433745)) (node (lf 16711622839) (lf 882809992917844030) (lf 16711622839) (lf 16711622839)) (lf 13208400242012121219110) (lf 3383707)) (node (node (lf 118209782161559) (lf 9371999941716876279880) (lf 118209782161559) (lf 118209782161559)) (lf 48933166964805) (lf 16175186096) (lf 109955995140107)) (node (node (lf 10805780625) (lf 972878683709308936) (lf 10805780625) (lf 10805780625)) (lf 14027448521) (lf 3449251) (lf 8855401009271242670104))) (node (node (node (lf 10000343173) (lf 131956831289446) (lf 10000343173) (lf 10000343173)) (node (lf 12819243183) (lf 12349259798) (lf 12819243183) (lf 12819243183)) (lf 17114587351) (lf 3490133)) (node (node (lf 3288604689) (lf 139652607492148) (lf 3288604689) (lf 3288604689)) (node (lf 11732417495893667069982) (lf 118760409858116) (lf 11732417495893667069982) (lf 11732417495893667069982)) (lf 131407411962059) (lf 1053925885017407512)) (node (node (lf 10330573015638421454856) (lf 1144046261378203760) (lf 10330573015638421454856) (lf 10330573015638421454856)) (lf 119310502109321) (lf 135255098540210) (lf 136354072559623)) (node (node (lf 1351717) (lf 6493974566855176880140) (lf 1351717) (lf 1351717)) (lf 14430134419) (lf 3260687) (lf 1785900))) (node (node (node (lf 1630343) (lf 119858981683244) (lf 1630343) (lf 1630343)) (node (lf 16174686383) (lf 96767761055776) (lf 16174686383) (lf 16174686383)) (lf 1859683) (lf 3359079)) (node (node (lf 1812127763) (lf 1144034164334379062) (lf 1812127763) (lf 1812127763)) (lf 14161584323) (lf 61030076833839) (lf 1105984)) (node (node (lf 119309428007049) (lf 76974940848136) (lf 119309428007049) (lf 119309428007049)) (lf 14027415693) (lf 17114783975) (lf 128653061865496)) (node (node (lf 10847144912193109417990) (lf 6493929535256949604372) (lf 10847144912193109417990) (lf 10847144912193109417990)) (lf 52232641372183) (lf 3178789) (lf 16643981364))) (node (node (node (lf 1269899) (lf 125358956118060) (lf 1269899) (lf 1269899)) (node (lf 1499191) (lf 93469628776486) (lf 1499191) (lf 1499191)) (lf 1876069) (lf 3359091)) (node (node (lf 3556941829) (lf 1080992560946430016) (lf 3556941829) (lf 3556941829)) (lf 47833655337027) (lf 140203773452495) (lf 16107266160)) (node (node (lf 4228112411) (lf 6493974564656153624584) (lf 4228112411) (lf 4228112411)) (lf 14027448523) (lf 2089087) (lf 8412535036313332006936)) (node (node (lf 12416589961) (lf 96766955749396) (lf 12416589961) (lf 12416589961)) (lf 1777753) (lf 3211569) (lf 15435874368))))) (node (node (node (node (node (lf 286725) (lf 117661166649416) (lf 286725) (lf 286725)) (node (lf 101166882259080) (lf 12349243412) (lf 101166882259080) (lf 101166882259080)) (lf 66526426882073) (lf 3473717)) (node (node (lf 1206973497100812292) (lf 1144039658134208556) (lf 1206973497100812292) (lf 1206973497100812292)) (node (lf 11437512780695877238806) (lf 122056931524646) (lf 11437512780695877238806) (lf 11437512780695877238806)) (lf 125909316706469) (lf 3375481)) (node (node (lf 10000416900) (lf 8634040106774604464200) (lf 10000416900) (lf 10000416900)) (lf 98530627489893313900199942) (lf 9372026984762365821102) (lf 125351036813319)) (node (node (lf 12819112095) (lf 6272631650169745866760) (lf 12819112095) (lf 12819112095)) (lf 14966972619) (lf 140204310388927) (lf 1035911484024553496))) (node (node (node (lf 1597603) (lf 15436824678) (lf 1597603) (lf 1597603)) (node (lf 3288719403) (lf 6272631657866327261206) (lf 3288719403) (lf 3288719403)) (lf 122060489179290) (lf 3522881)) (node (node (lf 1695903) (lf 963880277192015924) (lf 1695903) (lf 1695903)) (node (lf 1400987) (lf 972886383511928902) (lf 1400987) (lf 1400987)) (lf 1108016365720846502) (lf 3539327)) (node (node (lf 7896026205551489900678) (lf 9371972927815693402198) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 48933703852101) (lf 974899) (lf 139646432968711)) (node (node (lf 3422871587) (lf 108860778528776) (lf 3422871587) (lf 3422871587)) (lf 16174948497) (lf 3178761) (lf 9371972893730832941080))) (node (node (node (lf 11074183301) (lf 139653681234026) (lf 11074183301) (lf 11074183301)) (node (lf 16040452263) (lf 107762206408726) (lf 16040452263) (lf 16040452263)) (lf 140202699612319) (lf 3490135)) (node (node (lf 11879456909) (lf 1144046255204073524) (lf 11879456909) (lf 11879456909)) (node (lf 140200551833775) (lf 118760544075846) (lf 140200551833775) (lf 140200551833775)) (lf 130857655943338) (lf 360459)) (node (node (lf 119307817394327) (lf 9372063008604333998182) (lf 119307817394327) (lf 119307817394327)) (lf 972891882211819656) (lf 8121147447) (lf 1080992560946429963)) (node (node (lf 10773348923200854310916) (lf 90169349013516) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 680005) (lf 3227927) (lf 16643981356))) (node (node (node (lf 9731907717) (lf 128649974513708) (lf 9731907717) (lf 9731907717)) (node (lf 3557187619) (lf 130852622024736) (lf 3557187619) (lf 3557187619)) (lf 7181459523) (lf 3391851)) (node (node (lf 14161191059) (lf 1117002666804314176) (lf 14161191059) (lf 14161191059)) (lf 14161633475) (lf 132507192090855) (lf 13422911560)) (node (node (lf 1270031589404983306) (lf 7674512142180183867400) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 13960298636) (lf 16577650871) (lf 83567179038744)) (node (node (lf 15503646887) (lf 7969687075554907602964) (lf 15503646887) (lf 15503646887)) (lf 122610110881991) (lf 3227943) (lf 14631223350)))) (node (node (node (node (lf 77978150488493595035746308) (lf 128656283091016) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 10994736874783047434250) (lf 104463537258516) (lf 10994736874783047434250) (lf 10994736874783047434250)) (lf 66526426767385) (lf 3408183)) (node (node (lf 647185) (lf 963870381587218484) (lf 647185) (lf 647185)) (node (lf 7010591510958326464662) (lf 96768432144426) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 125909249589412) (lf 3473785)) (node (node (lf 47832447000599) (lf 1117012567778066504) (lf 47832447000599) (lf 47832447000599)) (lf 7896134315035445444742) (lf 62129856716849) (lf 900819990092513334)) (node (node (lf 14966579355) (lf 7231871349203642138632) (lf 14966579355) (lf 14966579355)) (lf 16040845519) (lf 140204243140798) (lf 8412616101106624823320))) (node (node (node (lf 2483101701) (lf 17047437438) (lf 2483101701) (lf 2483101701)) (node (lf 3154468903) (lf 91269531746326) (lf 3154468903) (lf 3154468903)) (lf 1576312102153994270) (lf 3490121)) (node (node (lf 1140957193) (lf 1026938369496236084) (lf 1140957193) (lf 1140957193)) (node (lf 1564735) (lf 14497022040) (lf 1564735) (lf 1564735)) (lf 1925227) (lf 10200743947)) (node (node (lf 13745439023113) (lf 1080989269525135460) (lf 13745439023113) (lf 13745439023113)) (lf 12101460469257547055112) (lf 1666396739890462770) (lf 1144024264971190279)) (node (node (lf 12013838499) (lf 8781623031379431981064) (lf 12013838499) (lf 12013838499)) (lf 16174948497) (lf 3178765) (lf 9371999915328597213208))) (node (node (node (lf 73735) (lf 100059182432300) (lf 73735) (lf 73735)) (node (lf 62125695688749) (lf 118757322850326) (lf 62125695688749) (lf 62125695688749)) (lf 14966988961) (lf 3514795)) (node (node (lf 14026940553) (lf 1035927976698970166) (lf 14026940553) (lf 14026940553)) (node (lf 175926223028256) (lf 118761215164496) (lf 175926223028256) (lf 175926223028256)) (lf 69826572574827) (lf 425995)) (node (node (lf 101715631349909) (lf 5903588682303826657288) (lf 101715631349909) (lf 101715631349909)) (lf 14698537163) (lf 7986798679) (lf 100065759117336)) (node (node (lf 125355399856260) (lf 828759097855049740) (lf 125355399856260) (lf 125355399856260)) (lf 5973254165) (lf 3408153) (lf 13422362676))) (node (node (node (lf 7379382255801213173892) (lf 1117002666804314156) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 12282388627) (lf 93469494558756) (lf 12282388627) (lf 12282388627)) (lf 15369789635) (lf 3285391)) (node (node (lf 12013756563) (lf 1144031961552699456) (lf 12013756563) (lf 12013756563)) (lf 125907571876035) (lf 140203907735783) (lf 15301640203)) (node (node (lf 14698111123) (lf 6493929528659879837704) (lf 14698111123) (lf 14698111123)) (lf 5436465223) (lf 206716307161176) (lf 1035911484024389656)) (node (node (lf 12416508069) (lf 87970862596116) (lf 12416508069) (lf 12416508069)) (lf 135804653068487) (lf 3260715) (lf 131953610063926)))) (node (node (node (node (lf 1335429) (lf 14631485526) (lf 1335429) (lf 1335429)) (node (lf 26941055131661) (lf 114359142055956) (lf 26941055131661) (lf 26941055131661)) (lf 136903762043081) (lf 3244351)) (node (node (lf 1187979) (lf 1144014369366392884) (lf 1187979) (lf 1187979)) (node (lf 9076653869361651826838) (lf 107763951239216) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 56631493189671) (lf 3219847)) (node (node (lf 84023517546408279781031942) (lf 9371981927318366765128) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 8486466157489704943750) (lf 202317723467824) (lf 1144014369366392843)) (node (node (lf 1318945) (lf 7231916385199915925512) (lf 1318945) (lf 1318945)) (lf 1513254010252492816) (lf 3227907) (lf 981902376712192024))) (node (node (node (lf 2483200005) (lf 136354743648356) (lf 2483200005) (lf 2483200005)) (node (lf 7449600047) (lf 891813891356016662) (lf 7449600047) (lf 7449600047)) (lf 17114587355) (lf 3342673)) (node (node (lf 2214731785) (lf 126458467762228) (lf 2214731785) (lf 2214731785)) (node (lf 69823350956063) (lf 114361960628286) (lf 69823350956063) (lf 69823350956063)) (lf 1630363545428901930) (lf 1026904284635267079)) (node (node (lf 18143619751945) (lf 1117021365079048298) (lf 18143619751945) (lf 18143619751945)) (lf 119311039013063) (lf 1859795) (lf 119861129863254)) (node (node (lf 15235080355) (lf 6272568601973985820684) (lf 15235080355) (lf 15235080355)) (lf 5839151171) (lf 3162383) (lf 524332))) (node (node (node (lf 1122439) (lf 125351036878892) (lf 1122439) (lf 1122439)) (node (lf 62125695672337) (lf 114359544709146) (lf 62125695672337) (lf 62125695672337)) (lf 14899937440) (lf 3457381)) (node (node (lf 1204243) (lf 981902378725457974) (lf 1204243) (lf 1204243)) (lf 5033746499) (lf 62129856897071) (lf 12214255627)) (node (node (lf 101715631349897) (lf 6493884492663606050824) (lf 101715631349897) (lf 101715631349897)) (lf 129207314768067) (lf 16712130791) (lf 14630977560)) (node (node (lf 56628540203047) (lf 12349177868) (lf 56628540203047) (lf 56628540203047)) (lf 52232775720983) (lf 3211553) (lf 15435874356))) (node (node (node (lf 352267) (lf 1080981565829988396) (lf 352267) (lf 352267)) (node (lf 169328347856916) (lf 7969876235535350530084) (lf 169328347856916) (lf 169328347856916)) (lf 15504007331) (lf 3457393)) (node (node (lf 29138736029715) (lf 1080989262411497536) (lf 29138736029715) (lf 29138736029715)) (lf 15369543813) (lf 140203773485287) (lf 15704342539)) (node (node (lf 4228128799) (lf 82472499068936) (lf 4228128799) (lf 4228128799)) (lf 6375989323) (lf 16712122552) (lf 900803493190074392)) (node (node (lf 12416508041) (lf 6494019607249497178132) (lf 12416508041) (lf 12416508041)) (lf 9076770979996205891734) (lf 3457325) (lf 14362001472)))) (node (node (node (node (lf 1335435) (lf 131955757547606) (lf 1335435) (lf 1335435)) (node (lf 1351106279510458404) (lf 6493974572352735019030) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 1117012018962432152) (lf 3375425)) (node (node (lf 1695889) (lf 125351036977204) (lf 1695889) (lf 1695889)) (node (lf 16711622809) (lf 891817192172601406) (lf 16711622809) (lf 16711622809)) (lf 13208400238163494748198) (lf 3408255)) (node (node (lf 118209782145171) (lf 9372026963314640552008) (lf 118209782145171) (lf 118209782145171)) (lf 40136939708425) (lf 132507124760752) (lf 14630871104)) (node (node (lf 88521290481808) (lf 12349145096) (lf 88521290481808) (lf 88521290481808)) (lf 1712329) (lf 3482023) (lf 9371909843336049639448))) (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (node (lf 16040468655) (lf 7674701301061115166742) (lf 16040468655) (lf 16040468655)) (lf 17114587343) (lf 3539285)) (node (node (lf 5436088337) (lf 1035953265466703924) (lf 5436088337) (lf 5436088337)) (node (lf 12819292319) (lf 122058944790596) (lf 12819292319) (lf 12819292319)) (lf 131407411962027) (lf 1080947480969019399)) (node (node (lf 10330573015638421438472) (lf 9150621013826612281444) (lf 10330573015638421438472) (lf 10330573015638421438472)) (lf 119311039013001) (lf 2023543) (lf 139652607565950)) (node (node (lf 55528894275619) (lf 8191075021639542636556) (lf 55528894275619) (lf 55528894275619)) (lf 14698569923) (lf 3293455) (lf 15301640236))) (node (node (node (lf 1122313) (lf 1053942375476805676) (lf 1122313) (lf 1122313)) (node (lf 16174686353) (lf 891813892027105312) (lf 16174686353) (lf 16174686353)) (lf 6913040483) (lf 3408231)) (node (node (lf 5570224147) (lf 8634103147273783115830) (lf 5570224147) (lf 5570224147)) (lf 15235326147) (lf 69826438324303) (lf 524299)) (node (node (lf 6789122479188201341064) (lf 5534689829625983565832) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 13624713357) (lf 17114783959) (lf 131951596797976)) (node (node (lf 12282290339) (lf 828744804740546580) (lf 12282290339) (lf 12282290339)) (lf 103367511432038939215151174) (lf 3227941) (lf 17046683700))) (node (node (node (lf 1400971) (lf 126458467762220) (lf 1400971) (lf 1400971)) (node (lf 30239992635415) (lf 12349390886) (lf 30239992635415) (lf 30239992635415)) (lf 195719848542276) (lf 3391859)) (node (node (lf 83572884127876) (lf 1117021358502264896) (lf 83572884127876) (lf 83572884127876)) (lf 56629748359235) (lf 140203773452463) (lf 16644104312)) (node (node (lf 6375596055) (lf 828750301493461000) (lf 6375596055) (lf 6375596055)) (lf 14027448519) (lf 69826438225983) (lf 8633895965198249279512)) (node (node (lf 828759099600830600) (lf 855785094202769428) (lf 828759099600830600) (lf 828759099600830600)) (lf 5973401673) (lf 3244337) (lf 15704342592))))) (node (node (node (node (node (lf 548869) (lf 14631370824) (lf 548869) (lf 548869)) (node (lf 1400875) (lf 1071957876316946452) (lf 1400875) (lf 1400875)) (lf 8120901705) (lf 3506485)) (node (node (lf 9731940485) (lf 1117021358502264876) (lf 9731940485) (lf 9731940485)) (node (lf 105015777091735) (lf 130853024677926) (lf 105015777091735) (lf 105015777091735)) (lf 15369781444) (lf 3408249)) (node (node (lf 10201768068) (lf 8855401035659521736776) (lf 10201768068) (lf 10201768068)) (lf 118210990497987) (lf 9372026984762097385646) (lf 128649974349835)) (node (node (lf 14966595743) (lf 6493992579054663139336) (lf 14966595743) (lf 14966595743)) (lf 16040714443) (lf 140203773386943) (lf 1053925882802470936))) (node (node (node (lf 7158066364012550996100) (lf 15705260138) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 3288719399) (lf 6493992586751244533782) (lf 3288719399) (lf 3288719399)) (lf 120410617757850) (lf 3547567)) (node (node (lf 1695919) (lf 1080973869248479284) (lf 1695919) (lf 1695919)) (node (lf 12819259547) (lf 13289062470) (lf 12819259547) (lf 12819259547)) (lf 1071983720075411622) (lf 83571943604235)) (node (node (lf 7896026205551422750854) (lf 9371981935014948159574) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 44535120437257) (lf 811091) (lf 119860190306376)) (node (node (lf 6644097059) (lf 111059801817096) (lf 6644097059) (lf 6644097059)) (lf 16174948553) (lf 3211529) (lf 8855473066865280729112))) (node (node (node (lf 13221666949) (lf 136355548954736) (lf 13221666949) (lf 13221666949)) (node (lf 16040583343) (lf 108861718052886) (lf 16040583343) (lf 16040583343)) (lf 9371950412022486253726) (lf 3277151)) (node (node (lf 14026940557) (lf 963870381587300406) (lf 14026940557) (lf 14026940557)) (node (lf 140200551833759) (lf 122059079008326) (lf 140200551833759) (lf 140200551833759)) (lf 129207784521898) (lf 1138732)) (node (node (lf 119307280507017) (lf 9150666053121420951658) (lf 119307280507017) (lf 119307280507017)) (lf 972891882211803272) (lf 8523800679) (lf 1144042956669141003)) (node (node (lf 88255274414894044026257412) (lf 828755799320117260) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 679957) (lf 3277079) (lf 17046683692))) (node (node (node (lf 10268778629) (lf 131948912050220) (lf 10268778629) (lf 10268778629)) (node (lf 3557187603) (lf 91270471270436) (lf 3557187603) (lf 3557187603)) (lf 7181459491) (lf 3441003)) (node (node (lf 10403111059) (lf 1144024264971190336) (lf 10403111059) (lf 10403111059)) (lf 15235375299) (lf 140203907735787) (lf 14362402902)) (node (node (lf 1270031589404983306) (lf 8191020976244990836744) (lf 1270031589404983306) (lf 1270031589404983306)) (lf 13557596300) (lf 2039929) (lf 963853888912719896)) (node (node (lf 127005875364007) (lf 6493974571253223391252) (lf 127005875364007) (lf 127005875364007)) (lf 122610110881943) (lf 3309863) (lf 125356540198966)))) (node (node (node (node (lf 1106053) (lf 131954818023496) (lf 1106053) (lf 1106053)) (node (lf 15771984035) (lf 107762072190996) (lf 15771984035) (lf 15771984035)) (lf 14564384969) (lf 3424567)) (node (node (lf 385055) (lf 119858981683252) (lf 385055) (lf 385055)) (node (lf 9076653869361651925158) (lf 12349423658) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 15369535652) (lf 3506553)) (node (node (lf 47832447049751) (lf 1144034165542338632) (lf 47832447049751) (lf 47832447049751)) (lf 8486430125394151096454) (lf 202317723713616) (lf 119858982346806)) (node (node (lf 12819095703) (lf 7674593206973476683784) (lf 12819095703) (lf 12819095703)) (lf 1712209) (lf 140203706269886) (lf 8486403077401597247512))) (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (node (lf 4228243499) (lf 6494019608349008805910) (lf 4228243499) (lf 4228243499)) (lf 1576329145188204574) (lf 3162443)) (node (node (lf 2214731789) (lf 1080981565829988404) (lf 2214731789) (lf 2214731789)) (node (lf 35738356211759) (lf 15973417070) (lf 35738356211759) (lf 35738356211759)) (lf 61030076604459) (lf 10201686040)) (node (node (lf 48929945346069) (lf 1117018066544164964) (lf 48929945346069) (lf 48929945346069)) (lf 12101460473106039095304) (lf 2023651) (lf 1144024265575612488)) (node (node (lf 15235063971) (lf 130851011411976) (lf 15235063971) (lf 15235063971)) (lf 1728595) (lf 3195149) (lf 9372026936926361485336))) (node (node (node (lf 188423) (lf 109955995041836) (lf 188423) (lf 188423)) (node (lf 62126769446959) (lf 122055857782806) (lf 62126769446959) (lf 62126769446959)) (lf 14564335777) (lf 3375461)) (node (node (lf 11879587985) (lf 1053942375476887606) (lf 11879587985) (lf 11879587985)) (node (lf 175926222913568) (lf 130855843250256) (lf 175926222913568) (lf 175926222913568)) (lf 62129856929871) (lf 1138740)) (node (node (lf 119307817394325) (lf 6051162634893771505672) (lf 119307817394325) (lf 119307817394325)) (lf 15772278987) (lf 7986798647) (lf 10201071640)) (node (node (lf 1368103) (lf 7010555458514021908492) (lf 1368103) (lf 1368103)) (lf 565269) (lf 3490073) (lf 14362001460))) (node (node (node (lf 1138699) (lf 1144024264971190316) (lf 1138699) (lf 1138699)) (node (lf 1466531) (lf 828759099465662500) (lf 1466531) (lf 1466531)) (lf 15369789603) (lf 3375473)) (node (node (lf 14161240211) (lf 125358956118080) (lf 14161240211) (lf 14161240211)) (lf 15369543875) (lf 132507192058031) (lf 15435874315)) (node (node (lf 981871590588432522) (lf 828744803935240200) (lf 981871590588432522) (lf 981871590588432522)) (lf 6376005711) (lf 25233924184) (lf 1080947480969183256)) (node (node (lf 11208532105) (lf 6272631656766815633428) (lf 11208532105) (lf 11208532105)) (lf 9076798002144061571270) (lf 3375405) (lf 136351656640566)))) (node (node (node (node (lf 1597573) (lf 125358687682646) (lf 1597573) (lf 1597573)) (node (lf 24741897609229) (lf 118757188632596) (lf 24741897609229) (lf 24741897609229)) (lf 16711885001) (lf 3277119)) (node (node (lf 1187975) (lf 109955995140148) (lf 1187975) (lf 1187975)) (node (lf 9076653868811560468630) (lf 108863462883376) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 61029808136231) (lf 3416479)) (node (node (lf 100615582834835) (lf 8855491107652069310536) (lf 100615582834835) (lf 100615582834835)) (lf 1646665) (lf 132507191877809) (lf 109955995140103)) (node (node (lf 1297054836638023696) (lf 855785093397463048) (lf 1297054836638023696) (lf 1297054836638023696)) (lf 1712335) (lf 3293443) (lf 8412679151501408124952))) (node (node (node (lf 4630683653) (lf 139653278580836) (lf 4630683653) (lf 4630683653)) (node (lf 11879702699) (lf 936849887629803542) (lf 11879702699) (lf 11879702699)) (lf 14967070879) (lf 3391829)) (node (node (lf 3288473609) (lf 131956025983028) (lf 3288473609) (lf 3288473609)) (node (lf 69823216672815) (lf 108864805060676) (lf 69823216672815) (lf 69823216672815)) (lf 1630361895557480490) (lf 1053925882802143239)) (node (node (lf 10330573015638421454868) (lf 1144042962843320426) (lf 10330573015638421454868) (lf 10330573015638421454868)) (lf 119311039013061) (lf 1859763) (lf 1144031961552699403)) (node (node (lf 15235113123) (lf 6493929530858903093260) (lf 15235113123) (lf 15235113123)) (lf 14698602707) (lf 3211535) (lf 13422362668))) (node (node (node (lf 1237127) (lf 100059853537324) (lf 1237127) (lf 1237127)) (node (lf 11215908654132681342992) (lf 90170691190816) (lf 11215908654132681342992) (lf 11215908654132681342992)) (lf 14899871904) (lf 3506533)) (node (node (lf 1543675923) (lf 9150548930943806783542) (lf 1543675923) (lf 1543675923)) (lf 13356277955) (lf 69826572574799) (lf 12214951990)) (node (node (lf 119307817394313) (lf 7453115184498247565320) (lf 119307817394313) (lf 119307817394313)) (lf 8634058124478159274122) (lf 16712130775) (lf 125354526933016)) (node (node (lf 10846928735012479320070) (lf 7969876222341210996748) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 48934106488855) (lf 3244321) (lf 15704342580))) (node (node (node (lf 614411) (lf 1117010363385823276) (lf 614411) (lf 614411)) (node (lf 1387137825643986964) (lf 108862657576996) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 15772442819) (lf 3482023)) (node (node (lf 3556941843) (lf 1144039658134208576) (lf 3556941843) (lf 3556941843)) (lf 1026930679425286276) (lf 140203773485263) (lf 15704612970)) (node (node (lf 6375612447) (lf 84671522357256) (lf 6375612447) (lf 6375612447)) (lf 6375989319) (lf 136905708208312) (lf 1080947480969248792)) (node (node (lf 12416589989) (lf 828755799856988180) (lf 12416589989) (lf 12416589989)) (lf 9076798002144061472918) (lf 3522861) (lf 1785920)))) (node (node (node (node (lf 1597579) (lf 136353804124246) (lf 1597579) (lf 1597579)) (node (lf 1351106279510458380) (lf 828750302432985110) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 122610245066907) (lf 3408193)) (node (node (lf 1302663) (lf 126450682822708) (lf 1302663) (lf 1302663)) (node (lf 136351858475160) (lf 936853188446388286) (lf 136351858475160) (lf 136351858475160)) (lf 108203214782563297027211302) (lf 3441023)) (node (node (lf 6715326495144419672198) (lf 9372062992111659581512) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 48933703852103) (lf 16174940336) (lf 125353654517824)) (node (node (lf 2617548835) (lf 104462731952136) (lf 2617548835) (lf 2617548835)) (lf 16174948553) (lf 3514795) (lf 1144034162321113112))) (node (node (node (lf 13221568645) (lf 139653412798566) (lf 13221568645) (lf 13221568645)) (node (lf 11745452199) (lf 7969849206241004863510) (lf 11745452199) (lf 11745452199)) (lf 17114587295) (lf 3359063)) (node (node (lf 5436219409) (lf 1144039658134208564) (lf 5436219409) (lf 5436219409)) (node (lf 17114325175) (lf 130855037943876) (lf 17114325175) (lf 17114325175)) (lf 131407411765419) (lf 1116976279532273688)) (node (node (lf 101715094462613) (lf 9150639028225121796196) (lf 101715094462613) (lf 101715094462613)) (lf 7969930299079227113608) (lf 8523817079) (lf 139652607598718)) (node (node (lf 29140078338053) (lf 87970325725196) (lf 29140078338053) (lf 29140078338053)) (lf 14698569875) (lf 3326223) (lf 15435874348))) (node (node (node (lf 40133852274697) (lf 1144014369366392876) (lf 40133852274697) (lf 40133852274697)) (node (lf 131953275027600) (lf 107762877497376) (lf 131953275027600) (lf 131953275027600)) (lf 7181475939) (lf 3424615)) (node (node (lf 10134659219) (lf 9150666024534118629430) (lf 10134659219) (lf 10134659219)) (lf 13624729795) (lf 69826438324271) (lf 1138752)) (node (node (lf 7969714099905612644488) (lf 6493920521460625080328) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 14027366541) (lf 17114783927) (lf 136349643374616)) (node (node (lf 15503515811) (lf 7305586274501646270484) (lf 15503515811) (lf 15503515811)) (lf 103367511432038939215151126) (lf 3309861) (lf 12214337590))) (node (node (node (lf 1663115) (lf 131956025983020) (lf 1663115) (lf 1663115)) (node (lf 34638307581975) (lf 104464745218086) (lf 34638307581975) (lf 34638307581975)) (lf 195719848542244) (lf 3424627)) (node (node (lf 83572884127876) (lf 981902379933417544) (lf 83572884127876) (lf 83572884127876)) (lf 47834058006599) (lf 9372026984762366017742) (lf 16643981323)) (node (node (lf 6375858207) (lf 7674566185375712411656) (lf 6375858207) (lf 6375858207)) (lf 14966989007) (lf 1720444884563640414) (lf 8855256894083166552088)) (node (node (lf 96768164659336) (lf 891813891221798932) (lf 96768164659336) (lf 96768164659336)) (lf 8120901719) (lf 3375413) (lf 16107044928))))))
set_option maxRecDepth 524288 in
private def p17667 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0xe04281414181ce0502077c41f01dd2dee20c845296f314ec0d6802708da07325bbc3b7086210825a0c5071682141223bc47908ed2dd611d825e96e706140ce422f85c60b8429d416580ea08bc0b24b7186fa0c3a19ac33506252dbe278858896db16941b7862e96d7015c0c780a896d3157421d858c96cf11ac24346638052198a5b2c23b03262caa576c19315d92d8e283850508e2131a5b0c4e9015117560cb80850b5e17525afc2dd05ed2bb61238aec96bb11ac2634b4188e212a2591cb41032d1a6e1c4830c8cc7198c030469786fa0c3234ac2730c02187c16545d38c5e174a349c2d706291a2e0d681cc8d0716a40314681873e147a33fc0410cfb030c044467b9646018233bc62505990b7616e82db0a75036e0308b2301b519d62ae843b0b1119b614086698c1617fa331c5a7052b16bc042428d851a14cc14a45c980a217222dac0510b6919860b9867487e30fc41f9411584620452002c1730009171e19585c680c701340314061809a01820ebc05103ad059e039816683b701440ed4113809e044a088c04f022102160388084841b01d4106434b80ee0d2a32fc68b0cfd194e345865e8c871a2c321462b8d1618aa307c68b0c1d193634586528be31a5c2f8400d8d0600322eec6830bb918be349867c845b1a4c11646278d2618ba312c6270c49182631386088bef189c2fb463b8c9a18ea316c64d0c59196e33b86688cab19dc330464b8cee19522c9c69b0b25192634d86628c8f1a6c32d461b8c36192a31ac61b0c69177e32485de8bb319b432345958cda17622c8c6950b2114b6340852c8b2719ec296400d8b2a00322c8c593001908b62c8800c82f3014411640db81b6013c0bc4b47830a2d1a0dbc07d036d08fe03e823e83d301640f4421180fa0842187c05b061d047e02b811e824b015c092412780ae049a036c05500d9022603c80888247015c091412180ae0482077c07b01dd05be03d816e8623016c188431380b60c4a186c05b06192d6e2aa857295e70b7c579433b807e0cea56bc05915ad11de23b802696770884596c6050beb19dc2fa45fb816e2cea0a0c0570306050408f4415882a155c2b945e98bf617a218ac05b062918661db84268c2b139c2c745e78c9218622f2c5e50d0618522ddc38106c9020e03880b1043200cc0414597801a165c2f34339807e0ce20ecc05103b1024e2dd80929657034c1bfc37f01512c7612d80a88c53189c31282ce8b730a6414745b59656024a116c22d16390c160498b2d0225001e04985b50b721a4c34185a50c52001c182435780fe0d5a592c059047202a258fc3a10a3d04560bd80730229001e0038062800709fc001411581b609fc08a45bf8b7e024a33ec5b50125172658f81d88b571a5c33e852c801701340168060800b04c405a82270007013400186490bce075c00580051649000e02685ab0b92000a595cb2b03b5185e3368616964f00340498b270b252ca611e85088b6f16dc049416581262ca40b24ae981260e5457485b496b308f428c4b5796aa0b3a105c07504152cde03c80c5166d2d56344862096a71f5c5a8c0f90eb5165e32485968b3f167c31d46a38a7e15aa344c68b0d1116f62de80928c8b191432686a28c6f1a5c31b4b4f825609d2588cb0b04e51a6634d869916212d361c080a8969709241014b3581822cd25a4c057031e0a1c08f4b4782aa2d16064819c96871a0c2f24b418bae16a634185a89677014459d4115809e024c5968114967f0b641b44b3d961615aa59dc02b00c12c36586856a8b5f1a542d745f98bf2096259ccadd0c9d2c862968b210c9d2cde020808896572cac2f24b3580f200e40444b338f7e1f540e0882e966316e4049400380c2000c08845fb8d2a17ea597c37b015106be0d780928b8b1a0c2e24b2d8b8a2cae34185b8835f16ec0d781108b831a4c2e04675809e00b405a813100c2024c33a85a482f305e408845e18d2617822e8c6950ba12ca62e88b278d2a16da2e9c5d3032d2c9608880611647170434985a496431a6c33d4af180fe2bc22ccc5990bcd199634b8664963f179c04985990b792c760d181d69637095c2fcc0930bf219d634985b48b3b167433a4b198a7e168c2c04b17871e0d82570c53f15c1184e1ce85188b4313b42c541b58b42184a0d9c1b3036a14ea2cfc59f0d1d168e2d18698962b046c1494b138a8215a2588c53f0b052c3e2b68b0d84ea2c2e34386018d2e18022cdc6890b36188416545a38b461a142b64b098a9a0c041ee4b078a7e15b2582c54b0b052c0e30e860b8d36182a301c603059a166c3104b018d321a6c2ff4aff84c609d257ec10d050519fe33f852c8b9f167c2e74afb8b36183c141463f8d3618fa57cc68b0c0506de0db8241042108fe11f821095ef0d4c1b04a938a960acc14049d793ae08645494af580fe0e0c16f83568b8f0c7c4d241af8cda171a0d6c1ad035e14ea1f8c56107e2016c1c1830e95e7016c1c1830c95e30e141ab4aef8a32147c11e8aed871a02a219dc0c900aa055c19d806c95d7033c12f4ae98d2618c21fbc3f70a620fc219cc055019a0ce40364ae78ad611fc572c6870ca31a5c3284ae38a7214c414c81e505250e6e1cd83a901512b862b5858115bf1a1456ec69b0d3110162a184050ad903be077816e95b715142b64ad984a6145256bc1b1047e07a256ac2530439) (ReplayFast.packedGroup 6 0x16c6458a970d4e325463b801918ca319c09680b700b601640258c7106b22a0456082270bf616942268ac702fa0dd2353c01918ca31dc22781591916319c09686a7089604b402d805900962a045618a97158e089c05c85fb02fa2db264acc7718ca016c562844f1921324e12982ce99232adc1938ac2991f07dc2444c8b80b602846458c7107422baa645c09f012e05640ce4c7798ee016c5304c7798ca006405a802b18ee319a359c173016a00ac3594c7782e61aca35fc1730d7d003e04b800f0111319e02b805b148d068e03a81a30b2131560188b23815e02121d9c56918ce0cb207fc05b00aa26944d183191351006600c8055133a03fc00c83b294330c644d143b380aa31dc4b4400584fe001200cc019005e0c9c1d980ff1432016c02b8a47158605f42278a610d7f02d4359c1310cc72c8c030401980320ecc02d8ab687670c8418e801915720c7400c866301fe0c7400c844f076604c452f43b38032016c63180ff00320c741d98153141d0ece00c831d143203fc1bb866307b61acc0be83fb08221afc2b786870c6e0f441d981130b9710b430d85ca8cc7015c5224019803203fc63b80ff1916323c62a8a1506be113c4d8866313d9323e02b89e29917322c02a832112d1322e02d8c8b142132360cf81d69917006463b80fe9913134c24c459f8b3e15ba637c4d305662fba331c1310cc518f631e860904f1006600c8a048cc702d43314c6580b601544d240ff80aa03fc4b480ff18de0c8c50b40ff9432016c6448c65085203fa644c42901fe315a63fc055190631fa562cab706522b12643c31d06462aea641c3231905321602a89aa99070c845664c81838209e453884828007000c54040ff81fe115263fc9ab00aa0c7c4d44c7d8d321a8a07fc14d01fd0c6e4d2831b1345286600c8a1898f701544d44c7986422a9a63bc15301fd31d63438c738c022bfa638cac306562b1250cca1918df016c5084a1998aa0c841918a17142a112450c41a7834e06942c94c6d8ad231ae2c9868498d311a42444c678c5a1a3a001c231000512ae3008278894f12ac29784a698cb2ab41918aa698c72a8c18e8aa693ab0d7c4ea40198032003c0824c23984615ba630c53f0afd317e1a984c08d07067c3414c3f8ab630fa62ec60104e5316e22e847c98b307042414c5780aa267262ac05512d1314e02b805512e9314602a898296130ec458449e980ae01544f4469584c61a52627cbb7178531362a9857293d325cc4f4896100ae015450fc12b12dd27a602b897300aa25f207fc019001e03fa4b9c973026204d44ee497393d204b450f496592e604ac4b24a37825a28da625ca8515a72b1c24b8ad298930acc5828c478596311631286a49887180413a4c41826204d44f04c3f80b6016427684aa984b30943554c3d84d20a5a61dc469095130e62a985748d07089c2e44633833e08cc0ec40c1872a1a0c3194039807203040364c378abe162a61ac2e70a7530ce5cc856e985f30bc5b48545057e1fb2618c40f08a22f3c1cd4c2f8a862072616cb3f06c930ae1a484b098531f4c07c8756984f0e8422c4c2581f21b2a611c6870ca211f25ddc4ed0c97156c2c446398aca14ea293c2eb0c720f44293852b090229c413a46398c7218f43258609177530861758c1f88be11f21fcc3b708422ef41fc4b0b983e192c23f85210a5215ac5858276983f18143468277183b14942b54c1b86a60d9a60cc469090d305e2b283ee982b117c327864909610bce265846109610bb617682f3004d304e15982cc982319343394c0f88be11fc5dbcbb70cb101e603f807906c9303603f807d0a5e131a2d0c55b0b41302e156858a938f08644e34c0980fe01ec2124c078aaa15d22bbc4110aed301656e85809807102c07c8b0e980311fc538c64b0c09273e10b8213139d270e4e1821514e12ffe03f807907420d925fec45f08fd2fee03f807b086a1092357c6af01f21b3a57ec55115f92fe6304863c95f72bec34f461980fe01ec30c4bf7873a11622bbc5570aed2fd632f869e97e701440cf822c86eb01dc1ba862e97e308c40bf8b30816302c405d894c97df151c2c04bed819e2fae0c280a897d3033c0c380a897cf0e2c1894be5807a01b234cc6990d092f8e2418be195ca15aa183c307004d2f3e02b8bce97bf117c2404bdd80922d7a5edc53509512f665c384b297af14445eac59d0d192f4e5cc8ada979b155c5e64bd188ba118446e4bcf80b60fda5e6c4110ae52f2e1388026979316442d34305809e0c122f4c049004d095e2b1853a8417089412b85e90415049e0c480e7024d2f1e1f28bc587120c4a5dec38317792f0e22e847e9783191c3274107876e108a080c107002604025dfc4cd0b012ef616f830e977709dc5dcc52909012ede3048272976b0d4c5bb4bb380e201d45ca4bb1874e11625d7c26305660a0a5d6c6490bdd2eae1a984269753133425a4ba788d613025d2c35308412e8e2378026974311bc2368026972710d45c94b9f8a6210825cec07700ea12d25cdc4f301512e665aa82cc972f065422b4b9584a6087a5c9c353171f10945c784209723091c2814b8f8a622e36151858c97170ab41664b89835608425c2c07700ea2e125c3c6890ccd2e1622f84b6970701e406180a897030b5c199830c967f2cfc1ab437f830e03441bf4b7f88e213025bec23d0a2e)) (q (ReplayFast.packedGroup 6 0x6545c3845f0c512e1e41b853f16db15b43488625059e092428f4b578fae1f2c1a487d31647117c1d08457032a18a628c851f099209243144b1d88be2f7c17483690a32147c04084c9049212c45d682228c9f193c32484b10992146258cc56502360fca589c3a108ad2c460ca82ce95a30e842284ac587421462560c40715b52af612e8b1c9553158418483ee94bf156414d857494b707942dc4a578aa61622314c6290961293e0e08a3984c609ca172c2e5186928de23084d9096127a61c380a893b3158c1b949d586f60e1c28c49cf9626224a476c54311d918a6314866a93870efc0b68422937f0afc4dec55f0b1926ee1c385088cef19dc35249a784c62c42255c4ab0ad9268605282c88e57002c395499b85662f4a4cac023002e040a13bc26304ed263e5ab856c931b152c1598580931711441c7850e803311842a0801885cf0b9c16c8486860b150418282f29313255c2eac5d50d3d26061788c1892f30624073816e92df2c442b7495b8d0e15aa4acc6650ce2143a4abc54709a615fa4a8c2bd052125362aa84a29227133426c8912922f03e43b044ab89561a1a488c02704e21b8e1dd853a8d6703e43a746a987422cfa34cc6990ad91a9e180849882bf057c48b4697873a105c228467b85e21232331c4cd163118ce63a8ada8c4f196c35085808bf70e7c2ebc2f10681175634486a28b8f197c33345c389a62fba2dbc45108ae106c0c0819c8b5f060405445a780161b8a2d1cb871751165e2a9858c8a03230426c88c489ff090428240c1817203020b2c17b02c912f62a38c88895f273c4e1448380a22fc20e8c54303a106c61c781b08883321c56243e584762fb21ebc2b3160903be0c680ee836f12f40db438987120f945c043758d1215aa1b9c269051d0d7614e857886b7105c2b943238026008c17b4305970e15b217fc53709510bf6235848885f714545ea856e85a30e1c12084bf0a050a562208106820b0114082423f95522abc2578a8e83a30ffc1d883e083630c8464841a382be2454265891a82bf134c2668910822304444d485c7135504466418c7081ff120c6088510815b11d4013400f8a7e003a050c2d70d2d02460d8823e811b063c1644057835207a2025c4ff014e140201bc04301110066635856a8017015c1ba800b0032314c1918a4c8033002c00c8037009611242278057011a02440bb8a4e8123015c511408d889e015c5118135016a00ac331404b80ae01540058974806f002c62983750016015c1908a4a8037108c1ab400b8016309400c400f8b4615fa005c03702be00641ba801b00160234025838f001e0d92047c59b0add012e0ac812900b2015402580a1011e263c048897e811f02840ac8129011e00c402c8055015a25e4059c173016302bc2ea40ad81020154025809112f602c411380ad02fa11244c040ad809600c403880d7052a02b2048c03100e2035c0b980af01222c8a050c1590252035c02c805518f60d7c4ab894d12a201dc1b9808f12aa089c1a583db08922562047c3a1011d02360af803706b2002c00d81590252006406b837500b20154025835d03a20234050898f12fe05cc0578c55012316c42d785c5015a044c04882fb0221028600c80310016057c00d8159025202cc62881730ba9023600581a2806f002c0af801b00320dd405080ff07ae04a40ac82fd18a2035c224830505a200dc0b9805506b60bfc04683770baa256217fc05900aa012c17f898b0222255217fc17301ae016402a80bb0baa254417f8958860b05cc02c8055131a26544d0822701760f6c1bb830487af003c1b3434b82e602ec18242ff82fa0f6c05d822706090bf60e8807700aa0d6c4d341d180e2068e02a895a815b170c05685b681ff002c07f40ad85fe044a050c00b00360dd400c80ff00aa023c28b89af00b2016c253805501ae016402581f71322268c4c4849705a200dc0cf86a90b2e18ca047c0a1012e097a005c15f003605641ba831d011e068c005835f14bd002e0d1815f0036056402c8a5903460dd400c802b02be006c06b81d102b204a402589bf015a002c0fb8a5683a3068c047815f003605641ba801903a202b405b89ba83a3056409480d714b617ec2d285c10d4e074422489bc83a317ec2d385af005602120d1c08f06ea0c7400c815f02e602d4015812901ae11240e885d503461a9c4ec42d58bae065a0e8c0b506be19ec3538abc834702d433d408f86ea00640af81a30035002e038819f011e002c17d8bc8811f067c03880ad001616942e085e117e6044c17e808f03b1068e0ac83210d66298a0afc37518fe00640d1805501e6015c0af8c24834700642268375034604b406b81d102fa0ddc1ed85cb0d4d07461ba832315a1068e1ba8c7f003232141ba83d7034611345e786e6834704bc079805700aa057c355401b8032015400d81a303a204b4097899a83a3068c1ba805700aa25bc1918a3883470064079801b13d201541ba8057034625bc190844f146d068e00d8019025a315a00dc05500362672088c03100e2035c0b98b23015e16c42d685c5001a18bc0e8811080370dd402d8321003602b463189d51555006e00c802b00c20dd419080190056028402d805900ae012c00d85a50b4e189c6318a7d14762aac06b835915520dcc16a834b034612b41088a8e8d4f05f41ed811286eb016c5538c7718ca) (ReplayFast.packedGroup 6 0x28e43348bae919f03ac29d46e38aca1b8a135c26b119d142604d809d0a11233e1368026919b233c26c88cc997315941dd826d0a752c562b28b14996f14e41474c618c1e1a7a071c0e301ca14ea2eac5d518c132d60ca845892df07044b7479987fe102c3cc4cb387fe102c3ca4b3f967e0d92658c2b315c132be29f83c987921b2a3c8c40708161e42482c40707fe2412656c561094932ae63f84589953026c04c82c8994f0b5c1884ca588be12c264bcc970d0d328e11d82c899430acc1654c9f899a2f5c5834c9d88322ec2353c4cb0d4d325e3288c2081ff0bac07f4a758a960acc64b49d793ae29d264dc55906b501ae1ce806b08320d1a64cc5490c8a15fa64bc4cd192b094c5ac4b3f870a2cfa647c2b3191719dc4c64c898aaa0d6a643c41717ed111e04e8446990b105c6264b9798fe2e5a641c39d068931fe1d18397015127564ea847e815b11cc05641df88ea077a63dc06b0401191632283de98ef17545c546998a7e1a6258dc229017e2c6a63ac3b10d8531c62a1854511a931b616482470486129a5ddc2630a96197a5b2c4ed1776146c5b28518980b02fc286822b0bf11b0e2a286c28cdf30143374c6b812617642164c6784c603e413a4c6584c6154432f4b3996722ff2631c3d7160228e232cc5490a962232313c6270cb10f0601280210781196622f84b28bef17dc32c4c0f8382303a62ec38705ca0d5a311c59d0c45315e075812298ab156c2c54b1786922c5a1dcc3b90a75314e2668b2898a30d241748360988f10a41568596986b13344c649038a8e240a608c2530a21092e128824b012530060bb887883bf077c2544bf188d2122a5f6c563061212a25f1c4cd0a1d2f8601f81fe84af11a412b4bdf8396123a5ecc2530b352f4e0058726979f2f642b54bcb85e2121a2cfc59f07a12f2618684a69773118426584b283c712a425181e30a0909be1378bca976f11bc0dc48c78a8a150c4634ba384a60b2a11bc23704212e3629f8b0e971713346304b7983da15d25b6c56303ca11a42524a5b8ac6296a5accc470b012ca65eb86a2964b134c2874b238952129458ec38b06192c2e4c682b3188d27660e089d9079e2c2a588cb3506812b960e0853f15c92b9e12981c10d292b963518ac195ce1a1c2948c5c93b307045f18c5913ab14945db493d88c224f2329c6670ca612624e7cae50ad126ee23781c9091125be600827890f302ec341459b8b3615aa3f7c4c904921472379c26905551b6e15986948d972f8460f449f81f212aa09ec13d0742127a361c26318d91aa60f289d88c5327541ab449f893e115a2e3c85f10f204343b8449f93aa0d5c24f86a8896b1b4c4dd449f802e19f21cfc16b05860a5621185310b1904f609e86db09e613244df8bbb13860d341a8807f0c520e7c14a849f0fae206c37988390fd6203418083fd0b8e12d442145c784c62c744b7845b0376122225ac597187216dc16180a9074a1b2a24fc2950db613244df8bbb0692127c25a87f50ff61f7c1d8855108c2171a25ac2950db613244df8bbb13860d4403f83490d8612d42cb8c390546108c29a8489090e0d64365c1f70a3d12d63f78263096a20f4230854f0d9512d613185450d9611844058ac10d0e1a4430086650c4a28e425a83a108ae084c58847ef8fde1f8c3f487e10a82101c2308301139e15b2323c6470d091b0e36187bf0f661ee4230854f04c60ec42c985ff147206ec2db449f852a1b6c26489bf17760d243ea87c90f9a1f3c230854f07620c041fe84b10cce190c329865f07c209f424f4b1d8a9e2b044e7c68d0caa126214ac55d171a0a52314c13d137e2eec31487d70f8220c441c87eb0cd7070422e864d980228e2314c6db099226fc1a683490c522eec4e7845f0962199c326866b0f6a1fec3ef81c10a9e098c5ef83c50cbd19ae22f84b10cd61894333864d0d122eec58e8b230742115c2cb819517152c760e083a116392c8e3df87c50f66153c2b549cf905e1f9c230854f04c61b2e258866715f2197c1e382748c530d243e9845f0962199c34486cb177601fc1d0845708a20fec31487db0b2e0f9428f499b88ba150457345c784c6171c258472b84c6153c2c946db8b1e162429882a30845193e12e851e8c532b6c4e745fb88c2136435345b7891e122417a8ba2828b29c413c413d827a01fc4e1839f069a0e84228845707f60654314864f0b6e10740ac8145033217ec36d80a90da72d6428f45fb80fe2c8c28f85190bf608f4054872b13361b4a2fdc51f0a322c9411e85fb0a112c8e42588210a862db234bc5191652147a2dbc5b70a3e108c2988535191e15d2327c107082605ac0ce4629819e147a2fdc2690a4f158c149439f85e20e7c1b48487166a14dc2fd805b05e20da4243848f0a6a14bc0208b78827b18a409e87f90f961ed40e087fd07420d2422f864e827b0e8422883fb069204f459187d70f82210c0e08697083620345a88526975b028c0ce413d8742115c0ca845107f61f4c41a8697083610444048af30eae30a440b83b1027a09d41318a5f0fcd04f630385cf0c7604f41e882e9063a32425abc0f90ea118a65ab8629074211441fd88450f8220c429f81c10ada1a1c5d4c6510c0209e413983cf1771269e4d38ada8c532d5c31487f908be0e841a487b50382193e3278b1c970f0974054462986920e84228845707f6))) (q (q (ReplayFast.packedGroup 6 0x161e3fb84fb09fa13242a1853d0b0e16345b4843f0e661cd405486790ade0fec2068795033632aa33cc68d0b3a144412988708b0f161c156867908a225dc22b4679855a13242a2838f0a1e19e43128ba3057e216a4bbc3fb032a30ca4b9c5411049245e07c87d880b301fc02c824513d1145e28b89d1138a084c4e54903873a0da20d4c0590351086e10d8b2d04e5233e265850e8f1f132466942ed841e0bb45b343d585060f54582478d88be1b0a3bcc353098d031e044809b018e2bdc108477586ce1cbe06380888e330dbc0bf862e8c9f091c5f545e9825204044b945b5817616d228bc517151a085c539451784320854536427f847a145c12f41a9835209fa2f0c5e103ad16d61158b308aff11ac24644e981a613a2048c09105550a2613680eb051113a611e8b4c888f005c03643ed81d2233a13fc2dd0bd1064e0c8812080af015c1024115822a085c10989b6822b26cc10a8a2681b715941f940cb8e9203e43d840b9887a2dba04bc19908a901ce3ac80f90fa9007e48b87dc8017033466140038742002c28c84e90da6147c0018573181a2fa422c40038006146427284c907f6007c5b38bcd0836025c03980cb14be10a42bf869f01721e3c3c6877907621174632877481972bdc47f40b988520ec464c810d15ee234a04bcb6315ee243a039c5491205007e28c851f003e0ba400184e5099210a420d8bcd012e1e2c5b1890f04920fec039857f0d3a1a9431b862511fe238c1d882cf193204ac1e840738a8e242a001c51909ca02e428f819307da000c065803f083601b2001c073022a146427280b90006036c1908974822b147c28c84e50172064c1f6801f09d21b4c0058b6303220f9c22380a880e7002c28c851f09ca02e400183ed003e036c1908073133e097457640738a32139405c800301b60c8428f807304fe26440f8899c80e7146427280b90006036c190899d0016146427486d30a3e139405c800307da007c5f480db0642260c0b980bd06da09740f88aef132206344bb823100e6045418085b481b7002c28c84e90da6147c1f6801f17d226a453180b51556193c5778aed0322063455a8a4b14aa04c438c81f714f200b406d47198a3e09fc0f88a82888f025c22343ed8a32139405c800307da1c3455c831d13511c361908a1887db147c28c84e50172000c0fd8aab06322a8a0c9ca690af102e65e38bc507da15ca001c00b0a3213a4369851f0e1a2694648801f00062e1a00fc011003e17dc17b400395861c344d280b90a3e05c40c88193030e291c5588a6102622a9c0f880028e1b147c0fd8aa6813f12fc1b240978a3e002c21b825d15dd002e00580970742147c5b1872f04921c646248a5f0e19025e1d08ba50ae6106c214809f012e067422b4ba5885214c45d28bd296c731342738a57089214624fec07f00fa131a4f8c07f00fa01ec1558539084d062605f818893b7276c1eb4987842e08544f8495596c613124a9c12d13f9253e4a98987129e084c4aa4987842a085c4c342ff8a660bfa67ac07d00f60afc37949938ac626160f284a90a6e0a3a4a9c953130a08644c94cf38ffe200c2e187fa939f273c60f4cf1869a10cc21045f780fa01fc5ae4481844617dc24041a5833e06941394b3d8a8a2cf451c4b21964211f2060c36f01811cae22e872a99df15145cc4ced81f21f6a279c4f30a352f7e5ef851889df13bc28d4ceb83361162674c563052d2ce659c8bbe99cf29f451d827f15412f3e23084cb179d33960f284f508e2156c2524c0b8596132460546e38dc6009a5efc38d17bd338e27a8a5692e30134027805312e119162a486450b0525b66108407139d03961c6896c81c30384072842299c30e841b04cdf8462076a65bc531196d31160ba80bd0b7d304e1be831297ab183c32182830a560f824edcc451825177e22880d108a914565ea85148b67177c2d9496d848e14124afca150642284231ac63507290cc619880a087070d24210420b832204920d0c9db12da257a0c4c1a10426082a073c0e703110c5609281230132004c03642df87060b7c18a45c5809e0144142400d8b8a00341da80d6827f10d421140df827e037c0914c43831e0492560c0f918852756560852113a92b06560856a99bb01240e64cdb88e60c2c2544cd98a8213642bf4bf597ea160a58dc36f02fe2c6a66bc355084125664ac84b099ab012408946698a9619a257dc54b15f62c12597c18100f6034459749db826a04c44ed4cd388d6130a668c4e70985333e05b8062999b075424d4ccb863a2ae25eacbd50ad533262358bca998f04b40958982827702e405e813a835f013c0d74cc58aa616241238596998700ec0364cc1887e115a5cccb990ad52e6e2788b9a97bf08f45f44b71886a115a545c07b00fe109a544c441135529ae5de8b7106c10a4614881ed052d1b8e13586e294d307ec0884a1f85ea2f7a495c56303ca2c8a48fc92b07fa247a4b6c135025625b2237c46f039207740dc49c988521152081c04702050ee62b283b88a13142428e4289851214ea4bec431020d25ce4b9897d143e25824e3ca89138e29a2257c4af1516272410c8a6a822701fc0894cad84d618e61db8638979332b45e441898312048265fc049090d32f60c480e7023d044e16c802681af035c08946038c0609ca223c099088d32ee1478149052d2ebe2a58bae8cd3) (ReplayFast.packedGroup 6 0x193e02a864e944f01545d0491180aa2442512c055165d288e02a8b9a822701540894a1980aa32b24f6c05518fd09ae02a826a84df015413745b780aa16da4f4c05517050dfe02a837e93a3015457649cb80aa2caa34ac05515dd02a602a80a8873701541cd402780aa009a32ec6650cb9185634a8807086a18543994983886a26fa34ac7f3101e272440387b70f9a10d44c182530b2e26fc15686950fc126ce02a8553087610444d949c99392202246dcc9315b2065446d49c98f6e20444ec87cc938b2e7c3c7461589ce10d43c784bb0c2a14c466882a9027d27061c78ad8936f0d4c2124287850e310a4dac8e30112005c57849b3926e19d24cfc45d1641261e04383648ce319c4608498580aa0ef466b8026897710d429a852f084212ec3c749838f9a0704404447780aa11da4bbc055086a2fec49b878e92970f6c635478f886a1622386c2c109f2162a311cc930c46304237ec2070f1d0fe620e855d020e32f41fc46e789ea192a355c43508a90fb61f681208d4f118435345a782622502202c1bb05f9016e2658c1080ab169c386840f0b4e1c3437e894b184a1b9c4a586ab080a1a1c31b870d0762169c1fd805b00aa0f44174839d068125ce131854b0566263434e869f191e18043078b4f05051bf620b86fc92a70434526495185660434520494b8b4e1064386c5a700b60154641447d88ba0c0423e8bc1097906c60d889a919962b0a0d8c1b10e1a26924a4c3e71886165a4a2c10d0cd116be26783910a1d01ee03d85ae8427084c4e046e387721b8a4a1c53b077b0efc1de802692832994530849714b124ee22c818708a124de2c684550e6a1142259c56b0d0e19943c58213096524ce2a08bce9263254c4cb416f82de0aaa078c16d077e03c2221cadb15be26320b4c1690886041a490c3b707e5245e08687ce921f245c3ae470f930e26c2030c02b016a04d403046998e1e1a6247fc3a111d3147c1b280c511c519de33b85c291c70d9401b836091b70e3c5b848d58992317a276c4ed0599234e14d87e4845b08b42ed81c491930b345aa86a2828711540a181831175018e18b80629177177c0ce8454910706544e4475f99da1d7a43bc9ed198e288a438c43115a11e7e124851a8e6b034439a46798a8e19e22d0c79f0b4109fe069827e80170cf4005485986e230123cfcc3f16c90e7e222839e8b97172c06b40a195e602841b2479d80ae080a0b1c52f0a6e058a349c39d05e20d8226ac24f09aa1442251c4c916d90eae3078280868f0eac1a2c3470d260d121c6c4691876128c122838c8f172f5c2b5438d871a141239fc4d315c11cf62aa846918d22de4591435d88360d7224cc499178211f239ac3810c9d1cce58983a1027a33841b2867d808619f2394c41307ed1c9e0628b3e8933117424c471d85ee010c1b247138382313a387c70f128613644a3470f899a134c4a04699928a252c26589488cf3118426c849a8cdf05dc0ba86988caf0e9c20e462d88161e72263c4c70982161e12085068a4b19bc287430997be147a023c04705ed045618481151369148614c810089f7043414241b9841e06e20a2c145178513ce2ac85748487090c0f444ed96060a0223cc4d3165110e642c8a5f10ed0fd60e08ba887df1de429a8baa87d311dc26343e787ce082a063c46b0ef215fc60d81ab0082031a183c55b087a13ec2c4411d85e2123a06dc0db182e0474183428b870a0a2a1f2c047132a0bda184c081022a289410c8a2e842b020410a89c6845f08bc186429381362eb2146c021004a16dc17b418f8ab616320b1c22f0621054623c877880170544005411984b613ca072ca3916022632033c11904d22542022c4eb16c100f601e80e50cea150c2a288d50a7a0afc2c5403d81ca150c2a085450a7e14f439e892111b624cc39f80450f3e046c20981e515c60a6458c83f5162a0a3421c830b04d6019c01e816307ca07f2022c40b0a7e1504499854511b6150c4908045061205860f284a6808b14fc0c789310a42243c1758c22807b011401e8160831f14fc2a288db0a822db449940e58a8615042a2853f0a7a063c39e892111b624cc39f80e509ca24dc149846918d2306402481e50392336c37142938a7e22ec498853f0a4a303c44140e58a7e22ec2a288db0a4a039414c879f081615bc560868681cb14fc49d85411266151446d81e5052624c42a18921099214f41f484a9130a14d423880e5126e305c1fd840f0ade325c48743e98a7e1504499854511b607942a18921052624c429082f90612243c20382eb08fa195c328862d0ce20cb4288805d16950a4e29f85411266151446d81e50e7e150c490873d0a7a11a461d8cdb052609ac0e58201007e122a149c53f0a8624842a089330612243c2a288db0a7a2c54149879f07d21034556418f92e613b40c78c2e85170b641ab418f89f613f42a2853d0b0e0a2c389870f18e2234c21d8b690612103c1fb83ef031e2dac1dd839b10e2047a145c4fd09f6161c38e867908762da415682c705161c9c39480a90e661e2c20985de8e671ca4393840b172e30ca145c53d0612103c1fb8c1705162f6a33cc4c909fa13ec2c3871d0a8623fc15f85430a7a163421f87330cf215ba399c3fb0a861ccc39a839b015211640cd8cb28e3b150c474854508762da446482c70e3a30c4471487183362dea3cac43b137d)) (q (ReplayFast.packedGroup 6 0x1e6406a43f787ee0e343a643f781aa0fec2a2838d07ee15ac3428add07fe1d4c3aa88bb10e21d84598875c87ef0e343a743cd8a8a15ac343860115fe0f34365438d8816035213ec2cb017a134426781698562174a0b2c72d0c6a311206ac1650fd60e340b280d50fca0edc30c8b7706a205a42b0846918d214ec0e5826e82d305940b4827c871b05941c6427d84fa05943ef438d8ade1a1c3e487e707ea1eca0b4c0d5071a26ec1d08bff143e23fc58f8ac516461b4c12e8387004e02a40b48356871b059406a8567053e15bc30d86870ca21f9c61087e084e3133464f866317162c6c28741658a8a05942b486870c021f5c5a88afe83d7151436c86dd0ff61fcc4018cf3119e136c2d78b8b05720e4c635416587ee151406a8567053e15a434686910b3a1894367865702ca11a42b08101140a243c0658c111926094c56c84c9032a2a44165838f094a0ab40f58b69071905962a285690d0a2b74346859d0d0e18041388165088620fc217805b0f6109c633a8b55013a0e0413846578ace0a7c1fb80d51376195c234856118d2072c0808a050d5e24da32bc567053e0404502807308c2151432b46cf8a8a15a434386010f961acc57f468f837628e43e54501969e2eba217c26315fe319c1e380190f5105962178aff18ce0f1c0b2442f8a02263446243f7885e151434785690d0e194406a8c2107ee04ec5c386cf14d91a3e347842f8a8a15a43438601085d1a3e2a2845f0caf15a434386651579186e2078aac885f30a457f87d282772b6c342854504c6242206ac0d50fd6159c14f8b7b01aa1f5c2a285690d0e180451c81bb023a03543eb8b9b0fae151413185690d0e18045a8827481eb0ec42a280f481d32d5c3e640d58ace2e5c09d80d501d22d4c13ec56f0d1a16743f687e900b61eca11cc23903d104ee06a856f0d0e19945a9813b0fd1035606a875301aa2b6c343860118ce1f3a11fc61b085d04ee2308abc81ab159c14f83b101aa04ec5a98adb0d1a19540b2823f14761d642a284610996006413e849a82cb1e9c3bb8263003104ee06a8567053e2d4c086823f147503562b3829f155a195c55580d50276116c22f846116a62f2c3d0413b87621b0c3a540d595b61a3c2e786850c7e04340e88a3b0276014c1b68123024e310c57580d514a62a840b28a8e81d3159c0748b9681eb118400c8301093a09f40e840e98fbe1e0407a898101d21dcc3c6878281d3159c14f80e88f0b084415547818f022ca444c423f82460494093820b0042008c07580a3014a084400d8503047d03d646385690d0a159c14f80f508c21fd40748c750ee503a60868a3b0246049c62180e915d60aaa26dc46109b6333207ac6ef113e1e1447589a701ea18ca575c123024a0084051821094db15745bc42bd857a29b21cdc55d07350a3600e828c8b6f2c8c2db42a78a660a9a1eac23b15d503762a483d4800f014c003400d81ba00325cfc55117a90bb603e82ec842b092410a428d802a0a32353c54d0d4d2e6e46e89d910b903d601a860b04c6171407a4b538ace0a7c0808b9b140a2d4c4c08567053e04045028c290ade1a1c3288c1f0ace0a7c08083cf14092e6e2b38b97853e2dea5c8c7b10fb22e1c2ad8284970f1f2c3ec84430fb92e0e55f8ac9063a26ba153c539054e04fa5bdc41d155901ee1d08bff00f529ce1848ad09213117c36583c50b25164620383ff12110a1634886250d1a16741298c0b18210766539884481eb03d4305810d15fa0a140cf823103b2178c2c88465076a164a554c40f1551110e266844296d7156c5b545018a021f5a5bcc40f07352dbe08681d096d713f42524b6587fe205a554c3b708622aa25b1c55b12ed2d861ff87e296ab2da45c886748ef71e943bd82b30f05080e19e8202969b102c3d44b1186d20b7c5884271870e238a078c27101e12a9e1d38aa6854f10d4153858c969714fc2c04b3185662efa597c10113612cb62ff860b152524de49b89108f1b0ec43c64b2b89922b12594c54504c6300a591c46d126d2bbe29d80eb15dd0d16034834495e32bc42c44b1981ce30f258aca6508a52c0e04e825e926f0bbc2434097812e10f449b42d788d230ec16b8b2296030eb428f472982361ca2577c2bf052101ae178806a95db0ef42104ae398d22b7e4dd81cb004d0e0e51b842907050e365f882fd08b2115c1c4838c874b11ac65c4399874a0e6405442c78abe0b1c21f858c957b2b1455e88fe896b2b141d084b511fd2af62648c2a956b132461b408786ca108404383bc92030ffc480471d87421c7467047278e4e2c7a553ccb5059901260248be08c5b0ffc3164a698bfa096221dc19b0c9d0e6e21d8936812f106404b839b14d124860f28bec8fdf26343f78ca087ef1fcc3f08a79101e1a8c34886251942094c3db43f188622482185c3f707e20c2c5de4aa38b36135c6004a8d899a3292541c4710ef129e630a881294e7094c6504a6d84d206440c68091052d025e21f809694d333ac05448bb873e10d445d4937926e16220c1c1830249299604e80a50339298e2a9893714ad01ee568830908b1015602a807a928701544a143bd80aa0ef249bc055126d1b8e02a86e28e6b015439a430980aa0c2252ac05515790fa602a83e885db0154176428d80aa0a32056c0550159036e02a80da808b01540224a2f80aa3352274c05509d1) (q (ReplayFast.packedGroup 6 0x1c9e2348b2312551c3e2358c5e82c7058c65384868def0e8461646d3808a1462267cb35099d1b461748c1a843326c4387821913e91b3e04e834f072e238a020c0410e5d1b0e31d83d081432bcc05083668a4f079429346bb8a7e23b2162c2c70abe0b120ccc4cd03311ae65458cf1015100fe01f82f68d6f2ac424b8a7e89cb13945624169803205a45c980948d2b2e4c00c41698d6e05a435c89d90a8a15ac34886250d0a182c56e86950f691ae62a2856b0d2218943e587dd0fb2328412987b08d2b1f1c36287c318de1a5235bc6b70031139e27386128d6f02541a988fe812b02543e840dd95ba182c06e46af88e2248234acb3d04c632c45d78ca105660f5c54984d702fa21e4677468f83ca31ea32bc84d021a214204ac9d90f750036027800c810f0254043464b981226120eeca7118b1044e0898aec837307740dc464785322ab21d5c35318be131c1d5838111c518d6203840b0f25172e0be85ca878306c41a0861483670f040d944f98732147a1ddc55f196e0eec14b42c5889227b4162858c89ef13e427b80a88c370ec440a45fb886a2dc40ac84508b672dd42c745af8c820f8217dccc50a0501b604a806c84870bec30a40978832025a0f4cc4112c904ee0f48243027513460c2858c87d7065431143bb87760fac5a4858c834306844f3897b025a28721a1c70f13dd0c6e1a1831b0c290fa626889fc86ab009c1aa83e8851f0ffc203890683c3157c16281e1051d160629f8bd88ad3233c58b83048a0f117424d44df89a6304226ec41307350666287838f0331134629a8a8a899f15a41b044b389ce2b12099c1330599119e4af89688313062428843f182621d5208ac115025a253a098c13107e225a2232cbe71826146222ccaf319c1110e40b8301105d110601f806c885f24ec0ce8458814f029c4d043ab81360274283425f847a097a11cc3b1133d08162a5858107561a7a100c205047208021fbc0a716050f26051809904bd0cae652893d09610ca618c8abe864b24c4519413190ee04d409889e286370c6c54441c7879225d2041c3f701060ca419289a88107268c1958ab8806700cc10c80830b66071a1fbcabb159a0c9c4d543f1998e25d21e4ca4b064e29121b1caf306c5068e57981b082bf068c0af439385ee0b641b2435789422f9a1a5c90512520ff448c41eb982a2ff2014c02b005226c20d1c1a303d50c6e220831a867f133429242fb933a31e4555427d8a9217ea0f5c9131239057e0af891a82371594209811b07e10766323856a833319443328c1f18a2329206ac53f099a12ca00cc0190fd6006406a819903b2104c3f2843116ee18641a883490736270c3f88ae30a7e256c3328a370fd1076600c87df03320354094833f03b21fb436a8b610fc61b443d987e10a86094c17d878b131e166c1c8839309a203d20ecc0d506ae06660cc80190fcd066600c81698f9227643d9413b848a162a07ac1750ba5006600c85450ad61a34348859d0c4a05a407a87c10276076442040f5803203d437b819901a905a600c87fc8277209c46d884081eb00643eb883113b21f0200cc0d5003204ec07a8129082615142b5868515ba1a1c2f881eb186a0d2c0b48bb304f90d2e3e386c7073507ae1e987d90df60e6c2a2856b0d221894342860b15ba1a1c3008aff01ee1be442482b3194223244c68baf09be13741a5413b8032035407a813b08260f4c2a2856b0d0e1a3434286010caa167456e806b0ffe1f2c36f8a39073606ec63481ea827715142b586870c021ed43fc8a4f0f9503d600c80d50826309c1d0887115a2066c4da8b3e8033035409d8019079203d41e6c40707fe229207ac98101e90f262a2856b0d0e180457f83cb003304ec2a283f70ad60354094801906ae0cfc5c883c90d9a09f207ac5450ad61a1431f868d0caa01ac3e787cd01ea1f5200cc13b07ee03540948b3d03760f3419f8c690a8a15ac343860115fe2cf400c8169085d0cfe20c822d93020bc4349839d12060b7c59a833e803303dc01a85450ad61a1430582630b8a11ec1e386c30032119423386ef045910be2a2856b0d0a18fc3468655103a203c07a883a879b16bc09d43c98a8a15ac342863f0d1a195445788a701ea23020b4c5450ad61a1430582630b8a1a44312868d0b3a1a1c2f88bb3192630441298ad9017a134426781690b3504ee09d83cd07920ffc45643c98a8a0f221e6c3cd16c90a0e203890082770fdc06a813b0fa615142b586870cca04a44e78b8505d20a0c13e87d8850719942a283a119c20d2465284c90a3a09244c78195193a25b43e6413b827615142b586870c022bfc59e8263050620cc22183c7106e1ef400c82850ab62cca141c5450ad61a44312868515ba0e843f78823106e10d4399427d8a8a15ac34886250d1a16743d886c919263044129827d15b1043e158810f05050fde21780d50a8a15ac343860100d60fdc3478c6887ef15142b586850c7e1a3432a83f68b5f03541abcbff03332c8c47f8ac5163e0e1c52a8357033210dc589456985be0cfa26dc4350c9510be2a2856b0d0e1fe436583cf18e61f2a1a3c09d068d0fde3f987f501ea1fea1c6c7270d29035606a83f7071a102c3be438d87ee0e3406a8791085e15143c3856b0d2218943428add0d6e1ae435d8a6d0f5a0acc4c683d706f2328467780bb045605dc2e9442f87ee) (ReplayFast.packedGroup 6 0x145c3a44057822a032c233403b800a002e26d84fd073e2fec4f68b70800f033c0698b70800b001c01d8005086a001c5b880e105f62fec662859713da062c4db4005820a001c5b880e1000a028c0b54005820a001c5b88bfb01322fec082800716e21aac02b841909ba1ccc005843500b20344298855f0b0a108409f81270186056c1d1800481a32fec0038b71062227b202cc00716e2038429784bb029900161a484e909ba132427b805906b200640ff883d090e06ec30a80d1000a07ac180892281870d2426e84c902ba033427b805906b20064243861519ce030a02bc00717f61cb4082800716e21aac21a829f02a609141fc833d04fe015a0a9c29f020a001c5b880e100161aac21a815301460fe41d383370a062d9c1a18a0482a704140038b7117f613a414f800716e21aac21a820307f1041621a80070b1e1e3c298813f03162dc45fd82c113d9038621a837b07022712005cb93000e2dc421a8b13072e0534298813f00160a8c2c7400b800e2dc421a8b13072e0e7417d86ab17f60b1400580e116fa05ac12283f902a604120a6c3110a061e3a01dc4351625001e003843501c200ec1cf81570a62108409f8155020211442ef814d144a0b042c7818d00b2041608281fc82ab05540034157800e25dc0aac14f0201047e21a8bfb14c602ae20d8100812f18f41e84007930601140c38bfb086a025c2cb858d0b1e2da429884c9084204fc1a481270302001c27b80590156047c1c78019107a339c00c87eb11be2f444ac411f86b2113c2cb8b6905be0a7c0aa831a81a3251c3eb8887127e19c447e40ab886a165c2c7858d0a6204fc0c08bfb09ee0064210805916d2049c1a484c908a202ac30a80c319ce056414f40c3907a1fac46f88d70d4e197419540ab886a11442c68531027e060420c819c800f025c5b484350b1a14c409f81270b1e108416882df0b2e061c12f80ab0336034406480c3053e090c18b8343136228044fb89f912c2277450189ff00e20dbc112817d07b6001a04bc25f086a061404b809b013a02ac0cd80d10192030c4e1811f02ae2e4c17d4157852a1e3c298813f055219d421a878f0a62108416f8971053e1a543ef875f00e228044fb89f913ba280c4ff8a0706e208940be894a812f06140c38bfb086a08f432782470e6a16141c58451033a025c2fd8157048508f60c282c10479097e21a825e847b1e3c29886b8831b033c21a858d0b1e14c411e8421070e06320c3c43500fe061c12fc0cf04be16ca0c3c435171e10d40c3878f0b1e14c4297813f06120ce41608a250bf61e7219cc15708a20d642434309886a061c2c78185168a10d40c3858f0f1e14c409f830905822892184c435030e295c228867505be175c1fc418780fe0e1c0c382959726140a12ec6b30f9506365fd843500aa193c14a4187862214bc299824500fe0b445fd843506a2270c0c6818706b22b7c246418d8cfe19f4246418797f610d41b482f5022607245db416b886a2e4c589850282a30114314413d86722f9424740e981d201cc180875282330c0409a40c5997e122204cc3ad144501fe04c83a1018a2dc46608b1317fe01fc1c640c5818a31a41d0807f027a046450f8088827b031404c83a1162601fc6348365070a1a5a062c09916260e8403f80c5008a2cfa062c3a1166e147a04cc0c5089e147c067807f08960262062cad1089a2ffc18440a583da0b5a04cc13d11c501fe1d0851f0132033c23583a10bee121c50f851905de1b4c4748185030201fa04cc46b074217dc5898b1f090e287c28c825d05de1b4c4e8818d11d201fe25f826e8037029404c80a3030e015400d407d818a07fa002ca971502291c5308ab1000a2692022c07d00fe0d4c1f483ef02a213141aa816b09d601141cc898680ff01fc47f4119818a142203fc13d069a01fc08c843709f229542774119827a0d3403f84b5088a046427c407d91fe0d4c1a6807d027a10dc52a8b1e8fdf031458047ed82fe0aea0c4c4cd03111f7e3af8b2e8d971b2c3eb416f857e09a40b747b5877e064a3d6c81f060220420ecc54103b2126a3d4c025002e07323d3c7ed09a61fa2350c24909922d621b5c2b316b10c4621a878f048e16320a5c541062103f603b836b15d100ee01d814b01f918c61318b2d15fd189e2a782b309a62d622ddc4a509520e2c27f45b796462b7c2db44f994aa13e21c1c38319b10ff61ff840710090d3e1fe8b08867f0d3c2dd8ba683132efc350859d0c4e2ce40c4833e86ab05b41aa4343985205a43af43118a9e151c47041c78e3218c209ac27b021a04a418b8135088e329c1888c130046048c0e341358252291c0c180df062a298450881351349045608a821984320d0a194cac906522b3a3c6cb670f191e862a5828118c22c123cfcbcd100919c61fa86708f332bcc4a6406d8f3e1b6a008c01100d91e4e2b586a30a822452137c26f055503b629d81ad01da28ba3c8c22719191e360d581cc8f0f164448f4781978a0c4c6098b14825b27ac4bf812d1441111e1898311013a111a3bbc01304da2d7a2c4cbc517ce16223b9c021002607323acc90f003e134c03942fb85f6295a396c55f0e591cce5e282df06220b84210472f85be304c65383608e5b25dc1628b708bcb26042f2467988d60eaa2f2c39d0d260bc458842098cf22ee410485e502f108265dc82090575))))) (q (q (q (ReplayFast.packedGroup 6 0x2bc2033c82d02d6019c48688f1015e33244c08935107a132c41e893508c2034c33284b106921a4a069c88104a6187c16582ad16d21792057c16b110223c4129873b017a24bc0e080d311b2098c5278ae70e26181430082ad05620abc41e85f50cb6167430f8223192602bc62a84c909ea144c49a845f01fa12c2069c2bf186e2204264867080cf20b405e806713b2201c0b784c901d6034c47740eb823a045c2af8269057e0a440758979055503ae0db82410a762e2407582ec82df05bc15f8c3682df045c090c9d91045045e664801881a7094c01e878a80cf20b405e886b024221ec08e81cb037600f43818b3d0ad6216c343855f04d20afc300829104f203e43b482990b72019c08b81e10352034c0b74121905a05a4435803d0ad61a3432a87030abe09a415f8a6d058e30dc264818106e60a5c2dc8b1902421bcc0db82888303073c0f2850710f902f644d80bd04a6214a05ec16b117200f4037816b117215ac34886250a2a1e2c1b8889b0e160b3c16580bd02ea08d4574416b990a201a07ac35f06b20cfc263408f80de094c56c8c9309aa023c05e839101e905961f18c568293271c10a821714dd03be0a48cbc81a71e345c440778a56191203ac991134a125c4d74071908e210c266884a80df0594038868700ea15ac2a086ef00de33940b280710d0e01d42b585410dde150c2b786a300de1cdc20386af0e6101d6038868702ca01d4038868702ca01dc351871480ef001438840758a8a15aa038c6c500e21b742f88075172a1be402286ea80df01dc0b2801901a62e1433386890d4615ac2b7814d00de102c01e811b0d81034e0698745008a1ce2069c0d30e8e001439c40d382ca1b7403a86a30d0e01c42f88b950e0d01de37a80d302ca01dc33386890d4615ac2b787430a821bbc0b28981080e1cc203bc0d302ca006403b86ef01de06045ce84a30e8503be0b586f880ef01dc03a818681a703bc06986ef00de1a1c33285f102ca1b74038807503162e544998706831701fc03b80750e8a061e23084b681df034c377806f0d0e19940b2801900ee01d43a08461057e2ad425c40d380de1a1c0b28019030e034c3a082bf0315034e0b28019031a09a412b8199033603bc134855f0122084414b80d30042064c0c7419b82ca006413482570336107c0c58738833705944de801881df09a415580ef031d066623481e716d5061e0c3818d82ca0afc00c418782ca00640c382991325062e3328b9d099231520c3c165030e05340b280190abe01dc0028c5515ea12841348cbb1595061e0b28795003101be0b2856f029a0fec037839a8303059403b80750b461a8a0b2c1650daa297c37f41658d9a1b74362807100ea05940c08b3b1471060612986f9038205ae03f86ec82cb1b1436682630dfe01dc0388075043606ec0e086ed05fa1bd410f85f30bde2be43248c67096e1ab4230829d180e1bba0afc7990981056e20b8bb1074e29ca096c1e90259055e0c1820b08a905560ee8a4e82a729c462d41118e9a03e43e440838222329c041414f85d611f20a6c14d07fe20520a6c567029a0d2c0a6814f02a61a8c343868d0b3a01140cc828e82a700142c8414f829a00142c8828300fe0a3c26683fb0d46175434684290b3a262a0a6c3ff029903860dd80e0829b00140a68817104232bc40d414d87f608b209fc43f09a23302093ca230152162c11d851c823f098c3368afe822b00143aa4059979a04543b68a5f00b21dc4002876880b31d943b187670a9a0acc02c4115979a1d9c35885a10ee2152458f8ac50492132452f876506d61d8a089c45b091100a62348028821f0b6c17b410593021c9a070c2990d1d030639880c081a714e41dd40d19812044a061c551021d01a6034834681331514159859a804f1f844048a5f01a2034c372881105ea0bbc134807f101e201c0708a2715c6009c50c846f100a081c061809881c3201c134816d077e25f412b88050186204a04cc0991235034e40487e101a2034c23680e1091e287c0a88105166e0d9a082c7750a3d038640487e101a6123c23480d10096057c52f80e1155e07dc54c40e18096057c4078aaf03f207b40708793157e26bc5438687005e333c11386010b4a06942f040e191ca094c43640d3890e2022068ca5f01a22d9c03f846b05de0bd4069872707562432069c5f708d609a41d286e315be06e2068c5f708d609a406888050aca0e941dc8adf037215fc17a891081a301fc40783d30a861c9c2b5868d0d22167431280c30e62239c437878715b2094c6498c11011e0dc411a80c08187150c2b5868515ba1a342ce87b71016255c26985c308f22c942158c11045209541ca871b0e2e071a060c0bd02c90266499891480b30e8428c86a10a3d015e2a784d3001500ee4a48a348053155416b848a80170acc64a400795aa1bf46084005800a10d43738007137e0062003c007000a10d40c782a3027d001e01d83b70016001c00284db09fa10d40c78b63060e2fec1cf80a913da2dc421d89e901921d7c20e8a0312c2280418b8029018100ee0038435007626fc14f403b800a136c27e8bfb007617ea005c101000a2d8c0a7800a80770e7c4f6400794be00145b1843509b61b9c20d841717f60c1c27e839f0152001c01d855b031e1cd44f480c9054e26cc117811f1292077c4e185b7042218540d88bdd00ae) (ReplayFast.packedGroup 6 0x1fe4075827b02d2023c41b40eb84f605a42a280eb0ad61a143488add02861f4a075c2b30e7e151463e8b9908520654589827b02d220ca013c0bb02ee05aa005c7f3004e04843a8879f00161f3401380f90dc203ac0b3c2b304c609d430080a58c3e059c166400b801629e401385550aea2f3463480a51831002e0058915000a242a0afc47102bd059e159860d0c3e1a745498afd01860b2c1eb898d046602ec21581e08017059c005881282cf0014403400b8f6e002c01380eb94be1f82005c00b1012117407587cc8017151c03f880f09a6002c3f9412186ba009a060c1c11289009e4e4881101821f3413d847b011e009a060c07f0fe6203c09088110fc2023c12985450ad61e2c28a869106e218946498ba319420abc060412190221fcc3f08545101e023c2b586850d222b74427886f18de050a01dc27b021a00ea057c7bb02421f42047c08f000a208c057809f0d0e001405ec7d107ea1eea057c169000a208c047c07f000a20a40028041007a15ac3fb82850f750106020808f000a154c45c408f808200142af808f02d222ca047c53d0ab614bc2ae80af008201fc2b686910c4a1a1431f868d0b3a00142af87d91156223c45a870b113602f4429830116de023a057c3fb07fa2fdc178867b0cfe240a020c17902ce156c2ae852f015e0fec1fe82f10cf6010448140af8abe00140b3817900fe156c29e87e504c60dd459489a70ada188433981bb0d0a02bc30585c5105220943dd8807011e1fda0bcc1670abe00140bac1691045059e2a98005105504ee0d9813a8293271c0a482131399010602084ce82c3061465140d1938603420a6c96b12c615f44b34143931a0f5c1bc82b304c6189430481b505960b3451c8a93017605dc0cd40b1931205fc23c8b25045209541b780b105750386269857b08ba09ec07081d9131211e44cd8ae10d1a1e4432a859d168612f4592836d017e063208cc52f179503f60fa802881cf1544086860b0c7e2bf462383de80df0f4c08c40138ac601bc0a181e514b6039c07e8ce90de6011400285bb0a6a11d40db8423042205841ce81930136004c044842f0666240a0a1c14305422a0a0a1c2bf055a041404f86910c4a1a1c0a6804502861f043e386630f85050e0a68175174605e435d880307ea06243eb406f80de2a0c15080fd86a6079452d8ce901ce2eac3da842480df159c082804503ca027c3438563092219940a6806f14b61aa467480e7083a1bcc07e8207028610dc0c983ed0042004c3bb83bf08b6084411b81cd084e026c1a48089096e275c40682eb106103f6080809f0d0e180413d80cb141627cc4f28cdf02f61ec42f182750ba2099c0b3406f820a05342b381e5013e1a1c24886910c4a0ab415f80fd0532148420e81c7019627cc03787b6838f05340ba8ba30d7605e41fa86cb05d6225a07ec2bf055a04140a681e5013e1a1c24886910c4a03f453e806f02ea2e8c35d817907ea0bac365417991ee198c47941758fb22764419406f80a2027c34886250d0a2b74346859d0d0e194413d806f059630cc05d822703b62d0c2fe825902ea2214610888882eb2b8433784d703b901be433886900de2192073c1e514b6039c674409f8ade027c070814d19ca15ac04f85410a862062070c09f0ad6150c35188b10ade1a8c04f862d0b2215ac2a18541124e05d449280e113a905d62b786a3013e16442b585410a862604493409f813e1a8c0ba882d0ade1a8c08d8aa90c6905d62b585410ade1a8c5a6811b105902c62f38180813f15ac002803c810b0b3c165822302ea02c2003c1bb03ce17cc00381e9040e0884040855f08d617dc0e5808515be09ac57740858abe09a417282dd06cd001e0dd81e70be619cc00385f702f2081c10e8221049a0954040809f071e021456f82e706c902160dd81e70d3e0e9435d856b0d0e180413982790a5209940188084813f06ec0f386730a1e13245b681e70ce61fec5928802810b0e9435d856b0d1a1954040827b071e143404285b10b5a2d0c0eb849b013e2db447c87211696071c2ea41798376079c2f98673000e17dc13d8cd316ba1324288824d04aa0b9c56f83a50d7615ac343860104e609e41328179044200c404285b11686075c54781ed14f505e60dd81e70be619cc0038b5d19a613241738511049a17dc25681bb03ce1a7c13d8adf074a1aec2b586870d1a180432a82730a52099410685eb0bda2d0c30b8179093607ac5a587ed0ba907ae08288f883d306ec0f3867319a613246088b5d0abe11ac2fb81c90396121c517826d12861fda0f3caf90d123074139406f80de09c20f0c06f0ba5077603785b4838f01bc38c41b980de31aa006c06f001906be0378b26835301bc42c41a580de092a0cdc06f0d05066603781ae831f01bc5f9418d80de120a0c5c06f0b7d024e0378092830f01bc317418180de16f20b7c06f0b9105ae03785f8822f01bc33040fd8f9a03f413d802681fb124440781e50d5229f415680fd1152225c2c0884e81fb01bc40789d913aa21bc430853f15c231f455188c881d7070432640d381720e845ff8b1f027e2952033c82d00ce034c0758939190a203a075c82d00ce034c03f8615190a20aa069c0eb0c2a034c27380190abe0afc67a8c37137a13c415e8a550d0103ae03f882881a722dc43f89d9125902be17e867b0a6e14bc236869318ba)) (q (ReplayFast.packedGroup 6 0x4fc37b87ef024d003e007883480e3003c03840af801e1f12055c00f0f59027e007883c812b003c415408f801e1d7a03ec00f0871019e007869880bb003c423405b801e2002024c00f109500ee00787da804b003c40f4023801e210a00cc423000d004e05d822b017d003e0038013003211ac06285f7001e10a4011803b01ce270c56f4023804a008c325403b811e0064009807f08d603142fb8a19020a0eaa007c00f0026006423588d50ba9006600c800f002601fc134805b0392072c00380490076002c05585e480931a8c346859d076e0ef408286f10dbe1b1c26f86fa8077003c351868515ba1a1c332801300fe095c024803b0f7e0e0c3e0405b802604740058c69001e1a8c3428add0d1a1954343866500fe001c024803b0f7e1f0413e8383076e1ee2024c6a30d0a2b7434686550d0e199441d884104fa0e0c1db881c807700ec3fd86d9012900ee351868d0b3a137c1298c531071003e009807f011e00ec00c809f0d1a16740078c69108a1f1c41f884900b6200a007c0130076023c03f800f0032027c34886250d0e18042f881bb04f203e407d88030f8e019c424403b811e004c23580c5000e03ac235807f18d20eaa009c0490076004c007807d0c661f9a009c03b015e003c03e808f013e1a1c34687bd106e18042ce8275000e098408d8045002620cc41784df0ff100ee03e87f900fa003c024808f106e2c1c3de80af01e602c400580c10d0a18fc07b82690c8e104c40b803b00ba04240e884430026001a02ec07d102e0ec4134829904f62c1c342863f0a7e04a40ae8527032a20bc221898f17320d3c1f0825104520ad42158198807701f440b8299160e1a3432a853f00ba2cd40a38527105e110c13e83b3007620c2058c0c10832191a024c0af07fe01f40248816815f01f4057840b0ead02be007807d1852023c41188370eae14fc58387bd093e2e3434685290a561674022859f10660ba406a883115ee27043fc400f80fa1f4c05887d7001e027c3428add0d1a167432a86870cca09ec057853f0f6201fc3ec84cd18a631dc5df8be31822093412a817f06de082405e83d30d9206e205ec105113d02c6007808f08d61f445da870f0ef201fc36781050b0d003e00c846b018a02bc3e88bb50e1e031c66484c9079a039c00781c908520342057c08f0fb902ae1db8565035a10c42078619076e036a054c431081e114204ac09f0d1a167413d80b10e7d0226210800680fb023c04a807d02d2027c34386650ca209a45bb86390692116c0228bb508fe02243e387c1151a1f0a044c169013e1a1c1fa87d90fae03543ee407d811202a40b48269000e004c03e40a9811205a404f868707ea09a423d87d9015e004c3ee80e10fa902260b4809f0d0e011405e407d82d21f1c3df80e10f85019607880068093030408d800680771b4400340178d86181a008c0110076026c024803706ca012401d8017000a154c386828a809331340088417001610441b48361166a068a023c047020611ac071403b989a106c0248011082e01e400b843f087a02a4208800514be2524225803b007201941c983688093313400b844b0022105c208841b000a30e452f8949007600e40fc82fd167d00ee08083f0802f004400b803b091e0da433f84568077005c626841b0822297c52b84c90022105c22b8195067601fc00582ef02021cf40b18467121e044403980cb0c461acc3fa803b0e95005e2a980d31872297c6628a570aa616340088c4d082e002c208841b000a005c1f28457027e0f5419d804903da0d5c09d828d08ce0c1c6718211019627a428b4049809207fc087868a802f313452b8011082e002c208855301562cd40d88589163a128400b87a900fa0222055cc4d0022105c20883631872154c2c6801107822d1c22b4011802202ac62640118aa63134224858d089e104420d8c39050e0044098811518990046626841b0aa611242c68a570702331420b8011019a0b0c0544115883604520a1cc89103104d62a884fa81d711ac2fb8779054a06ac1de8baa81cf030417e8018818305a407587e6817f0de40f0406f84c60acc301403b862e154c2c4830100de00ea042c0bb0371019e1298084800f001c033882a81330acc2ff860115ba187c1eb88830599019e1ae80670ea900f6175800a800f019c3aa808f105a001c41181350fa1001e04c87f7013e1a1456e868d0b3a1954047882d007a01fc3748829000e209c5f18b8b18a62efc05f817f06de093c156806b053206e400586a90d4e2092003c7bb00fe20a43e8800705f902663fb817500fe023c41687e51052026412987ba80cf1f4407c806701ce030401e800b104601fc3498981081620a41a4882509560c140dd82fd104d019e3e880c101ce019c09acae50f75030641580e700ce002c3e887f70f7604d4414807f1936105441187e50182205209ac0e700ce002c64488250a8e1fdc269825306d6326c3f240e781ce1f44415803d081a15b43438637026a03e42558b0f037614ac1e882eb18d2208a09ac82501ce20ac01e840d0ada1a342ce87d101f212ac58681bb0a56167c17482eb104601fc2bf88290ad2209a073cbcd01ce205420183170252050c3c0882506022a9409a88d282872d6c073c411102a1f4407c83fb0fee1ba430d8a5f0fca098c0b38aff105a039c2ff4121817605aa075c27b02d2) (q (ReplayFast.packedGroup 6 0x1aa044c1730241009e0da860f0d4a18842c182cd004e0b2a029c45d04c60acc2a3809105021e840bb86110c1e1954310849d0596014c090406d80fe1fd401c874b0f2e1d9c0e0806c805702c40154029805200aa019c0330055021e06f802a80f3034c015406f83f600aa033c1f1005501560fb802a804b07e401540118682004200dc0e7089e015400d867d0049017650a804380ba25a200dc02b013e039c0ac8293000a020422780c701e2019c02a807906460cec53280db0896022404d80b900362c7c0f1806f008602b2037ccdd00dd006e01580c701ce056403380f114ca036c2258089000a0a4c0f880cf094e12a40ce8b410a6a11cc00d871c80df00ac002809f163e1414080821100de008410c8a15010e171c0a6805d80ba2842040c185059101be08084af0196283202ac02b018e039c0ac80f1089e299406d844b0112026c149801103ea2d1c06484a905fe0154238878480cf11a45e580e701b6016e59180fe807302bc015403183aa08ac102400d88ba00c40de81c3017600340e082b304c6152c01c80510b8a047c30683c70b5500e605d803102ee098c0b5809318de165434e869f032e18043078500801b05dc131854b06f2263434e869f0c0216ac3078aff175e04ac006403188ba0acc131854b18c60f5c57d8bf513b606f40e1869d02e602ec3008aff169e003600682d4802701bc631866901ca1b6c0bb804f0025004602d80108057029407180bd01c6038401c80fd00fe00ac07180c1019a00c403381228073038c06d80e301c200ac09280c1018e028c01c83c90f3900e605480e3005602f4018c147062900ae07e81050152038c07080bd000a00ac2238313014e02544cb402b81c603840408005020a02a405e8031007202cc0748999153a00ac6548b730d7e2972059c0e301c2040400285e9064a32a45b940398062020408280e30152038405e8005146a28cc0748ca916e617a2018c0e301c202040888005003e041405480bd007229f40188107147500c607180e1017a00140188a34807300e456b81ef03e60524065403180722a744e98ca900622dcc52e812b0165041e03980e90076125c0958c8b0fe9020607180e10101041607180e1020200145028021803e0444159825c803b029c189400786b20a8c00340158042007400a8477041e130a04dc0c703bd004604d8ab8800b0044002410382b6001207fc73d000903f6603800480b30164002400380060012078c35b000903be643800481db322400240eb882a0012073cb5b0009038e2bc800481c3106c00240db8822001206ac5730009034e2b8800481a3156400240cd8aae0012063c555000903062ba8004817f00145e68142817b105c00240b1800a07e407e4029800a07c40fb8028815f0a740024019800a2aac14e829b0e9600640588417082a02f415987f5021a100405740bd800a2aac14e874b053622342008acc816300140588aab05361f22058c005155602c414e874b00320acc14d808f0fea043452580b987ce060c22b40b1800a2aac14e874b00320acc14d808f0fea043402480af82ae2922047cbcd000900660028bcd003100ce002829b053a03bc1f3808e80330014555829d0e9602bc024829b020200645598a13050e02c45244019800a2aac14e8101015e1d2c14d857b00320a1c6548b73025a07ec01c81f903ea11040198a1501631d2c48b8110806728c44dc8a291456290c0cf803d006500660028aab053a04043a5829b141204443e7810d147a03bc0928165003102be002809d082e2aac14e842e8157057c00240a98aee0012052c4f3000902760028417191202741d4834480d3001420b8c8900d20e9c217408995e60c3417080888143297c002409f85360012033c0210ee6080202dc05b1346019c4d2409b9586017c4d4405b80b6017455b4095994e304c54d805b153d00de1d885490b25009601b83648033009400c409184c6152c276408f82ca0062043c9df12ba01744f040818202281203bc07715f501c65cf869e80170cb4005406b865e002a033c3190015017e18e800a80bb0c84005405b864e002a025c05f00150126204800a808b100c005403b8602002a003c427000d00de1a98006804b10dc003402386fa0cd2007c2b30149001601d8023001e02bc04a8005008a017402d802500e219c2012c03b0046003c0578095008a017402d8253038200140248bb506a61b3c012803700160e7457b88e306ca0ba404d808112aa12041038529043500de07f814f09922dfc04f4023812a001403f805d004626042348c69006e121c59189bb018a012c49580eb01a210dc2198c6d03c627c429985b702da024413784ff1791012604a8005009100de2348981090e31a459189bb00962bcc05083310d36021c01b404b886202c2011c095000a142c04f808f00d6019c33c8023009602a4055872f159102ae230800516ee046c1a4814b0ca60bca054c09f08c2002c04a82f9015225f45bb8431076e1ca4209830b069225641c7831f0642114c0a089ac815302ac04f406789921c3c033406b80d6023e04a808f073a02a42f2408f812a0014285800b1646023c0638a6b00ce012c5c18329019a04f2047c005017212141d5808e8173001417e808f80ce012c080808f143502c61db81070ac203b421040838106002a020c3a117fe12cc00280410172) (ReplayFast.packedGroup 6 0x9c08688b1017e00ce02b8850804f03b444a884d1126000c1f580ee8033028400280270792328c1fb806f00320004094808f024a00cc45f889d112225444564033811e012401e8033142e283c0988b81089e0172019c1290201009e00c80a10002001401388bf113a224442a854b056629d41298b590fae189c26488bd011e02aa013c0490002028400c8129006a0f944fd8a170066023c01389e2806b00f40008a0f152a023c0508087148a009e01282530cad0096050888b021a1fd200cc019023203c200cc001000a1f74000800d0142009c04781290032009401a87d6804b0e3c5b382fd00b600940b18083008601e44ca8046806b1f2453a87b08033000400680a1004e023c00c80350fae19643e484cd0566149201ac00516ce11ac02d80f4804f000400288a30142222c094808f0fea0434005802300b6227a011c491000600ec5288be7148d00363ec8001811e0004050800d08021f8a006c12902021ecc3f186d70762002c00687e700ca16da006c1c1012e051401e80ed0fd1002e019815680030014131800100161c9404787f5021a15441d88401158217343068641026e04e457e813507be0f840bb80b504620ddc11f818a8017002c2ff8c668017152c00082630c1618fc005808f0fea00dc0868afd026a0ec456083df05720adc0d383e10b9a10ac24a8137027202d40b7400b8002100400a400195fe17fc300860b0c3e0004005800515fe17fc000840100920f0c04780f1017e1cac2978bcb1249002e5d782b30265000657f86070c7617fc3058263000a023c00083d10a460ec42e2882115fe180430f85ff0c162b745d7863107ae2634159810b06f208cc1658085059900060478aff0bfe2b743048263000a0ba41e2800b00f202f400680230c62152c4c681cf0a5a1324000845b094a2062011c08f000a2082006c6070b9e17fc31f810d0aa20f8402f81388017023c57f85ff04f604a404c815701aa031c2978953011e2064243872b1249000e26480030c260004050800a800702840018001001712443d34003814200043e4807f014200e400084d900061df446e8bd110ba03e44b7400380020284264800b09c2138c248857b0006146428d804b0492096c037806700ea312c2be86b70596328c04681610c3e05c4300804d128202d40c081870b3216940308279022e3234516400b8002134c264800b0142222c468807f0a36232c42b805500ce0704533849714ed002e005800109a61324050861311a1002e00084d30922132405088cd11a2012c28c40018016000426984c91142184c005800109a6228426c87d704f612442bd84c90072000c3a585190a36012c12d806f00ce312c2be86b702c2023408081308017023c00080390e96002c15984d309222cac457810d008a00ec03b8b9f08521884166819508aa115c0198023148d002e00084d30992184c3ec4009878e0f140a9827480030004004803508ba098c2a3872b164217fc1e78afe8013002c02880090002117413184e109a6138c2a382b3004e2ebc04a80890c3e16ac1ec808f00a5002e000826309c6002c1598a930122183430786010c4228e400682ca8017000413185470016005401e8238806b0ec400a400b8002002422e82630a8e03ac3fa83b10b56183409a80390ec90026335800184f6136426984910af61324000800911ea23cc28d85190072096c03780670f0600d424b800b0006012c03a8ac70afa1adc04680810b4e291a025c37d177a0c3c17184c0806b002400084c909a623d42bd80390f06146c033806f04b6015428c871f09c2138c2a38a67132200d42be8a8513960dfc0c88a59022e28b201ac27b023e29fc079808d010204c200ac08f0fe9002e30988f48013000426984d900fe23ec26480090bfe0054305846b174e1c8c13182e7018a00e43c4800b0fea0334488400b84f6124426483d315fa043409a82df0afa125c523820b15a500262028a388003136426980010072002413185ff15f2182c01a8a92801301fc51c81bb05fa319c3d540018002098c27084d309c6151c264800900a2124c0e9800b175e00d457c865f15fe012c6248c6707b2172a025c4c909a6092428d8832806b151c27184e10002014424981d300162ebc15986210d3e0b3416583d704a205dc131803515fe17fc2c983d9037100d609581e080170acc131860d036a183c30085ab0d4a188451c8aff01b20f5c16682cb037e05dc12881a5035e17641da842c80130acc1318a930c1a183c30086210596092401c851b18ce1e8a000c4d30002218c03f88668003098c26984e30a8e0acc005804f0002002404585c50cd2183c0e286210bba29a4165400b89a601b403580cd0566098c27084e30a8e009c5498baf0926074c24b8109012a10a40be80890c3e188430085ab0c5609d451c83af01b200d40e283f30bb60fec20785c1030e063c06b804b05a6002a044c2cd01120b2a036c26309c2134c271854700da024a04ac9db01123122036c07f056600e43b5870500d9024e15980390ede1c24036c02715f901ae43a807f10e5014e3fa82b304c6134c26480530596187c300827500d603e4036406b807203e43cd405389a619ac43a84e10fea151c159866b09c6134c0298051004e2ebc04489db02fa05ac05b8263059a187c30082750e0206a4310862b092e1324036812f0206)))) (q (q (ReplayFast.packedGroup 4 0x23a426480b900de2bcc098805d032a007c6478110801f02f403d400d88ba000c01d8498800f00e407580690001001603f8001807200040028761001a00043a580a1000e06ec009874c800f02840008007001a003c17e874d0e9229d43ad400f8002023c3cd83b1000a1ebc2a486bd0e96003400380a10efe098c009800f0376044c2d5400d80021d3a003c0010e9600143a787610eba1d5c050874d05662b9c3a44001800e03e40004007800e0014000812901420082003c0010796001a005c4010fe9001e094808f000e02740058b73000e02f4094800b001a09ec0478183032a001451f810d004a22c44578677017d002e07780078252000448780050002001c094801e800f003400e810d011e012400c812904f6000407980770852002c22b802300e609740138c29007a29140988a41007e0b6c003402781e604a401580290342094c065401d811e1f3a00cc129011e003413d81830036001400c88c31162043401d8a41003a291a00cc005001a023c00d8019025200043ac801b032a009c647889e804f04a413d8183032a009c33b87f4804f04340114019918a23044578003007604340388bee801b000409480a1022100060068001000a006404780f101a2009c20088b1017e1fd4019888c804f03c406880bd011e285c0438a4d004a) (ReplayFast.packedGroup 3 0xec434e869f0d4a074c5dd86010c1e190c3128463092a2bfc06182cd07ba03ec07b80bb085606ba005c263000201041fd800b0f4a1e0c3bd879701ba1874553400b801600642008924801f0054024800e802b004c00680010082001401c87a50f06000c4c6869d0c0230a457f400f802600340008041000a003c00a808f12490056009800d001e006400a400f8a9e098c1d8810d00762b042d7400d814200143f38001001e00f40508039002600340888c80801b00f400080410142023c03e885f0a920032004cc6717f200f400483d08033000c4b9401380720404047874b0142000402080070f962b141d0807b163e)) (q (ReplayFast.packedGroup 2 0xf40aa800100720162002c0f90092098c0044003801a00040208005014200e4009800f01d6002c0018015124a00643fa401581f2153c13183b1021a2b042e6860d0c8204e409b8afd026a0f7c1f080b5060606342d48063005a00bc00b82768007153c13187a50f061ad43bd879700062c2c4c682050062) (q (ReplayFast.packedGroup 1 0x1194037807302020172002c01b01ce13941d0808f163e2c4c0378005002223fc16c8150800b0e2422c40038006001c0068013000a000c0038013001a) (ReplayFast.packedGroup 0 0xe000400283a1000601ec0478b1f01c2))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok17667 : (runProg 6 (evenMask 217) (s17667,get4 s17667 0) p17667).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H4_R1_H1_R1_H4_R1_H1_R1.H4 := by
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
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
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
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z303 := (m.upC 6 0 [7, 2] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z327 := (m.upC 6 1 [2, 14] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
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
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z396 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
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
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z589 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z590 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z591 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z638 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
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
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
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
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z889 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1001 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1004 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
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
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1276 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1279 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1475 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1476 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1592 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1594 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1595 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1762 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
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
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1995 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2137 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2141 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2143 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2154 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2160 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2257 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2258 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2262 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2292 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2354 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2524 := (m.upC 48 0 [52, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2639 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2660 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2662 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2664 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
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
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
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
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3975 := (m.poolC true [11, 13] [4] 0 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4025 := (m.poolC true [11, 49] [2] 0 0 (by decide))
  have Z4033 := (m.poolC true [11, 52] [2] 0 0 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4037 := (m.poolC true [11, 55] [2] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4054 := (m.poolC true [13, 21] [2] 1 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4056 := (m.poolC true [13, 21] [4] 0 1 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4061 := (m.poolC true [13, 26] [2] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4070 := (m.poolC true [13, 31] [2] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4073 := (m.poolC true [13, 35] [2] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4089 := (m.poolC true [13, 44] [2] 0 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4220 := (m.poolC true [21, 42] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4229 := (m.poolC true [21, 49] [2] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4241 := (m.poolC true [21, 55] [2] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4448 := (m.poolC true [31, 49] [4] 0 1 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4465 := (m.poolC true [31, 62] [2] 0 0 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4509 := (m.poolC true [35, 62] [2] 0 0 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4646 := (m.poolC true [44, 62] [2] 1 0 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [13, 52, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 12, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7034 := (m.poolC false [5, 46, 51] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7290 := (m.poolC false [10, 46, 51] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [12, 39, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [18, 46, 51] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h42 h46 h52 h64 h84 h93 h94 h102 h106 h112 h116 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u102 := posOk (f:=f) (i:=102) ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mpr h102)
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u38 := (R u102 Z1924 102)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u125 := (R u126 (R u94 Z3199 94) 126)
  have u122 := (R u126 (R u94 Z3206 94) 126)
  have u118 := (R u126 (R u94 Z3208 94) 126)
  have u96 := (R u126 (R u94 (R u93 Z1530 93) 94) 126)
  have u90 := (R u126 (R u94 (R u93 Z1533 93) 94) 126)
  have u86 := (R u126 (R u94 (R u93 Z1535 93) 94) 126)
  have u78 := (R u126 (R u94 (R u93 Z1536 93) 94) 126)
  have u45 := (R u62 (R u46 (R u42 Z2354 42) 46) 62)
  have u14 := (R u62 (R u46 (R u42 Z2367 42) 46) 62)
  have good : Claims4 f s17667 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R (R Z4989 u14 14) u78 78) u96 96),(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z7132 u28 28),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,(R u42 Z2246 42),Z3564⟩,⟨⟨Z247,(R (R Z5290 u45 45) u86 86),Z247,Z247⟩,⟨(R Z1363 u28 28),(R (R Z7616 u52 52) u116 116),(R Z1363 u28 28),(R Z1363 u28 28)⟩,(R (R Z2585 u54 54) u58 58),Z3841⟩,⟨⟨(R (R (R Z489 u78 78) u90 90) u106 106),Z5674,(R (R (R Z489 u78 78) u90 90) u106 106),(R (R (R Z489 u78 78) u90 90) u106 106)⟩,Z1773,Z2873,(R Z4220 u86 86)⟩,⟨⟨(R u71 Z733 71),Z6790,(R u71 Z733 71),(R u71 Z733 71)⟩,(R u71 Z2013 71),(R (R Z3233 u61 61) u64 64),(R Z4829 u96 96)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z5028 u14 14) u78 78),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z7197,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,(R (R Z2342 u110 110) u125 125),Z3616⟩,⟨⟨(R u71 Z328 71),(R (R Z5349 u90 90) u96 96),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u94 (R u93 Z1475 93) 94),(R (R (R Z7739 u28 28) u52 52) u116 116),(R u94 (R u93 Z1475 93) 94),(R u94 (R u93 Z1475 93) 94)⟩,Z2658,Z3884⟩,⟨⟨Z541,(R Z5795 u45 45),Z541,Z541⟩,Z1825,(R u57 Z2939 57),(R Z4449 u96 96)⟩,⟨⟨(R u1 Z817 1),Z6860,(R u1 Z817 1),(R u1 Z817 1)⟩,(R u112 (R u102 Z2070 102) 112),Z3339,Z4889⟩⟩,⟨⟨⟨(R u65 Z67 65),(R (R Z5051 u14 14) u78 78),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u71 Z1171 71),(R (R Z7263 u52 52) u116 116),(R u71 Z1171 71),(R u71 Z1171 71)⟩,Z2439,Z3718⟩,⟨⟨(R u71 Z361 71),(R Z5409 u90 90),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u93 Z1594 93),(R (R Z7821 u52 52) u116 116),(R u93 Z1594 93),(R u93 Z1594 93)⟩,(R (R Z2766 u118 118) u125 125),Z4047⟩,⟨⟨Z577,Z5864,Z577,Z577⟩,(R Z1867 u116 116),(R u57 Z3020 57),Z4679⟩,⟨⟨Z882,(R Z6949 u28 28),Z882,Z882⟩,(R Z2131 u106 106),Z3422,(R (R (R Z4933 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R Z162 u20 20),(R (R Z5235 u86 86) u96 96),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1235,(R (R Z7472 u52 52) u116 116),Z1235,Z1235⟩,(R u57 Z2518 57),Z3789⟩,⟨⟨(R u65 Z418 65),Z5508,(R u65 Z418 65),(R u65 Z418 65)⟩,(R u65 Z1700 65),Z2842,(R (R Z4073 u14 14) u78 78)⟩,⟨⟨Z596,(R Z6738 u28 28),Z596,Z596⟩,(R (R (R u102 Z1971 102) u110 110) u118 118),(R u121 Z3058 121),(R (R Z4750 u14 14) u78 78)⟩,⟨⟨(R u84 Z948 84),Z7048,(R u84 Z948 84),(R u84 Z948 84)⟩,Z2213,Z3498,(R (R Z4954 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),(R (R Z4996 u14 14) u78 78),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z1027,Z7140,Z1027,Z1027⟩,(R u42 Z2257 42),Z3570⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z5309 u86 86),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨Z1377,(R Z7633 u28 28),Z1377,Z1377⟩,(R (R (R Z2608 u116 116) u118 118) u122 122),Z3860⟩,⟨⟨Z493,Z5679,Z493,Z493⟩,Z1799,Z2877,(R Z4241 u86 86)⟩,⟨⟨(R u71 Z742 71),(R (R Z6804 u52 52) u116 116),(R u71 Z742 71),(R u71 Z742 71)⟩,(R u71 Z2021 71),(R (R Z3258 u125 125) u128 128),(R Z4835 u96 96)⟩⟩,⟨⟨⟨(R u1 Z36 1),(R (R (R Z5033 u14 14) u45 45) u78 78),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u7 Z1137 7),Z7210,(R u7 Z1137 7),(R u7 Z1137 7)⟩,Z2401,Z3645⟩,⟨⟨(R u71 Z333 71),(R Z5362 u90 90),(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R u93 Z1487 93),(R (R (R Z7757 u28 28) u52 52) u116 116),(R u93 Z1487 93),(R u93 Z1487 93)⟩,(R Z2663 u116 116),Z3955⟩,⟨⟨Z546,Z5812,Z546,Z546⟩,Z1833,(R u57 Z2946 57),(R Z4484 u45 45)⟩,⟨⟨(R u65 Z840 65),(R (R Z6876 u52 52) u116 116),(R u65 Z840 65),(R u65 Z840 65)⟩,(R u112 Z2074 112),Z3353,Z4897⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z5055 u14 14) u78 78),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1182,Z7283,Z1182,Z1182⟩,(R u112 Z2485 112),Z3756⟩,⟨⟨(R u71 Z365 71),(R (R Z5435 u45 45) u96 96),(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R Z1604 u96 96),(R (R Z7832 u52 52) u116 116),(R Z1604 u96 96),(R Z1604 u96 96)⟩,Z2825,(R (R (R Z4057 u14 14) u78 78) u90 90)⟩,⟨⟨Z582,Z5871,Z582,Z582⟩,Z1871,(R u57 Z3030 57),(R (R (R Z4734 u14 14) u78 78) u86 86)⟩,⟨⟨(R u84 Z894 84),Z6973,(R u84 Z894 84),(R u84 Z894 84)⟩,(R u46 (R u42 Z2147 42) 46),Z3428,(R (R (R Z4937 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u84 Z186 84),(R (R Z5246 u86 86) u96 96),(R u84 Z186 84),(R u84 Z186 84)⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z7502 u28 28),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,(R u121 Z2535 121),Z3806⟩,⟨⟨(R u65 Z427 65),(R (R Z5617 u45 45) u96 96),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1712,Z2854,(R (R (R Z4089 u14 14) u45 45) u78 78)⟩,⟨⟨Z638,(R (R Z6746 u52 52) u116 116),Z638,Z638⟩,(R (R (R u102 Z1976 102) u110 110) u118 118),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R Z4776 u45 45) u86 86)⟩,⟨⟨Z969,(R Z7072 u28 28),Z969,Z969⟩,Z2224,Z3519,(R (R Z4961 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R Z5000 u14 14) u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R Z1072 u86 86),(R (R Z7156 u52 52) u116 116),(R Z1072 u86 86),(R Z1072 u86 86)⟩,(R u112 Z2274 112),Z3577⟩,⟨⟨(R u7 Z316 7),(R Z5321 u90 90),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1390,(R (R (R Z7695 u28 28) u52 52) u116 116),Z1390,Z1390⟩,Z2613,Z3864⟩,⟨⟨Z514,Z5698,Z514,Z514⟩,Z1815,(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z4339 u45 45)⟩,⟨⟨(R u71 Z749 71),(R (R Z6816 u52 52) u116 116),(R u71 Z749 71),(R u71 Z749 71)⟩,Z2036,Z3317,Z4845⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z5043 u14 14) u78 78),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u7 Z1146 7),Z7243,(R u7 Z1146 7),(R u7 Z1146 7)⟩,(R u112 Z2428 112),Z3689⟩,⟨⟨(R u7 Z337 7),(R Z5389 u90 90),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1559,(R (R Z7780 u52 52) u116 116),Z1559,Z1559⟩,(R (R Z2740 u54 54) u61 61),(R Z3984 u86 86)⟩,⟨⟨Z551,(R Z5827 u45 45),Z551,Z551⟩,Z1845,(R u121 Z2956 121),Z4511⟩,⟨⟨(R u65 Z849 65),(R (R Z6899 u52 52) u116 116),(R u65 Z849 65),(R u65 Z849 65)⟩,(R u57 (R u42 Z2086 42) 57),Z3375,(R (R (R (R Z4921 u14 14) u78 78) u86 86) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z5199 u86 86) u90 90),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1196,(R (R Z7292 u52 52) u116 116),Z1196,Z1196⟩,(R (R u112 (R Z2501 u110 110) 112) u128 128),Z3776⟩,⟨⟨(R u71 Z369 71),(R Z5440 u96 96),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u1 Z1663 1),(R (R Z7849 u52 52) u116 116),(R u1 Z1663 1),(R u1 Z1663 1)⟩,Z2829,(R (R Z4061 u14 14) u78 78)⟩,⟨⟨Z587,Z6718,Z587,Z587⟩,(R u102 Z1902 102),(R u57 Z3034 57),(R (R Z4739 u14 14) u78 78)⟩,⟨⟨Z928,(R (R Z6990 u52 52) u116 116),Z928,Z928⟩,(R (R u42 Z2160 42) u58 58),Z3443,(R (R (R (R Z4944 u14 14) u45 45) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),(R (R Z5277 u45 45) u86 86),(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u121 (R u93 Z1280 93) 121),Z7513,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,(R u121 Z2544 121),Z3827⟩,⟨⟨Z436,(R (R Z5630 u45 45) u96 96),Z436,Z436⟩,(R u102 Z1750 102),Z2859,(R (R Z4104 u14 14) u78 78)⟩,⟨⟨Z705,Z6757,Z705,Z705⟩,(R u7 Z1987 7),Z3107,(R Z4783 u86 86)⟩,⟨⟨(R u84 Z1001 84),Z7084,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z2237,Z3528,(R (R Z4965 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z5024 u14 14) u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1088,(R (R Z7170 u52 52) u116 116),Z1088,Z1088⟩,(R u112 Z2286 112),Z3611⟩,⟨⟨(R u71 Z320 71),(R (R Z5343 u90 90) u96 96),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u84 Z1428 84),(R (R Z7732 u52 52) u116 116),(R u84 Z1428 84),(R u84 Z1428 84)⟩,(R Z2634 u52 52),Z3880⟩,⟨⟨Z525,Z5703,Z525,Z525⟩,Z1819,(R (R (R Z2925 u116 116) u118 118) u128 128),(R Z4422 u96 96)⟩,⟨⟨(R u112 Z791 112),(R Z6841 u28 28),(R u112 Z791 112),(R u112 Z791 112)⟩,(R u102 Z2059 102),Z3326,Z4872⟩⟩,⟨⟨⟨(R u65 Z62 65),(R (R Z5047 u14 14) u78 78),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u71 Z1161 71),(R Z7253 u28 28),(R u71 Z1161 71),(R u71 Z1161 71)⟩,(R u112 Z2432 112),Z3712⟩,⟨⟨(R u7 Z341 7),(R (R Z5395 u45 45) u90 90),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1572,(R (R Z7810 u52 52) u116 116),Z1572,Z1572⟩,(R Z2745 u61 61),Z4035⟩,⟨⟨(R Z570 u28 28),(R Z5835 u45 45),(R Z570 u28 28),(R Z570 u28 28)⟩,Z1857,(R u121 Z2963 121),(R Z4635 u45 45)⟩,⟨⟨Z859,Z6912,Z859,Z859⟩,(R u121 Z2123 121),Z3385,(R (R (R Z4928 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z5213 u86 86),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z1205 u20 20),(R (R Z7421 u52 52) u116 116),(R Z1205 u20 20),(R Z1205 u20 20)⟩,(R (R u112 (R Z2506 u110 110) 112) u128 128),Z3783⟩,⟨⟨(R u1 Z396 1),(R Z5486 u45 45),(R u1 Z396 1),(R u1 Z396 1)⟩,(R u65 Z1692 65),Z2836,(R (R (R Z4069 u14 14) u78 78) u96 96)⟩,⟨⟨Z591,Z6728,Z591,Z591⟩,(R u102 Z1951 102),(R u121 Z3048 121),(R (R Z4746 u14 14) u78 78)⟩,⟨⟨(R Z940 u20 20),(R (R Z7034 u52 52) u116 116),(R Z940 u20 20),(R Z940 u20 20)⟩,Z2202,Z3472,(R (R (R Z4949 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z5284 u86 86),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R Z7559 u52 52) u116 116),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,(R u121 Z2551 121),Z3832⟩,⟨⟨(R u42 Z456 42),(R Z5646 u96 96),(R u42 Z456 42),(R u42 Z456 42)⟩,Z1765,Z2866,(R (R Z4111 u14 14) u78 78)⟩,⟨⟨(R u7 Z716 7),Z6780,(R u7 Z716 7),(R u7 Z716 7)⟩,(R u7 Z1997 7),(R (R (R Z3123 u116 116) u122 122) u128 128),Z4801⟩,⟨⟨(R u84 Z1010 84),(R Z7118 u28 28),(R u84 Z1010 84),(R u84 Z1010 84)⟩,Z2241,Z3545,(R (R (R Z4985 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R (R Z4990 u14 14) u78 78) u96 96),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R (R u84 Z1021 84) u116 116),(R Z7134 u28 28),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,Z2251,Z3566⟩,⟨⟨(R Z268 u14 14),(R (R Z5291 u45 45) u86 86),(R Z268 u14 14),(R Z268 u14 14)⟩,⟨(R Z1364 u28 28),(R (R Z7625 u52 52) u116 116),(R Z1364 u28 28),(R Z1364 u28 28)⟩,(R (R (R Z2586 u52 52) u54 54) u58 58),Z3854⟩,⟨⟨(R (R Z490 u90 90) u106 106),Z5675,(R (R Z490 u90 90) u106 106),(R (R Z490 u90 90) u106 106)⟩,Z1782,Z2874,(R (R Z4224 u45 45) u86 86)⟩,⟨⟨(R u71 Z736 71),(R (R Z6791 u52 52) u116 116),(R u71 Z736 71),(R u71 Z736 71)⟩,(R u71 Z2016 71),(R (R Z3234 u61 61) u64 64),(R Z4832 u96 96)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R (R (R Z5030 u14 14) u45 45) u78 78),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R Z7200 u52 52) u116 116),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2344 u110 110) u125 125),Z3617⟩,⟨⟨(R u71 Z330 71),(R (R Z5351 u90 90) u96 96),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u94 (R u93 Z1476 93) 94),(R (R (R Z7746 u28 28) u52 52) u116 116),(R u94 (R u93 Z1476 93) 94),(R u94 (R u93 Z1476 93) 94)⟩,(R Z2660 u116 116),Z3885⟩,⟨⟨Z543,Z5805,Z543,Z543⟩,Z1827,(R u57 Z2940 57),(R Z4460 u96 96)⟩,⟨⟨(R u1 Z823 1),(R (R Z6861 u52 52) u116 116),(R u1 Z823 1),(R u1 Z823 1)⟩,(R u112 (R u102 Z2071 102) 112),Z3341,Z4891⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z5052 u14 14) u78 78),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u71 Z1172 71),Z7267,(R u71 Z1172 71),(R u71 Z1172 71)⟩,Z2440,Z3719⟩,⟨⟨(R u71 Z362 71),(R Z5411 u90 90),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u93 Z1595 93),(R (R Z7825 u52 52) u116 116),(R u93 Z1595 93),(R u93 Z1595 93)⟩,(R (R Z2767 u118 118) u125 125),(R (R (R Z4054 u14 14) u78 78) u86 86)⟩,⟨⟨Z578,Z5866,Z578,Z578⟩,(R Z1868 u116 116),(R u57 Z3021 57),Z4691⟩,⟨⟨Z884,Z6950,Z884,Z884⟩,(R u46 (R u42 Z2137 42) 46),Z3424,(R (R (R Z4934 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R Z164 u20 20),(R (R Z5241 u86 86) u96 96),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨(R u57 Z1239 57),(R (R Z7481 u52 52) u116 116),(R u57 Z1239 57),(R u57 Z1239 57)⟩,(R u57 Z2521 57),Z3801⟩,⟨⟨(R u65 Z421 65),(R (R Z5590 u45 45) u96 96),(R u65 Z421 65),(R u65 Z421 65)⟩,(R u65 Z1701 65),Z2843,(R (R Z4074 u14 14) u78 78)⟩,⟨⟨Z597,Z6739,Z597,Z597⟩,(R (R u102 Z1972 102) u110 110),(R u121 Z3059 121),(R Z4769 u86 86)⟩,⟨⟨(R u84 Z950 84),(R (R Z7051 u52 52) u116 116),(R u84 Z950 84),(R u84 Z950 84)⟩,Z2219,Z3500,(R (R Z4957 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R (R Z4997 u14 14) u78 78),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1044 u29 29),Z7141,(R Z1044 u29 29),(R Z1044 u29 29)⟩,(R u42 Z2258 42),Z3572⟩,⟨⟨(R u7 Z303 7),(R (R Z5314 u90 90) u96 96),(R u7 Z303 7),(R u7 Z303 7)⟩,⟨Z1384,Z7634,Z1384,Z1384⟩,(R (R Z2610 u116 116) u122 122),Z3861⟩,⟨⟨Z499,(R Z5682 u45 45),Z499,Z499⟩,Z1805,Z2878,(R (R Z4281 u45 45) u90 90)⟩,⟨⟨(R u71 Z745 71),Z6807,(R u71 Z745 71),(R u71 Z745 71)⟩,(R u71 Z2022 71),(R (R Z3259 u125 125) u128 128),(R Z4841 u45 45)⟩⟩,⟨⟨⟨(R u1 Z37 1),(R (R (R Z5034 u14 14) u45 45) u78 78),(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R u7 Z1139 7),Z7222,(R u7 Z1139 7),(R u7 Z1139 7)⟩,Z2418,Z3654⟩,⟨⟨Z334,(R (R Z5382 u45 45) u90 90),Z334,Z334⟩,⟨(R (R u93 Z1499 93) u125 125),(R (R (R Z7761 u28 28) u52 52) u116 116),(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,(R Z2664 u116 116),(R (R Z3974 u14 14) u78 78)⟩,⟨⟨Z547,Z5816,Z547,Z547⟩,Z1836,(R u57 Z2947 57),Z4506⟩,⟨⟨(R u65 Z843 65),(R (R Z6879 u52 52) u116 116),(R u65 Z843 65),(R u65 Z843 65)⟩,Z2075,Z3357,Z4898⟩⟩,⟨⟨⟨Z88,(R (R Z5056 u14 14) u78 78),Z88,Z88⟩,⟨Z1184,(R (R Z7285 u52 52) u116 116),Z1184,Z1184⟩,(R u112 Z2487 112),Z3757⟩,⟨⟨(R u71 Z366 71),(R Z5437 u96 96),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R Z7838 u52 52) u116 116),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,Z2826,(R (R (R Z4058 u14 14) u78 78) u90 90)⟩,⟨⟨Z583,Z5872,Z583,Z583⟩,(R Z1897 u45 45),(R u57 Z3031 57),(R (R (R Z4735 u14 14) u78 78) u90 90)⟩,⟨⟨(R u84 Z906 84),(R (R Z6980 u52 52) u116 116),(R u84 Z906 84),(R u84 Z906 84)⟩,(R u46 (R u42 Z2149 42) 46),Z3430,(R (R (R (R Z4939 u14 14) u78 78) u90 90) u96 96)⟩⟩,⟨⟨⟨(R u84 Z187 84),(R (R Z5250 u45 45) u86 86),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨(R u121 Z1276 121),Z7503,(R u121 Z1276 121),(R u121 Z1276 121)⟩,(R u121 Z2538 121),Z3809⟩,⟨⟨(R u65 Z428 65),(R Z5620 u96 96),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u42 Z1726 42),Z2855,(R (R (R Z4091 u14 14) u45 45) u78 78)⟩,⟨⟨(R u93 Z641 93),Z6747,(R u93 Z641 93),(R u93 Z641 93)⟩,(R u7 Z1981 7),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z4778 u86 86)⟩,⟨⟨(R u84 Z997 84),Z7077,(R u84 Z997 84),(R u84 Z997 84)⟩,Z2228,Z3521,(R (R Z4962 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R Z5001 u14 14) u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1077,Z7163,Z1077,Z1077⟩,(R u112 Z2275 112),Z3579⟩,⟨⟨(R u7 Z317 7),(R Z5322 u90 90),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1391,Z7708,Z1391,Z1391⟩,Z2626,Z3866⟩,⟨⟨Z515,Z5699,Z515,Z515⟩,Z1816,(R (R Z2902 u54 54) u64 64),(R Z4340 u45 45)⟩,⟨⟨(R u71 Z751 71),Z6818,(R u71 Z751 71),(R u71 Z751 71)⟩,Z2049,Z3319,Z4848⟩⟩,⟨⟨⟨(R u1 Z41 1),(R (R Z5044 u14 14) u78 78),(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u7 Z1148 7),(R Z7248 u28 28),(R u7 Z1148 7),(R u7 Z1148 7)⟩,(R u112 Z2429 112),Z3691⟩,⟨⟨(R u7 Z338 7),(R (R Z5391 u45 45) u90 90),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1560,Z7787,Z1560,Z1560⟩,(R (R Z2741 u54 54) u61 61),Z4014⟩,⟨⟨Z553,(R Z5831 u45 45),Z553,Z553⟩,Z1846,(R u121 Z2957 121),(R Z4590 u45 45)⟩,⟨⟨(R u65 Z851 65),Z6903,(R u65 Z851 65),(R u65 Z851 65)⟩,(R u57 (R u42 Z2093 42) 57),Z3378,(R (R (R Z4922 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R (R Z5200 u45 45) u86 86) u90 90),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1197,(R (R (R Z7360 u28 28) u52 52) u116 116),Z1197,Z1197⟩,(R u112 (R Z2502 u110 110) 112),Z3778⟩,⟨⟨(R u71 Z370 71),(R Z5446 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨(R u1 Z1668 1),(R (R Z7852 u52 52) u116 116),(R u1 Z1668 1),(R u1 Z1668 1)⟩,Z2830,(R (R Z4062 u14 14) u78 78)⟩,⟨⟨Z588,Z6719,Z588,Z588⟩,(R u102 Z1905 102),(R u121 Z3045 121),(R (R Z4742 u14 14) u78 78)⟩,⟨⟨Z932,(R Z6994 u28 28),Z932,Z932⟩,Z2189,Z3469,(R (R (R Z4946 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z5279 u86 86),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R Z7520 u52 52) u116 116),(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,(R u121 Z2547 121),Z3828⟩,⟨⟨Z440,(R Z5639 u96 96),Z440,Z440⟩,Z1754,Z2860,(R (R Z4106 u14 14) u78 78)⟩,⟨⟨(R u7 Z710 7),Z6759,(R u7 Z710 7),(R u7 Z710 7)⟩,(R u7 Z1990 7),(R (R (R Z3118 u116 116) u122 122) u128 128),(R (R Z4786 u90 90) u96 96)⟩,⟨⟨(R u84 Z1002 84),Z7103,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z2238,Z3530,(R (R (R Z4979 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z5025 u14 14) u78 78),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z1097 u30 30),(R (R Z7172 u52 52) u116 116),(R Z1097 u30 30),(R Z1097 u30 30)⟩,(R u112 Z2287 112),Z3613⟩,⟨⟨(R u71 Z321 71),(R (R (R Z5344 u45 45) u90 90) u96 96),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u84 Z1429 84),(R Z7733 u28 28),(R u84 Z1429 84),(R u84 Z1429 84)⟩,(R Z2635 u52 52),Z3881⟩,⟨⟨Z529,Z5704,Z529,Z529⟩,Z1820,(R (R (R Z2926 u116 116) u118 118) u128 128),(R Z4423 u96 96)⟩,⟨⟨(R u112 Z802 112),(R Z6844 u28 28),(R u112 Z802 112),(R u112 Z802 112)⟩,(R u112 Z2061 112),Z3333,Z4873⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z5048 u14 14) u78 78),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R u71 Z1163 71),(R (R (R Z7255 u28 28) u52 52) u116 116),(R u71 Z1163 71),(R u71 Z1163 71)⟩,(R u112 Z2433 112),Z3713⟩,⟨⟨(R u7 Z342 7),(R (R Z5396 u45 45) u90 90),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R Z1574 u29 29),(R (R Z7813 u52 52) u116 116),(R Z1574 u29 29),(R Z1574 u29 29)⟩,Z2757,Z4036⟩,⟨⟨(R Z571 u28 28),(R Z5836 u45 45),(R Z571 u28 28),(R Z571 u28 28)⟩,Z1859,(R (R (R u121 Z2964 121) u122 122) u125 125),(R Z4641 u45 45)⟩,⟨⟨Z864,Z6935,Z864,Z864⟩,(R u121 Z2125 121),Z3386,(R (R (R (R Z4929 u14 14) u45 45) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z5214 u45 45) u86 86),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1215 84),(R (R Z7442 u52 52) u116 116),(R u84 Z1215 84),(R u84 Z1215 84)⟩,Z2507,Z3784⟩,⟨⟨(R u1 Z398 1),(R Z5487 u45 45),(R u1 Z398 1),(R u1 Z398 1)⟩,(R u65 Z1694 65),Z2838,(R (R (R Z4070 u14 14) u78 78) u96 96)⟩,⟨⟨Z592,(R (R Z6729 u52 52) u116 116),Z592,Z592⟩,(R u102 Z1954 102),(R u121 Z3055 121),(R (R Z4747 u14 14) u78 78)⟩,⟨⟨(R Z942 u20 20),Z7042,(R Z942 u20 20),(R Z942 u20 20)⟩,Z2207,Z3488,(R (R (R Z4950 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z5286 u45 45) u86 86),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1341,(R (R Z7576 u52 52) u116 116),Z1341,Z1341⟩,Z2560,Z3833⟩,⟨⟨(R u42 Z460 42),(R Z5647 u96 96),(R u42 Z460 42),(R u42 Z460 42)⟩,Z1767,Z2868,(R (R Z4112 u14 14) u78 78)⟩,⟨⟨(R u7 Z719 7),Z6782,(R u7 Z719 7),(R u7 Z719 7)⟩,(R u71 Z2007 71),Z3211,Z4807⟩,⟨⟨(R u84 Z1013 84),(R (R Z7126 u52 52) u116 116),(R u84 Z1013 84),(R u84 Z1013 84)⟩,Z2242,Z3546,(R (R (R Z4986 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z4993 u14 14) u78 78),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R (R u84 Z1022 84) u116 116),(R (R (R Z7135 u28 28) u52 52) u116 116),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,Z2252,Z3568⟩,⟨⟨(R (R Z269 u14 14) u38 38),(R Z5302 u86 86),(R (R Z269 u14 14) u38 38),(R (R Z269 u14 14) u38 38)⟩,⟨(R Z1365 u28 28),(R (R Z7630 u52 52) u116 116),(R Z1365 u28 28),(R Z1365 u28 28)⟩,Z2596,Z3858⟩,⟨⟨(R (R (R Z491 u78 78) u90 90) u106 106),Z5676,(R (R (R Z491 u78 78) u90 90) u106 106),(R (R (R Z491 u78 78) u90 90) u106 106)⟩,Z1787,Z2875,(R Z4229 u86 86)⟩,⟨⟨(R u71 Z739 71),Z6794,(R u71 Z739 71),(R u71 Z739 71)⟩,(R u71 Z2018 71),Z3255,(R Z4833 u96 96)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R (R (R Z5031 u14 14) u45 45) u78 78),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u7 Z1132 7),Z7203,(R u7 Z1132 7),(R u7 Z1132 7)⟩,(R (R Z2345 u110 110) u125 125),Z3619⟩,⟨⟨(R u71 Z331 71),(R Z5354 u90 90),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R u94 (R u93 Z1481 93) 94),(R Z7750 u28 28),(R u94 (R u93 Z1481 93) 94),(R u94 (R u93 Z1481 93) 94)⟩,(R Z2661 u116 116),Z3886⟩,⟨⟨Z544,Z5806,Z544,Z544⟩,Z1829,(R u57 Z2941 57),(R Z4465 u96 96)⟩,⟨⟨(R u1 Z825 1),(R (R Z6867 u52 52) u116 116),(R u1 Z825 1),(R u1 Z825 1)⟩,(R u102 Z2072 102),Z3351,Z4893⟩⟩,⟨⟨⟨(R u65 Z69 65),(R (R Z5053 u14 14) u78 78),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u71 Z1174 71),(R (R Z7270 u52 52) u116 116),(R u71 Z1174 71),(R u71 Z1174 71)⟩,Z2443,Z3722⟩,⟨⟨(R u71 Z363 71),(R Z5416 u90 90),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1597,(R (R Z7828 u52 52) u116 116),Z1597,Z1597⟩,(R (R Z2769 u118 118) u125 125),(R (R (R Z4055 u14 14) u78 78) u86 86)⟩,⟨⟨Z579,Z5868,Z579,Z579⟩,(R Z1869 u116 116),(R u57 Z3022 57),Z4711⟩,⟨⟨(R Z887 u20 20),(R (R Z6957 u52 52) u116 116),(R Z887 u20 20),(R Z887 u20 20)⟩,(R u46 (R u42 Z2141 42) 46),Z3425,(R (R (R Z4935 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u84 Z179 84),(R (R Z5243 u86 86) u96 96),(R u84 Z179 84),(R u84 Z179 84)⟩,⟨(R u57 Z1244 57),(R (R Z7488 u52 52) u116 116),(R u57 Z1244 57),(R u57 Z1244 57)⟩,(R u57 Z2524 57),Z3803⟩,⟨⟨(R u65 Z422 65),(R Z5596 u96 96),(R u65 Z422 65),(R u65 Z422 65)⟩,(R u65 Z1703 65),Z2852,(R (R Z4076 u14 14) u78 78)⟩,⟨⟨(R (R Z620 u14 14) u29 29),Z6743,(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,(R (R (R u102 Z1974 102) u110 110) u118 118),(R u121 Z3060 121),(R (R Z4771 u86 86) u96 96)⟩,⟨⟨(R u84 Z952 84),Z7064,(R u84 Z952 84),(R u84 Z952 84)⟩,Z2220,Z3501,(R (R (R Z4958 u14 14) u45 45) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R Z4998 u14 14) u78 78),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R Z1049 u29 29),(R (R Z7143 u52 52) u116 116),(R Z1049 u29 29),(R Z1049 u29 29)⟩,Z2262,Z3574⟩,⟨⟨(R u7 Z306 7),(R Z5318 u90 90),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨Z1388,(R (R Z7641 u52 52) u116 116),Z1388,Z1388⟩,(R (R Z2611 u118 118) u122 122),Z3862⟩,⟨⟨Z503,(R Z5685 u45 45),Z503,Z503⟩,Z1813,Z2888,Z4322⟩,⟨⟨(R u71 Z746 71),Z6810,(R u71 Z746 71),(R u71 Z746 71)⟩,(R u71 Z2023 71),(R (R Z3260 u125 125) u128 128),Z4843⟩⟩,⟨⟨⟨(R u1 Z38 1),(R (R (R Z5035 u14 14) u45 45) u78 78),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u7 Z1141 7),(R (R Z7225 u52 52) u116 116),(R u7 Z1141 7),(R u7 Z1141 7)⟩,(R (R Z2423 u45 45) u48 48),Z3658⟩,⟨⟨(R u7 Z335 7),(R Z5384 u90 90),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1553,(R (R (R Z7764 u28 28) u52 52) u116 116),Z1553,Z1553⟩,Z2719,(R (R Z3975 u14 14) u78 78)⟩,⟨⟨Z548,(R Z5825 u45 45),Z548,Z548⟩,(R Z1842 u52 52),(R (R (R u57 Z2948 57) u58 58) u61 61),Z4509⟩,⟨⟨(R u65 Z845 65),Z6880,(R u65 Z845 65),(R u65 Z845 65)⟩,(R u112 Z2076 112),Z3372,Z4900⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z5193 u86 86) u90 90),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1186,(R (R Z7288 u52 52) u116 116),Z1186,Z1186⟩,(R u112 Z2489 112),Z3763⟩,⟨⟨(R u71 Z367 71),(R Z5438 u96 96),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z7844 u52 52) u116 116),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,Z2827,(R (R (R Z4059 u14 14) u78 78) u90 90)⟩,⟨⟨Z584,Z6716,Z584,Z584⟩,(R u102 Z1899 102),(R u57 Z3032 57),(R (R Z4736 u14 14) u78 78)⟩,⟨⟨(R (R Z915 u86 86) u90 90),(R Z6982 u28 28),(R (R Z915 u86 86) u90 90),(R (R Z915 u86 86) u90 90)⟩,(R u42 Z2151 42),Z3433,(R (R (R Z4940 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z189,(R Z5256 u86 86),Z189,Z189⟩,⟨(R u121 Z1277 121),(R (R Z7510 u52 52) u116 116),(R u121 Z1277 121),(R u121 Z1277 121)⟩,(R u121 Z2541 121),Z3823⟩,⟨⟨(R u65 Z430 65),(R Z5624 u96 96),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1741,Z2856,(R (R Z4099 u14 14) u78 78)⟩,⟨⟨(R u93 Z644 93),Z6753,(R u93 Z644 93),(R u93 Z644 93)⟩,(R u7 Z1984 7),(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z4779 u86 86)⟩,⟨⟨(R u84 Z998 84),(R (R Z7080 u52 52) u116 116),(R u84 Z998 84),(R u84 Z998 84)⟩,Z2232,Z3522,(R (R Z4963 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R Z5021 u14 14) u45 45) u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1079,(R (R Z7165 u52 52) u116 116),Z1079,Z1079⟩,Z2276,Z3609⟩,⟨⟨(R u71 Z318 71),(R Z5326 u90 90),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1392,(R (R Z7710 u52 52) u116 116),Z1392,Z1392⟩,Z2629,Z3868⟩,⟨⟨Z519,Z5701,Z519,Z519⟩,Z1817,(R (R (R Z2904 u52 52) u54 54) u64 64),Z4367⟩,⟨⟨Z758,Z6831,Z758,Z758⟩,(R (R Z2052 u38 38) u48 48),Z3321,(R Z4868 u45 45)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5045 u14 14) u78 78),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u7 Z1149 7),(R Z7250 u28 28),(R u7 Z1149 7),(R u7 Z1149 7)⟩,(R u112 Z2430 112),Z3696⟩,⟨⟨(R u7 Z339 7),(R (R Z5392 u45 45) u90 90),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1563,(R (R Z7789 u52 52) u116 116),Z1563,Z1563⟩,(R (R Z2743 u54 54) u61 61),Z4025⟩,⟨⟨Z557,(R Z5833 u45 45),Z557,Z557⟩,Z1849,(R u121 Z2961 121),(R Z4592 u45 45)⟩,⟨⟨(R u65 Z853 65),Z6905,(R u65 Z853 65),(R u65 Z853 65)⟩,(R u57 Z2097 57),Z3382,(R (R (R (R Z4924 u14 14) u78 78) u86 86) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R Z5202 u86 86) u90 90),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z1198,(R (R Z7390 u52 52) u116 116),Z1198,Z1198⟩,(R (R u112 (R Z2503 u110 110) 112) u128 128),Z3780⟩,⟨⟨Z387,(R Z5473 u45 45),Z387,Z387⟩,(R u1 Z1672 1),Z2832,(R (R Z4063 u14 14) u78 78)⟩,⟨⟨Z589,Z6720,Z589,Z589⟩,Z1914,(R u121 Z3046 121),(R (R (R Z4743 u14 14) u45 45) u78 78)⟩,⟨⟨Z935,(R (R (R Z6999 u28 28) u52 52) u116 116),Z935,Z935⟩,Z2196,Z3470,(R (R (R Z4947 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z5282 u86 86),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z7542,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,(R u121 Z2548 121),Z3829⟩,⟨⟨Z443,(R Z5640 u96 96),Z443,Z443⟩,(R u102 Z1757 102),Z2862,(R (R Z4107 u14 14) u78 78)⟩,⟨⟨(R u7 Z713 7),(R (R Z6762 u52 52) u116 116),(R u7 Z713 7),(R u7 Z713 7)⟩,(R u7 Z1992 7),(R (R (R Z3119 u116 116) u122 122) u128 128),(R Z4787 u90 90)⟩,⟨⟨(R u84 Z1004 84),Z7107,(R u84 Z1004 84),(R u84 Z1004 84)⟩,Z2239,Z3531,(R (R (R Z4982 u14 14) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R (R Z5026 u14 14) u78 78),(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z7191,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,(R Z2292 u106 106),Z3614⟩,⟨⟨(R u71 Z322 71),(R (R Z5346 u90 90) u96 96),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u84 Z1440 84),(R Z7734 u28 28),(R u84 Z1440 84),(R u84 Z1440 84)⟩,(R Z2637 u52 52),Z3882⟩,⟨⟨Z535,Z5706,Z535,Z535⟩,Z1822,(R (R Z2928 u118 118) u128 128),(R (R Z4440 u45 45) u96 96)⟩,⟨⟨(R (R Z805 u78 78) u96 96),(R (R (R Z6846 u28 28) u52 52) u116 116),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,(R u112 (R u102 Z2067 102) 112),Z3335,Z4875⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5049 u14 14) u78 78),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u71 Z1165 71),Z7260,(R u71 Z1165 71),(R u71 Z1165 71)⟩,(R u112 Z2435 112),Z3715⟩,⟨⟨(R u7 Z343 7),(R Z5403 u90 90),(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u93 Z1591 93),(R (R Z7815 u52 52) u116 116),(R u93 Z1591 93),(R u93 Z1591 93)⟩,Z2758,Z4037⟩,⟨⟨(R Z572 u28 28),Z5855,(R Z572 u28 28),(R Z572 u28 28)⟩,Z1862,Z3018,(R Z4646 u45 45)⟩,⟨⟨Z873,Z6943,Z873,Z873⟩,(R u121 Z2126 121),Z3388,(R (R (R Z4931 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨Z141,(R Z5218 u86 86),Z141,Z141⟩,⟨(R u84 Z1227 84),(R Z7446 u28 28),(R u84 Z1227 84),(R u84 Z1227 84)⟩,(R u57 Z2509 57),Z3786⟩,⟨⟨(R u1 Z402 1),Z5495,(R u1 Z402 1),(R u1 Z402 1)⟩,(R u65 Z1695 65),Z2839,(R (R (R Z4071 u14 14) u78 78) u96 96)⟩,⟨⟨Z593,Z6731,Z593,Z593⟩,(R u102 Z1957 102),(R u121 Z3056 121),(R (R Z4748 u14 14) u78 78)⟩,⟨⟨(R u84 Z945 84),(R Z7043 u28 28),(R u84 Z945 84),(R u84 Z945 84)⟩,Z2210,Z3491,(R (R (R Z4951 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z5287 u45 45) u86 86),(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨Z1355,(R (R (R Z7595 u28 28) u52 52) u116 116),Z1355,Z1355⟩,(R (R (R Z2581 u52 52) u54 54) u58 58),Z3835⟩,⟨⟨(R (R Z487 u78 78) u90 90),(R Z5648 u96 96),(R (R Z487 u78 78) u90 90),(R (R Z487 u78 78) u90 90)⟩,Z1768,Z2869,(R (R Z4114 u14 14) u78 78)⟩,⟨⟨(R u7 Z723 7),(R Z6783 u28 28),(R u7 Z723 7),(R u7 Z723 7)⟩,(R u71 Z2010 71),Z3231,Z4809⟩,⟨⟨(R u84 Z1017 84),(R Z7128 u28 28),(R u84 Z1017 84),(R u84 Z1017 84)⟩,(R u42 Z2244 42),Z3547,(R (R (R Z4987 u14 14) u78 78) u96 96)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R (R (R Z4994 u14 14) u45 45) u78 78),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z1023,(R Z7136 u28 28),Z1023,Z1023⟩,(R u42 Z2256 42),Z3569⟩,⟨⟨(R u102 Z286 102),(R Z5308 u86 86),(R u102 Z286 102),(R u102 Z286 102)⟩,⟨Z1373,(R (R Z7632 u52 52) u116 116),Z1373,Z1373⟩,(R (R (R Z2607 u116 116) u118 118) u122 122),Z3859⟩,⟨⟨(R (R (R Z492 u78 78) u90 90) u106 106),Z5677,(R (R (R Z492 u78 78) u90 90) u106 106),(R (R (R Z492 u78 78) u90 90) u106 106)⟩,Z1793,Z2876,(R Z4239 u86 86)⟩,⟨⟨(R u71 Z740 71),Z6795,(R u71 Z740 71),(R u71 Z740 71)⟩,(R u71 Z2019 71),Z3257,(R Z4834 u96 96)⟩⟩,⟨⟨⟨(R u65 Z34 65),(R (R (R Z5032 u14 14) u45 45) u78 78),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u7 Z1135 7),Z7204,(R u7 Z1135 7),(R u7 Z1135 7)⟩,(R (R Z2346 u110 110) u125 125),Z3620⟩,⟨⟨(R u71 Z332 71),(R Z5360 u90 90),(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1485 93),(R (R (R Z7752 u28 28) u52 52) u116 116),(R u93 Z1485 93),(R u93 Z1485 93)⟩,(R Z2662 u116 116),Z3895⟩,⟨⟨Z545,Z5810,Z545,Z545⟩,Z1831,(R u57 Z2945 57),(R Z4482 u45 45)⟩,⟨⟨(R u1 Z827 1),(R (R Z6872 u52 52) u116 116),(R u1 Z827 1),(R u1 Z827 1)⟩,(R u112 Z2073 112),Z3352,Z4895⟩⟩,⟨⟨⟨(R u65 Z70 65),(R (R Z5054 u14 14) u78 78),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u71 Z1175 71),(R (R Z7276 u52 52) u116 116),(R u71 Z1175 71),(R u71 Z1175 71)⟩,Z2453,Z3754⟩,⟨⟨(R u71 Z364 71),(R Z5434 u96 96),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1598,(R (R Z7830 u52 52) u116 116),Z1598,Z1598⟩,(R (R Z2770 u118 118) u125 125),(R (R (R Z4056 u14 14) u78 78) u86 86)⟩,⟨⟨Z581,Z5869,Z581,Z581⟩,(R Z1870 u116 116),(R u57 Z3029 57),Z4719⟩,⟨⟨Z889,(R Z6972 u28 28),Z889,Z889⟩,(R u46 (R u42 Z2143 42) 46),Z3427,(R (R (R Z4936 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u84 Z181 84),(R (R Z5244 u86 86) u96 96),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R u57 Z1245 57),(R (R Z7499 u52 52) u116 116),(R u57 Z1245 57),(R u57 Z1245 57)⟩,(R u57 Z2525 57),Z3805⟩,⟨⟨(R u65 Z424 65),(R Z5597 u96 96),(R u65 Z424 65),(R u65 Z424 65)⟩,(R u65 Z1704 65),Z2853,(R (R Z4086 u14 14) u78 78)⟩,⟨⟨(R (R Z625 u29 29) u45 45),Z6745,(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,(R (R (R u102 Z1975 102) u110 110) u118 118),Z3071,(R Z4775 u86 86)⟩,⟨⟨Z961,Z7071,Z961,Z961⟩,Z2222,Z3505,(R (R Z4960 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R Z4999 u14 14) u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u93 Z1067 93),(R (R Z7150 u52 52) u116 116),(R u93 Z1067 93),(R u93 Z1067 93)⟩,(R u112 Z2273 112),Z3575⟩,⟨⟨(R u7 Z314 7),(R (R Z5319 u45 45) u90 90),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨Z1389,(R (R (R Z7650 u28 28) u52 52) u116 116),Z1389,Z1389⟩,(R (R (R Z2612 u116 116) u118 118) u122 122),Z3863⟩,⟨⟨Z512,(R Z5686 u45 45),Z512,Z512⟩,Z1814,(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z4338 u45 45)⟩,⟨⟨(R u71 Z748 71),Z6813,(R u71 Z748 71),(R u71 Z748 71)⟩,Z2030,(R (R Z3261 u125 125) u128 128),Z4844⟩⟩,⟨⟨⟨(R u1 Z39 1),(R (R Z5042 u14 14) u78 78),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u7 Z1143 7),Z7227,(R u7 Z1143 7),(R u7 Z1143 7)⟩,(R (R Z2425 u45 45) u48 48),Z3661⟩,⟨⟨(R u7 Z336 7),(R Z5387 u90 90),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨Z1558,(R (R (R Z7768 u28 28) u52 52) u116 116),Z1558,Z1558⟩,Z2735,(R (R Z3976 u14 14) u78 78)⟩,⟨⟨Z550,(R Z5826 u45 45),Z550,Z550⟩,(R Z1843 u52 52),(R u121 Z2955 121),Z4510⟩,⟨⟨(R u65 Z847 65),(R (R Z6883 u52 52) u116 116),(R u65 Z847 65),(R u65 Z847 65)⟩,Z2083,Z3373,Z4902⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z5196 u86 86) u90 90),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1191,(R (R Z7290 u52 52) u116 116),Z1191,Z1191⟩,(R u112 Z2498 112),Z3775⟩,⟨⟨(R u71 Z368 71),(R Z5439 u96 96),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z7848 u52 52) u116 116),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,Z2828,(R (R (R Z4060 u14 14) u78 78) u90 90)⟩,⟨⟨Z585,Z6717,Z585,Z585⟩,(R u102 Z1900 102),(R u57 Z3033 57),(R (R (R Z4738 u14 14) u78 78) u96 96)⟩,⟨⟨Z917,Z6983,Z917,Z917⟩,(R u46 (R u42 Z2154 42) 46),Z3437,(R (R (R Z4943 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨Z194,(R Z5257 u86 86),Z194,Z194⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z7512 u28 28),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,(R u121 Z2542 121),Z3826⟩,⟨⟨(R u65 Z431 65),(R (R Z5626 u45 45) u96 96),(R u65 Z431 65),(R u65 Z431 65)⟩,(R u102 Z1744 102),Z2858,(R (R Z4103 u14 14) u78 78)⟩,⟨⟨(R Z647 u78 78),(R Z6754 u28 28),(R Z647 u78 78),(R Z647 u78 78)⟩,(R u7 Z1986 7),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z4781 u86 86)⟩,⟨⟨(R u84 Z999 84),Z7083,(R u84 Z999 84),(R u84 Z999 84)⟩,Z2236,Z3527,(R (R Z4964 u14 14) u78 78)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5023 u14 14) u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1082,(R (R Z7168 u52 52) u116 116),Z1082,Z1082⟩,(R u112 Z2285 112),Z3610⟩,⟨⟨(R u71 Z319 71),(R (R Z5340 u90 90) u96 96),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1393,(R (R Z7716 u52 52) u116 116),Z1393,Z1393⟩,Z2632,Z3875⟩,⟨⟨Z522,Z5702,Z522,Z522⟩,Z1818,Z2914,(R Z4421 u96 96)⟩,⟨⟨(R (R Z780 u14 14) u48 48),(R Z6839 u28 28),(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,(R u112 (R u102 Z2058 102) 112),Z3325,Z4870⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5046 u14 14) u78 78),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u71 Z1158 71),(R Z7252 u28 28),(R u71 Z1158 71),(R u71 Z1158 71)⟩,(R u112 Z2431 112),Z3708⟩,⟨⟨(R u7 Z340 7),(R (R Z5394 u45 45) u90 90),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1571,(R (R Z7801 u52 52) u116 116),Z1571,Z1571⟩,(R (R Z2744 u54 54) u61 61),Z4033⟩,⟨⟨(R Z569 u28 28),(R Z5834 u45 45),(R Z569 u28 28),(R Z569 u28 28)⟩,Z1855,(R u121 Z2962 121),Z4619⟩,⟨⟨(R u65 Z856 65),Z6906,(R u65 Z856 65),(R u65 Z856 65)⟩,(R u121 Z2121 121),Z3384,(R (R (R Z4925 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R Z5209 u86 86) u96 96),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z1203 u20 20),(R (R Z7409 u52 52) u116 116),(R Z1203 u20 20),(R Z1203 u20 20)⟩,(R (R u112 (R Z2504 u110 110) 112) u128 128),Z3782⟩,⟨⟨(R u1 Z389 1),Z5479,(R u1 Z389 1),(R u1 Z389 1)⟩,(R u65 Z1689 65),Z2833,(R (R Z4064 u14 14) u78 78)⟩,⟨⟨Z590,Z6725,Z590,Z590⟩,Z1923,(R u121 Z3047 121),(R (R Z4745 u14 14) u78 78)⟩,⟨⟨(R Z938 u20 20),Z7012,(R Z938 u20 20),(R Z938 u20 20)⟩,Z2198,Z3471,(R (R (R Z4948 u14 14) u78 78) u90 90)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),(R Z5283 u86 86),(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1312 u28 28) u58 58),(R (R Z7550 u52 52) u116 116),(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,(R u121 Z2550 121),Z3830⟩,⟨⟨(R u42 Z450 42),(R Z5642 u96 96),(R u42 Z450 42),(R u42 Z450 42)⟩,(R Z1762 u106 106),Z2865,(R (R Z4108 u14 14) u78 78)⟩,⟨⟨(R u7 Z714 7),(R (R Z6777 u52 52) u116 116),(R u7 Z714 7),(R u7 Z714 7)⟩,(R u7 Z1995 7),(R (R Z3120 u122 122) u128 128),(R Z4796 u90 90)⟩,⟨⟨(R u84 Z1007 84),(R Z7108 u28 28),(R u84 Z1007 84),(R u84 Z1007 84)⟩,Z2240,Z3534,(R (R (R (R Z4983 u14 14) u45 45) u78 78) u96 96)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R (R Z5027 u14 14) u78 78),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z7192 u28 28),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2334,Z3615⟩,⟨⟨(R u71 Z327 71),(R (R Z5347 u90 90) u96 96),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R (R Z1443 u90 90) u96 96),(R Z7736 u28 28),(R (R Z1443 u90 90) u96 96),(R (R Z1443 u90 90) u96 96)⟩,Z2639,Z3883⟩,⟨⟨Z540,Z5707,Z540,Z540⟩,Z1823,(R (R (R Z2930 u116 116) u118 118) u128 128),(R Z4448 u96 96)⟩,⟨⟨(R u1 Z814 1),(R (R Z6854 u52 52) u116 116),(R u1 Z814 1),(R u1 Z814 1)⟩,(R u102 Z2068 102),Z3337,(R Z4882 u45 45)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5050 u14 14) u78 78),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u71 Z1167 71),Z7261,(R u71 Z1167 71),(R u71 Z1167 71)⟩,(R u112 Z2437 112),Z3716⟩,⟨⟨(R u7 Z344 7),(R Z5407 u90 90),(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u93 Z1592 93),(R (R Z7817 u52 52) u116 116),(R u93 Z1592 93),(R u93 Z1592 93)⟩,Z2761,Z4042⟩,⟨⟨Z575,Z5858,Z575,Z575⟩,Z1866,(R u57 Z3019 57),(R Z4648 u45 45)⟩,⟨⟨Z881,(R (R Z6944 u52 52) u116 116),Z881,Z881⟩,(R u121 Z2128 121),Z3390,(R (R (R Z4932 u14 14) u78 78) u86 86)⟩⟩,⟨⟨⟨Z159,(R Z5221 u86 86),Z159,Z159⟩,⟨(R (R Z1232 u86 86) u96 96),(R (R Z7466 u52 52) u116 116),(R (R Z1232 u86 86) u96 96),(R (R Z1232 u86 86) u96 96)⟩,(R u57 Z2512 57),Z3787⟩,⟨⟨(R u65 Z415 65),Z5506,(R u65 Z415 65),(R u65 Z415 65)⟩,(R u65 Z1698 65),Z2840,(R (R (R Z4072 u14 14) u78 78) u96 96)⟩,⟨⟨Z594,Z6737,Z594,Z594⟩,(R u102 Z1963 102),(R u121 Z3057 121),(R (R Z4749 u14 14) u78 78)⟩,⟨⟨(R u84 Z947 84),Z7046,(R u84 Z947 84),(R u84 Z947 84)⟩,Z2212,Z3495,(R (R (R Z4953 u14 14) u78 78) u96 96)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z5289 u45 45) u86 86),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨Z1358,(R (R Z7603 u52 52) u116 116),Z1358,Z1358⟩,(R (R (R Z2582 u52 52) u54 54) u58 58),Z3837⟩,⟨⟨(R (R Z488 u78 78) u106 106),(R Z5672 u45 45),(R (R Z488 u78 78) u106 106),(R (R Z488 u78 78) u106 106)⟩,Z1770,Z2872,(R (R Z4115 u14 14) u78 78)⟩,⟨⟨(R u7 Z725 7),Z6788,(R u7 Z725 7),(R u7 Z725 7)⟩,(R u71 Z2012 71),(R (R Z3232 u61 61) u64 64),Z4810⟩,⟨⟨(R (R u84 Z1019 84) u116 116),(R Z7130 u28 28),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,(R u42 Z2245 42),Z3563,(R (R (R Z4988 u14 14) u78 78) u96 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p17667 ok17667)
