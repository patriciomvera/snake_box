import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1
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
private def s43450 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3277089) (lf 104465953521726) (lf 57349)) (node (lf 87046201075363972919787536) (lf 1053936877918584860) (lf 87046201075363972919787536) (lf 87046201075363972919787536)) (node (lf 15235326147) (lf 117656200593472) (lf 15235326147) (lf 15235326147)) (node (lf 141302345375905) (lf 134704133898320) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 95117487743109) (lf 3227993) (lf 95117487743109) (lf 95117487743109)) (node (lf 11879637157) (lf 1026940568519524380) (lf 11879637157) (lf 11879637157)) (node (lf 1053962173398212802) (lf 1026937271729553492) (lf 1053962173398212802) (lf 1053962173398212802)) (node (lf 131407546245291) (lf 7453151215494289850380) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 46732801122323) (lf 3473791) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879702695) (lf 9150593961442522431532) (lf 11879702695) (lf 11879702695)) (node (lf 5839167571) (lf 1080990362862747750) (lf 5839167571) (lf 5839167571)) (node (lf 141303419363537) (lf 6051252714582900473878) (lf 141303419363537) (lf 141303419363537))) (node (node (lf 101715094462601) (lf 918817891968090136) (lf 101715094462601) (lf 101715094462601)) (node (lf 105015777091735) (lf 9150666023434607001652) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232909840411) (lf 1103472079396962336) (lf 52232909840411) (lf 52232909840411)) (node (lf 2007277) (lf 8191210140623480274976) (lf 2007277) (lf 2007277)))) (node (node (node (lf 1597587) (lf 3178801) (lf 12348883032) (lf 1597587)) (node (lf 12013838499) (lf 98964502642716) (lf 12013838499) (lf 12013838499)) (node (lf 13758931139) (lf 125352782102592) (lf 13758931139) (lf 13758931139)) (node (lf 15504007363) (lf 666607518621007880) (lf 15504007363) (lf 15504007363))) (node (node (lf 647215) (lf 3490145) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 1080990361923141660) (lf 1400875) (lf 1400875)) (node (lf 130306155323533) (lf 8486511197877514797142) (lf 130306155323533) (lf 130306155323533)) (node (lf 16175177957) (lf 765688908372852748) (lf 16175177957) (lf 16175177957))) (node (node (lf 810731505810817156) (lf 126450682822663) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 11216124826914795126800) (lf 9150404814656219037748) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 8043744303020015894674) (lf 1103489669972656136) (lf 8043744303020015894674) (lf 8043744303020015894674)) (node (lf 1666396739890462770) (lf 101165136805910) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 14698111123) (lf 8412670144302153367576) (lf 14698111123) (lf 14698111123)) (node (lf 9076653868811560468630) (lf 8486457137089800208438) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 15101305051) (lf 1103492970386636836) (lf 15101305051) (lf 15101305051)) (node (lf 3260675) (lf 1071957877390688292) (lf 3260675) (lf 3260675)))) (node (node (node (lf 11074084997) (lf 3309887) (lf 999910174259609674) (lf 11074084997)) (node (lf 12148056227) (lf 123151745286172) (lf 12148056227) (lf 12148056227)) (node (lf 1695939) (lf 8486466156383682871372) (lf 1695939) (lf 1695939)) (node (lf 1099004218327990436) (lf 8781370829800298774536) (lf 1099004218327990436) (lf 1099004218327990436))) (node (node (lf 5435957257) (lf 3441003) (lf 5435957257) (lf 5435957257)) (node (lf 3288703019) (lf 8855247897879028072492) (lf 3288703019) (lf 3288703019)) (node (lf 14966989007) (lf 1117010363788755030) (lf 14966989007) (lf 14966989007)) (node (lf 61030076833871) (lf 76972793987084) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 118207768879251) (lf 1026904284635299864) (lf 118207768879251) (lf 118207768879251)) (node (lf 1482931) (lf 8855355988668131672116) (lf 1482931) (lf 1482931)) (node (lf 1098999269653250196) (lf 134699570495500) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 2023543) (lf 7674566195271317061658) (lf 2023543) (lf 2023543))) (node (node (lf 6375612447) (lf 9150566928849641881624) (lf 6375612447) (lf 6375612447)) (node (lf 12752076954) (lf 1026920779055136822) (lf 12752076954) (lf 12752076954)) (node (lf 69825364451407) (lf 1103489672254357546) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244301) (lf 101166210547750) (lf 3244301) (lf 3244301)))) (node (node (node (lf 10268778629) (lf 3178833) (lf 10268778629) (lf 10268778629)) (node (lf 1368103) (lf 1008922871206674460) (lf 1368103) (lf 1368103)) (node (lf 58829979623499) (lf 8486466160781729382484) (lf 58829979623499) (lf 58829979623499)) (node (lf 1108016365720846502) (lf 8781505937789120135176) (lf 1108016365720846502) (lf 1108016365720846502))) (node (node (lf 1543675923) (lf 3506547) (lf 1543675923) (lf 1543675923)) (node (lf 1062946280693907620) (lf 7896161321232462676012) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 12396716473473078755344) (lf 8855473106447699329120) (lf 12396716473473078755344) (lf 12396716473473078755344)) (node (lf 1080995317913796814) (lf 828755799856988180) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 48929945346069) (lf 7822230218754297856024) (lf 48929945346069) (lf 48929945346069)) (node (lf 101716973625493) (lf 8265123228703135580212) (lf 101716973625493) (lf 101716973625493)) (node (lf 1108007568553951382) (lf 1103473178237517846) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 16577650871) (lf 7674593220167616217120) (lf 16577650871) (lf 16577650871))) (node (node (lf 14966841503) (lf 1035911485635477528) (lf 14966841503) (lf 14966841503)) (node (lf 11732417495893667069982) (lf 963886874261880896) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 1008928926440472734) (lf 16443179096) (lf 1008928926440472734) (lf 1008928926440472734)) (node (lf 3227927) (lf 1071950177185234986) (lf 3227927) (lf 3227927))))) (node (node (node (node (lf 548869) (lf 3309861) (lf 999906881764573252) (lf 548869)) (node (lf 1008894837821472912) (lf 819754091852234780) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 14161633475) (lf 1080983764853276736) (lf 14161633475) (lf 14161633475)) (node (lf 1153045214564843680) (lf 134706147213400) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 94567664820356) (lf 3391835) (lf 94567664820356) (lf 94567664820356)) (node (lf 11879637129) (lf 1026943867054456860) (lf 11879637129) (lf 11879637129)) (node (lf 42336231399437) (lf 1035944470984310868) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407411962027) (lf 666609717644263436) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 46731190509573) (lf 98959536390151) (lf 46731190509573) (lf 46731190509573)) (node (lf 12819226795) (lf 8855473077860397006892) (lf 12819226795) (lf 12819226795)) (node (lf 6107619411) (lf 1117024657439916144) (lf 6107619411) (lf 6107619411)) (node (lf 141303419117745) (lf 720658409657204758) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 101715631349897) (lf 1026904284635594776) (lf 101715631349897) (lf 101715631349897)) (node (lf 135802102669463) (lf 963870381587300406) (lf 135802102669463) (lf 135802102669463)) (node (lf 1558295504352788506) (lf 1103486373048336416) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 69826438225983) (lf 936836689329520672) (lf 69826438225983) (lf 69826438225983)))) (node (node (node (lf 872488965) (lf 3309873) (lf 130854232637544) (lf 872488965)) (node (lf 15235080355) (lf 963870381587218460) (lf 15235080355) (lf 15235080355)) (node (lf 125908377182403) (lf 126452293746752) (lf 125908377182403) (lf 125908377182403)) (node (lf 8634112179769926238370) (lf 828744803935240200) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 1695889) (lf 3424613) (lf 1695889) (lf 1695889)) (node (lf 10994736874783047434250) (lf 1117021358502264860) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 8707854109071898132620) (lf 1008923972731666518) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 15906676909) (lf 882806691430170636) (lf 15906676909) (lf 15906676909))) (node (node (lf 954862087049461892) (lf 136347495432203) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 132503030849709) (lf 963869282075672628) (lf 132503030849709) (lf 132503030849709)) (node (lf 46734814781461) (lf 1103503963624030216) (lf 46734814781461) (lf 46734814781461)) (node (lf 2007219) (lf 855766398478565398) (lf 2007219) (lf 2007219))) (node (node (lf 2214830107) (lf 9150539907251877609496) (lf 2214830107) (lf 2214830107)) (node (lf 16711622839) (lf 8486466144289054965814) (lf 16711622839) (lf 16711622839)) (node (lf 15101305037) (lf 1103512761596231716) (lf 15101305037) (lf 15101305037)) (node (lf 3482023) (lf 936838888352776228) (lf 3482023) (lf 3482023)))) (node (node (node (lf 11074183301) (lf 3178821) (lf 114356189331536) (lf 11074183301)) (node (lf 125906229436579) (lf 131948912050204) (lf 125906229436579) (lf 125906229436579)) (node (lf 1892559) (lf 8634085144969901506636) (lf 1892559) (lf 1892559)) (node (lf 61029942616103) (lf 828753600028393480) (lf 61029942616103) (lf 61029942616103))) (node (node (lf 9731940489) (lf 3244399) (lf 9731940489) (lf 9731940489)) (node (lf 3020251149) (lf 9150404810258172526636) (lf 3020251149) (lf 3020251149)) (node (lf 16040714443) (lf 9150593986731289870426) (lf 16040714443) (lf 16040714443)) (node (lf 69826438291503) (lf 828744804740546580) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 100615985488019) (lf 1116976278524887064) (lf 100615985488019) (lf 100615985488019)) (node (lf 12282388643) (lf 8486457135990288580660) (lf 12282388643) (lf 12282388643)) (node (lf 12618104422856315822162) (lf 1103473178103300116) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 8121147447) (lf 792718202718519322) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112407) (lf 8634085116382599184408) (lf 4228112407) (lf 4228112407)) (node (lf 532525) (lf 9150639002936354357302) (lf 532525) (lf 532525)) (node (lf 105785658228184424395685918) (lf 134702523875376) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (node (lf 3211535) (lf 936839987864404006) (lf 3211535) (lf 3211535)))) (node (node (node (lf 1187977) (lf 3293521) (lf 1187977) (lf 1187977)) (node (lf 10847144907794593103878) (lf 1080980466318344220) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 99740291233317385788735498) (lf 963886876946251860) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 66528037642341) (lf 1071931485487562760) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 10403094675) (lf 3424633) (lf 10403094675) (lf 10403094675)) (node (lf 1433647) (lf 8855392013067104190508) (lf 1433647) (lf 1433647)) (node (lf 15101206735) (lf 1080987064327864416) (lf 15101206735) (lf 15101206735)) (node (lf 1080995317645164718) (lf 101165002588180) (lf 1080995317645164718) (lf 1080995317645164718))) (node (node (lf 18143619751945) (lf 8412526029114077249560) (lf 18143619751945) (lf 18143619751945)) (node (lf 1098977826827436180) (lf 8412724202890844700724) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 66526963769431) (lf 1103489670912180246) (lf 66526963769431) (lf 66526963769431)) (node (lf 206716307161192) (lf 792721501253402656) (lf 206716307161192) (lf 206716307161192))) (node (node (lf 53328528793625) (lf 9150666008041444212760) (lf 53328528793625) (lf 53328528793625)) (node (lf 12819292319) (lf 1035944469373550656) (lf 12819292319) (lf 12819292319)) (node (lf 53332690018337) (lf 1103489673596534846) (lf 53332690018337) (lf 53332690018337)) (node (lf 3375385) (lf 855780692129726512) (lf 3375385) (lf 3375385))))) (node (node (node (node (lf 286739) (lf 3260711) (lf 111063023157322) (lf 286739)) (node (lf 123156108083344) (lf 963869282075574300) (lf 123156108083344) (lf 123156108083344)) (node (lf 55531042021443) (lf 1053965465221333056) (lf 55531042021443) (lf 55531042021443)) (node (lf 7181475939) (lf 5460866824533992112136) (lf 7181475939) (lf 7181475939))) (node (node (lf 112161729912964) (lf 3162463) (lf 112161729912964) (lf 112161729912964)) (node (lf 12416491657) (lf 1117015860944044060) (lf 12416491657) (lf 12416491657)) (node (lf 1495237412451287052) (lf 1080980467258097748) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 1071986469458690218) (lf 7453160222693544607756) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 83418980840614172431630340) (lf 123151744991239) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 16040583343) (lf 1080958477025542188) (lf 16040583343) (lf 16040583343)) (node (lf 14698586323) (lf 1103466580228128776) (lf 14698586323) (lf 14698586323)) (node (lf 9445818464107209818288) (lf 738672808166719510) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 828750302635278472) (lf 1116976278525181976) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 135802505322663) (lf 1035927976698970166) (lf 135802505322663) (lf 135802505322663)) (node (lf 122610245066907) (lf 134700912541728) (lf 122610245066907) (lf 122610245066907)) (node (lf 1720444884026638398) (lf 999887084515426336) (lf 1720444884026638398) (lf 1720444884026638398)))) (node (node (node (lf 1409392645) (lf 3522869) (lf 8191291221909447508030) (lf 1409392645)) (node (lf 1351717) (lf 1053942375476805660) (lf 1351717) (lf 1351717)) (node (lf 15369674949) (lf 1117024657037197376) (lf 15369674949) (lf 15369674949)) (node (lf 1603338648727339076) (lf 8781325793804024987656) (lf 1603338648727339076) (lf 1603338648727339076))) (node (node (lf 113261375897744) (lf 3408231) (lf 113261375897744) (lf 113261375897744)) (node (lf 129204227498147) (lf 136347898544156) (lf 129204227498147) (lf 129204227498147)) (node (lf 5436465227) (lf 1026938371241181270) (lf 5436465227) (lf 5436465227)) (node (lf 69826572574827) (lf 999900281742016524) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 30238650343447) (lf 810731499300290584) (lf 30238650343447) (lf 30238650343447)) (node (lf 132503030833297) (lf 1035926877187342388) (lf 132503030833297) (lf 132503030833297)) (node (lf 1531270608053633044) (lf 1103466580496564236) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 1859795) (lf 882787996242837526) (lf 1859795) (lf 1859795))) (node (node (lf 18143888187405) (lf 8412679151501408124952) (lf 18143888187405) (lf 18143888187405)) (node (lf 16711622809) (lf 963870384271835190) (lf 16711622809) (lf 16711622809)) (node (lf 53332690034775) (lf 1103489671985922086) (lf 53332690034775) (lf 53332690034775)) (node (lf 3178761) (lf 8781650068370359042084) (lf 3178761) (lf 3178761)))) (node (node (node (lf 188423) (lf 3342661) (lf 1071978764487606360) (lf 188423)) (node (lf 12148056197) (lf 1008918473160097820) (lf 12148056197) (lf 12148056197)) (node (lf 1712325) (lf 9150611993433217990732) (lf 1712325) (lf 1712325)) (node (lf 13208400238713586335782) (lf 792708308187611144) (lf 13208400238713586335782) (lf 13208400238713586335782))) (node (node (lf 10805715081) (lf 3375473) (lf 10805715081) (lf 10805715081)) (node (lf 3020201997) (lf 981879282807078956) (lf 3020201997) (lf 3020201997)) (node (lf 1712209) (lf 8855473103149164445786) (lf 1712209) (lf 1712209)) (node (lf 110621361578709332299202606) (lf 693635712381304852) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 819742003801809042) (lf 7822194189957278826520) (lf 819742003801809042) (lf 819742003801809042)) (node (lf 1482805) (lf 954862085505450036) (lf 1482805) (lf 1482805)) (node (lf 12618104422856248672278) (lf 1103489670777962516) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 7986798679) (lf 999900282681540634) (lf 7986798679) (lf 7986798679))) (node (node (lf 10805829783) (lf 8486529178191163850776) (lf 10805829783) (lf 10805829783)) (node (lf 368669) (lf 954875276826345536) (lf 368669) (lf 368669)) (node (lf 123710025162959) (lf 1103496269726875696) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326223) (lf 792726998811541546) (lf 3326223) (lf 3326223)))) (node (node (node (lf 352267) (lf 3424597) (lf 352267) (lf 352267)) (node (lf 11745419427) (lf 1008923970718318620) (lf 11745419427) (lf 11745419427)) (node (lf 129206375243971) (lf 8634085149367948017748) (lf 129206375243971) (lf 129206375243971)) (node (lf 1621361844068098148) (lf 5903624713299868942348) (lf 1621361844068098148) (lf 1621361844068098148))) (node (node (lf 12013723795) (lf 3539321) (lf 12013723795) (lf 12013723795)) (node (lf 7449485359) (lf 8412679162496524402732) (lf 7449485359) (lf 7449485359)) (node (lf 14027432081) (lf 1035953267077333092) (lf 14027432081) (lf 14027432081)) (node (lf 62129856913457) (lf 855765298966937620) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10330573015638421454868) (lf 9150395792063801491480) (lf 10330573015638421454868) (lf 10330573015638421454868)) (node (lf 34638307581975) (lf 1008905281033994292) (lf 34638307581975) (lf 34638307581975)) (node (lf 53332287332377) (lf 134700241584150) (lf 53332287332377) (lf 53332287332377)) (node (lf 140754200477940) (lf 909828290536620064) (lf 140754200477940) (lf 140754200477940))) (node (node (lf 53328528777241) (lf 94562295316508) (lf 53328528777241) (lf 53328528777241)) (node (lf 35738356162593) (lf 116556688949312) (lf 35738356162593) (lf 35738356162593)) (node (lf 1585320401457315872) (lf 134703328460868) (lf 1585320401457315872) (lf 1585320401457315872)) (node (lf 3162395) (lf 8191291214212866113584) (lf 3162395) (lf 3162395))))) (node (node (node (node (lf 1204357) (lf 3195179) (lf 999913478834339920) (lf 1204357)) (node (lf 2886000675) (lf 1035926877187244060) (lf 2886000675) (lf 2886000675)) (node (lf 11953868503918561476612) (lf 1035953265466703936) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 15772459235) (lf 5903624711100845686792) (lf 15772459235) (lf 15772459235))) (node (node (lf 385035) (lf 3342687) (lf 385035) (lf 385035)) (node (lf 96768164659336) (lf 1080989262411497500) (lf 96768164659336) (lf 96768164659336)) (node (lf 130306155323595) (lf 8486484176279750525014) (lf 130306155323595) (lf 130306155323595)) (node (lf 16175177963) (lf 720652912099065868) (lf 16175177963) (lf 16175177963))) (node (node (lf 99516071190661) (lf 98960341893127) (lf 99516071190661) (lf 99516071190661)) (node (lf 62126769446957) (lf 7896026217641687826484) (lf 62126769446957) (lf 62126769446957)) (node (lf 14430134467) (lf 1103475376321282056) (lf 14430134467) (lf 14430134467)) (node (lf 974931) (lf 792716003695263766) (lf 974931) (lf 974931))) (node (node (lf 85232590831888008332066826) (lf 8855355973274968883224) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 9076653869361651925158) (lf 100064014368822) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 999920078253867162) (lf 1103473179177041956) (lf 999920078253867162) (lf 999920078253867162)) (node (lf 141303889133792) (lf 1071944679627227168) (lf 141303889133792) (lf 141303889133792)))) (node (node (node (lf 4630683653) (lf 3522871) (lf 999906875724726340) (lf 4630683653)) (node (lf 10773348923200854310916) (lf 112155286831132) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 117111747289221) (lf 8265096220299510841420) (lf 117111747289221) (lf 117111747289221)) (node (lf 1603338648727093284) (lf 828750301493461000) (lf 1603338648727093284) (lf 1603338648727093284))) (node (node (lf 3288473613) (lf 3309929) (lf 3288473613) (lf 3288473613)) (node (lf 15771984035) (lf 7896017206044386557996) (lf 15771984035) (lf 15771984035)) (node (lf 7449731147) (lf 8855491115348650704982) (lf 7449731147) (lf 7449731147)) (node (lf 62129856897103) (lf 909804096448970764) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 84023517546404981246148614) (lf 954846689523630104) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 3691421747) (lf 98964502741044) (lf 3691421747) (lf 3691421747)) (node (lf 1098999269653364932) (lf 1103478675124649996) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 2040053) (lf 8191291199919214952470) (lf 2040053) (lf 2040053))) (node (node (lf 1302559) (lf 9150548914451132366872) (lf 1302559) (lf 1302559)) (node (lf 12819194011) (lf 9150593966940080570422) (lf 12819194011) (lf 12819194011)) (node (lf 69825498701903) (lf 1103503965637296166) (lf 69825498701903) (lf 69825498701903)) (node (lf 3293449) (lf 855785095410728998) (lf 3293449) (lf 3293449)))) (node (node (node (lf 9739988966106397196292) (lf 3342667) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 125906229502117) (lf 1080976068271767580) (lf 125906229502117) (lf 125906229502117)) (node (lf 13960249480) (lf 1117004866230616140) (lf 13960249480) (lf 13960249480)) (node (lf 16577847527) (lf 999900281473581064) (lf 16577847527) (lf 16577847527))) (node (node (lf 14027071633) (lf 3482023) (lf 14027071633) (lf 14027071633)) (node (lf 97318390243469) (lf 1053936877918748716) (lf 97318390243469) (lf 97318390243469)) (node (lf 62128917192721) (lf 8486529217773582450784) (lf 62128917192721) (lf 62128917192721)) (node (lf 132507192058063) (lf 828752501322055700) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 963870386419851410) (lf 9150359763266782461976) (lf 963870386419851410) (lf 963870386419851410)) (node (lf 1387137825643986964) (lf 8486466143189543338036) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 16577716439) (lf 134700107366420) (lf 16577716439) (lf 16577716439)) (node (lf 16712130775) (lf 1071941381092212762) (lf 16712130775) (lf 16712130775))) (node (node (lf 12819095707) (lf 1026904286380720152) (lf 12819095707) (lf 12819095707)) (node (lf 69823350956079) (lf 1053954470104891456) (lf 69823350956079) (lf 69823350956079)) (node (lf 1008928926708973774) (lf 1103512762401538096) (lf 1008928926708973774) (lf 1008928926708973774)) (node (lf 3277077) (lf 882798991359115306) (lf 3277077) (lf 3277077)))) (node (node (node (lf 80999653353768227677749252) (lf 3408215) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 15503581351) (lf 1080981565829988380) (lf 15503581351) (lf 15503581351)) (node (lf 129207314768067) (lf 8486529211176512684116) (lf 129207314768067) (lf 129207314768067)) (node (lf 1630363545429098538) (lf 6493920523659648335884) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 7748434236364146507923) (lf 3359103) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228243495) (lf 963864886713696300) (lf 4228243495) (lf 4228243495)) (node (lf 15101206673) (lf 1080989263351119972) (lf 15101206673) (lf 15101206673)) (node (lf 1657386792662138928) (lf 936830093333495828) (lf 1657386792662138928) (lf 1657386792662138928))) (node (node (lf 84122774184073) (lf 7896026202248525037592) (lf 84122774184073) (lf 84122774184073)) (node (lf 105015777091763) (lf 1026919679543509044) (lf 105015777091763) (lf 105015777091763)) (node (lf 12691900403601495457816) (lf 134702523695130) (lf 12691900403601495457816) (lf 12691900403601495457816)) (node (lf 140754200461496) (lf 101165808025632) (lf 140754200461496) (lf 140754200461496))) (node (node (lf 53330676293657) (lf 981879282806915100) (lf 53330676293657) (lf 53330676293657)) (node (lf 5033730115) (lf 1035945568885194816) (lf 5033730115) (lf 5033730115)) (node (lf 141302345490641) (lf 134703731114058) (lf 141302345490641) (lf 141302345490641)) (node (lf 3326235) (lf 999895881279586352) (lf 3326235) (lf 3326235)))))) (node (node (node (node (node (lf 90117) (lf 3326241) (lf 1071961177267748926) (lf 90117)) (node (lf 123705863954585) (lf 1080958476085461020) (lf 123705863954585) (lf 123705863954585)) (node (lf 1663171) (lf 1026940568519524416) (lf 1663171) (lf 1663171)) (node (lf 1153045214564942032) (lf 1103512764549021776) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 112709673787525) (lf 3277145) (lf 112709673787525) (lf 112709673787525)) (node (lf 12416508069) (lf 1035947767908483100) (lf 12416508069) (lf 12416508069)) (node (lf 1679437) (lf 8634112170965712289876) (lf 1679437) (lf 1679437)) (node (lf 130307900334251) (lf 7674512144379207122956) (lf 130307900334251) (lf 130307900334251))) (node (node (lf 29139004497941) (lf 3506559) (lf 29139004497941) (lf 29139004497941)) (node (lf 12819243183) (lf 8486529189186280128556) (lf 12819243183) (lf 12819243183)) (node (lf 6107603027) (lf 1117019159881777254) (lf 6107603027) (lf 6107603027)) (node (lf 141303419363505) (lf 6125039690877872898070) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 88520954912905) (lf 954846689523925016) (lf 88520954912905) (lf 88520954912905)) (node (lf 135802505339063) (lf 1080962875072053300) (lf 135802505339063) (lf 135802505339063)) (node (lf 1558297154224275530) (lf 1103473178908606496) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 2007261) (lf 882793493800976416) (lf 2007261) (lf 2007261)))) (node (node (node (lf 1597603) (lf 3211569) (lf 130854232637528) (lf 1597603)) (node (lf 15235063971) (lf 100059853537308) (lf 15235063971) (lf 15235063971)) (node (lf 14295802051) (lf 1053968763756265536) (lf 14295802051) (lf 14295802051)) (node (lf 15504007331) (lf 5903633718300100444168) (lf 15504007331) (lf 15504007331))) (node (node (lf 81605370723245044590002182) (lf 3514795) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 10994466657705893576714) (lf 1117019159478976540) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 8707854109071898132676) (lf 8634085150467459645526) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 16175177933) (lf 792710506137124876) (lf 16175177933) (lf 16175177933))) (node (node (lf 954846693886673028) (lf 126450682822667) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11216124835161333678096) (lf 819754096684089396) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 1744981) (lf 1103492968507588616) (lf 1744981) (lf 1744981)) (node (lf 2023669) (lf 999900282413105174) (lf 2023669) (lf 2023669))) (node (node (lf 119857371898002) (lf 8486457120597125791768) (lf 119857371898002) (lf 119857371898002)) (node (lf 12416639157) (lf 8634031089679745056822) (lf 12416639157) (lf 12416639157)) (node (lf 14832853205) (lf 1103496268921569316) (lf 14832853205) (lf 14832853205)) (node (lf 3293443) (lf 855774095059959844) (lf 3293443) (lf 3293443)))) (node (node (node (lf 10000375941) (lf 3350935) (lf 111057654448202) (lf 10000375941)) (node (lf 15369281699) (lf 125351036977180) (lf 15369281699) (lf 15369281699)) (node (lf 1761475) (lf 8855401037858544992332) (lf 1761475) (lf 1761475)) (node (lf 9003074083391570215076) (lf 828752500516749320) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 3288604689) (lf 3457387) (lf 3288604689) (lf 3288604689)) (node (lf 26941055131661) (lf 9150395803058917769260) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040730831) (lf 8412724223781565628506) (lf 16040730831) (lf 16040730831)) (node (lf 61030076833839) (lf 1071933684510818316) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 100615985504407) (lf 1035911484024258584) (lf 100615985504407) (lf 100615985504407)) (node (lf 12148170915) (lf 7896161325630509187124) (lf 12148170915) (lf 12148170915)) (node (lf 1761367) (lf 1103464382010146836) (lf 1761367) (lf 1761367)) (node (lf 8523817079) (lf 720660608680460314) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080595991) (lf 981868290106933272) (lf 2080595991) (lf 2080595991)) (node (lf 11946770586) (lf 8855473083357955145782) (lf 11946770586) (lf 11946770586)) (node (lf 69825364418639) (lf 134701583630378) (lf 69825364418639) (lf 69825364418639)) (node (lf 3260685) (lf 999900283486847014) (lf 3260685) (lf 3260685)))) (node (node (node (lf 1122437) (lf 3211601) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 1026937269984591900) (lf 56628540137507) (lf 56628540137507)) (node (lf 58829979639883) (lf 8634040113371674230868) (lf 58829979639883) (lf 58829979639883)) (node (lf 62129454243941) (lf 882780299661443080) (lf 62129454243941) (lf 62129454243941))) (node (node (lf 1812111379) (lf 3252619) (lf 1812111379) (lf 1812111379)) (node (lf 1062946280693907596) (lf 8265096202707324796972) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14027448525) (lf 9150621011627589025888) (lf 14027448525) (lf 14027448525)) (node (lf 1080995317913796782) (lf 765693306419363860) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 18143619768329) (lf 7896017195049270280216) (lf 18143619768329) (lf 18143619768329)) (node (lf 1098979476296319140) (lf 8486484157588052852788) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 53332287348821) (lf 1103478675795738646) (lf 53332287348821) (lf 53332287348821)) (node (lf 1117028512710705334) (lf 747685504979615776) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 1318945) (lf 8855491081263790243864) (lf 1318945) (lf 1318945)) (node (lf 11732696719620923834398) (lf 981901273039798336) (lf 11732696719620923834398) (lf 11732696719620923834398)) (node (lf 1004422578034032798) (lf 134705074077790) (lf 1004422578034032798) (lf 1004422578034032798)) (node (lf 3277079) (lf 936849889374634032) (lf 3277079) (lf 3277079))))) (node (node (node (node (lf 155655) (lf 3162407) (lf 107764488405060) (lf 155655)) (node (lf 123156108132504) (lf 98960341893148) (lf 123156108132504) (lf 123156108132504)) (node (lf 15235375299) (lf 1117012562409111616) (lf 15235375299) (lf 15235375299)) (node (lf 1153045214430625952) (lf 134705073422430) (lf 1153045214430625952) (lf 1153045214430625952))) (node (node (lf 112159850864772) (lf 3440987) (lf 112159850864772) (lf 112159850864772)) (node (lf 12416508041) (lf 1035951066443415580) (lf 12416508041) (lf 12416508041)) (node (lf 44535388872717) (lf 8855491114249139077204) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411765419) (lf 8781316788803793485836) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 46732801187861) (lf 98959536390155) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040452267) (lf 9150620983040286703660) (lf 16040452267) (lf 16040452267)) (node (lf 5839151171) (lf 1103458883646619656) (lf 5839151171) (lf 5839151171)) (node (lf 1153054011731837136) (lf 720658410730946582) (lf 1153054011731837136) (lf 1153054011731837136))) (node (node (lf 720660063086346376) (lf 1035911484024553496) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 105015642841239) (lf 981884780365217846) (lf 105015642841239) (lf 105015642841239)) (node (lf 122610379350219) (lf 1103489671583268896) (lf 122610379350219) (lf 122610379350219)) (node (lf 1720444884563640414) (lf 8191291205416773091360) (lf 1720444884563640414) (lf 1720444884563640414)))) (node (node (node (lf 1409359877) (lf 3326257) (lf 882809986475393086) (lf 1409359877)) (node (lf 12013887651) (lf 1008906378532012060) (lf 12013887651) (lf 12013887651)) (node (lf 14295867589) (lf 1080992560946430016) (lf 14295867589) (lf 14295867589)) (node (lf 1876069) (lf 7010438362724686807048) (lf 1876069) (lf 1876069))) (node (node (lf 1433759) (lf 3457381) (lf 1433759) (lf 1433759)) (node (lf 11745468587) (lf 128651317035036) (lf 11745468587) (lf 11745468587)) (node (lf 8707854107422429315212) (lf 8634103164865969160278) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 15906480301) (lf 909828289194442764) (lf 15906480301) (lf 15906480301))) (node (node (lf 954862087250813060) (lf 1053958868151468043) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 16174686383) (lf 981883680853590068) (lf 16174686383) (lf 16174686383)) (node (lf 48933972254741) (lf 134699302060040) (lf 48933972254741) (lf 48933972254741)) (node (lf 2023651) (lf 855766399552307222) (lf 2023651) (lf 2023651))) (node (node (lf 15944730714125) (lf 954846692342661144) (lf 15944730714125) (lf 15944730714125)) (node (lf 136901614297241) (lf 8634040096878999814198) (lf 136901614297241) (lf 136901614297241)) (node (lf 14832804045) (lf 1103478676869480486) (lf 14832804045) (lf 14832804045)) (node (lf 3514795) (lf 999889283538681892) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3195205) (lf 1071971067906162768) (lf 13221666949)) (node (lf 12148121765) (lf 136347495432220) (lf 12148121765) (lf 12148121765)) (node (lf 1892567) (lf 9150593979034708475980) (lf 1892567) (lf 1892567)) (node (lf 61029808365607) (lf 828755799051681800) (lf 61029808365607) (lf 61029808365607))) (node (node (lf 10805715085) (lf 3285391) (lf 10805715085) (lf 10805715085)) (node (lf 3288703013) (lf 918828887084367916) (lf 3288703013) (lf 3288703013)) (node (lf 1827023) (lf 8855464095949909688410) (lf 1827023) (lf 1827023)) (node (lf 110621361578709332567834670) (lf 7010438369321756573716) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 118208171532435) (lf 83571339657240) (lf 118208171532435) (lf 118208171532435)) (node (lf 12282388627) (lf 8634031088580233429044) (lf 12282388627) (lf 12282388627)) (node (lf 103367511432038939215151126) (lf 1103478675661520916) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 8523800679) (lf 792718203792261146) (lf 8523800679) (lf 8523800679))) (node (node (lf 6375596055) (lf 8855446045267516456984) (lf 6375596055) (lf 6375596055)) (node (lf 532509) (lf 9150666024534118629430) (lf 532509) (lf 532509)) (node (lf 123710025195735) (lf 1103486374122078256) (lf 123710025195735) (lf 123710025195735)) (node (lf 3244303) (lf 999890383050309670) (lf 3244303) (lf 3244303)))) (node (node (node (lf 1253513) (lf 3342673) (lf 1253513) (lf 1253513)) (node (lf 10847144912192639614982) (lf 1117009263874179100) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 120410416455883) (lf 8265123246295321624660) (lf 120410416455883) (lf 120410416455883)) (node (lf 1621357445551800420) (lf 1071931485487693832) (lf 1621357445551800420) (lf 1621357445551800420))) (node (node (lf 12013707411) (lf 3449251) (lf 12013707411) (lf 12013707411)) (node (lf 3288719403) (lf 9150539918246993887276) (lf 3288719403) (lf 3288719403)) (node (lf 16174948559) (lf 1117015861346893920) (lf 16174948559) (lf 16174948559)) (node (lf 1076488969238724782) (lf 999900282278887444) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 48930482233365) (lf 8486313005409049673752) (lf 48930482233365) (lf 48930482233365)) (node (lf 1098979476296204436) (lf 8486511179185817124916) (lf 1098979476296204436) (lf 1098979476296204436)) (node (lf 53332287348761) (lf 1103496267982045206) (lf 53332287348761) (lf 53332287348761)) (node (lf 206716307161176) (lf 792721502327144480) (lf 206716307161176) (lf 206716307161176))) (node (node (lf 53330676293663) (lf 1116976278928293912) (lf 53330676293663) (lf 53330676293663)) (node (lf 105015575691422) (lf 1053958868151468096) (lf 105015575691422) (lf 105015575691422)) (node (lf 53332689952801) (lf 134702925807678) (lf 53332689952801) (lf 53332689952801)) (node (lf 3408153) (lf 8781505959779352690736) (lf 3408153) (lf 3408153))))) (node (node (node (node (lf 548883) (lf 3309863) (lf 999910180299456586) (lf 548883)) (node (lf 1335331) (lf 981883680853491740) (lf 1335331) (lf 1335331)) (node (lf 55531042086981) (lf 1080987063388209216) (lf 55531042086981) (lf 55531042086981)) (node (lf 7181492323) (lf 828739306377019400) (lf 7181492323) (lf 7181492323))) (node (node (lf 253969) (lf 3244383) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 123153758814236) (lf 12416589961) (lf 12416589961)) (node (lf 1495239061920055308) (lf 1117009264277127252) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 1071986469458493610) (lf 7674521151578461880332) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 99516071190675) (lf 125351036682251) (lf 99516071190675) (lf 99516071190675)) (node (lf 1450033) (lf 1116987274044571692) (lf 1450033) (lf 1450033)) (node (lf 14295916739) (lf 1103469878763061256) (lf 14295916739) (lf 14295916739)) (node (lf 1153054011731607728) (lf 738672809240461334) (lf 1153054011731607728) (lf 1153054011731607728))) (node (node (lf 828750302635262088) (lf 83571339952152) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 135802505322647) (lf 1053942375476887606) (lf 135802505322647) (lf 135802505322647)) (node (lf 122610245001371) (lf 1103503965234642976) (lf 122610245001371) (lf 122610245001371)) (node (lf 17249018097) (lf 87967910264864) (lf 17249018097) (lf 17249018097)))) (node (node (node (lf 2483134469) (lf 3359031) (lf 999903577189843006) (lf 2483134469)) (node (lf 55528894341157) (lf 1080963973643681820) (lf 55528894341157) (lf 55528894341157)) (node (lf 14295801989) (lf 131949851967552) (lf 14295801989) (lf 14295801989)) (node (lf 1603338648727339044) (lf 693629115311538184) (lf 1603338648727339044) (lf 1603338648727339044))) (node (node (lf 1187857) (lf 3424615) (lf 1187857) (lf 1187857)) (node (lf 15772000427) (lf 6715425585324827770924) (lf 15772000427) (lf 15772000427)) (node (lf 6376005711) (lf 8634112172065223917654) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929871) (lf 101164465848332) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 47832447000599) (lf 819738698689249304) (lf 47832447000599) (lf 47832447000599)) (node (lf 16174686353) (lf 1053941275965259828) (lf 16174686353) (lf 16174686353)) (node (lf 1531272257522401300) (lf 1103469879031496716) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 1859763) (lf 7674755344256643710998) (lf 1859763) (lf 1859763))) (node (node (lf 2214830101) (lf 8486466127796380549144) (lf 2214830101) (lf 2214830101)) (node (lf 1116994424628740248) (lf 9150566945342316298294) (lf 1116994424628740248) (lf 1116994424628740248)) (node (lf 69825498701915) (lf 1103492970520854566) (lf 69825498701915) (lf 69825498701915)) (node (lf 3211529) (lf 828755801064947750) (lf 3211529) (lf 3211529)))) (node (node (node (lf 319495) (lf 3162443) (lf 130849266532440) (lf 319495)) (node (lf 15369412773) (lf 1026932871938015260) (lf 15369412773) (lf 15369412773)) (node (lf 1613961) (lf 8855473095452583051340) (lf 1613961) (lf 1613961)) (node (lf 16040911075) (lf 855785093397463048) (lf 16040911075) (lf 16040911075))) (node (node (lf 11879456905) (lf 3408241) (lf 11879456905) (lf 11879456905)) (node (lf 97318390292645) (lf 1008900880973955116) (lf 97318390292645) (lf 97318390292645)) (node (lf 53331750412365) (lf 1035947769519194202) (lf 53331750412365) (lf 53331750412365)) (node (lf 132507192090855) (lf 7010483405318030360596) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 963857191877664914) (lf 7895981166252251250712) (lf 963857191877664914) (lf 963857191877664914)) (node (lf 3557187621) (lf 8043744285419708792884) (lf 3557187621) (lf 3557187621)) (node (lf 14967038163) (lf 1103496267847827476) (lf 14967038163) (lf 14967038163)) (node (lf 7986798647) (lf 909811793030365210) (lf 7986798647) (lf 7986798647))) (node (node (lf 12819112095) (lf 8634103130781108699160) (lf 12819112095) (lf 12819112095)) (node (lf 1564735) (lf 963882476215304256) (lf 1564735) (lf 1564735)) (node (lf 123710025162911) (lf 134701986283568) (lf 123710025162911) (lf 123710025162911)) (node (lf 3178773) (lf 936849888971980842) (lf 3178773) (lf 3178773)))) (node (node (node (lf 614411) (lf 3490133) (lf 614411) (lf 614411)) (node (lf 12282290339) (lf 1026938369496236060) (lf 12282290339) (lf 12282290339)) (node (lf 129207314784459) (lf 8855446078252865290324) (lf 129207314784459) (lf 129207314784459)) (node (lf 1925227) (lf 6051198665889813790732) (lf 1925227) (lf 1925227))) (node (node (lf 14161207443) (lf 3187075) (lf 14161207443) (lf 14161207443)) (node (lf 3154468903) (lf 8486466138791496826924) (lf 3154468903) (lf 3154468903)) (node (lf 132506252353741) (lf 8855491123045232099428) (lf 132506252353741) (lf 132506252353741)) (node (lf 62129856716849) (lf 7674755343157132083220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 10330573011789929414664) (lf 810731504266543128) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 11437512784544503578662) (lf 8486529193584326639668) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 66526426865689) (lf 1103512760656707606) (lf 66526426865689) (lf 66526426865689)) (node (lf 1153058410315284664) (lf 936849888300892192) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 53330676293661) (lf 918828887084204060) (lf 53330676293661) (lf 53330676293661)) (node (lf 4362477601) (lf 981902372551442496) (lf 4362477601) (lf 4362477601)) (node (lf 1585320401054597152) (lf 1103503967650562116) (lf 1585320401054597152) (lf 1585320401054597152)) (node (lf 3195163) (lf 999895880608448560) (lf 3195163) (lf 3195163))))) (node (node (node (node (lf 1335429) (lf 3244331) (lf 114361558171728) (lf 1335429)) (node (lf 3422904355) (lf 1053941275965161500) (lf 3422904355) (lf 3422904355)) (node (lf 11953940561512599404548) (lf 1053967664244621376) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15369789635) (lf 828743704423596040) (lf 15369789635) (lf 15369789635))) (node (node (lf 647179) (lf 3375457) (lf 647179) (lf 647179)) (node (lf 101166211170440) (lf 1117018059967332380) (lf 101166211170440) (lf 101166211170440)) (node (lf 114912724082829) (lf 8855419057754612645974) (lf 114912724082829) (lf 114912724082829)) (node (lf 15906726117) (lf 738667310608580620) (lf 15906726117) (lf 15906726117))) (node (node (lf 117108257235077) (lf 98960341893131) (lf 117108257235077) (lf 117108257235077)) (node (lf 62125695672337) (lf 8412535051706494795828) (lf 62125695672337) (lf 62125695672337)) (node (lf 14430134419) (lf 1103478674856214536) (lf 14430134419) (lf 14430134419)) (node (lf 811091) (lf 792716004769005590) (lf 811091) (lf 811091))) (node (node (lf 10404368998033136959498) (lf 9150503878454858579992) (lf 10404368998033136959498) (lf 10404368998033136959498)) (node (lf 9076653869361651925142) (lf 9150503894947532996662) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 999920078253801626) (lf 1103478676735262756) (lf 999920078253801626) (lf 999920078253801626)) (node (lf 3162371) (lf 828753601907441700) (lf 3162371) (lf 3162371)))) (node (node (node (lf 4630814725) (lf 3162431) (lf 107759119564868) (lf 4630814725)) (node (lf 10773348927598900822020) (lf 116553870213148) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 125907840311429) (lf 8486457149184428113996) (lf 125907840311429) (lf 125907840311429)) (node (lf 125909316706469) (lf 7010483398720960593928) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 5435957261) (lf 3342697) (lf 5435957261) (lf 5435957261)) (node (lf 1053937981860438178) (lf 8412526040109193527340) (lf 1053937981860438178) (lf 1053937981860438178)) (node (lf 7449862223) (lf 1053959969005453398) (lf 7449862223) (lf 7449862223)) (node (lf 62129856897071) (lf 936825694213242892) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 84023517546408279848181766) (lf 963853888912588824) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 3691405347) (lf 7822338320538517733428) (lf 3691405347) (lf 3691405347)) (node (lf 1098999269653364884) (lf 134702523580428) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 2007269) (lf 999881586957287446) (lf 2007269) (lf 2007269))) (node (node (lf 2214846491) (lf 963853891597418520) (lf 2214846491) (lf 2214846491)) (node (lf 12013887643) (lf 8486529194683838267446) (lf 12013887643) (lf 12013887643)) (node (lf 69825498701855) (lf 134701315325990) (lf 69825498701855) (lf 69825498701855)) (node (lf 3326217) (lf 882806693175001126) (lf 3326217) (lf 3326217)))) (node (node (node (lf 1188959098322862084) (lf 3391821) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 125905692565637) (lf 1117004865827602460) (lf 125905692565637) (lf 125905692565637)) (node (lf 1663051) (lf 8043744303011894837332) (lf 1663051) (lf 1663051)) (node (lf 135805726941351) (lf 101164197412872) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 14027202705) (lf 3359091) (lf 14027202705) (lf 14027202705)) (node (lf 130304007577741) (lf 1080958476085624876) (lf 130304007577741) (lf 130304007577741)) (node (lf 12396644407632502292496) (lf 8855464099248444571744) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 132507192058031) (lf 738671708655091732) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 1253401) (lf 774702707247513624) (lf 1253401) (lf 1253401)) (node (lf 101716973740197) (lf 8855401024664405458996) (lf 101716973740197) (lf 101716973740197)) (node (lf 14967038103) (lf 1103512760522489876) (lf 14967038103) (lf 14967038103)) (node (lf 16712130743) (lf 738678305724858400) (lf 16712130743) (lf 16712130743))) (node (node (lf 14966579355) (lf 8634112137980363456536) (lf 14966579355) (lf 14966579355)) (node (lf 69823350956063) (lf 1080976068271767616) (lf 69823350956063) (lf 69823350956063)) (node (lf 8265145767599913156766) (lf 134702926594110) (lf 8265145767599913156766) (lf 8265145767599913156766)) (node (lf 3326229) (lf 909820589123387434) (lf 3326229) (lf 3326229)))) (node (node (node (lf 81000833945388945089052676) (lf 3490135) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 15503646887) (lf 1117010363385823260) (lf 15503646887) (lf 15503646887)) (node (lf 981897982156300482) (lf 8634103163766457532500) (lf 981897982156300482) (lf 981897982156300482)) (node (lf 1630363545428901930) (lf 828743704692031500) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 7449468967) (lf 8855419034664868462636) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 1117018060370149476) (lf 16174948497) (lf 16174948497)) (node (lf 1657386792661942320) (lf 8781587009179482718228) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 101715094462613) (lf 8264961083723387158552) (lf 101715094462613) (lf 101715094462613)) (node (lf 101717107957927) (lf 8855473082258443518004) (lf 101717107957927) (lf 101717107957927)) (node (lf 12691900407449987498008) (lf 1103489671180615706) (lf 12691900407449987498008) (lf 12691900407449987498008)) (node (lf 2105589) (lf 1071957877122252832) (lf 2105589) (lf 2105589))) (node (node (lf 87045020344130017658339344) (lf 1008900880973791260) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (node (lf 1614019) (lf 1053959967663112256) (lf 1614019) (lf 1614019)) (node (lf 123710025113761) (lf 134703731245130) (lf 123710025113761) (lf 123710025113761)) (node (lf 3178785) (lf 882809992917844030) (lf 3178785) (lf 3178785)))))) (node (node (node (node (node (lf 155653) (lf 3195173) (lf 909834889216999492) (lf 155653)) (node (lf 123705863905425) (lf 1116987273641295900) (lf 123705863905425) (lf 123705863905425)) (node (lf 1728707) (lf 1035947767908483136) (lf 1728707) (lf 1728707)) (node (lf 1013431976714698912) (lf 134705073340504) (lf 1013431976714698912) (lf 1013431976714698912))) (node (node (lf 112711552868493) (lf 3342681) (lf 112711552868493) (lf 112711552868493)) (node (lf 11208532105) (lf 1053962166686400540) (lf 11208532105) (lf 11208532105)) (node (lf 44535388921925) (lf 8855473099850629562452) (lf 44535388921925) (lf 44535388921925)) (node (lf 130307900137643) (lf 666609716570521612) (lf 130307900137643) (lf 130307900137643))) (node (node (lf 46731190542357) (lf 3539327) (lf 46731190542357) (lf 46731190542357)) (node (lf 16040468655) (lf 8855464070661142249516) (lf 16040468655) (lf 16040468655)) (node (lf 5704933443) (lf 9150666053121420951658) (lf 5704933443) (lf 5704933443)) (node (lf 132507191877809) (lf 828750302432985110) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 101715631349909) (lf 963853888912883736) (lf 101715631349909) (lf 101715631349909)) (node (lf 101717107859607) (lf 918834384642506806) (lf 101717107859607) (lf 101717107859607)) (node (lf 1558297154224275482) (lf 1103478676466827296) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 1941725) (lf 7674755349754201849888) (lf 1941725) (lf 1941725)))) (node (node (node (lf 106663500726404) (lf 3244337) (lf 122058139566174) (lf 106663500726404)) (node (lf 11476983971) (lf 918834384642424860) (lf 11476983971) (lf 11476983971)) (node (lf 15369543875) (lf 1080990361923141696) (lf 15369543875) (lf 15369543875)) (node (lf 15772442819) (lf 6051207670890045292552) (lf 15772442819) (lf 15772442819))) (node (node (lf 1302673) (lf 3375461) (lf 1302673) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 126452293746716) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8117504253868195217548) (lf 8855446079352376918102) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 16175177901) (lf 792710507210866700) (lf 16175177901) (lf 16175177901))) (node (node (lf 954862087250813074) (lf 128649974513675) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11216124835161333661712) (lf 918833285130879028) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 48933972369477) (lf 1103496267042521096) (lf 48933972369477) (lf 48933972369477)) (node (lf 2007267) (lf 101165136936982) (lf 2007267) (lf 2007267))) (node (node (lf 18143888236565) (lf 8634031073187070640152) (lf 18143888236565) (lf 18143888236565)) (node (lf 101717107974297) (lf 9150539923744552026166) (lf 101717107974297) (lf 101717107974297)) (node (lf 14832853197) (lf 134701180977188) (lf 14832853197) (lf 14832853197)) (node (lf 3318163) (lf 8781505953182282924068) (lf 3318163) (lf 3318163)))) (node (node (node (lf 11074117765) (lf 3506497) (lf 1071967769371279434) (lf 11074117765)) (node (lf 99517413499043) (lf 126450682822684) (lf 99517413499043) (lf 99517413499043)) (node (lf 1892547) (lf 9150548943038434689100) (lf 1892547) (lf 1892547)) (node (lf 1099008066820014244) (lf 738665111585325064) (lf 1099008066820014244) (lf 1099008066820014244))) (node (node (lf 5436088337) (lf 3506539) (lf 5436088337) (lf 5436088337)) (node (lf 3020251173) (lf 810742499382820908) (lf 3020251173) (lf 3020251173)) (node (lf 1695947) (lf 8486511200076538052698) (lf 1695947) (lf 1695947)) (node (lf 69826438324303) (lf 1071933684510949388) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 118208171548823) (lf 1053925882802176024) (lf 118208171548823) (lf 118208171548823)) (node (lf 12148170899) (lf 8265096207105371308084) (lf 12148170899) (lf 12148170899)) (node (lf 52232775720983) (lf 1103469879568367636) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 828753601236353050) (lf 8121147495) (lf 8121147495))) (node (node (lf 4228112411) (lf 8412724187497681911832) (lf 4228112411) (lf 4228112411)) (node (lf 104465551409306) (lf 9150620988537844842550) (lf 104465551409306) (lf 104465551409306)) (node (lf 105784551419033653416149022) (lf 134701583761450) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (node (lf 3326221) (lf 101166210678822) (lf 3326221) (lf 3326221)))) (node (node (node (lf 10268844169) (lf 3244369) (lf 10268844169) (lf 10268844169)) (node (lf 56628540203047) (lf 1035944469373550620) (lf 56628540203047) (lf 56628540203047)) (node (lf 99739700883462732043010058) (lf 8855401042256591503444) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 66527500755045) (lf 936823496263729160) (lf 66527500755045) (lf 66527500755045))) (node (node (lf 1812127763) (lf 3375481) (lf 1812127763) (lf 1812127763)) (node (lf 1062944631225090188) (lf 8486457131592242069548) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 123709085573325) (lf 1035951068054077536) (lf 123709085573325) (lf 123709085573325)) (node (lf 8855513644349823500462) (lf 792714904183635988) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 48930482233367) (lf 8043591147639215128600) (lf 48930482233367) (lf 48930482233367)) (node (lf 1098979476296319124) (lf 8855419039062914973748) (lf 1098979476296319124) (lf 1098979476296319124)) (node (lf 66526426882133) (lf 134702523662358) (lf 66526426882133) (lf 66526426882133)) (node (lf 2039929) (lf 765699903489130528) (lf 2039929) (lf 2039929))) (node (node (lf 18144022470681) (lf 9150638986443679940632) (lf 18144022470681) (lf 18144022470681)) (node (lf 11732696719070564040734) (lf 1008922871206674496) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1843297) (lf 16443179112) (lf 1843297) (lf 1843297)) (node (lf 3293463) (lf 101166881636400) (lf 3293463) (lf 3293463))))) (node (node (node (node (lf 155659) (lf 3211559) (lf 1071964475802632260) (lf 155659)) (node (lf 123156108132496) (lf 918833285130780700) (lf 123156108132496) (lf 123156108132496)) (node (lf 1613893) (lf 1026943867054456896) (lf 1613893) (lf 1613893)) (node (lf 1859683) (lf 1103512765488545886) (lf 1859683) (lf 1859683))) (node (node (lf 918828891648401540) (lf 3473755) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 12416589989) (lf 1053965465221333020) (lf 12416589989) (lf 12416589989)) (node (lf 1495239061920104516) (lf 1053958869493825620) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 129207851638955) (lf 828744804203675660) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 83417800140907063963435012) (lf 4295196679) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12819226791) (lf 8855491092258906521644) (lf 12819226791) (lf 12819226791)) (node (lf 6107586579) (lf 1103463281693196296) (lf 6107586579) (lf 6107586579)) (node (lf 1153054011731837104) (lf 8781370837496880168982) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 828750302635278484) (lf 1053925882802470936) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 100617327796375) (lf 1008906378532094006) (lf 100617327796375) (lf 100617327796375)) (node (lf 121510733373595) (lf 1103492970118201376) (lf 121510733373595) (lf 121510733373595)) (node (lf 1720444884563640382) (lf 936836690403262496) (lf 1720444884563640382) (lf 1720444884563640382)))) (node (node (node (lf 2483101701) (lf 3375413) (lf 909831584239665214) (lf 2483101701)) (node (lf 15235113123) (lf 1026920777309929500) (lf 15235113123) (lf 15235113123)) (node (lf 15369609413) (lf 1117021358502264896) (lf 15369609413) (lf 15369609413)) (node (lf 55531981545509) (lf 675614716802023432) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 1695903) (lf 3506533) (lf 1695903) (lf 1695903)) (node (lf 129204361732267) (lf 1117024657037197340) (lf 129204361732267) (lf 129204361732267)) (node (lf 8707854109071898083468) (lf 8855464093750886432854) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 1957999) (lf 936849886958714892) (lf 1957999) (lf 1957999))) (node (node (lf 1237015) (lf 1117024657037197319) (lf 1237015) (lf 1237015)) (node (lf 11879686289) (lf 1008905279020466228) (lf 11879686289) (lf 11879686289)) (node (lf 1531272257522516036) (lf 1103512759717183496) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 2023635) (lf 7453367393773962166294) (lf 2023635) (lf 2023635))) (node (node (lf 1946378261) (lf 8043744270026546003992) (lf 1946378261) (lf 1946378261)) (node (lf 12416622745) (lf 8855401025763917086774) (lf 12416622745) (lf 12416622745)) (node (lf 1008927827197329612) (lf 134702523793446) (lf 1008927827197329612) (lf 1008927827197329612)) (node (lf 3547567) (lf 90166933520420) (lf 3547567) (lf 3547567)))) (node (node (node (lf 13221798021) (lf 3227973) (lf 999913473465630800) (lf 13221798021)) (node (lf 11611185285) (lf 8456241180) (lf 11611185285) (lf 11611185285)) (node (lf 15503909071) (lf 8486529206778466173004) (lf 15503909071) (lf 15503909071)) (node (lf 13208400242012188368994) (lf 7674638242969750470664) (lf 13208400242012188368994) (lf 13208400242012188368994))) (node (node (lf 11879456909) (lf 3309935) (lf 11879456909) (lf 11879456909)) (node (lf 26941055082509) (lf 954857684640202796) (lf 26941055082509) (lf 26941055082509)) (node (lf 1958095) (lf 9150612001129799385178) (lf 1958095) (lf 1958095)) (node (lf 110620845065368920025317422) (lf 675621313871790100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 118209782145171) (lf 6641602569237720039448) (lf 118209782145171) (lf 118209782145171)) (node (lf 1466531) (lf 8855392017465150701620) (lf 1466531) (lf 1466531)) (node (lf 12618104419557713788950) (lf 134702523645972) (lf 12618104419557713788950) (lf 12618104419557713788950)) (node (lf 8523800663) (lf 936849887898239002) (lf 8523800663) (lf 8523800663))) (node (node (lf 6375858207) (lf 9150593950447406153752) (lf 6375858207) (lf 6375858207)) (node (lf 434221) (lf 1080963974583681078) (lf 434221) (lf 434221)) (node (lf 123710025195727) (lf 1103489672657010736) (lf 123710025195727) (lf 123710025195727)) (node (lf 3260687) (lf 91266445148198) (lf 3260687) (lf 3260687)))) (node (node (node (lf 106507) (lf 3375445) (lf 106507) (lf 106507)) (node (lf 10847144912193109417990) (lf 116556688949276) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 129206509478091) (lf 8412724220483030745172) (lf 129206509478091) (lf 129206509478091)) (node (lf 1621361843598311524) (lf 5534689831825006821388) (lf 1621361843598311524) (lf 1621361843598311524))) (node (node (lf 14161191059) (lf 3473785) (lf 14161191059) (lf 14161191059)) (node (lf 3288719399) (lf 954857687458938924) (lf 3288719399) (lf 3288719399)) (node (lf 15101206733) (lf 8855473108646722584676) (lf 15101206733) (lf 15101206733)) (node (lf 1974385) (lf 101165002719252) (lf 1974385) (lf 1974385))) (node (node (lf 48929945329673) (lf 8633886957998994522136) (lf 48929945329673) (lf 48929945329673)) (node (lf 1499191) (lf 8855446060660679245876) (lf 1499191) (lf 1499191)) (node (lf 66526426882073) (lf 134700241453078) (lf 66526426882073) (lf 66526426882073)) (node (lf 206716307046488) (lf 8781442900588476366880) (lf 206716307046488) (lf 206716307046488))) (node (node (lf 18143888220177) (lf 810742494416699420) (lf 18143888220177) (lf 18143888220177)) (node (lf 4362592305) (lf 1080980466318344256) (lf 4362592305) (lf 4362592305)) (node (lf 53332287299617) (lf 1103503967247908926) (lf 53332287299617) (lf 53332287299617)) (node (lf 3490073) (lf 909823887658270768) (lf 3490073) (lf 3490073))))) (node (node (node (node (lf 548899) (lf 3326247) (lf 111063023288394) (lf 548899)) (node (lf 2617548835) (lf 1008905279020367900) (lf 2617548835) (lf 2617548835)) (node (lf 55530505150469) (lf 1117015860944044096) (lf 55530505150469) (lf 55530505150469)) (node (lf 7181459523) (lf 630578720528236552) (lf 7181459523) (lf 7181459523))) (node (node (lf 385041) (lf 3277151) (lf 385041) (lf 385041)) (node (lf 828759099600830600) (lf 1035953265466703900) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 114912724082885) (lf 8265123247394833252438) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 675616915825278988) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 117108257235091) (lf 126450682527755) (lf 117108257235091) (lf 117108257235091)) (node (lf 35737416622125) (lf 819754092523339828) (lf 35737416622125) (lf 35737416622125)) (node (lf 14295916691) (lf 1103472077786349576) (lf 14295916691) (lf 14295916691)) (node (lf 1153054011597390000) (lf 828753600967917590) (lf 1153054011597390000) (lf 1153054011597390000))) (node (node (lf 1269787) (lf 7822338305145354944536) (lf 1269787) (lf 1269787)) (node (lf 135801968320663) (lf 1080963973643763766) (lf 135801968320663) (lf 135801968320663)) (node (lf 120410684874907) (lf 134700912672800) (lf 120410684874907) (lf 120410684874907)) (node (lf 17249018081) (lf 1071944679627096096) (lf 17249018081) (lf 17249018081)))) (node (node (node (lf 4630618117) (lf 3408183) (lf 104460584681534) (lf 4630618117)) (node (lf 10773132750418740527108) (lf 1116992771199516700) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 15369543813) (lf 136347898544192) (lf 15369543813) (lf 15369543813)) (node (lf 13134550210374361710628) (lf 6051252706886319079432) (lf 13134550210374361710628) (lf 13134550210374361710628))) (node (node (lf 1140957193) (lf 3457383) (lf 1140957193) (lf 1140957193)) (node (lf 11745452195) (lf 810742495222071340) (lf 11745452195) (lf 11745452195)) (node (lf 7449747535) (lf 9150621006130030886998) (lf 7449747535) (lf 7449747535)) (node (lf 62129856929839) (lf 855760900920426508) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 84022336846697872777953286) (lf 83567178907672) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1080961229026328720) (lf 1080962874132135988) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 117112149942421) (lf 1103472078054785036) (lf 117112149942421) (lf 117112149942421)) (node (lf 1728691) (lf 909809594007109654) (lf 1728691) (lf 1728691))) (node (node (lf 2214830093) (lf 8634040080386325397528) (lf 2214830093) (lf 2214830093)) (node (lf 12819259563) (lf 8412724203990356328502) (lf 12819259563) (lf 12819259563)) (node (lf 69825498701911) (lf 1103496269055787046) (lf 69825498701911) (lf 69825498701911)) (node (lf 3227913) (lf 765703202024013862) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1122313) (lf 3195211) (lf 1071978764487688286) (lf 1122313)) (node (lf 15369281669) (lf 1035940071326973980) (lf 15369281669) (lf 15369281669)) (node (lf 1712265) (lf 9150621000632472748108) (lf 1712265) (lf 1712265)) (node (lf 131407143526567) (lf 936849886690279432) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 14026940553) (lf 3441009) (lf 14026940553) (lf 14026940553)) (node (lf 97318390292621) (lf 1026915279751872556) (lf 97318390292621) (lf 97318390292621)) (node (lf 62128917192783) (lf 1080983765792981082) (lf 62128917192783) (lf 62128917192783)) (node (lf 132507192090831) (lf 720657310145576980) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 963870386017198226) (lf 8043555118842196099096) (lf 963870386017198226) (lf 963870386017198226)) (node (lf 29140480991253) (lf 8265105214304626065460) (lf 29140480991253) (lf 29140480991253)) (node (lf 122609976631447) (lf 134700107235348) (lf 122609976631447) (lf 122609976631447)) (node (lf 7986667575) (lf 936833390794637338) (lf 7986667575) (lf 7986667575))) (node (node (lf 14966595743) (lf 8855464059666025971736) (lf 14966595743) (lf 14966595743)) (node (lf 35738356211759) (lf 1026932871938015296) (lf 35738356211759) (lf 35738356211759)) (node (lf 122610245099727) (lf 1103503966308384816) (lf 122610245099727) (lf 122610245099727)) (node (lf 3195157) (lf 101166478983210) (lf 3195157) (lf 3195157)))) (node (node (node (lf 1155085) (lf 3539285) (lf 1155085) (lf 1155085)) (node (lf 15503515811) (lf 1035945568885194780) (lf 15503515811) (lf 15503515811)) (node (lf 129206509461699) (lf 9150593983432754987092) (lf 129206509461699) (lf 129206509461699)) (node (lf 61030076604459) (lf 6124985642184786214924) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 12013756563) (lf 3219847) (lf 12013756563) (lf 12013756563)) (node (lf 4228243499) (lf 8634040091381441675308) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 9150639028225121796196) (lf 132505178579089) (lf 132505178579089)) (node (lf 62129454063665) (lf 909808494495481876) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 10330573015638421438472) (lf 819738699360550936) (lf 10330573015638421438472) (lf 10330573015638421438472)) (node (lf 11437512784544503578646) (lf 8855464075059188760628) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 66526963769369) (lf 1103469879971020826) (lf 66526963769369) (lf 66526963769369)) (node (lf 1153058410315284664) (lf 101165807894560) (lf 1153058410315284664) (lf 1153058410315284664))) (node (node (lf 35736342700049) (lf 954857684640038940) (lf 35736342700049) (lf 35736342700049)) (node (lf 1441187619047604256) (lf 1008923970718318656) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 123710025212113) (lf 134703328591940) (lf 123710025212113) (lf 123710025212113)) (node (lf 3244315) (lf 96764003287088) (lf 3244315) (lf 3244315))))) (node (node (node (node (lf 1597573) (lf 3260715) (lf 1071971072872398928) (lf 1597573)) (node (lf 11208532131) (lf 1080962874132037660) (lf 11208532131) (lf 11208532131)) (node (lf 11953940565910645915652) (lf 1080989262411497536) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 15369789603) (lf 7010429355525432049672) (lf 15369789603) (lf 15369789603))) (node (node (lf 385055) (lf 3408225) (lf 385055) (lf 385055)) (node (lf 101166882275464) (lf 125352782102556) (lf 101166882275464) (lf 101166882275464)) (node (lf 112713566560397) (lf 9150566962934502342742) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726093) (lf 828753600296828940) (lf 15906726093) (lf 15906726093))) (node (node (lf 117110136316053) (lf 123151745286151) (lf 117110136316053) (lf 117110136316053)) (node (lf 11215908654132681342992) (lf 8486322028001467220020) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 14698569923) (lf 134702523547656) (lf 14698569923) (lf 14698569923)) (node (lf 811059) (lf 855785094336987158) (lf 811059) (lf 811059))) (node (node (lf 10671579283) (lf 7896161310237346398232) (lf 10671579283) (lf 10671579283)) (node (lf 9076626847213796245654) (lf 7896161326730020814902) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 990912328639266970) (lf 134702523777060) (lf 990912328639266970) (lf 990912328639266970)) (node (lf 3195139) (lf 765702102512386084) (lf 3195139) (lf 3195139)))) (node (node (node (lf 9463472261) (lf 3244351) (lf 1071964470836396100) (lf 9463472261)) (node (lf 10773348927599370608644) (lf 117653516058652) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 125908377182341) (lf 9150539935839179931724) (lf 125908377182341) (lf 125908377182341)) (node (lf 1099008066820260036) (lf 720650713075810312) (lf 1099008066820260036) (lf 1099008066820260036))) (node (node (lf 2214731785) (lf 3359083) (lf 2214731785) (lf 2214731785)) (node (lf 1417261) (lf 8486313016404165951532) (lf 1417261) (lf 1417261)) (node (lf 14027448523) (lf 9150666042126304673878) (lf 14027448523) (lf 14027448523)) (node (lf 69826572574767) (lf 8781587004781436207116) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 84023517546408279781031942) (lf 981868287690506264) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 3691405331) (lf 7896125296833490157620) (lf 3691405331) (lf 3691405331)) (node (lf 1098995421161226388) (lf 1103489670241091596) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007253) (lf 82470352125974) (lf 2007253) (lf 2007253))) (node (node (lf 2214846487) (lf 8265123213309972791320) (lf 2214846487) (lf 2214846487)) (node (lf 12752142506) (lf 8855464076158700388406) (lf 12752142506) (lf 12752142506)) (node (lf 52232909938767) (lf 1103512761730449446) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178765) (lf 909828290939273254) (lf 3178765) (lf 3178765)))) (node (node (node (lf 1188963496369373188) (lf 3440973) (lf 1188963496369373188) (lf 1188963496369373188)) (node (lf 125906229436549) (lf 112158642372636) (lf 125906229436549) (lf 125906229436549)) (node (lf 50033081294923) (lf 8265105231896812109908) (lf 50033081294923) (lf 50033081294923)) (node (lf 16040911015) (lf 855758701897170952) (lf 16040911015) (lf 16040911015))) (node (node (lf 7674638256168252833928) (lf 3391859) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 130303739076749) (lf 1116987273641459756) (lf 130303739076749) (lf 130303739076749)) (node (lf 12396716465226540220432) (lf 9150612004428334268512) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 131407411994831) (lf 828753600833699860) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 18143619768341) (lf 6715425574329711493144) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 9150548929844295155764) (lf 101716973740181) (lf 101716973740181)) (node (lf 135804653068439) (lf 1103469879702585366) (lf 135804653068439) (lf 135804653068439)) (node (lf 16577781975) (lf 738678306798600224) (lf 16577781975) (lf 16577781975))) (node (node (lf 12819095703) (lf 8855473066865280729112) (lf 12819095703) (lf 12819095703)) (node (lf 69823216672815) (lf 1117004865827602496) (lf 69823216672815) (lf 69823216672815)) (node (lf 1008928926708973726) (lf 134703329247300) (lf 1008928926708973726) (lf 1008928926708973726)) (node (lf 3162391) (lf 936842186887659562) (lf 3162391) (lf 3162391)))) (node (node (node (lf 81000834017446539126980612) (lf 3178841) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 127005875364007) (lf 117656200593436) (lf 127005875364007) (lf 127005875364007)) (node (lf 1053955576194228418) (lf 8855464092651374805076) (lf 1053955576194228418) (lf 1053955576194228418)) (node (lf 1630361895557480490) (lf 7010429357724455305228) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 15944596496403) (lf 3408255) (lf 15944596496403) (lf 15944596496403)) (node (lf 7449600047) (lf 9150566939844758159404) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966672) (lf 9150639029324633423974) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 1657386792259289136) (lf 81370840498196) (lf 1657386792259289136) (lf 1657386792259289136))) (node (node (lf 88520954929289) (lf 8633895965198249279512) (lf 88520954929289) (lf 88520954929289)) (node (lf 101717107957911) (lf 9150620987438333214772) (lf 101717107957911) (lf 101717107957911)) (node (lf 12691900407449987481624) (lf 134700509888538) (lf 12691900407449987481624) (lf 12691900407449987481624)) (node (lf 2105581) (lf 7674701306558673305632) (lf 2105581) (lf 2105581))) (node (node (lf 87046200935750735069642768) (lf 1026915279751708700) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 13624713411) (lf 1080981565829988416) (lf 13624713411) (lf 13624713411)) (node (lf 141302345490593) (lf 134704133767248) (lf 141302345490593) (lf 141302345490593)) (node (lf 3211553) (lf 936853188446388286) (lf 3211553) (lf 3211553)))))) (node (node (node (node (node (lf 286725) (lf 3227941) (lf 936856486981271620) (lf 286725)) (node (lf 88521290481808) (lf 94566456066076) (lf 88521290481808) (lf 88521290481808)) (node (lf 1859779) (lf 1053962166686400576) (lf 1859779) (lf 1859779)) (node (lf 1153045214564941984) (lf 16442523736) (lf 1153045214564941984) (lf 1153045214564941984))) (node (node (lf 112711552835717) (lf 3359067) (lf 112711552835717) (lf 112711552835717)) (node (lf 12416589991) (lf 1080983764853276700) (lf 12416589991) (lf 12416589991)) (node (lf 44535388921869) (lf 9150621005030519259220) (lf 44535388921869) (lf 44535388921869)) (node (lf 131407411962059) (lf 8191020978444014092300) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 46732801155093) (lf 83567178874887) (lf 46732801155093) (lf 46732801155093)) (node (lf 11745452199) (lf 9150611975841031946284) (lf 11745452199) (lf 11745452199)) (node (lf 5704933395) (lf 1117021358905032810) (lf 5704933395) (lf 5704933395)) (node (lf 132507057660081) (lf 7010483406417541988374) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 101715094446217) (lf 1008889885857677336) (lf 101715094446217) (lf 101715094446217)) (node (lf 135802102669479) (lf 954863182198341686) (lf 135802102669479) (lf 135802102669479)) (node (lf 1558297154224209946) (lf 134702523744288) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 140753864851676) (lf 909815091565248544) (lf 140753864851676) (lf 140753864851676)))) (node (node (node (lf 1089541) (lf 3260721) (lf 1071978769453793374) (lf 1089541)) (node (lf 12013854883) (lf 954863182198259740) (lf 12013854883) (lf 12013854883)) (node (lf 117111747289283) (lf 1117019159478976576) (lf 117111747289283) (lf 117111747289283)) (node (lf 15772442787) (lf 6493929528659879837704) (lf 15772442787) (lf 15772442787))) (node (node (lf 1433745) (lf 3391845) (lf 1433745) (lf 1433745)) (node (lf 10994736874783114616842) (lf 1080992560946429980) (lf 10994736874783114616842) (lf 10994736874783114616842)) (node (lf 8707800064226900869260) (lf 9150593984532266614870) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 15906676941) (lf 8781442889593360089100) (lf 15906676941) (lf 15906676941))) (node (node (lf 7822230218758660702340) (lf 136347495432199) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702701) (lf 954862082686713908) (lf 11879702701) (lf 11879702701)) (node (lf 48933972369429) (lf 134699301928968) (lf 48933972369429) (lf 48933972369429)) (node (lf 2007251) (lf 1071957876451164182) (lf 2007251) (lf 2007251))) (node (node (lf 18143888236557) (lf 8855392002071987912728) (lf 18143888236557) (lf 18143888236557)) (node (lf 12416639129) (lf 8412679167994082541622) (lf 12416639129) (lf 12416639129)) (node (lf 15101305045) (lf 134701181108260) (lf 15101305045) (lf 15101305045)) (node (lf 3449251) (lf 909817290588504100) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221601413) (lf 3547567) (lf 999913472794493008) (lf 13221601413)) (node (lf 125905692565667) (lf 128649974513692) (lf 125905692565667) (lf 125905692565667)) (node (lf 1761487) (lf 8412724216084984234060) (lf 1761487) (lf 1761487)) (node (lf 1892455) (lf 738665112659066888) (lf 1892455) (lf 1892455))) (node (node (lf 5436219409) (lf 3162479) (lf 5436219409) (lf 5436219409)) (node (lf 24741897609229) (lf 819749694476828716) (lf 24741897609229) (lf 24741897609229)) (node (lf 14966972619) (lf 8855446081551400173658) (lf 14966972619) (lf 14966972619)) (node (lf 69826438291535) (lf 5903633724897170210836) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 118209782161559) (lf 1080947480969052184) (lf 118209782161559) (lf 118209782161559)) (node (lf 1499315) (lf 8412670159695316156468) (lf 1499315) (lf 1499315)) (node (lf 52232641470487) (lf 1103472078591655956) (lf 52232641470487) (lf 52232641470487)) (node (lf 8121147479) (lf 765696604954247194) (lf 8121147479) (lf 8121147479))) (node (node (lf 6375596059) (lf 8486511163792654336024) (lf 6375596059) (lf 6375596059)) (node (lf 532533) (lf 1035927978309894198) (lf 532533) (lf 532533)) (node (lf 105785658228184424664121374) (lf 1103512761998884906) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (node (lf 3162383) (lf 1071957877524906022) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10268844169) (lf 3260753) (lf 10268844169) (lf 10268844169)) (node (lf 10846928735012479320070) (lf 1053958868151468060) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 99740291179273090748661770) (lf 9150548947436481200212) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 66528037642343) (lf 74773770731528) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 10134659219) (lf 3408249) (lf 10134659219) (lf 10134659219)) (node (lf 1062946280693858444) (lf 8634031084182186917932) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 132505178595533) (lf 9150666047623862812768) (lf 132505178595533) (lf 132505178595533)) (node (lf 1080995317913600174) (lf 936849887495585812) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 48929945346057) (lf 8264952076524132401176) (lf 48929945346057) (lf 48929945346057)) (node (lf 9002839869819446395028) (lf 981883683269722164) (lf 9002839869819446395028) (lf 9002839869819446395028)) (node (lf 48934106603545) (lf 1103486372377247766) (lf 48934106603545) (lf 48934106603545)) (node (lf 1693419988264484952) (lf 7674638256163890004000) (lf 1693419988264484952) (lf 1693419988264484952))) (node (node (lf 35736342749209) (lf 1053925884144992280) (lf 35736342749209) (lf 35736342749209)) (node (lf 12819292335) (lf 1026937269984591936) (lf 12819292335) (lf 12819292335)) (node (lf 53332690018385) (lf 134706147819630) (lf 53332690018385) (lf 53332690018385)) (node (lf 3326231) (lf 1071957878195994672) (lf 3326231) (lf 3326231))))) (node (node (node (node (lf 286731) (lf 3227943) (lf 936859785516154954) (lf 286731)) (node (lf 1008894837821472912) (lf 954862082686615580) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 55530505150531) (lf 1035951066443415616) (lf 55530505150531) (lf 55530505150531)) (node (lf 6913040483) (lf 134706147213416) (lf 6913040483) (lf 6913040483))) (node (node (lf 112161729937549) (lf 3490139) (lf 112161729937549) (lf 112161729937549)) (node (lf 11879620745) (lf 1080987063388209180) (lf 11879620745) (lf 11879620745)) (node (lf 1495239061920104460) (lf 9150666041026793046100) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 1071986469458690250) (lf 7231799293808627335180) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 83418980732527781374738436) (lf 4295196683) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16040452263) (lf 9150666019036560490540) (lf 16040452263) (lf 16040452263)) (node (lf 14430150867) (lf 1103464381204840456) (lf 14430150867) (lf 14430150867)) (node (lf 1085498367919390896) (lf 828752501456273430) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 828746454143238280) (lf 1080947480969347096) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 105015642742935) (lf 1026920777310011446) (lf 105015642742935) (lf 105015642742935)) (node (lf 122610245066955) (lf 1103496268653133856) (lf 122610245066955) (lf 122610245066955)) (node (lf 1720444884563509310) (lf 8781587015776552484896) (lf 1720444884563509310) (lf 1720444884563509310)))) (node (node (node (lf 4630585349) (lf 3391797) (lf 936853182003937342) (lf 4630585349)) (node (lf 8338730055520019054755) (lf 1035927976698888220) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13758931077) (lf 128651317035072) (lf 13758931077) (lf 13758931077)) (node (lf 57731139018789) (lf 675614717875765256) (lf 57731139018789) (lf 57731139018789))) (node (node (lf 1695919) (lf 3539301) (lf 1695919) (lf 1695919)) (node (lf 11611234467) (lf 131949851967516) (lf 11611234467) (lf 11611234467)) (node (lf 1695823) (lf 9150611998930776129622) (lf 1695823) (lf 1695823)) (node (lf 62129856929895) (lf 101164465717260) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 30238247673875) (lf 774702701744455704) (lf 30238247673875) (lf 30238247673875)) (node (lf 16174686381) (lf 1026919677798383668) (lf 16174686381) (lf 16174686381)) (node (lf 1531272257522515988) (lf 1103463281961631756) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 2023603) (lf 7674728322658879438870) (lf 2023603) (lf 2023603))) (node (node (lf 1946378253) (lf 8265105198911463276568) (lf 1946378253) (lf 1946378253)) (node (lf 16711622837) (lf 9150548930943806783542) (lf 16711622837) (lf 16711622837)) (node (lf 1826911) (lf 1103486373450989606) (lf 1826911) (lf 1826911)) (node (lf 3383707) (lf 1071946878650351652) (lf 3383707) (lf 3383707)))) (node (node (node (lf 73735) (lf 3260741) (lf 122052770775128) (lf 73735)) (node (lf 15369347237) (lf 963882476215304220) (lf 15369347237) (lf 15369347237)) (node (lf 126458200178882) (lf 8855464088253328293964) (lf 126458200178882) (lf 126458200178882)) (node (lf 108203214782563847118798886) (lf 792708307113869320) (lf 108203214782563847118798886) (lf 108203214782563847118798886))) (node (node (lf 14026940557) (lf 3342703) (lf 14026940557) (lf 14026940557)) (node (lf 3288702989) (lf 963864884029161516) (lf 3288702989) (lf 3288702989)) (node (lf 16040845519) (lf 1026940570264436826) (lf 16040845519) (lf 16040845519)) (node (lf 110621361578709332567638062) (lf 675621314945531924) (lf 110621361578709332567638062) (lf 110621361578709332567638062))) (node (node (lf 118209782210711) (lf 774702703086764056) (lf 118209782210711) (lf 118209782210711)) (node (lf 1466515) (lf 9150539922645040398388) (lf 1466515) (lf 1466515)) (node (lf 12618104422856315822102) (lf 1103486372243030036) (lf 12618104422856315822102) (lf 12618104422856315822102)) (node (lf 8523800631) (lf 101165405241370) (lf 8523800631) (lf 8523800631))) (node (node (lf 10805829787) (lf 1008889887871205400) (lf 10805829787) (lf 10805829787)) (node (lf 434205) (lf 1116992771602710582) (lf 434205) (lf 434205)) (node (lf 123710025195679) (lf 1103492971191943216) (lf 123710025195679) (lf 123710025195679)) (node (lf 3293455) (lf 1071947978161979430) (lf 3293455) (lf 3293455)))) (node (node (node (lf 221195) (lf 3391829) (lf 221195) (lf 221195)) (node (lf 88859811120685952352403462) (lf 981902372551442460) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 120410282221763) (lf 8486511196778003169364) (lf 120410282221763) (lf 120410282221763)) (node (lf 1621361844068098150) (lf 5682263784414951669772) (lf 1621361844068098150) (lf 1621361844068098150))) (node (node (lf 10403111059) (lf 3506553) (lf 10403111059) (lf 10403111059)) (node (lf 4228259887) (lf 8265105209906579554348) (lf 4228259887) (lf 4228259887)) (node (lf 16174948557) (lf 9150621013826612281444) (lf 16174948557) (lf 16174948557)) (node (lf 62129856913489) (lf 7674701299961603538964) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 48930482233353) (lf 8855247886883911794712) (lf 48930482233353) (lf 48930482233353)) (node (lf 30239992635415) (lf 9150593965840568942644) (lf 30239992635415) (lf 30239992635415)) (node (lf 66526963769429) (lf 1103503964563554326) (lf 66526963769429) (lf 66526963769429)) (node (lf 141303956299961) (lf 855785095008075808) (lf 141303956299961) (lf 141303956299961))) (node (node (lf 35736342732825) (lf 819749693805658140) (lf 35736342732825) (lf 35736342732825)) (node (lf 4362592289) (lf 1117009263874179136) (lf 4362592289) (lf 4362592289)) (node (lf 1585320401457315920) (lf 134702925938750) (lf 1585320401457315920) (lf 1585320401457315920)) (node (lf 3522841) (lf 936845485422542896) (lf 3522841) (lf 3522841))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162411) (lf 114361558040656) (lf 77978150488493595035746308)) (node (lf 2885984291) (lf 1026919677798285340) (lf 2885984291) (lf 2885984291)) (node (lf 55531042021381) (lf 123153758814272) (lf 55531042021381) (lf 55531042021381)) (node (lf 15504023779) (lf 5534689829625983565832) (lf 15504023779) (lf 15504023779))) (node (node (lf 647185) (lf 3318163) (lf 647185) (lf 647185)) (node (lf 101166882275492) (lf 1053967664244621340) (lf 101166882275492) (lf 101166882275492)) (node (lf 121510062301387) (lf 8412697199984778100822) (lf 121510062301387) (lf 121510062301387)) (node (lf 1071985919098699946) (lf 693631314334793740) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 117110136283283) (lf 128649974218763) (lf 117110136283283) (lf 117110136283283)) (node (lf 62126769446959) (lf 7822239241346715402292) (lf 62126769446959) (lf 62126769446959)) (node (lf 14698602707) (lf 1103473177297993736) (lf 14698602707) (lf 14698602707)) (node (lf 974947) (lf 765694405930991638) (lf 974947) (lf 974947))) (node (node (lf 10404098780955983101962) (lf 8265060162915189489688) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 7010591510958326464662) (lf 1116992771199598646) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 999920078253867210) (lf 1103512761327796256) (lf 999920078253867210) (lf 999920078253867210)) (node (lf 17248952545) (lf 999887085186564128) (lf 17248952545) (lf 17248952545)))) (node (node (node (lf 2483200005) (lf 3424567) (lf 1071961172301512766) (lf 2483200005)) (node (lf 10773348927599370608674) (lf 100064014286876) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 125908377247941) (lf 7896161338824648720460) (lf 125908377247941) (lf 125908377247941)) (node (lf 1603336999258325028) (lf 6125039683181291503624) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 2214731789) (lf 3228009) (lf 2214731789) (lf 2214731789)) (node (lf 15772016811) (lf 7822230229749414133804) (lf 15772016811) (lf 15772016811)) (node (lf 6375989323) (lf 1035945570495938646) (lf 6375989323) (lf 6375989323)) (node (lf 69826572574823) (lf 882782498684698636) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 84023517438318590189256710) (lf 918817891967795224) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466419) (lf 1116991671687970868) (lf 1466419) (lf 1466419)) (node (lf 121510330671253) (lf 1103473177566429196) (lf 121510330671253) (lf 121510330671253)) (node (lf 1108019663920054450) (lf 936831191771381782) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 1946329101) (lf 8855401009271242670104) (lf 1946329101) (lf 1946329101)) (node (lf 12819259547) (lf 8486511180285328752694) (lf 12819259547) (lf 12819259547)) (node (lf 53332690001951) (lf 134701315194918) (lf 53332690001951) (lf 53332690001951)) (node (lf 3260681) (lf 828759099599880230) (lf 3260681) (lf 3260681)))) (node (node (node (lf 9739988966106397196292) (lf 3244363) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 99517413499013) (lf 1053954470104891420) (lf 99517413499013) (lf 99517413499013)) (node (lf 14027366537) (lf 9150666036628746534988) (lf 14027366537) (lf 14027366537)) (node (lf 15504007335) (lf 101164197281800) (lf 15504007335) (lf 15504007335))) (node (node (lf 11879587985) (lf 3457393) (lf 11879587985) (lf 11879587985)) (node (lf 95119232770189) (lf 1035922479140831276) (lf 95119232770189) (lf 95119232770189)) (node (lf 62128917192781) (lf 1117012562812010586) (lf 62128917192781) (lf 62128917192781)) (node (lf 132507192090799) (lf 720657311219318804) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 963870386419859607) (lf 8264916047727113371672) (lf 963870386419859607) (lf 963870386419859607)) (node (lf 3557072917) (lf 8412679166894570913844) (lf 3557072917) (lf 3557072917)) (node (lf 14430134423) (lf 1103503964429336596) (lf 14430134423) (lf 14430134423)) (node (lf 16712130791) (lf 84669375381530) (lf 16712130791) (lf 16712130791))) (node (node (lf 10671579287) (lf 9150611964845915668504) (lf 10671579287) (lf 10671579287)) (node (lf 69823350956087) (lf 1035940071326974016) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099679) (lf 134701986414640) (lf 122610245099679) (lf 122610245099679)) (node (lf 3227925) (lf 999900283755282474) (lf 3227925) (lf 3227925)))) (node (node (node (lf 42334217805837) (lf 3359063) (lf 42334217805837) (lf 42334217805837)) (node (lf 12282355879) (lf 1053959967663112220) (lf 12282355879) (lf 12282355879)) (node (lf 129207314800843) (lf 1008922873220038740) (lf 129207314800843) (lf 129207314800843)) (node (lf 1630363545429098570) (lf 6272559594774731063308) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 14161240211) (lf 3416479) (lf 14161240211) (lf 14161240211)) (node (lf 7449468971) (lf 9150548925446248644652) (lf 7449468971) (lf 7449468971)) (node (lf 16175079633) (lf 9150666049822886068324) (lf 16175079633) (lf 16175079633)) (node (lf 1657386792662138960) (lf 936830092259754004) (lf 1657386792662138960) (lf 1657386792662138960))) (node (node (lf 88520954929301) (lf 7822239225953552613400) (lf 88520954929301) (lf 88520954929301)) (node (lf 11437512780695877238806) (lf 9150611980239078457396) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 12691792317210438565912) (lf 1103478676064174106) (lf 12691792317210438565912) (lf 12691792317210438565912)) (node (lf 136905708437688) (lf 999900283084193824) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 53328528744465) (lf 963864884028997660) (lf 53328528744465) (lf 53328528744465)) (node (lf 1597507) (lf 1026938369496236096) (lf 1597507) (lf 1597507)) (node (lf 123710025212065) (lf 1103512763743715396) (lf 123710025212065) (lf 123710025212065)) (node (lf 3277083) (lf 1071953475720118320) (lf 3277083) (lf 3277083))))) (node (node (node (node (lf 1335443) (lf 3309867) (lf 122058139484248) (lf 1335443)) (node (lf 11476967587) (lf 1116991671687872540) (lf 11476967587) (lf 11476967587)) (node (lf 11953940565911115702276) (lf 1117018059967332416) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 15772475619) (lf 666607517547266056) (lf 15772475619) (lf 15772475619))) (node (node (lf 647199) (lf 3440993) (lf 647199) (lf 647199)) (node (lf 101166882259080) (lf 1053968763756265500) (lf 101166882259080) (lf 101166882259080)) (node (lf 114912724033677) (lf 8412724221582542372950) (lf 114912724033677) (lf 114912724033677)) (node (lf 15906726061) (lf 828755799320117260) (lf 15906726061) (lf 15906726061))) (node (node (lf 117110136283269) (lf 123151745286155) (lf 117110136283269) (lf 117110136283269)) (node (lf 11216124835161333678124) (lf 8855256909476329340980) (lf 11216124835161333678124) (lf 11216124835161333678124)) (node (lf 14698569875) (lf 1103486371437723656) (lf 14698569875) (lf 14698569875)) (node (lf 679987) (lf 936849887629803542) (lf 679987) (lf 679987))) (node (node (lf 14698143899) (lf 8265096191712208519192) (lf 14698143899) (lf 14698143899)) (node (lf 9076653869361651826838) (lf 8265096208204882935862) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 999919527894007962) (lf 1103489671851704356) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3227907) (lf 792723700276658212) (lf 3227907) (lf 3227907)))) (node (node (node (lf 10000343173) (lf 3277119) (lf 936859779073704010) (lf 10000343173)) (node (lf 11611185315) (lf 119852807749660) (lf 11611185315) (lf 11611185315)) (node (lf 8412670172895966150788) (lf 8265105227498765598796) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1099008066820260004) (lf 720650714149552136) (lf 1099008066820260004) (lf 1099008066820260004))) (node (node (lf 3288473609) (lf 3391851) (lf 3288473609) (lf 3288473609)) (node (lf 26941055131685) (lf 8633886968994110799916) (lf 26941055131685) (lf 26941055131685)) (node (lf 1712335) (lf 1080981566769725526) (lf 1712335) (lf 1712335)) (node (lf 69826438324327) (lf 999876089399148556) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 100615582834835) (lf 1008889885857382424) (lf 100615582834835) (lf 100615582834835)) (node (lf 12282405043) (lf 8486421107193269551156) (lf 12282405043) (lf 12282405043)) (node (lf 9003002017000365523092) (lf 134699570364428) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 2007221) (lf 1071939182068957206) (lf 2007221) (lf 2007221))) (node (node (lf 4228128799) (lf 8412697165899917639704) (lf 4228128799) (lf 4228128799)) (node (lf 12752142490) (lf 9150611981338590085174) (lf 12752142490) (lf 12752142490)) (node (lf 69825364451415) (lf 134702523826218) (lf 69825364451415) (lf 69825364451415)) (node (lf 3195149) (lf 936849888703545382) (lf 3195149) (lf 3195149)))) (node (node (node (lf 1188963496839159814) (lf 3490125) (lf 1188963496839159814) (lf 1188963496839159814)) (node (lf 8412526040113556504708) (lf 963886874261880860) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 58829174317131) (lf 8412679184486756958292) (lf 58829174317131) (lf 58829174317131)) (node (lf 16577781927) (lf 855758702970912776) (lf 16577781927) (lf 16577781927))) (node (node (lf 1204243) (lf 3424627) (lf 1204243) (lf 1204243)) (node (lf 792728653582860428) (lf 94566456229932) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 12396716473473078771728) (lf 1026943868799320160) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 131407411994799) (lf 7674593213570546450452) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 13745439023113) (lf 810731500105793560) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 963869284760207412) (lf 99517816152213) (lf 99517816152213)) (node (lf 16577650839) (lf 1103472078725873686) (lf 16577650839) (lf 16577650839)) (node (lf 16577781943) (lf 828753601639006240) (lf 16577781943) (lf 16577781943))) (node (node (lf 14966579351) (lf 9150620972045170425880) (lf 14966579351) (lf 14966579351)) (node (lf 69823216672799) (lf 112158642372672) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008928926708908190) (lf 134704134553680) (lf 1008928926708908190) (lf 1008928926708908190)) (node (lf 3211543) (lf 93465468403754) (lf 3211543) (lf 3211543)))) (node (node (node (lf 81000834017453136398098442) (lf 3211609) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1035927981531652258) (lf 1008926169741606940) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 1053962173398221003) (lf 9150611997831264501844) (lf 1053962173398221003) (lf 1053962173398221003)) (node (lf 131407546245323) (lf 7231790286609372577804) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 46731190509587) (lf 3441023) (lf 46731190509587) (lf 46731190509587)) (node (lf 11879702699) (lf 8855446056262632734764) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 9150666050922397696102) (lf 1728595) (lf 1728595)) (node (lf 132507192107185) (lf 1071938082557329428) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 101715631349911) (lf 9150404799263056248856) (lf 101715631349911) (lf 101715631349911)) (node (lf 105015777091751) (lf 1035926878798266420) (lf 105015777091751) (lf 105015777091751)) (node (lf 1794139) (lf 134700510019610) (lf 1794139) (lf 1794139)) (node (lf 2105565) (lf 855771896036704288) (lf 2105565) (lf 2105565))) (node (node (lf 87046201075363972919820304) (lf 1035922479140667420) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (node (lf 14161584323) (lf 1117010363385823296) (lf 14161584323) (lf 14161584323)) (node (lf 123709890896033) (lf 1103503968455868496) (lf 123709890896033) (lf 123709890896033)) (node (lf 3244321) (lf 104465953390654) (lf 3244321) (lf 3244321)))))))
set_option maxRecDepth 524288 in
private def p43450 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xbcc88e51f581b647c242ac8f510a947ce06b91f185fe02c28f7c0d7040d47b603782f90f8f013c05187c711e61ec402d8007223d47ae19880b0a3d3035c10451e7808e022a8a4c0a3229204da8f2c3010161478e02f916b040147862f284dea3bf0dc489851dd897e02c28edc3ed0645476627880b0a3af00a403e4aa58d5e2a928eac17f040d430e19190c32239474e05187c711e6218426e5179809e45e23e8c7d10145470e02791c2a3a31e241f251cf808e02228e6c04f02c604da8e5c5eb211d47260ad820aa38f1ed443251c58f8e028a8e1c0a30f8e23cc3d8805aa23f447c13451a7a34e028a46ec8f711ba1c828dbc04f236d47063da8824a37f446402f51bd817a46ee027805ea37313b430551b7805a015a8dac163017a0bb489851b38c8e1baa8d8c04f228946be027802f00b146b61f88322a357197437551a98bd6137a898c04f229e225c40982670022001c898514f809e1ee43f2914ea28f451c13651a78f9a20fe465883ea26f028c89b8200a277005c051913b0f39207e44b881e909b238c426515ba2b6028a8d2c7c90145423e05184df211e1f1a8d1c3050e154686015804f017a069402c87d50219467e8b581faa33b013c05a807900b2466e3da87c0a333039409a51978a1216c42c251958b62337a151c0710545464e3f087fea323232c40e513390d6210c3e24b4b819a0b64899496da32225b45a58105143546468c88103020e299a8c8c9a5021625123d1c8970f45463e2818573221d1eae3d58872a31b434c2f8518b8e861da28c4c8fd111323dc44451878fc2206a474c8eb11d11f3e3e780a2a18321ec451890290df23dc4374817902e430418e51858e9a16d43c751838cca41ea8c0c0cb11ad45fe24f808c91f323ec47c91068fab1f5447a87b2a2fb2bf42df8af6a2f7130c0585179800e016a8bbc4cf0bbd455e0649156a2eb029446b517383ba0e040a8517183120344103516f91e6205a8b6c8e3101d45ae3ff87b591c61ed28b4c0510146452409e51679032453419047bf91ea1efa410c8210641459683488a4a2c718cc893c721224e22928a9c07100a608648a982a5101a458647a8818a28f451c407515f80a6454a8aec0cf0111456e3e388f30f794566023808ca2af00f404451558d622a923e5c7cb0145454e10c8268a2a3056c103514f80ae001409a514d91ea208a8a5c4bd016120a641480a28fc3238c3f051498fc2451e47187ca90531f3485c81348f4b1e9441447dd91e61f728a2c0572233028c88c87b0a25b232c3fb480ba25a202a8a1c1c302694506186839ca27f23cc40547f391ea1fca89ec0a30fe644ee47a87c8a2731fec0fe5137a2321fea89ac0e702a144ce02280888fc71f8c4658810a26304d402b912f8fba44b647987b0a2571ff4894c8f50fa9449e47d88daa24b126c23f51238f4a204a890c8fd117f23dc45f511f9026028c3d287cea23b0864133511b863a20860518821223323cc3e348d7808602223d4c7a911ad445e3a1878d20d61d9a88ac4cb0bc541be3a1906ea22713b438548398e7a10ac2d585388f5b1eb441c5111844e08a439b510f8a5e4436439876b0f571eac47747af8f5e23e2885c1f10be144260a3839ca20f1d0c3c7482f91ee20ba882c73f22091ebe3d788e50ed5441619f8364a20702bc2f047738e721e4c3b951018e861daa87fc2230049227e2f88501113e43f6438852ea1f71d3c3c7483391f620ca87cc5ef21ef21bc47b889ca1eb0eb4879c73d068204741b250f182660dd246fc8df0e4121c64758870a1df03dc07a87368fdb1eac3f650ed90da221e47d8886a1d71ce43b847a78f4e20dc1ba50e990da21de47d8876a1cf007c0108628a1cb08b418582baa1c71d542b590e18266152a86fc3070575437639587250f2a1dc286dc78b0dee436647c88fb11a1435e3b390d58bde434e47488eb113d434639d863d0f0a14e2867c74f07ae0dca866c5010a59432e110821f078543261df83c3043e431e18482baa10f156c2a980f886bf0d7c075812098ab100c8434c51898a100c2404c4d989a313e62786630cd23152627cc570cca314a626cc51189e199c62647798f2a1de2862c3212187202c860c8f3104142fe26581df0ab6176a41dc8f3107542f62b087370cae113a85dc0a9015a082285cc8cb0fc542de1a08362844708841118736a16b131c24050b38ee21d5c3ac844ea16303440e8817d040d42be3858715215b0c14855c4cf016142a60768520a14f16a425450a58e561cc42b050a3898242860ea85daa13f1d5c3bb509d81a207440be8208912323cc448509b82ee42660738122842316a4256420b8422029410550978d561e1a84ac7390ef1424e055820ca123035c19a508f91e62182846c113211709140125089860a1ba2843c4c508f517e630085ff0f0d17d62fc85f50f0d421639f82530c89420e0ea82068bbb0ff484145d98bba02b42ec5083892a420625e847aa0ff09741248024a0fb1d242ba876aa0f71da4319907991ce229e47b88a6a0ef16a43c3507588c21622839c65d20b141c627484f9016141be3b4906d8f1a41ae472906991f623e2833c7470ada1daa832c0f70345418e8318c730aca3292831c5690ade3192830c7490ed5417e1e583d115b5417652483c91405416e289851500494166112830704fd415e2d885090b05) (q (ReplayFast.packedGroup 6 0xbcc154881b22da4b6296dc6290e6d4b661b891f6a5af0c0c19a52d583a6081a969c407080a1cda968c80b04d146661b891990fc6099a967c37101c247dc3f18134a59b001402e52cb88ae4b26287853889430b6c2505187a30e0aa2963c5b103f94b1610a91b72587202c13352c1867e0d8a95fc4cb089d4af625988a2a577077405852b98bf6083a95bc02909164ad602c92b3a33601ea958c7bb255f21ac26f52ad8092039c1b0817b024147560e891d4a557077c0a852a98d3a1a5289cc7dd22714a9e30c863c8e0f1c243838786a54b02d40148058a5470bdc3e552a18afe066a94fc1d504194a762fd820ca53712d445152998b561e1a94bc2f50fe245bc94b801105514a5e0e28196a52b0db41f5529387d60d1c1e152138606078490950ab83c242aa948c123025603ac1b1528f8a1e20e2946c6d501614a2e0738158a47f077491f52898f7e1ff2943c029034e015a942c4cf24a54a0e17686490de21b32855c31121554a0630c8694a4ff1a6434a527da376471c26d527b8bda46ec93cd16b03f9410682284bb208149de245807aa4eb1ec402d52738bda07f2938c0a7014a0faa16ec2dd0f0d464e2f4854503fa464c09b50c585da192437890c504d149be00f825ea4db14ac087526b83c246b2934c48309b9005e3ec8016a4cf1a5430c862704bd49961fd844ea4c708648b782a8a4c3150c92fc647089d4976111825ea4b7016c40591f6a4b300b402d51b5817e46d292bd1230f7246ea92ac73f0e720eca929c3110dd148d604592350419494625f844e89431284046524f8d3e0b82926c1dd2269492e307907aa49313dc38a524786224802922c4ef0e29459e1759167054948a634e8786a417007c078836504bd478e0dd81a50056015a8ebc7b1237545fe067917e902f01c415f8217102d1006897805887ff10041ff8736a39b071c45151c580b244bc8a151b58de612d426e51ad86220faa8d4c0bf05d600b415f8217054a454c40d51a18f2642521cfc1ab073d1fde3fb8152a33b058c8a1515ba2461ee402d47f78ec20e621cfc0e30fed0e5e1cb872f073d207640e883f07c1454e3da805a80bf013c02f45c1839a17028a3c04f23c5205e1758816a23f01b48ad50c380a6447a859c053228d4236063920aa0bb0bb486148fb823242323fbc2f50fed23de06084da91eb12cc8d448f385de46b2475c0e32341238e036919c91c31ce485948df837a473246dc1bd2369236603691d6919f0bcc8a9405b809e016a02ec04f00b901660278058832f01bc0cb426780a6099a03ec06d00f90a9603882a4833301bc0cc419b80de066a03cc06d00f1119e039846684d7014c135426f80a609ba136c05304d904f6028813c826f014409b413980a204e209dc051027504d6028813488cb01cc232407b80da01ea03fc06d00fd123626b848c855301c4154446980e611a2153c071054d233682f905c8ee31ce43b848cb82fe48a2463c8eb11bd22ce47588b2906f23ac41b48a991d622a242dc8f710b51e7e471879e916f238c45b488191c62202403c8e3100d1f5e47187d6914723cc8e2479b91e61e6a429c8f3118d211e47988529063211c41847ef908e1fba450c8a31141223e451888e90f7228c43d4873914621ca42fc8a310bd230e46c88c2916b236445a48ab91b222aa3d0c8fb0f4122f647d88bc9087210c46748bb908622ea44cc84311312216421888490d7210c43548519086214244bc897119922e644b88b89013225c404489591962252441c8cb1105200646588008f3b23d43ce484b91ea212a402c8f510091c8647087208f43236c39040178f42005a3cfc79f002d1e763ce80168f371e6c00b4057817a013c02b51f780a647da8a1c0e500a2450a91cc1bb247145c60e99170a4871d5c87552418f2643aa3bcc7390ef1427e39c909e86bf01241af463f8e7618fa1b3c73f06cd0da639f83688a771cf429d463d8e7618f2322c73b0c89190639d86408c871cec32145418e7a150229ec73d0a7914e639e85388a7f1cf429f43658e7e0d921b5c73f06d50d8e39f83628eef1ce43bb47758e721dd285bc73f216d48fe188917a902f205c152523d82de07f28cfc1d102fe054202bd19f00ad48ee0e88177226948e603780e3034a065a8f1c5ed23c548de3128024a46b12842fc52338d560b823b8c7590ee1453617780c307e20c723fbc071038a1fdc0cb4819a29a20628d3c2bd230146660e2805306e24662851c5fb2145017e05f805e8b83469c8b4813d0b821f9442083e4a34f16fc2de91a707c948c60ea85e28fef1fdc15451918d3e0b8a3fbd1910fed210644b8840a23b0be402981c507c24474407c80f11c620f242cc84310b148be27784a28fe323cc3f8481380da02e4166803300f11e8e00b87a3102548b6010843ea457076c909522983a2489e1c28150a44b07440585223804610fa624c4851891488618586eaa43f1bd426f426980a609a290ec4cb01611f3622a871481471f34051521b90c2136a90cc0cb0111485e0298371228d485606d91dca427036c908c4c10161456e8ad807ca41f0cac058520d81a602c23ecc8cb0fb1482e37984dca4130fc40fd5207865a02c2902c2870735480e1829201899a02c2861c04f218547fe1038606a3fb0e9c1cc51fb819e023a3e4c0a310aa1f228fcd1930401451e8a380a2a3ef) (ReplayFast.packedGroup 6 0x212c3d954ad8c1e18c2a55c5a5267d52a63548786a94f041c29954a5a36e1ec413288a2a947470419054a187a60e82a4fcf111c8a058c7ad549d9cae0594714549b84de1f8c09e549982c63ddaa4bc54b21d214b2a4ac501292643a48715493820e4e42982c1bf2609524617690c2a91f1cc439a822ea91b29cc2b48a88a917085417d8268a913136c8a9d15310c9521e00e802320b614f242bc4b1090a119420c884d10ad521605480a70dd5520e24e948187fa11eaa3fc0e303560662a3ec581033547460e682fd23a151ee0e180e5027951e62058736a8ef05dc0a954758b263152389c2f304dd1c3e387877d0e2551ce079855702b151c60e4813c919f16942358608863701cc33a8219218609a446788150636210c366546fa8ce1cdaa36ca3307962e52a35c73f212d51a68388602a8cf1324343840b08f92236461888ca8cb116c33b5463a8c651944a0810714c55196081810b1341518e4b48a17020a2d1aa30c8e7114e18c2a2fc7450ecd5176287945b8ec21cda928d25108b11dd63ad83a90ee9516638e8358a8af184431854558ec21582a29c3a5220951460e993bea89f1d0c3b3544d8e3614a431b544b8c2e18f2a24c85f1159511e3bf877d08da12a29b6c61126da19daa22c345022e0da2a21c5b30b05510635786130ced10962128435004950fe1d6943d80d6063a916c019245950ee0238090a8730c4c37c543791522352a1ac24b06d54b46206853c9e5f4b4402d4e93820a5082747cf2f1d2612147474f2f890e1224797528783764a1aa19c06b03211c86390943190e614b2a17c46120ad23c6478876aa85b1e14171542b8b4e4d12a14c6110c65509e3998368a84b11842c154238a0614ba878c75521e1508628085670a5d505e1d894168f4f1e9c47f541f8ed61eb4478541d8b661612a0dc5170b395066014805923362362a0bc7590ee950560d58e98a82744bc09a422d845608b439b54118e6e08b41e1540fa0ae15a42d88889113a17c2a06c07105d61f3aa05c5e1014a13f2a04c0db09f91e6e02982150f35501e0729148a80b11f424085a50255500e03984b71145500617c81cd0f954ffe2ab8405089d4ff62f385c8a7f7033416a808ca7f31d2c3c653f781ae4eca9fac0d727e7075405853f1984e0f2458553ef98624fb61e48b0e91f323e447253eb8c2241ea9f4c5030b094f9e83c8768a7cb2c4c1e48c3495fb2bf460553e3888600929f0c6110c6d4f7e82c8298a7bb121c2428e7e95cf2fac1e48ae695fb0f2457e53dba62e19e29ecc6f927af1ea447653d591ce21bc29753d39d0a059c7365189a312161234bc6970d3a11ea9e8c0d901963a0a9e7c2bf05454f3633a92e6a79700a4243807aa793160423253c78092049a9e2c65d04fd4f0e33a8466a783471c26e526d807249b29dfc30901614ef66288c5527771a7434853b98f6e01623eac52b0faa01629dbc0e101ca39ba3eac7d5021d4ac69588058a76b1e743d953b383a602c29d8c02b00b145260289148a75f013401253ad842e0b1c15153ab8c424ea63af8736a74f02a405386e690330bac18e881905454e961758217057e0a929d1c6f306454e860eb80ef02b14e7e33c939d87a64e6e15083bc911f223c481888d11861ac433b87170f154e66066808ca72f133c8445395a72216d443690690f15227e2b1889ea727183c31953918a02158c29753898a024e228b1c60f22c54e3e2b1938d8b6a46149c5c5f11142240a9c4c563230a14bc9c3c87111fd4e161258362a707169c3c353818b4e14e29bfc743231d04ae28b8598824b04ac00c8124a6fb1ac43c6537b8a721cc431e53798a2220e29bbc30907d54dd62888538a6e71a643c35371899e1ba29b7c0cf09f94db6318936b915223029b4c7930f0d4d9e067808ca6cb43ac395863ea6c716cc2f853618b46144429d535f90de229c318871b0a594d76280935b90de14b29acc5110a7d4d5e12c8368a6ab0d041b45353861e1baa9a8c76107354d3e218934d8a1e14f29a5c4310a814d2606b860303aa42ba9a3c79709ee182a9a2c50f0a754d0e21b8642a6831d840a3839aa67f1cfc3c3533d85660f0a887c565221d19ee358867aa677186434753398b4a11cc2cb53378ec2051c2b0533588624342999c06b08b14cc6477876aa1fb140c87e888aa65f239c3b5532d83f217ca995c61d0c360092994c4d10be54c9e2888596a3d70ca48f5532584a60d8a991c4510a71248e1598690922b248c48a532185660ef2491c3cb12454c7e1a083bca63b0c2c98dc21f05754c66039807126254c5e47488c0a62b23a43b553138c2219f22c4c5030b114c4603984b911454c3e06580b0a61b16942ce529d81b24a72985c1cf0b214c260ea80d924214c1e0d88078a60b0bbc1f883e0a60700bc980c0bf00b54bfe30f868ea5fb0bbc1f887cf10820f8297dc0b9091200d403e52f9807a022a304c5d50a2e165a2c8c59120c91816304877f0c094a2603c928903f94bde3bc820ca5eb075c979c17b02a14bc61f881bf00ad4bbe0a983a702b14bb60e4837102694bae28b85a10b96165a974c0bb006a122c03e52818d364a02973c2bf042e459a948c1d1041d0b6e8c0804305b60b6410592910e7a17e2972c1d3041d4b8e2a2813ca5c31c1419a52378c4e48da96fc02101d603b422792dd8ca6196439b52d98432))) (q (ReplayFast.packedGroup 6 0x566646183d32b315786216944aabbf103431e55dd83ae576e07781a2abb31c7c29755d7881a190aaeac3cf078e292aae9c6690df1574650f83cb166d573eade959cab9b239c3b455cb91ce1db2ae4d5b92b2d571e1e98195077d43f687e95aeab771d2c35b878aaacb56ec6454b33aaca2ccaae2c3cb1655570e1f4839aab830a74169829aab7f0a4c17355bd879e0f1c52455bb8d6e320aadcc3cf078e2932adbc6b10d7e3382adac6b10d7e321262dc5b30b6a316aad9c10b020e252aad8c6b10d7e2deaad7c503288556b6012834f21db146c39b45898a061624876852c994316fc65055ab8216041c49a55a98b66532a33dc67b18a1569e1e78a22ab4b031c8e955a3879628523d7c5010f5d4da639c9368ab4304148c7559fa21a14caacac56f0a654a2e9458190aac302ac107538f8be6445e869876ca21f1abc64448f991f21daa33dd5610cf51ebe08587ae8cf716942cc851f0e6a1cc4393812b055e0efc3c383d3271e19ec3cb87952af211bcab280252b2a0f3c1e38a43149a292c5248a3d0cd2159435891168f5f1d1c887467b85421ebc1e383cf148e116c52083d3149a292451e9185224219eaac6c4f1085e12b23d7c3d30f2655e41e783c7149629045268a3d0e8615bc3d79184a71f16942cc87270f0e1cd41df83d302560a8422d958d271e1e5459995972b3a19ec35888c312021e343a1874d16b9567650e955f87962cd29c7c3d32af2116c5999597271e0f2cabd955f1422230c4809184ab37230caccc9010f1956362d285990e4e1e1c39a83bf07a60abc155851f025611ac23787970f265634abc80b107d2565c9c783cb142a287c5088a092ab246148359060a71f2cb45058b29271206cc9c7559794420f2c59c55958876096c321559391d2462aac6c0852b1a0092ac8c6b727f1563e0e780b0ab1b13d419884ad009a0b9aac5d57b2b130f3c1e38a40aaf728541e58b2caacf041c085893eaac35584ab3556b849e19129b5d36b0c65559e15781a12af611ac23795672ad60092ac3c74320f55616127863eab07239c3b3558183e22622abfcb2f2afb0f2c50b557b855e06842d284ad08de10bc0125579aaea55de1e783c7147555d650783cb164d2cce50d83cb166555ce0fc8930aae301ac0c5556f81d204a2ab6c569133955ae06d824d05cd55a619682e6aac311bc0439560aaab55542f385ed1b25559e155819f016155961e383cf148d558e18586e6aac30684aad555f943a19ec510555d8e861d24591555b855e0092aacc56f0ac62d72aabc1cf041955566c885eb1c09554e2b7857112e152260609488a51302dc94451938382464a93dc0c124f5451e0609146a417039c905550b8992542aa30c66528c1534e3a594d290af0fe442b53a3818e4e8aa00c053280148f605e923ca72b1d349ca540b8982502a9fec4b327f94b3e0e492cea3330be48cc52df899a4b7a82ec0bf20b9554606b820ca9d31d1ca7454ff8d3e53faaa7c0d72521535e01994d6a8fb071ca3e545d8e7a5172971c1cb25c549de05d9276a7ef0c0c9fb530780624c1a924c797249149163519244a56f02ec95b51e382d2478a47ac0c511e923ce06188f291d705a4475550d89625432a83c1db2a0d55360ed94eaa9c300c4a70547783a251daaa5c66327254f1618793c4aa930f5c87d52f581de4bd294ec1d52539128606784a0aa8f035c8ea48d9816a236299dc69b267516460ed8590a1cb1a248725545808a097a23fc47f08fa14441fe853eaa870a4c38755418b321cd41e1553f899e54f618580b0aa77135c2f755398f56419aa26c747221a54c242ec85d115221c4299852d06ae5132a9bc7850efa180aa9ac347073154ce1d89094aa63041ca10552f8c321a6c31f46978d2e1a42a96c163298154ae39a839ca5e305a401592f0aa530d041df528b82ae4a2c0c95527857e4532a92c4c906161a2c3725523899e54860f085de8e270864389551f809204a2a8ec41327c153a62b294158a0215327a1d4e9282a3d0aa8dc5a70a7554663a887470e9a340a4ccc9d51332104c4d348e38052238a88ac5532229545e10a82f904cd4be606492f882f300fc0738179024554564f989fd082627d2a89c5110b31544639b83ff2a1f188c012550d87f21214232550b8d16501286fc22521bd542601d862f0835541e26385930bbd54160779172aa071a7431284710d1d4bce073837d25e554060ee83ea8dc7087413f46e18dc202bc37154ff85660b82847c6f5211d53f6402880ca9f7159c2b5856d18e951863a2860f28c21da2a7cc60f0cca5316a628768a9ef1e543c354f58f82201c11c54f38b5614faa78c5030a5953be3d7878aa9db08041e581fca9d7164c0d1481f8546207ca0654e98362069474b484591422112a73d3a30de653961e48320a9c70724a6053318b4a12a243dc7470a9221ec9985279837a02f493c54e1836202dc03d54df8ec20e82a6ec10f29b71f5c3fa527982c649e402c54d98f620162a6bc2cd00f9535610a8266a9a71adc32654d18d6e0f5c9fc54cf8e8e1daaa66c2192185457e179915ea99723e48c54823900a208aa64c165037a0802a63d279236d53163d088e4a987185c31f54c185f2477aa5fc7430f1552f6239868ea9770854a4854078386501aa5cc5a30f0d52de45085f0a96b1a8431e54b3805e0164a58c41b295f) (q (ReplayFast.packedGroup 6 0x22a64548b26ae4f16c42f85725a5a6113ab91c5610996177ab90c043024d1d463a885010e4141b6836876a95eb2fec1e48af4ae3f03cc0aa571d815a13f2b8dc3d305424c7ab8cc0fb06d1599644e88fd2cc95c5e1298640ae2b146439b56c38d625b0a445c5b30e8615bc98a888b11fe5074883819507a654a2b89c45b081a128ab88c8bf20d24e7ab87c88b10e253c2b32c74d0b6a5992871c5090b62438ab86c6b12bd95c2e1d4877687570eac3bb537787864ddc1df570986321be2b83c4350c815c163578ce4ae070bfc1de57018d621d3c3c556ff898e11f2b7ec2a10cf1005e19e833b002e0432b7dc3a722115be610b879f2def206c15156f58c2e1902b79c6a129855bc63508644a1ab43543b556ef8a0641d29d4c73b0c2e4ea2a0ec5032839598e12a8644a7b74f6c3b4485facc6217a507c8c5141d2e863a4874517415bb663b85751355203e40783e0add70ce43a48372add31d145bf56e7898e1782b72d0491f2617ac82756e3adae0ef2b70c22f056a02c2a4ac5b529295b7e3a187490e8a2f1ab6ec6130d5e19e2b6dc3c915652d9e55c83c916512d4e5a98b670b622d7a5a9c5b50b662d4a819d03312ce15b45aa56d995820f2459a50338aea15a44b15031adae0efa7c0c9590ad62bda2edc0a90bb53df67be90310bda3e027bec5e90bce3df27bfcf7f205e17ac81956d7869a0d3c01256d58e921d1c5c4560dac1a12aab69c2ff05755b4612a8640ad9f0ef48728736ad9b043c89581fcad970ff423e56c98d6252fa9cfc6130d7e4e7c9fc56c78ebe09ec30b8660ad8b13fc29c56c3a7b2462ab60c3472735578635395e0ad7f16d488556bd95520f2c61656bb8d464da2b5cc6a50f0d5ade1e38c18992f16cc64b56b587ae46125d9cbb318160f5c66b56b38ebe188c39b56b18086033404456af983e0f2c54d56ad8b7e16cc65356aba1be0ef2949c347252603a41e150c78786431c1df42c985923142b54c3cd15ad5a9e2df8c9ead4b1ccc1de56a3a31a1daab50d0790ecd592630e82430c7d5816350944a9d7b1d7439b42c98592594cb2482c9ac3a1a9416485a30a2216640cf962b2c0a3af2b4fc34707ce0ef275ec46b08de1a9475e569d89921c3ab4dc3cf14855a662d18511009a012429f55c7ab8e441ab4bc739068e1d6c39b569587d60ef2b49d0d5289d5a461a383c4a7cf4f9ca2b5431a8ae22b6a1888acad1f140c2808c9cacc35924b29c3c7079e594ab24d6492cc116262098588ad1b0f3c4ff568b96620f2455e56658f1659942f75663878e598ab44ca0515870f24525485f90be2b0ab43c2a107855a0e1e38c26a65f0ce446e932eacdb104c9af564d84f65932b31c3cd15b9595eb2b83c7079a2b7ab2bcac507922ce2b27c3c7181958ee15d83bca5270d1c1e1961703452afe0828972943716a4b36467b83464a4c1e042c9943619ec1648abf0d4a593a55fc3cf143719ec35282c9141f2adc1e88a0e90bf0f2459b42c98cf61a941648a1b0d4a2afa164c2c9079a0b2442f867b0d4a598aa24d63b1159217e1e782c98cf61a8422d96572d065a1c209885f26260b24162944890bf104c42f56878d460f2459256578cf61a94b2b89ecad0b16d43c5568387a2285a8c1c60f0e8a460ab40c3390ea61e82b3fc3330e29468e8d18714acfb0d1cb3dc75f073959e62ca8736acef02ac1035675878e285ab39c3cd15a92aee1e48abaace31e4c3ba566f86160ef2b36c4f30c0559ae09988752cd31fbc0b8520f8666483ab33c4ef0e15599626886ad0e15589e3a29626acc70f1c4f8566193da0f245054abf879e2afaa3cc40928f1597e140870eacbb15942b78c9eacb7184c35f8676acb313dc385565787962ad2b2ac807046959261e59648ac9f0f344fa48c5878e22a61e68acc90bf230446288a910be547416884909437286c1e68a00ac9b1d7ca9a4abf87a22afa33dd64d0cf6593c5059653879a27c2b27d64d0cf60f1cb27565189fe14bab27c3c913d9593633d964b87960f3cb24c3d11569591e022808aac8b0c4c17056438cca517ab20c3c7142958fe1e78b2cac7b033c045563b90e614cab1cc74718015126a8e9449092158de1e78a64ac6b0a7cb19d2f905cd58c61e38a44ac5f0ff4012467b8cf65872506ca0d07962c92b16c4250c7958ae28f81a10b3158a625e847cac4f19943b45625865e1c52b11ccdd0ac632bab10c4132199587e1a393aaac3b100c262847cac37093c170529383464a4ab0cc56514e1585e1a383e9077919ee33d8c50aa830ef40ec81a28cf719ec237846b0b4a55040cf81a11d793b1604382e29d7b47ac17082e3010e08fc012490b92160f2c48d490f878e243a753cebd1d4e1bd476256158b56125425e85390a261444240561381521202b08c1f303de2712b07c06b0241581615793792c0a16ac00e8439010e583624084bd0959582e0fc81f312815606ac08a42ac1302b41f5560783e62512869c5f121a61d9ab02d05b1071325e2da8c96ac071d0c98a560181d20482affc021003a049aafec3c7183d57ee1e38c30abf30ce41ac55f78e8657c2a7bc73929ed57d628c8024abe70f1c5f355f1820e463aaf7c32f05cd57b63a783d70f1957ae0e983beabd3102c24054c58c261d14a6255e78a62579643988acabab28641e58b30aba35754ae85593ab2623faaf1c66728bd) (ReplayFast.packedGroup 6 0x22c1735849a6ba239ac23c92305665a92491c69f1245611635095178862512a3d1c2150f46545a9d1c2f12745610e0ae9842b01b1a64c06522f8b5648bac09c79324894d0e3539342a9af02e4a6b5307816e4c1a095c5a10255531e3549812a6eb168c9ba547781ce51da85ed2d32179529602994a4a46b033c91a45c180a21702414c05110514bf60df92fca4c70bcc93144a7817a531a252c4a70f0a1292c21c1bd2ff5501e0379406b083010487f583f865e092c14f583d84f21982c1dc63d2c921092c1cc34506c960de06c917ab06b08c431c5833879628c2c18ca3107962e4ac17c30527e960b60358147031d5b461a583490c2e111421296d12fb560ae2d990fab05302ac05686e6b04f0e6c14183a0b04b5f6cbf05823827e0e7236dc32b0db61c3ac10c72d0e5e03e221dc6a10876598ac0fc0c90119607630d84290c79606e1cb82810c7e6066399872b0735605e3f987b28cb7196c39b5815828a0642c04cfa330123ebac09c61d048e18fabe1c5012f155ab605395609993012c0934c6bad5a31ac6645715868e4422b87c7612e295466a8c97c2ab5f5c3cad758118aea30e2c07c6d70d2104ae2e5812a9f033e04580580d8da61a42876c75d21d9602e350863ead3b40e48154fe59faa3f941618eae9ff73fec804878920193fcea42870e9fa307841df4f9f89ce5a727cecf9d1fa23a8c1638f9e9f3b3e7415f82cd1d413e7674d82c31f393afe7d58ebf059a3fcac04c7891f55601ebed945ab00b13042f05039a0721e2481e545b8a2e516ac01c2ff060a1a42c00c1d702a549de01a9276afff0d041b24ecd83ae03bc0a84e2d9c5a3b5470f81631d995ff609b800d11455fee07081369c5b38f471681691e1138f60ae815f1c790a9633a82a4aff3102423d57f7873a0e640ee8152af030294bc057f5829e0e72b73d6e70b395fce18886eaafe311bc25147f78fee0e5abf7cb8b0b662e32bf6c51b01f15fae7ff901f0f12408a778d6ff0b3926f64de8ef0afd31d7cbed8736afcf0e74bf2c0f30e6d5f8ebed8398afc31d8487657df86860d1401257db86925f6a8bfc04722fd5f760ef8190a09f414c81a8789209d5f6e1a58024a0db1d0c836431b85f60c6aa77c74329dd32767fe85ed1edd31ae2da8c9c98b7316c63557d9a88a0da41a18024afaf2e4c35f8b90af6f5eecbdb55238ec2146c1a58736a9bf548c2ef85d903be537a884c76122115f5639a8398937b26f47944c6b98ba16fc63549bd82be39724d6c9ad137a16fc4d757d393865f462d889baaf9f147c2ce57cd981616cc60a57cb81d603b439b57898e865e22be4c34b07315f1e0ea85e0af8b1da48c587472f871d1465b56e98ed2462cb745593ab2652fabdbd7b717dd5eeebdd85652f7615cc4c257c18b7e5b229ced39d26f95efe0a383a728655ebebd785650ae626d2bdec56d134d5eee5f0856d13055ee664789e90ace32f2bdbcbff0ace2642bdac4ed0c095ece33483d720dd5ec6bd885650ae6254abd8cae10ada2542bd7cc630ada269224cc4990f0d5eb63578c28af572bac57b856712b15ea65c9898d02662feabd3c7430e8e32fa5e6c7430e922f32bd2c6650cd22deabd1c2cd11c55e863968538af3f184433b54a18e9a5282870c5bf21c15e760998f20af3713dc387579986060faa9ced39d2e5d5cd63a493e6ae575cd4b955797878e2e0abcad77106c52fce281850117e5513e35893d9289d438628490e0af271034a30579191fe57b2bc7cb0f04662e02bc6cec3059a3ebabc5c74d21821e2abc4c74d0e9e2ebabc3c85510c55e163ab97838f2a43aa8c4c74d0b7e14248c4878aaf0302a42f1577f8a06142463342c58cc61abc1624c9f938a15b464f577b8ad25deabbec57513415dee2ba89b0aef35974bbbc56918bd543e3ae87370c431884a87522f8d4610ac91754a190ee41a428485bf0a961e3c09694a08b0b16fc2c256c5881a5b12badc56d139d55263a681332a924306860854aad9319a4ac996c8ab8f1ac4bad458591ce239444490692b8e1612bbac86f2cc923e63a188f8ac074614b0188feaee715a42b78ae0a7c34f8423088a5110e161abb8c24104a20092bb7c45b0b05231e19c874f118d5db63519666adf71d84b7d576b8d4612b2bb4c6b12e02448433c5767878e2c6abb2d0df05315d8e58383c9183d5d868648368aebf03ec9c8575da266136abadc66905894dae44393e8858b4dac46988a7117e50a4162972eaeb319a44d3481f85d6207ababc0c70de60bc4410532f8e924cbabaac2a10d5a19e2ba9c35720f15d4619984fb0e1d41e63b3907928515d3e2b98565135d5d36473973b914e21bca14973b0a5d5d2e43b88e4ae93028c44a85c4ad570d1cb559534ae8f1d3428485bf23121e3ab82c8fd10de5082adbd5b72e0a33a2ba2c6b12b355d0e286833d11b94e2e9c5878ea4df012493757418ac658823c8d72f22421e42b9fc3c912b55cf60fc85710be15cee07d823106d15ce63ac9240a6d7184437c82c105964dacb97573787621ddab9ac3c72db15caeb958b34993716cc2da8c9aae671d343a78b18935b16cc2da89acae631df4875559bab365cbe3088678ae5b56c43578b7ea8235044863572b879a2b6a8ecc4e323b122364468676abcb14c4af29456ace759cc1e38abaace759cc59754318a0250c2b94c0fb0a65)))) (q (q (ReplayFast.packedGroup 6 0xf1c191595186721d4c391872711ba20d41ba812d0ac216bc19c87530e7223741e388fd21f630d2ca4c7390e761cfcafe8b76b05b0e9cc1659478cca199cca387290ef61e04ca5994eb28f1cec394877b0f0215bcca3994919b6652e195870d06160c441de59498e7664dc54c59478e761cfcca3810b326e2dd2ca1d93b01f6650c225806b3296111c39d80b1325e59fcca7856f32a2336c3329948b2a31cec39c873d0cce19a4c64594f8e761cf4ca78c798cce19a463c594f8e761cf4ca6cc7d0cca3212ca5c7230e4e05142b081d5031559fe3bd87812cfd6526225806b088e1e0c391877b0f021c9cca48561028a02c4a348ce12cff13ecb3f59498896111c3bd87810ab6062c0ea930927ea02c438a992f19c1651e39d873f0ade042c5b459458e721cf439f99450cc6323c0858b80b28b1ce439e873f190e042c5be59438e721cfcae859419496042c59b593b8e7264ec5ff873f078e2d72c9fc77b0f0213ac266870ab27b0cac13b829cb27764f439d993b0e7e64fc3348b57021629cac9fcb5b021629e2c9ed93b0ae615bcc9e993f326e26bac9fc7830ef61e04c9584f7040a080c8578602b27b15bc3c19347325564ee39e873f32732d0c1e38be0b26f1e0c3bd8781269164d6c17870aa69313dc9249349268d26c62b989b0b267041c4f459318e721cfc4ef810716f964be3c1877b09f20814305592d8e7a1cfc4b1893b02162672c95c73d0e7e29c45aa810b18b95f4e39e873f17c22ca40858a3c935b26b4be989ce901f0be41b8880f04d964a63af83a0b24f1a7c30f8690a7b7184c357866727b55b3e1dd85912d9d59161509644b24b0c4c46144098812163c24059238e7a0e641ce81dd2fce51740a95921845a0aea9afd35f2b05647e4c383c712cd647615783c2b2371e1429c5919849e1aa431f59178b5610dc29c5825b04a0092c17c4cf305d6456350870ab2270a5c14c806b07653f460ed8fd0aff3145cbfc5911817e0bac10b802d057e0c744118234b1a702fc37a98d283ff17ac0ff590f818202f47b3590d809e02fc17580a2a38347048db590b8cd22a52a5cc73d297164262d994bea1af1d1c2d890d6a1831d34860878eb20f14043a691850b6a158c86056cd81c206f4b6659058b42068ac0fc03d303d640e0229366a66f143c99b59018e864f9ac7fc04b0a7150962849424b1fb1ac433c5679acf20f0ac06c61f301963ee3538644b1f3126c0219366b1ef03a40768598b1eb0e8c96050db8cc61adc3a590dab1e71b4c97f58f1861660dac77c81d13d532d665a89df0ace321ac76c2f904d95f5639697d4b1d71a2c15d54b1805e0fe424494b130d302d402d54f58b5615026bac71f0a9934ce30180d90c0d34c66998d75036234c2699c1ab034a34ca768ce851da2069c76a53d7a7ae1bf2a4ec033059a53d4a6b4e4f86221b9a722d49d02de058c7904e279c4e05bc0b18f189c4f39147134e259c4a05bcc344e4582ca393a712ce4502ca3892c74c01f024101e60148078b1cf039409b58e5af960482c71c0e50331638626385932901637e2639480b1bb15fc0d151c1a3820c72c6dc2ef226d5b2e25e96cab1b3077c0ab58d78f4a23cac6ac217057e206296cce7d1cda39d496c8e76a3f306f48fc8134b1a70bac19158d190a21f12b85c75b2e15633e545894303f22912939c7950c153dfe06292729efb3df47bf580181de6002c66c03f024d632e068820eb193336463c856f19dd631e2628403089d6316324948b102a22ec33558c38b6a6306c6081f903e624eac60c98503e228f260bd8c1182e264c0f88a4cb183630454981ef139d63060fc81f3129562fe1fe96feb0d71a6cc3558bd8efa0b82c5dc473261962e60bd98b781ce0552c5ac1dd02ad62ce4379530b163051c0c858af8e8a492ac56c02d315702fca51805ab15343343d594cea4470134911825eb14f12c426e58a5809a097ac51c7950ee162863ac8776ac0715a4b01589fafbe00940898364b13b047429e589b959627ce1e589f2b1331cc42cc859d08165bfac4bc37306ee072409b5895898e11eac49c7350e5e1582580d89312ae15bc4a84aeb95d62c042b88958b12715d42b98ae2af575ec4bd554378d6e552ca1b95d2b12316ac256588f8ebe623630f8660b09b22d4480516588f2165a40ed59122ca552a10dc21b103a0a8a88dc0c70966446a461c6111156230cc268632b1170134b17536f89364dbac24c56530924402c44c5811e89621e453886f0c720d5c29847a78e9e1e9c87d5885818e0c8426e886b1055605e01580e3034a02f40cc981700b1620e2429508b103072c2a297fab0ff0354908c1e1242161f62018c51277a187c227587b860e02c295ac489256961e62f481c1247961de077954cb0eb12f424d91fb0116007402294ff08f961ce0e8817f04111f5601587d4b0e3070c09b586f8a561062c36c68b2ac5561634f86192b0961ae30c8690aa27168ca89586982c63c42c33cfc106e23ffac32c67f08f9618e426841ab0c3187c491585f8e9a1e9c8c2549984ca193a791cf2329323962c2ec45b0d1d616e345847cb0b30b2c88d5857886252d2b51c56f2d45615633495d327af4f5c3b4585382be057471f52758b46165a3cdc02d0f3649d2c28c3370f414ed69da805aa7ab4f543b3584f914e22fc9c9984dae5e08c415082e0b097) (q (ReplayFast.packedGroup 6 0x5a86b509456b2df0b5418183c303b202c2cb6c8390856144cb06596bb2ce65a615796e2b2cf00940d09030b2cb0acca7f996385ca0334045595784960b82ca2c6030f0a1c2ac9dc41328ad64ce39c873d0e7e2e04c998c8eb25b25744bb810b126564060828a10b12f1dec3c08714ac9f19944ee54f9a25e04e28d1d7a516e6199c5ba4ba1818202fc6e8426b842a09aa5aec49d23cd287e19792448c6b0f1c4c1435586aa287c39e873f2af10d565d08b5d0e7a1cfc39d946306aa258429591a286ab2e840808b5d079e0d52293c7230e4e175c0a7856086ab1cf439f873b28c61ce449c8949126214ac293844b1286183c3a2876929f2239c1aa88a70c69449e8938630abb71e0c3bd98970161468e39f873912e2112ca30896a943f1ce439f8573020e041450f4b5d8e7a1cfcc968b5d0ae6297c0818b429a630854176826897432e848d18d309bff593c5b44d8faaaa37fc6c7527b896652226ffc5e90bda37fa8d1c06b01f6064c1d3818b234604043c1873b0ef61cf43938d9524f606946bf81d72742576c223855b0886181c2cb936f08b2011ca73c49d087d49ee0ad810100d634ac015805d0f6e200407d818b29ce156c93d449f893e479a93dc1011b2a34ac07d8193074e062c39e93a116ba297c6bf856f037648f2698c06b1742056c0808d2b0056017469887b30f7e36546a08dfb017a53840d892b5090e37d47004d3180d603ec5d0818b02b60404015805d0f661edc8948801320234c46bf80e324da36546fa81bb24f63802c9bc55b318d6406c3b8d951a8206c4a73ce0b30f236526fac4511be9487630796809743640407d921d305a01ac0ad81010996156c5d0852b1a5600ac02e87b10f721f743d28df51ae21144bfd99431c0202740498def24d64fdc70794e71bad2e86c9b802b326e03ec90e844b305a468c0ad81010e761cf439f805d0f661edc8948805110615e45d0876911ce229cc9d8b49169a2c9c0888b472a960f240088234b27703ec90e99010ab61cf4225982d02b664dc02e87b7110615e45d081010ed2239441987b322521ec43ee8d7101c204e4c9d994383925feac9dc33906ea03841e7810eb26f01ac0808d2ab203487408087230e4e15840bf8de4a43b1cf439f9939243a1ce4c80873f0ade55641e38bfeb2031cfc9a4cb55078e2fd290ec06b269217ec90e8458afa703048d7521da69217ec90e82030bca01ac0ad81010e761cf46958e01005601743d887dd2fa6172c2ad8d7101c25fecc38809f1afe52240d1848324595f4e20680af0e4a1c8c93297d304f2198436f990096bb1ce439f8b5ca6931e0c3bd860308a204049a4852b1be94d262f2806b02b604042bb88830f6e37d4695803900b948761019349040664bc90e590182021cec39c83cb14f629cc53e990114ed4d263c1877b28d1468e3c1877b0f024d248d159318f061dec101992b8ba6181ac07c7250f02603ab3fc73f2cc1554e0f0860696bb2d7439c873d18ce042c53d5201b2c247728d1c1012cfe056c035993f1a5600ac02e87b10fba468c90080b103720744bfd8d70a403056c3bd878106561c34185830f062237146dd829d1bde4b3c0bf8d70a347056c080806b1a5600ac02e87b90f4a64fcb3f86ed0ef61e046ca91a301620cac6eb870d11e60c446f751a38202365407d818b028a077c70585e9325537063bd87810e16468c9004101b2761cec39c873f0202112cbbe8dc120ba650cc98505d8e761ce439e99469b83554c05580a708965df43bd878123460cac386830b06220c3cc9b845508a20a7410786ed0e721cfc1d9995706da14ac6d88d211bd237346e08d8b07e24172aa9c44b2efa6514aa9967f32ba1ca47e8967f32ba1c8c39380ad0e52158495d81d7077d6586391872703aa07442b0595d888e02c2ca2d9373289625e2e89468aefb1cecbbe857332ba64dcc4b89d132bf199c4ea595d8ae615bccaa866513895df639d873d329e64dccad86652efa31b2cadcc6f0aea268aca1d94316ee198c5c059599fa21582cabc7390e7a1cfc5a789a9020629aacaac56f0ae6271aaa9c73b0e721cf4ca387390e7e650caa98b6eb28b1cec39c873d0e7e518cc4b9945129265465358107143d625eca786690cca625aca5c56f0ae6272aca3cc7f191e198c64359438e761ce4c98810713d2198c4eb58978ae62772080d93b0896650c39c873f0202625cb418b7cb12f1cec39f9897328e6526b5b8b72b28f653c39f86692f4a042c55058978e521dec3c0994a820303ecc9d982d32861ce439f99473292625c0808b21078e2e5ac4bc7290ef61e04ca599448203650cca486630e521dec39c87810e7e0404ca58b80820301acca199490cc665440808d170c9234b418899588203056c015805d0f6e220c2bc85270202625aca8c77b0e721e04caa589780d6650cca486630ef61ce43c0989732a236b4caac30f06021c34afd595184c2192414e83051bcd625ec9d99490c1e654419c875300d6650cca486630c1e056c3bd87390f02237441a9955312e1f7c85c91290f6e49b402e8d211a2e114418083070506468c68d8d1905c2345415f8b0eb2ab0f4c035815b0c920dc4cab817f32aa06fccac8d2d24f602f470187d508a237dacacc7292cdd65561748d971a260c1402e99551b09655e1748d731a1e0c1402e8d6332ab1ee405f99538f4a) (ReplayFast.packedGroup 6 0x21ac42184df0b761b428b3ce7101ba06fc88fd0ab1cf93cbe001800f1e5d148632381d50996197473a82ed223e4c240588e8301a238447e985211d013f4e03984b10f8d14860688e110cba39d432381d51a5e459c73e8fd31cda14841b88e7f31da202c9814fd3888a112c32986471fa60db4c76913f0f6246ec02d815b004e054c07997e8a2cf112c06881d5099634bcbc085e108b2163c102852125ba0e2c0ab511f9d12197473a82ed0c8e0c2c36f8e7700e208648af90c3102a21ac0ea84cb089617842f285fb1d061bd425884e11d023f5e241961c82fb024c0e48e6d0ab660040ad817d1fab46ec708452187f6197432986591cda34bc29096ff0ce61a2c7ea92d88a43197473a982f1cf20bb432986591a5e125474180c71faa39f40e485209fab075418883eb068e1cdc2c791148a43197473a83fd03aa131c6978e7d1faa39bc2c994750902148436f8fab016203447084fd59cfa197473a83fd03aa34bc0ca8fd50ab614847e996ff0d165a427eacfab08a63842290c65307fa10bc215844b1fa65fa4079858f0a413f4e0ac947301e24b727d5ce6d27a6477a7a4cedb1cf53c3e1f88e7c9e0b0a0c73d4ee98f721e941908ee187920c8a76dcedb1ce2467c0bf80ef1cde071473e927125a93b6e0dd81c11cde3a1c764c55b27410e7e37786f11d0639e418192148453197418784cd0452113cc6394248453197418784cd08860e7c37582290e62145c28d927f18aa3b2413980249db324e449f856f12913b262778ec7885e018c22c4ea186c644140248122845308a40f0997d073d3a6e2b9857518d93966352832f32ad0e7e11481d9278a089c1e142298cba133411498c7073e1dec38187011cb2053c9ff855f22224f1272cc65d099a0c3c3758687318e100c72c8e9b0ec20dec39b97e12ff209cc1458025085e116274dc4031d353a7e2a9855922213a3606391669cb31974c6384031cb23a3474dd3c500365b8a746c0631c3d396632e98c708060c3c71c93511cb2387a72ec95f079e24d272cc459312610bc2eb8c549c731b8c14f439f861e197411498c7099a1bac34c839f251e52e462a4e339eea38e40b38f04873f0c3c32e82290806631c26686eb0d321a1c719931f073d392e0b3816d02de3b1a719c63f296a10d437182831c6527b668d83f11a3d0e7e32e8229318e150c201839f03be07542eb85530ab231542779245050e0a240c88459085e387c9e2801f22223324080cd4d020237821cfc229099a197418798c7014a0e7c4f692452ff265f49e286e30036022c7254e53b2822fba725c2df2cc1390e1e58a049c270f2c4fd4aeb96022baa55bcabf135527b632e8229318e0a1c4f6814f31264d424f6c2890452133432e870508b20a1c140830f318e1bac34381b9278a006c00f82273376120c24e89ed02522ada4f6c543024e27b47098e29a7fe386e2af87369c27384c7738e7b1c363b647708ec901820b1c0b394189c27384c74f8fd31fae392c01885e724f5384e72e8e551ca6390c7148e131cb20bd401b8051058e02ec259911e9cbb00ac0b6805d0f621ecc3ee87bf2ff63a3478782c711b127b66a68101820237921cfc2290806197418798c70dda0e7c62a84ef248a0a0414382890906116424e842f13da09fc719c14f1c3f5f6c9a849ed803e04a47578fd513da3ba255bc145031d27b60188e57016a61a43d987bb0f7e21ac03e82c71f523eac25984dc873f08a4266865d061e631c37580a50a2e4ce41cf832f32fa4f14371801b01160b7a1cfc65d0452631c28b84cd061e1bac99c86990ce60294376808f337a1c5422a845132fa4f14371801b003e084c7ce812913da056c0a2818b039e2adc1cf8ea11c2a3a8ccce8e9a873f0e7c7ec8f47035654521cfce1f1c660e7c72e4e1f816a238c8b381ab1e9127b67ce89ed156f3b8c70f8edb1dca3a1405a92e693db66fc55b89f5020e27b255bc103020a2adacdfc951125e042c4a659bd8cba08a4c638517099a0c3c37593390e0a0a0414499bd278a006ccdd8458b37b145ccbec14f28a908a632e830f099a08a42279425880e49fc375488d8a1222325e8cbe317a250945f04ef3b2fa3bcc2448e82b2fb122c2428e808453197418784cd32fa08a28a9c0c122a6629a114c65d061e133437586950e621ccc395822904fe053c2b081db078966ee0118229301610facdcc04d087d66de05a9418b36b010c09454e7808e1cec39e94e6b3671214c53867510c6215423359b1809604a2a73c3fd29cd629e24298a6b35f1e0c39e87270b2e316c6f159ad85f61f1a963c1c3217244b44008137258e0662958c0c1256166ae89984dcb353126cb0e59a7833e54a2c46c6d3311966961e181d90779668e1018604b343080c30355b3928629940838a18957f56cc55f8a20b33f1ccc34483c2b33b02fc973599b83aa083acccc69930061b5c38659978a1e3af2ccac77f0951664e13d829ca64b0e9419f9324b323135c2f9598f8a021594297598d84a610c4b7a598b8a0604142974f4387464412768cf431da1662612996f2b30f10c496459858b4e4d2abddc0c731a95ec6bd883c92f75660e1478458b3030cbc12f488d88c222342c1597f865e1c32cbec6990dd565ee45d8814b2f339cc3178e7eb2ef17842d0859cb2eb069c0fe59738a2e167a9b4c6a526d165c608a8141031d))) (q (ReplayFast.packedGroup 6 0x39f417794031d02025473681d11ce20fc4a93914d340e39dc15e8e8b044a63aa04ace7b051616f473e82ef1c22685c3dc87a51d12683c74387b5009e47141418e7334321fc43ee809506463a2c73883d5341a0c722deda190fba47140dc81dd03b239b49db8095026e3a2ccff93c487ab06e40e881cf03a65a447368e6f276e39f41ea813700de066c2de87cab4331ec4d0b99f6b40f0bc4d035a1780be682a8e2cf051ce64714d05569183a2073c73691431cdd47169718e11005a0db405f80590f621f748e08e7b070a3a2473691c506465a4473751c183a607740ec8e71238239b2d0ad4d91cf9684e0609a118966470ad07c1df03c2075473683231ce1616674294911c2206e4bf18e7102ca39b473d81d705160a4c1488e6f1cea39e4739806f00a60be41f880c330b1524674293d302de07447384095a922074c738809502c667de9718e10a9234b8c70899f700de39bc0e78e7102c65242cfbce111cfa0bf40dc99f702c639ec73882870506075473c8e731d0e02fc01684bb238567de7088e7d05fa524473881cf03aa39bc74384bb341e00b4739828133ee02fc73c5a0f83aa3a1c25d82fd00a206e48a280bf3417682473c549186463a2204ad2e303c23a1c25d81d91cde384405e809529210c8ed048322a38346747374323b4163a2c70880bd1cfa06e405680ab1cf20bbc1f891c106da453c3d283230dda197437451c19c2239f41f882ef017a3c1473991c1341b0afc8398e76b417384405e8e7d341239e437888f3104a3c143da91b71ce568261438e7ab40f1bc419159f780de06e48d8d9f72361025605680a51c22025417b82fd05e239dc73e8e7928a207740ec81e11ce239b49db8e8702c60a04739802d00b21ec43ee9a05a48e237aa48d407248f15147424ee181624efc18683031cee39d473c80710432491c05f8ee12921680e17d84af099612fc26286d11d0e3a0c74080c11fa616ec26f5a018182470acffc65d0a86008ccfd59fd8cba67ee266844eb3f307740ac59f7805a673aa76c4d729d967d643587e6b3e7035c91259f189620fe423359ef861e133437257e38fc64b8e1458e7a8fc71f8c74251b3818e1bd4c5347e3afc6114ccf78e7501a213349718e7705e60864cf880b1244a07540e981cf1cda3a1c73e8e6f25b215141b887e30ce646cacf8d9ef1cea3a241828e79018e1bd4846821905e639fc739997900760afcc3f8823047167be2298e891cea3a2ccf7908d33d967be74486f1333967b67399979318967ae1fc9882a5c713340689451061639f4058922505f207540e78e6d1d0e0dc49db92e30fca448ca6a99cca5c74b8c74252478c92491c745549b860e39dc03883011cf20c3c745805105d202bc05580c7096a1bcc3e891a510861fcc36686d10cea1e247408e870bc615fc2c98e6f276e066a137c1c900a20dc4a4d87cb22d245b4008826ea9370034007949ab3d301c410c94908fc709bc3f1947aab4b1bccad2431b89720c6acf3d9df040167960de81bf071f39b41c78e7cafcb03c4bf259e38a865c928f0d1e10bc1678669784b109663a047438e9f318d677e0ad816333bb054473653cf85d64f3acedc0bf0f6221848dd816f1ce24f4425985e7243d67662ad8e86a39712cc8e559d781663a0c9e880d51ce267567088e8502de46ea8efd07123be674e25a8e82a3bf0bc42f290711d061bcc26f91df0d9967460f0868b32ef65dc2f159cf9cf60a0c73959cda11a39cabfec86510c21f84bfe59cb80e20bd43e558ed80c263b4ce4c17f1cf5671e405826ca3eb0bb41798e7923ea39da030c0612fc7115474140618302051c25884b51d023a2c20198c7338e1d7c32e80612fc563b60c983851cea38440a3815b06da025c2578d2f03260e241be83811cfa46ecb9287b10c8e44fcc7659c7896612d47438e8b00ce42aa9d7c3ff275d671669791b700b239cc013821d005e00941ff8e7eb38739ec1c28e6cb383077c0a959bf805a66b2cdec4b51d1566ee0088266b35b030402d599d9cf20a4c73d521f818e487aca0c68b0dd561fe15f8320aff30e1473d56cb898e1022b48c1cf1ce153661bf8e7aa99b01c4a66529584da42cc89f800329b14a0e24a96caa4f7164c6284ee1812619248af881510861b2c33986751d0249ec62846cb87a61bc432482ed25061b2c25a84bb1d063a1c0f08ee1043239dc184930930fe39c47089691252a09b2770c6f10c920bb4862826922da20947705691902a44fc45d87b10cde46ec0b788f8a9731bc432490c3284b01c40378e7728330ee473750c385da014c86187cf1042084c10c8897057a39dc36683b90ce60ed4863531f8c923cbccd6527b8372027c2c584d124f64f4473881bb03824c7a93dc4c50de2192417693bf1cee08648af90c5102a44fc15f88430f6239cc36686732c3a125473f93031c2242361488e7a8b171bc4324809f03720bb474184c5080649eca0c8e7d0b164efc73b915f102a21ac421908d0d9a120c339847ca83307340e2931f9d0e164c737527b880613143788c550902120c33984dd2506477e44b88688b173a0c20183130de2192404f81b905da098469791df1cde06ec0e181c71ce239b4743855b0b1e162cc63927b02a6055c00c836d2fd209b430f8815313221ac241908ca4f703440bf829ca3bf192404f85931d0e0ee473b915f102a) (q (ReplayFast.packedGroup 6 0x3cc0788d2f2d220e4cccf87368727025490b8e7d07260faabf0cd2f01e203cc96e5691a58e485c73e80f301e234bc96e97f2aa5b014c03794c9838e028c896947ca9231a1ca0252c7a9220c8c9635491a42e39f4a488e7b07023b6aa48c4c501de39bc0378009095e1b9c73a8053014644b406f8e8128fa132c7435405890211f42d28598a38b67ec8e28e1aa76f156ccfd533b81660c8c05892c7897e3a0a950c0f101de12ec25c8e871d02421cc63521781de0f4c8fcc0f1077d47d60108095095e12d423e91d91d051b9ebfc86e68ff300b48e146e781e603c400f8d2f04fe0bce32b865f0e6d002617980091a5e1fe474091ab0dce3a2a8d5c021003e4f1432e8687069646aa373c6e700111fe600487f9342a0d2c1798009004234bc17e82f51d1639dc32e868923575f84cfd485981aa47723fcc45b05e6002417480210032007c04a8d2f04fe4f1430f92ff0cbe3a2c99d869d1d120bf41788e7d1cf25b5c1cf921505020a2439b8e831ce6384482d802d22a610fc73f42f380120bcc74586e785e2682a32dce8728fa3a02179c4cd05e5195619986e488d3195432d42f380120ba48d5400985d2007c04a8e7505f60bb41798e8b1cf239dc8fa8009057647ac37340099cea0bcc73b82f91cfa0ee401080192dae47d417d8e8b003e0254697868900123a1c234851b2b5a157407c4469b3a2147c2f140099cea0bcc73b82fb1d161a2c740867305f239f41dc8e6f05da39e404a82e923ea483470893f71ce2028406f858128fa1fd43fc87b510b211a400487e31d0947d673a82fb099a3a2a8f6c2fb1d16025426191f4a38b13243439404a383073476d83811cf946660e091ca9087192417d8269102a21ac4219a02a2cf12d490a8e829d1b12d417e87ca904f17b42c78e87096619fe90f8e888b1f100c26285ed0646134404a8e8908b21bd490f84e1096a120c745961d28ce315441386730d1619fc953858f1ce639dc74699fb0dbe01a40584e8d80821bd46978559300e61041118737278a0d1412f8e75057a08647464f0f864613447408ef30962136a413c1e309a20c4c41391671e1d209e744823108a639fccbc88271cfa01a485548278dea17b419184d107e223cc4128827105622dc400886b0cd6532427086471cda64dc7794f0f83c613441898e1101ba05bc8558f0f228d464e2668095060a48328bdc30522f51f8e05e840182de0162152c2f70549026625a81bd00a20c8c2f686ef2ffa137a04ad1991d060c8c04c84b31d0e0254a968e10812b3a1404a8e7523323a0c04c84b31d0e078473e81df1cda0dc40ea8e7103b64edc19185ed02ca47b48fc4099a3323a0c19187e31ce2026473e81dd03b207847368e6f276e3a1c1378e850352464a04cd1991d060c8c8e084011c2202643f18e71012a39d402981b905f2028c40091c51cda077c74385eb23da616410051ed87e266728e2c0951cea46647418323013206e417c921684df05947424099a3323a0c19180951cea01bc04c8e6f03ae07640ed8e6d1cfa3a1c923826e88031f8c73891991d060c8c04a8e75238a01bc001800d1cde075c0ec8e6d1cfa058c20092eca38b1f8c73891991d060c8c8e080951cea06e4a9687c71d0e0be473e81dd03b267fc7368e6f276e46ec3db81a9258d1f8e8cc8e830646470404a8e7503721f8c0e781d31c2239bc8f68e7c864703040628322a383191c8cc8e83012a39d405680ab23823844bf18e7108a63a2473f8e850c9217b474591c523323a0c04a8e7500a606e495098c70a86524405188a3112a218426d848318aa15fc2eb85c51d0d524620180951cea0be41798e7d1cee07640f0950aa543466474180951cea014c0dc80ab1d023bcc1fc84db10ca218c430884d10aa228cc41846705e60bb473986731cee39e410f82d30575470695080951cea0be41328e7d33fe68148e052a19d0a5244c3880032541471603880731cee65047405199a332115470851999d12025473a91c5017a39c40e881cf03a639b47378e7d06e25244b4891992172001cd06c7b700b9681689791bab3ff074c0ee8e7102c639b2c38c0951cea54b4c388e86a38b67fc7408073012a39d4a968e87238a3a14a489871a3761ec43da87dd280239f40ee81d91cda39bc2a293b730e167fe04a8e752a5a47140dc8451292239fc8dd802f0f621fc498f8e8b25420bcc73b868b33fd4a86a4880951cea014c0dc914500de39bc0eb81d925414c7e17d931eb3ff587462884970afe06e40cf8e6f0b32066c39a80e5077e077473658eb8c3e1a2c33051c5b1d63a2c04b91c50f6252448dd552d812a39d40dc81df03c20754736952d1cf963ae04b80a1012a39d40dc84bb1d0e077c0f092a19f5639f28e2d13f0fe21f7405080951cea4714323915f04d209b473b8011254239b41b88e7d03a607847389a051d0d4a860dc80ad03ae077c7378e87096e3a04201868b254212028e2c7dd22de025c04a8e75037263ac73e91c51d0e077c0ea8e6d2a5b54b473858eb83a607740ec81e11ce239b49db8e8711be12dc2a198c71d01471604b80a1012a39d40dc80ad0b5e12dc7408403318e3eac0eb94052a1619cc73b8219055116f69e98e10812b67dca489a0b012a0f5606180bf064739c4bf18e10812b68640dc80ab1cf60a2c1418e111d1239cc0279a17341e1ee474387a50b7a) (ReplayFast.packedGroup 6 0x2406f85bd026e19548a445bd87264f4a1f2c3931cda002406f84af0996131425f8e871d023a0c0e5807306460f948a484638b7a39b21f2c3931cda132c9238e8682730e4c736800901be04e425784cb098a12fc7438e811d06072c0398323248e45a209cc393027242e43db88151c220f9473a84631cf24f4c40d4829a60639fa40dc3d52375148622893d3235e39fa204c393003e34bc25a84b31d163a1c9e291ab069649ec20480f888c7025469784630602479490a91670a423a0a1f2c8151c2204e485c87b70fca448c004871307ca39e404b8462902b04e43f3886b2fc611542298e711d0639fc74285ed1e1e209c73c8463232666f21f2c00907ca016a389d30107cb001c1334139872639b401080951a5e206c73e87130126027c0e581bd03863a1c7388e6f2fc603d407b8e1107ca39d409c844f102a4b749e8858b8b163a2a09cc3931cda037c2a193d3027120562318e790012008404a8d2f089e191c96e826d1d162054379886b23c10f9604983e48e270e4c73680df0e25206e1c98e6d01be0724389c1350b7b09bc2de46c59e5e42ca137d7e304de39c2231c3931cda014400480df00421b14182830106060bfc7458e751cfa39dc0e4807108c61f2c1918e831d121924389912308aa1f9470893d325d91b161c98e6d0012037c04a80b1241a02cc06b8e111ce2058c0de81351052195685c800327710f961c98e6d01be008469781cb037a070c7438e711cde5f8c98580f51c220bcc227854327a653e48dd431b863639e41f285c1b41239d2290c4b11d163a0432e91ab0ca90f961c98e6d039201c4028800906e20f9425784cb099a028c7438e8b107e47421f2c3931cda0dc410c831b1cf2072403880510012037c010809508c6206c41e87cb05520f943628e8b060a464c0588e1101ae39c40b1913086370e4c73681c900e2014400480df00421484740831b1cea0dc42e08463107a1f2c98284b1096e39c4741929d1d0d170625784cb099a503474390871d150c6e18d8e6f01ee03d41c98e6d0392014400f8d2f05e6170405784af0996133413f940d1d0e3a2c1b69087908247422e0cd2f063639bc07a80f705e6148474080710042007c227912d0a8612e42e08e8b06da4f12290c31b1cde03dc07a80710042007c69784c50a4239d4179844f225a150c2e0836d278a39ec745828309763a247398e870de249ec33992e68b830e4c73681c90012037ca3887df0fca42e48b088410f6e0f949828e712fc638442e091790551170633986c526a63a2a290c4c5063639bc1c98e6d039201c4028800901be008410c837108c6206c41e87cb05520f94339927b23ee3a1c40885c3217251c2231c7e122da04f4930871286370e4c73681c907a60a8406f90c3033615fc843831b1d02314433992d88637037c1c98e6d0392430c0cd800900e215fc89e90871cea0dc42e08e870432008418d844f0a8645a4a3d8463230d0c6e323831b0e263a2c4088521107e4c14738513d8996131474385811d01421e03882a1032a421c896c3931cda072402880090f961ed473d828b0506384492c8e72a10f0e4c010801f095e421c9e2865d06965fb42275087895e3a2c25d84b91d0e3a04c3e93bd0e66421a861c3931cda0724038805100121fd489687b50fc2028c8618e75227a0c3c74584b51d06114422a8e7f2606384289ec4af072639b4010801f012a02c489e865d1d1612d4ceb513d84fe113c1b6854328f5430e3fa916d04321b9e1b882668727002406f80211a5e03bc07880f31cde01bc1c986e721863a2c182830f1cf239d41ea805323ea4edc74391c51d0251f425b913ca3eb430cbf08e8aa1870e4c8618e7901de0c0c17f80f10789430e8618e7523ea384402780ef1cde0e4c1ea86e7015e029c03780090042025413c92a1089e1f2c0a087b51d0a46ec0b782071ce147d61c990c31cea0c341838e771cfa5f8c73883f107aa63541428e72a1870f5437380ef1cde01bc8618e87097647d4708969107aa52ecce651f58dce477e98f8e88a1870f540048019003e025486184b525423a0c323855b08a2115473f8e111d121bc498199ed0f621ee489f87a5117209b4190866b06da0af431581571cf60eb412f50c380a60f5437380ef1cde01bc00487cf0f4a430c73e91df1c225f8c73888f30de23a228efc6e701de39bc0378009072602bc010855b089e191c3e350c387aa52e474446e7872602bc05380ef1cde027c0e381bb038a3a1c7388e7d21565f8c7458e11012a162e7708e88872702543738e75258e02c405983931d16532474091df1ce20364cf98e792186162c74450c3812a4b1c05891df1ce24f441c98e8b33e639e437984b50166485c73e86e71cea03bc737806f30b2430a8efd4c91d020e4c7458095258e02c405998592a5a12ec25a916723ea3a1c7418e790ce6156c8ef91d909f6502ac2cc3931d161b9cb488e74aa5b03bc73781bb0dce39d41c98e8b2a5a5a463248e88aa5b1b9c73a805301de39bc0378009012a4b1c05880b30f9e225c051912d29923a041c98e8b242e39f406f8021033615fc24086730d9a0e7c74454c987263a2c25c8095258e02c405986e71cea014c0778e6f00de03c400480df2a5a421ca648e86aa5b0e4c74584b908b6025496380b101661b9c73a80ef1cde03cc00480df2a5a65dc743439381de))))) (q (q (q (ReplayFast.packedGroup 6 0x9fc1c78e8d33ed0e3e0e581cd071d3a36027807305e212bcad291c327ba009c32ac3fb00490c8ed0484cb009e025473c8f0f089e156c73693d310361ed4191865501610c8e191830d060e0c3c73e8e771d1607240388e8c9e1f0fec73f802f08063a048a98edb8dea3a2241ece7929b239f476d99e506da0f540048347260a20f442087b5229e67141ca8e6c9db7058cce146559db6002404a8e791cf619540ad922727a519561418e730f721e943d8916f00123c3c73e8fab1cda0e144658655037e39c27d5c7b122de3c3c73e82831ce61ee43d287dd015234bc0e4865506da0e1c1bd99e30275195605980a70caa09fc82c99e11cee4f44a938e709e1f029c1418e7306fe09fc82c8213279e39da76dd9cf005a2166059805a871b089c1c6827e902b0bb41ea8009012a1ed48b691bb0e26056c9e9836d02a11f1e73681c91f551b8e30c86428d970f5473c83231d06025402a9215012738441ea8e79060239d41828e8b0c920bfc73b915f102220fc1818e7d017a39c404999c90cb7002404a815302a2156c1b691d11d0d024e73693d307aa39e41808e75060639f41b883051d16192417f8e7722be44fc3d888112172024c96681348cab013c82c86e31cee39cc03882f5005a45121cfc69f05cd02662288e7f1c22013c00480951cea47b404c8e81073e3a2c1c98e79053a4c0c3d8913f0caa39f432d8e7131e239dc8fb836d06e2467c736465b87aa013c0048095037e16f47d58e870ab64bba32ac095072639e41ea84bf062260dc05891d920e239c427d85bd1d0e4a14225940a8b7b0704a01439f81323a0473a91ed1c22114473f84bf09a2025425c839f0162485405993d1053a477c73881bf038206f40dd8e7d1d0e39b473783811d910e7e7448e750c9212e47088095014e3b8473e839f1cee0bfc73c829d07aa4c0c8ef87b1039244fc736826d06da3b6a1cfc21922be19d440691610551026673a91ed1c22114473f802f1d0a3a24004809501323a2c324839f014e16f473c82ff060639dc73e915f102244fc44a87b10fc6016c02e8e710126025c0ad93d32572054c1078e870a8617943c485c88b7b3a2470883d526061bc43dc87a529ca681a1cfc4511cfe00bc74484bf09a20254058921523b202cc9e88e792c3a016c73886f10ce61ec43dc88530f4a1b2c4798e7c8133100c2288e7f1c2212fc04a83931cf24c0c3d8913f013202c48ec84fb2c3a1a2c73b915f0c8e1ba204cce1108a239fc04a83931cf24c0c3d8913f0f6a0f54188830b1cfa39dc038915f23ee191c1b88e6d276e3a1ca008e11012e114473f802f00b61edc40087b1227e027c0508e850012025425d8e8b072639e404c8f051cea0a741cf8311061639f473b8fab23ee0db48cf81511ce2056c204c5e907e208021cfc09509763a2c25b8e81012e114473f802f00b61ec48ec961d0ce61a2c9318e7681330e4c25f8299061e197404c80b08727036c8bd431ba98239d209cc7ff0f6a1f8a04cc4fb0dd100261c98e6d00a2002469781390132191c18d84091cea19747458e890b7a39bc03781c30caa1f3c3d28897073e39f4d048e790de2681c1eb86d0873f0e4c7368051063634bc04c84091cea16f473781c3001201bc32a87cf112e46943f98e890cba3a2c32f86570c8e037c0108019003e02541cf96d72b5a0bcc28f819b0d9a44f43398c510bc6196a32ac099081239d413c8095267516f607a80f705e510262048e110132191c09c83931cda0dc42de8e7d0126070c0988e6f077239dc92b915e8b7b0e4c736813906e239f400480990c8e0c6c2048e110b7a02543e38e79242a3a0c19194cd0caa39da3e3c4091c220c6c04c864700120f5479787c68cab0ee4737806f0f8d16f618183091cf239dc1ea94cc881304e41c98e6d0b7a148404a809906360e4c73697e31ce206f420488591d060c8c3238d2f1cf60a4c1488e791ce63a24a5d94b900de3a2c73786590ca643ba204c647060609e41848e791cea39dc1ea99e886370c6c7088139072639b420485bd9cfa0dc4290d2e31ce9102618d8e11095e025403480b106223a2c22a99d286370e4c9e9831b012e46ea18dc4af02720db41c98e6d06363a0c25884b509663a047458e87081239d41b883e5a4d639f218dc4af01be027c1c98e6d0f621f7409b8543012a3a142a28e87063613e42f0431b8f6244fc04b84af012a02c41f28e75061a61ec73e831b1ced0f9604c864702720e4c736809506e2457c73e93bf1ced02661c98e6d01be00841f2844f0a86026474184551c224f4c2de809f012e04dc89785208b7b00841f280991d06115470884511cfe00bc1c993d3089e150c73680df0b7a3a1c0e58137217268322dec0991d060f9409c83931cda02542de8e792426036c73e91e506e239d22dec3e501323a0c22a8e111d120e4c736809507aa16f40de81c91ce239f49e890ab1dc23a2a04cc3e5072639b400480991c224f4c32a81bd0392070c7388e7d1cde4fdc73c83b9102a39da413c02f0646454c26e8e81090651d240ace1106463a248dd86f50f721e94a7298d28cab00841f2844f0726026470893d30646150c73680df04df681409b409980420f942278e850a860e4c736800901be5f8c229826f1ce23a2473f81bd0bda026409b8e8b0fce464c4358e79104e3c3a2dec02107ca113c2a183931cda) (q (ReplayFast.packedGroup 6 0x384404980b3001234bc73d837b070e0f6c3fc8e7287b708749d743d5813639b473e81c9012602cc0308e11298209b6231809b81260184708826d01ae39c404d816f1d09026e1ea913f012609b404d8d2f07b60db43b084091cea0cb48fb8e77068e119c17d8e8b21ca155c39b4467881239d41ea913f07b60db48fb8e77012609b404d876108ce035c73880b300c2384402792c504ce39cc007828d114654d40dd941888cf024c13680db1d06026c25999d8889b17ac2e44409aff20f6e13685c1012a00240a883d51122024c13680d71ce2036c741809b0a8602cc05380611c22156c74281931d0e07049fe828d07d6451c7398e7d07b20f5c96243d58f62024c13680d71ce202cc03099d484db026c2ad8e871d0a01847088e7904da39d440a87ff10ca0f5474184b30bce19fa1eac09b0ab63a1c7428e7900c2384404980b301b239c40b781c10bd2080473d83f11cfa0e04938426d8012025413697f902a109b673c809b0126029c0308e11012a34bc0a385570abe156c74291111d0e09fc9e286471d163a2425d82f133b61bc442986d10f120fac73e409b801202540ac815331da056c1b68093016602a40308e111a5e026c74193d101b639c40c98e79070a0e041c4837d1cea39f4b9282ed037e191c94a409b801202540ac815331da0db404980b3015201847088d2f013639e406b8e7103260a1c1c0838906fa39d473e972505f206fc32386c482fb15a42b78be0813701842688009012a054c049831333920372049c3d50126132c2268e868127018470883d5012639b40e48e7d081202542c5409387b605f474184090126026c73a82ed00c23844004809502b2054c1b6815b0a421ec489f91f704ce09b473b80070c8e631c93280b11d0239fc18584671d1514860308e111036024a1edc3db1cfa0f5420480611c2202542908e6d0b17072c74390ab0b1514860be8e830812026c73a809300c238442ad8e851d0e179c40a88650cfd0f6e1ea81c9039a14821eac6cb1cee1024049809b1cea0bb40308e1107aa013c04a83db0f9601cc74084c501620c2c74588090c8e3cba404c09b1cea5a4448a46cb8812024c04d8e7505da018470883d5009e01c43e583db80c23844049809b102a39d213ec02f335905f62048093013639d417680611c220f540278095097e0f6c058830b1cee01c40be87cb0f6a1b2a0bec3db097e025405883111cfa0c2c73b809b1cea07340e281bf04fa3a1c7378e7123ee202c0be43db9d1612fc2048093013639d417680611c220f5404a881523be3a2441288c90de219247709a070da20f6c73e44098126026c73a82ed00c238441ea8095095e10243e393d31cfa4efc73b88091d0620a474584511cfe00bc02c87b11d1244fc324915e901320247438093013639d417683d500c2384420487c71cfa12d48558e8a905320247438093013639d417683d500c2384420487c7223d2026049809b1cea0bb41ea80611c2210243e38e7d012a12cc25d84b71d063a2c7408311229510260308e110126026c73a8009012a10240a8815306da156c74384b3097612dc7418e8b1d02452c1858e7723ee44fc3d886cba606114473f4409813e01847088093013639d41ea8009012a056cc7681590ab63a1474384b309763a0c745923f102a39f43ff8e7b02fe1024738438f86da002404a815b0262677213ec1c91cda0db47a4409b871e0c3c74580930d963a0c37984b5060e39dc038830d1cfa0ba41ea80611c22002404a82a31ce6087404d8e870646191c225827d02b239b40e4949a81370184708804f00120734d0888a3004e218404d42a3805a0afc10b805b0f6245bc15146cb871e0c1c73b830f1d16024c1ea80611c223a243788f051ce64b9c40886730cea209474087b5250620a21c7c38f1d0602548ee444d901239ea1c7c0930626025474480b1071e0184708809307aa002404a865d099613142268e8b1d0e3a0413d827502b21b2c746481185d661fa404d1c10d97072c73640939cf2024c744446789a23bcc8a983f9335a1abc3d8884708cd196ecef8e708b1f085401699ad047220243dc40938b82024c04a864924063a2a10cc26b005a456a049c5c10b1e3a2c0308095043247c40588e7701260c0c8af8e7d102244fc41f87b100c238448dd815b0cb64f4a10cc2fb00c2384404a80af0d96485426584c51d063a1c74086ef1fa6210c0e381cd043239bc73e83b91ced1b2e03086cb1c21163e04a92028a436764736409b804a0fec2018e7f314e3a02030d99d211a026c74580611d06035404a84bf016239cc2908e890de20ba41ea97e31ce2192410a8269218a45b415f88251cee23cc1848e7c8137018474180d5012a12fc05883d52fc639c418583111cee39f41f8908d31aa39ca030c5211d121bd4bf18e710012025404d8e6d1e1e163c415886b243e23d4743855b02b201840a9458fafc639c400488f31cfa39ec0c0917281373c3c742809b2fc639c40de82ed00a63a2437a83d523963a1c03484531f5612d42588e8b1d0242ac2c78e7d31ae21a27d5c2ed00a6423a04dd7e31ce206f4176805307aa3a24039809b001e3a0420184c51d0a059490f88652ffa45b42a1925f04d13c3ebf18e710bda3a121c7ce790dea0f5426684c51d163a041c7821d044a39cc9e68e76871f131474084cb1d0e133474583d50012) (ReplayFast.packedGroup 6 0x129283bc6b12e5d3fe6317805d295e107209cc13930f13fc60b58f7f225649b27eac0e30fa93f4e25b93c89f57013c17691449e9309cc8844f2f88265792787c0ed2be93c1691097f307793bce12c97d89dc3010cb1e4edb81d2073c0d14e8d81963a2e021808a9d13305c1058f749d0f09ecb8a4e85815e0c1417f86969d0731ac6754e818d3a52f273fc66920dd39f63c9953292071d34b42978b272a240c0ae94b69cf73d6c3178f829cf31a7c15982e49cef135c37b4e75914e20bca2c86329ce71a8c3cb90769ce31e5c9c14e6f8d4a0934af74e6db076592499584252cc539160a183472b8538ce36998609c231b5c9464d2fafbe0da266ad4270c81331e2098630998b10e4a794cbf8c2e5c1a64cc77f09590d9e19f83a502320d9a62ec76d02e21fb447748c9809201040c7488f867e0e948844869865e1a9492448598e3214ba421c24b31e921061028604907f008400e8120907b04140838a14905720ac0828107143920ae53481031699202ea7d880b0ae615d462e4829897a4492413d95532b5206e26393f2901753ec4058ca6902b13b4108480ba9f615c46334809901241343788ff090131bbc3798ff88ff316c465f47e5993216d466247c7998e326c66a47a3839e632a365c6cb139a26a42b189b88da3008423d46cb8d965d3c4cf46cb8ade55b2362c6252e1d161e230888f0b0d19fe7228e328cb710aca7a4655875a60fa2e4c72b0e5a4cd22c2c5090b0917063eb810e8b170dd42a290fa8a431594b1044678d3e649c17086ad2871118e2069848881307842f043e58d3e0acc34a43db823e5a649aa43d588e64aa21c7c257023e0da21c1c77f0efa128c8ae84aa86f3073c04d97fe86471ccc395839886371aa412794c284db12cc0e688a284d70c449d9409b81d2068a04cc0e106e21e8a04ac30525c1024e24d9367003a58a2047c0c5257901861fc93c2801f1b8437484c90d29003624d808e8013002473a9a090019002673d800905f239f417d8e8b012647b4741809b1cda0184708800f1ce2058c050809d01660254739802d236e1edc3dd880110d602649358e870bd623d4a7694888133002404d8e6d00c238440078e7102c6024c05980951ce646dc3d8913f0fba0be473e809d015234bc1b6838306f204ec13585430c8e5c9204ac00905da0a3473c400f8126035c006ce7900120bbc73e82eb1cee0bc474582ed1cea536483940098136024c05980611c220024007809527a212cc25a800d1d0e3a2c73a87c707c902560308095012603747388099339e026c73680611c22058c04a8e79012602cc8db87b122de09b41c38e7684db1ee43d280951cf2003c04990731d163a2437888f324e239f204ac00f0012027c04d8e6d012602cc05380611c22025406d80d722ce3a0c7388e8b096600340b18e871cea49aca608e7c801f00241b6800f1cea027c04d8e6d012602cc0308e1127a644c2007c09300c238440068e8327a2036c41e8e70801b018470884b3096a3a1c745865d06450026136800f07aa1ec48b7809b1cda070c737800d001239d4a12831b1cf20ee473b99cf070f085c9e7400f801a002473a9425012602cc03091b11c2100260308e11001239cc10a80930166003400787b1227e099c1c7916f070e39e49e78e7704d2026c7369425077252940e18e6e871f00247398215001e1ec489f8267001a024c05980611c22013c1c794251145003e0048e7300c2384401684088013026c0308e1127a60e1c73c800d284a003c1ea87b10f7644fc4358093013639b40de8e7127a2072c74381c31cde02a40308e11001234bc98583db1cfe3b6c41343db809a0fec0128213044609a42ac864724c90f5604980b300c23f52007c00f01250e1e00694250637026c736809301ae39c40de800f81660184708804f237d003604d8e6d012602cc0308e111cfa07240068e7901ae39c40b1831b3416003604980b300c23844027809b1cda39f40e4800d0f9645b445187b1001e39d41b88712801f0e1c04d8e6d1cfa07240308e11009e024c059800d11461ec40078e7f07aa009c0168e73043a002432a43d5813639b473e81c900c2384402780930166003445187b108c5003e0308e11005e0f52006c3871cfa026c736800900e201cc001800f1cee3a040068e73043e622c73f83d50f6244fc3738f051ce90f5604980b300c23844004809504fa01649e8865a801b024c73e8387001a39c49e880611c22000c0598e890dea016c3dc87a523b500360308e1100de39bc0398e81001a026c73681c9012602cc004809502c60fc48db87b10f6e553441d87dd10023a1c46f99e70b6a0f8a1c3ce7d07aa39d41c383db1cfe00240388e77044a01cc7408093311639cc006836d013639b40e480b300c238449e9813488c70184708840990b2024a09ac135225e46da1edc387001a000c1b6809b1cda072404980b300c238441ed8e7901ae39c40b1941300b10f6e1c3800d06da026c73681c90126018470883db27a239c40b181350fca210498243db86260db404d8e6d0126018426880dd07b61f7409a815b08121eec4358e89243e1794105440980c209f470843db80c238443d8827c870f0db404d8e6d0392024c05980611c22013c45187b107b60e1c13e8e7e87b7024c05980611c22013c74193d101b639c497e8e78870f026c73681c900c2))) (q (ReplayFast.packedGroup 6 0x2832b10ca0b2cc26184ae486ad24c20d1c50495ed11fe23a43a7834f0c3e58b43349620ac5b282cb3087692c434504ae8847920ad4986b3098612b921ab430f82b3077a581c1e98e7f2ba14626b30824f29fe39e437180cd16b9415eb3096070e5e1cd493089230d5a0f94159869f23120f04935831120ad5406ac28a16a0af0f2c1e38a131412116cae495012bda23f4444962d142a415cb10562da9ee16a462a518987960f1c509834f0e5e1cd40ca954d2bba57248c496218ac22842b03d26112460acc1de99a52359498639c83e505665a5c3ad83472c2e59e4832933c941b28341e39260abeb19ec056847aabdf0cb4ad2808129fe11e48a096d703424cf2368c0a9014a029c368867aabcb019410280dc9ccb418c6738cbd0ac6323a726ce4d1ca21bcc7324e4d8dde1bc4726426f82ce09baae1c1671f293d8e0b38f62ab67416434855a585664642ac6c5652f7955b6264985aaa7b068428f80f8a39b01bc8e655398a8a4b8aa51c0bf29464c0aa9acb710b7e2d52a99d6a719bd19de2428676a5331cf494c506ba0c241acaf65317abc64c5cb6e552daa5a3e342f396e4aa5b17a4b72552b8a2e1582a8cc13314213b8e0048ee305863b925d7c82b128e042c4b74b9d879e27da4bccb9d175e25fc2b28978975f159c2b98bae973b25dc5ce856d174953ee25a95a4a9f3412c3788feea9e7340c684866319f533ae649857119d52c3eb6b937696170f24bdb4b0796162c3c3318b06a6bf10849af54ed805602f40b48058a3a301c417587caa39747448e554e58f2e16a42798715095203348e754498826512466354df8e5e1ccc33051cf8952473c251447f907e11faa6cc4c9290153369c085412666532628a8120a8e31454a385343b22e1cc49a154c1828e0e9c9a85227a44e5002a5ec56f284552ee264847aa7fb093c19796f127fa127c1734ecb8ba665f270ece1d02ce3b2a70bc1651c2d2ade55f8ab714da040c5a854b98042007409454b7829a03e2a57d4c72c59387ebed8e1ea95701bc2c084b72e91450611f824d00493ed610b82151f69387e3b091411c3d47fe28793809a6734cc8ff54a9820a4dfaa52d4a532a204140818b4ea94b26a44a4810b12e13e3e83493f89edb3b5cc298f0a9ecf3db47b386f11f1d3db637a86ef1ed9526e2b99810a913339c2b88c8ea8fb13cc38a5471810e0482a2cc2f905ea3eca930c3cf1471481e1939206939349846088a8d03de2722a13c9cb131e07cc4a35425849e5bc2a0ccc1d078e2dd2a09c0f133f150363a385090b621d9cba58548a8170f445484af795ee0f4453d4bb18e921d0c5d84cd798d6335aa00c11502360092977c1bb25dd48362d1920ca3cb03648f251c18e9647028d7c663235d44960dd9124827300bc09c53fd8d421c52373c2f90dcd4fce3a69684a7bb1cf4ccb53d980e2643295cc1d525714f560679874a7a71214cf850d98d564362420c4f910814f4635594aaa79f1974cf7409581b6025282ed94f20b94f3605f990ea79300a4c34536f897a4dba9e1c4c930d94ef60b09880a6a71d949a953358d464cd2993c5a3264d4a9e34d92a6a7731a64c79449f819e127a9dbc34d2dc14ece1a597e6a72b133ca6f538f896a5d5a9c1c7570cc143863a690e0a28f05bc8a3520b8032482a71ec1611c794d7e2d297f0a6a71d0ca8c51b98b5246e299dc3492d654cd63c99666a63f19cc164530b81065632982c68f0d2a1334a9e4e399c720a7297ec0cb23cd49d6287927503454bde065808aa1ff012487f52ef816e65d2973c121024a012c9ba52e38386639a970c7e122da66ec9764079858601e296cc04902411b1610f80e70092009418481dd26360ed489a86c502a54b360eb9070a58f07649df50b58b2642d295ec30b0d164c6a950c72d2a554a562d387950c054a362d486a709da10b42514a1b8f2e286a931d2f72515498693081f103f2291a930d6071319445e209856f26bd1aee2ba911722150fce1f9938e862f0c5c35d86f8a4bf04149c8524190721cb49204c5d82663172762c6ab07763b14b6b518da31a533a8cbd19703525c9a92bd26508b1491e08d84330a79489e2118538a42f4f643b450d9885a55aa37dc78d21b21bea909c10527a948369ba9283264d47d62d38602a3db1ceca5451e5898609aa8f0c56d2f39477e437998ea3bb0414a9c998e9ce31cf473851db882661228ecd16120b20ef28e8d1d119fe1afc68251d18d621adc67e51cb9a0634243578d06a38b1fdc0a851c18c261afc32751bf97e2042c52651b7885a52d28d8cc690ae626ea8d7c60f2b766134a6951ab8d2a1a3c8c9c30b0dd1461ec9a8714a2f716ac29c5179874e0e8c0924c9d993a3ffa8b9c13306ed45a615c822ea2cf3d7c78a81631c914586186827ea2bf0c348adc1d907d52276444889d036617c28a9c23123051b8e34d86e2a29f145c99c5145806a1064c68807a86470c8c330513d8ad2533a898d23724fd38560b181651c291c0e0de81fc8dff1c0c37f8786a25b05ac7bf512b82d649b2892c169302d448e399834b06921094a5a511f8206041c51d5111907e18a4873801b024144263c9997ea1df10b4c7d50c587a20f2c569406189720182796ce8f1e59430e00d801f024542ce0539676a11f0d849e3508dab664234082810b12d542364d181031691421e25685a50902) (q (ReplayFast.packedGroup 6 0x1cf4b4c925c99b309ec1cb875f07325f24222844b2fb6054c03180ab014a664c14d914106692c165828cdb0cce33649058dfe960b593454c941910860f445825419ac9a5062905c3a32415593633398f3152a59341d19675acea290ab26d64d07a62a74b01844b14e563ce33398ed0746210c9058b0387a22c0ac76c3cb079e2cba905d0b710861cfc1a3875f04f60e7490592d32f29639e0a69770b1a701ac1b398d2b1ab039c1ce58d3ae3604fc01257f7a7665fdab8dc27304820a6a1b3c25106cd23ee2da856929dd0e9619f9453074a23ec1b14ebd9e1e3af228cc5192a1d41de472906911ce22fc83b971b26f963460748122b15f11c41c158a983e26642c53d7bb0ded484e2b99212b107104c9f356cd82ba5b32c40c1e126ed51f6351947cb0ff10348ff552b8b9654aac3ec79709e616a4305587b88f21a3ac2fc13330bd61c635895caa8d716a4a3546dd8dba1b7c0585583805a49e297fc6dd098a4bfa23fc47f2dfd524eaee83a0a1274c248c3508b8a124872807c50f2a1d401e82d853a8a7f14fcbb985150a26095c8454ea586323a92802c0a721253c060e881569c6b02a405682069c4b389471a8f5b02ce3c0271ace251c693aae79b8f31090a3cd2754d0071d56121c2428ea89d5740142458eaaa00f3ab48078489200d389e7138f68a7d309d4a47513da1860da23d5d4930f5644f29b5c73f1ce544c61189870a22f0d041d69384915b0e04c5a489f8cd244c244ec71b198d1c66473835311b91c5e20991170e2e1c644568630835b59b4ac141a98b6206b4a11889f10da06a49b541ad835a22749f455cb8f52649437c51098d4a44229b6c46126d944c6b3695ca810762ec0d0933908e61a641dc91310d2642ac27a808326615a9615996a507c961d6c0180cd066961c61d690b6a50b4a141dc98baa50b1a7423983d50d26187c9425869a6721cc4c34586d81f64d52c34c5a508e60f541dc859aa2cb147c8b28024b0cf48dc39b585b869e0d04090585982265e52c26c5a5245160fe12097710c4a3a42c1dc11d26c160de0e78206b02f66d4012905b3023109c8bd57f99d1a048409280ed107104d605f8134afe3157c3af844eacb31e5cb2c57ed81ce054abf2d7e502a531762b68c5ca1af15a486b5773aee60da2bf1d7e306d15f9e2b390ccafc71cd4a8d53598b464d62bf0d7830e5a546ab84c6af2e115f6689f87b126015ef6072978aa42f199c90b579d8afe11eabc5c57f03315dce39a853eaeaf07e48c6574f84a654baba5c73b0d5217e2b93c56d03de317290bc7450d5e485aa9dc569231921162d8953a87eb21141fa570f8aca62a2b83c1c103f95b86c338f20a67f1e5c99f56b3a99e1eaccc756a781f6663ab48c231216d5a1626893d6a67f1a9499f56798d4210c484256778d5e1bdab33ce810e624ce2b31c60f0cc618c2b1ec5a7268d58b615c83c2ac4f0acc99e83c10e660d1c0f091ad1245588628890649583280c1e78ac0ac0f0eec39b537b886243ac3be877f26f557d635786778cee1bdaaf7c105331d54d61a594c095c75dcc577856515c5540624388d8a9b7536c0cb53f994fe29c42df8a92a7b71e043bd870a96c31bbc37a8ff696a72d4ca9a8b60a09b1dec3c186029f2f3e5c2f6904ca4c31a9ca614f51868e0ef2758cf771d62069c7a84f4b8b7e29ea752cf6b1d4a069c7a5458988c216225d8c747176144ce258848709b644cc03e4f338b4e1502795d05b0a7d202eb8798248d97202c3654f1b9e163cac1f88f1a9e5b500429e4be38a122f8a20ec52b00721072748c7370a3f147c28e80249d1f3a3c7968e9109163cca40ac6ab102946260e9820ca2a712d437984dea0af182c0ea860290b321bc42c48d18ed2239c45f9217057e19e2368c7450d5e589c23398af242e23b4c6a87a9018e1bda233c74527b50ca6b3082b306520f9436880a5334a0d3c233832f2b4a53fc8a084712c8d119eb3082b30652248c46883e50d3e567400784672312285a368d6610652248c46886d114320f9415983eb01620ef41e0834f2bde068a468c6df0dae2344ace43298da25984159869f0e66187c1de99a511a20facace831106521a4c82b95a527aa1e4c38846d1acc20acc34f83472c2e0ef41f386d129fe39e406680b11432189430f88d12b3a38449fc869294330f9426489228da359841598347077a0f9cb0b869f14320f9449184c901621b44ace800f24c2093c50b46d1acc20acc8f595a5010a57bc3684a19846259841598347077a0f4cae4869f0c32187c50b8a1911a21d2cace91530d261ab43c688fd114e4e4c33296712ba1454e30f88d12b3a1a1cb38905794325744468959d2cc20acc34f869330d6248c50b87330c4a0ef4cd2905714120f9c8a993f985661a7ca7f91eb08da11dccb280192be9415e332836d315e08c4a7f832907d523463768a192a02415c50c88d10d6e5722468d66105661ccc1de83d30c32285c50c88d10df20c4ca7f8231103a5722468c3d311a241a49fc95c8aa0359843319500a0af282cb3083e5124613243568a192b3a462450b90570df2234c453954b04624224a7f5057acc20f9418995a529fe011411891832ba2581c82b84792dad119eb308a0b0566187cc3086ad2b9249841a38a092bda0f5c3a789010f525884a7f8467062619a437d95d120ae5e141ea8a1509ae) (ReplayFast.packedGroup 6 0x16ee09e83a70b76674487996b28f570f2ca4645bb827a6744a1f98fa827b674409e8549981a0f2c544413d827a67442dd854913b2308464083c71962419c5bc88e71e8621bcbaf45498b76674409e977916061eac2a489a1329e317a2a4d9d1160604f4bbc85bb0f560f1c44585b50a925d5c4b447ab93122f9c5fb87ab165e15261d185488b7716ecce8887b98420f2c54e45bbb3a204f4bbc8b0310f616ec62f85b533aa298a2ddd9d10b75222e1e58a728b770f2c2dd8a7290f70e9c5f38bf731f6152628085b50e8a5ffc07d939110da21dc2a445bb8b6a140443d413db3a226ec0798347027a337c6068c6d25ce27141e38b690e7e0e8c85b97ff1086094412080fb1d42202c9bf965f198504f6ce899dd027a3a6ccec413db3ba0d1c581874533a203cccef813d13b232041e3876b16f2239c39f83a3216e210c437825104823a8454e998b1016597c667413db3be6774581874533a20f1ccf083470a860db444581f90ed65a8c47388ef0b7621bc3f688a10be655f41d197ff01f63a840b881752b2a037c09e912f04f9222e1a380f312d21cfc1d190b71086222c12882411d4226fcb2f880ab3c30f2c53159dfb3ba0d1cce880f318422f9cb4d8b2f0e7e0e8c85b884304a20904445880b18063a84b2fc3470ec200840d0814d32ce387c1e1839d07d265e4872965eb3bb26ec97380f2b3b72714cecc56f13412c0ece889bb160546362da918cb3af0f3c52259d38a3e167ace8d9d333a167560f9918cb3a719944dd83c707920f2caea884313fd5c561e58a74a5cf0d1c1d3806b327a1d840a392e7305a5c549a08e4504e665e499984470886012ccaa843f1e1e5d44a4280832e45674633289bb148a19944dd83cf1662210cce7c3d115ad6736607856917f150fe08e943f0846521ace4c6a523d61c52ce2ce8b05cd670ea998cc2b37b4e540904cc99992633422c59bb8e62165accfc6990da61c2accec79723e9665e39e85110e6d65fe2198459007e1502cbcc4eb09f602c29aed35d11f9645ec8b870eb2ef103486659758b2e1e0c39b59718efe128abbbd77718d9657615782e0b2ab0f9c1f480b087330e641ce83e72575650660699091805645ec4b8468aa536004a9458ff823e645abadc5ab2b4614ec29c84272801568e2d5851320b6500421c8540a9bf17840ed859ca2271e5c3519112a72b63fc29d50d58e8616cc86a520b8f0a1dfc38649bb889626ea8d8c5d30bae4e52654c2c90b2d258e4b189610ada2d0a4b1c5650ae6258a4ddc0f3137621a49059660935746c42b2856d13552c26ba880b093775d6ca6f8b091376482c596827b165240cc65454dfaeb6537c90595a2b1630f2c49d54dfaeb6537c905982387962842a6fd4df1377608c4dd95c907463a22c11c44501e61d7c13d83a7304601accc9829b065e5dc4b2b575b878e5d6cbd2c3cf14795d6eadc958929bf09ec2b48ca9a202239443b90690e86580c9f985b507a61ab4a6f97a493775d6c654857513755d6e2b4975aaf4b64a4096854ea8331444a0c555f94860f4456a54a189de1c3aa26c44901612c26079844504f61d7c1d3806b3046664c14d9771065e5982582c1e1016103ce0798b0916094b9e28783a700d64cdccb892473162111c2218025200a4fd4139829c961319a43328c250cd219941e397a510860f24584505f878e2d32743c6692b3a19a4ade4a87879e2922191c3a71d0d03ce2258b050cca19a407983232f4a210c58483d115410c8e582866932aa03ce5828669150e4b9c079905f16b503ce19192e704f61d7c58286692abe5134ace833f07460e641ce81dd02a6039c079951aa89b0c8c9738a87160a19a482f9940a5cf0f3c543cb050cd229e4aaf8b050cd20c8c4a3906711ca2a1c50e884311992a1e33489470ada09ec3af8351289a29a49738a87068e5284557595b878e263a191c3232abf2c1433286692abe2a84cad97a510860f44584595b960a19a4caac66532a30f1c61258d38796304aaafd8d3160a19a41e7955f20bf210c82f5941969a47744b758d3b2822c1433498d3321e2a3c53c89471492653e2da9756b2832c143348aaeb21f643c652856d1395643e2ba8569136d634e58286690ebe09ec1d39823088a01ac14d9771143a45041e68a02af2f0f1c5ad571baf2e30ca582cb05321d08161d3806b31620814101995d04ee5c52582c667160a63cc582866715292c162258b04a87f0e9c035971b06ce634ca1f8024b26f0e9cc1192d3004964d621084a2a87f044ca1f592587963072c8bc11700492c16582990f983a0f2c54c4b058cce2c14581ca95079e2dcc4218b02b21b199cc79c3cb183162662b6856513412c165828a7307962fda191d8f3064533662119400960b2c1466c832310826264c7dd8ed1485626666c8b0506462104b59c3c72afd210613d875f067e0e8c1cc98fb07390c8e222827b0ebe0e9c035982333260a6c8a08323066a5e0442043238ebe0c8a66cc75f160a63cc66c96b32be64b9e2d0873d26f24d8497380e92f96187cc4c56b38a461594a3196b299b363cc13d875f067e0e8c1ce8cd931f707740a980e7220963ce222827b0ebe0e9c0359993053663ccc1197712282547c0c9909106470c0c1828322b0470d2cc1158f38e7a14449b0811521fd57ceaf98b46ad330f1c4c4564d868e0efcc0083a0a833)))) (q (q (ReplayFast.packedGroup 6 0xfec836975f2fb60f4c0a4992888c72314102843b00ee118c3338ad7210e30145a44ad780ee421c2318667118a081403b8ad715e5118e462843b00ee118c8438b4c88c701dc8438077087608144628b8316b6118cb6c413f918a01dc09f952f04a62c343338ee5169225841d38b6a9dcb01dc09f8c85a54e1034a9782530c32646446282052cae61245b34b6ba54e1a6c30c873b0ebe09ec9d983fb2ebd2c3603b813f2a5e094c30c991908762314b6c413f918a10ec03b8ad7027e2c343338b49264a268a586cb4d264a269a09fcad700ee231409f8667190a01dc4628ad7027e199c102932515e72d645bf968b08c7118c748413f80ee10ec462813f210e25ba09fc0770876231456b8af3040a0e9c8438b3317062d6cad885652db21aa4c8c8e911cda103409f90cd303221b41e98f8e95e7421c5bd4ad7840a10ec6028076918b081403b88730cce2b5c57986192a5e646411888c526a62dac1e68ae4918b01dc579952f0d361864c8c92a715ae21cc102873b0ebe09ecb63845107f65d7c96f93b3051a231408385731dee1bd47724af395ae21cc333820500ee2c34b1b815b13664d4c3b588e710de0f34a539531081a2bcc748c6a92ad52c365868ad790e6199c102843b00ee2b5c1e683c717d241146024ad790e6199c1028077079a0f1c748861932322b5c822d52f04aa1a6cb24861932324a9c39d875f04f60fecbed9937129d3a461e38667087601dc602935313160e9c5fc8565262a23fc5b686a9049e39b49d4813f3036308c1e9937d18513016b63875f04f6133472796d123fa5a8a5b5c1070ae657625b1cbed16830f2c5344b0d82b6081421d80770e76185c13d96c7099a0d1c8914873878e0f3c21d8a488c831834aef4243884a1902102c43b00ee112c12186e1040a21cc5868b410cce3214748857316d6421c5608b3316fe2cfc5b186b108c23012748c07708962c345a08667210e2d22642d08712d52d0603b843b161a21cc121820508961b848438b33169a2e0c4b795b10ae62dac5608b41180b58748224b0d90e601dc121820508962c3433383c713162dac5608c0518521d0caf88be8961b081421d83c7131e2c342b98bec961b10ec03b8243040a0f1c22583cd184a263c3a2876b11ce239445f9069161a32446458c09868e4e7a586c7450ed6239483488e7117e21bc08394a72bb2103411886450c821aa43998b11273e2c325b5c7610d4e4a34736814d2a552b06b0e92ea90e701dc21d844b10e6094c1278ac12db22d96333968a958301dc439824f04a610ec2258ac10cce2db2439c43b00ee090c102844b0dc22d94333887331ea090c8778b3316d62cfc5bf86b109ae5a2c354864508a204948468efa90e701dc2258b650cce081441383c716da1aa4322840d13162fa4a53887311de44046144b6d879a5a325b2c43b040a31ccc7a843b00ee43bc1218e910e660814afb86a90c8a39b4206814d18122d345b68b83322a2d945a095ae981301dcafb86a91cda0534322840d08763a44399820508960f1cc8a8c850e8a1dac473886f17da53c46045915824a54f2afbc43b2e5531ceca58c730aea269a5a0cb41166611845b24ac1879a2b02642cb7b190a340466895f713b93a4603b98f532325982121c7610e761a6ca9792a71d2259241a393ae840b051c1d3876100ee1cecc8a825504860814035982d03223c3c2b0844708860754bed8e1f0bbe516c984863b08b164560a383a70ec2081403593a90322035c722820cb13365445bd577984aa090c012575fa986592412a8024aeaf416ca46528d885a4a349538c50abb31dac473886f105e57641ac56a38c2e1d7c39d86610892448ab2fc6410c8a1cc4c8d461d8c82335430d861d31fd52be35494ae82930e240a497e4ac33029c05784fca2471d7cc148e4f2fca64a221dc43b10d2448a779d8ff1de55236a00951a887710ec03b86a108624214ab59660a8974b242d1948d0ac14ea603583a7053d3a4639d86192a4510ee748807708761a84891956b065e56147f9c24f05ce127c7f9512380ee5984843c25331e930fe2b78565187d3a4603b86a11cda0064b24876522461ceca25875f2de6185c13d96c70636112c2068e9104a61ab49d4993709fe1b2c8439656aabf3d9474c82c31ed12b4656883d1147d5396218863ca91b0784b914ff3a3ce03347f9414382860fa41cb535b8ade0f2c8db417d82fa2fd42b28be4a36f58645305087a20253bc473935b18b510ee350842d2bc246dc87784ef254e186cab5843b291a1a842529087095a13243bf9914a91b02245a58ff2a8cb633c0f781f3138d18fe0738121009218fa9bfd64705c518f6c0e863d0e621874796463f8c8a18fc21e932aa5cf13d427380b0a31b02a4056820ca22701a492b4b69a1ce5f2a079d1130d462da4a724077b3a203cc03b8869225f16ecaaf49b1b13226c462f5067a876607c22c49b3936631842b689a2936715cc2b289b29d4313dc3cb933324ca132c266994499b30f1cb454b698d5a5192581d0e72a4527f61e58a6480ef674403b854893b34d8466c937480ef674403b887a937f038c0cd407780ee67441e3957d108616ee1e583c913f904f61e5894080ef16ec09e99d1131215d41058a4303e201dc8c68bf680ef290c9478bd5079e2cbc1d18843216e2b54128807701223a624ddc32f29fd) (q (ReplayFast.packedGroup 6 0xcbcb2b930b09d64c949ad945105564aeccbc81e1059254741d983b92a260f4cb23886916a6112c49e85750ada29c41e58bf4927b26b47589013126e24f4230894496a721a4197876507661154225829d04c257245d888f916a64a341e397eeaa3b55c42229400a6b759242229140a6170cbc35280770eca0b9cc898e8b0cba54c27cfc70f1f3e4882930cc973385476e19786a50636093c37551018cca2de2744cb2f0cca2cc2540c7490e8a2eea375d913091f416417043318a9e1a9403b848f014e029405484fb33921dfc1f583312616021425684a9084265ac2404331891e02a4053854f09f60cc438786eb0caa01a45408e6f88b2111421f4a81810239ba247c54f091e13ac19784cd0e1d123e2a78655091d1a6e19786a50d36396232ac31b21b23fca247c54f10d21d942478655220258da32ac54f065e123c32a84ef0e1e287c3bd86a515023964125922105ce021c1a09355024603b496e4a818a9e0cbc247865509de1c3c352968d091e153c197865509de1c3c3568a1f0efe3a2411f824d15025722744c48f00ee153c3b283b3065e1954277870f0d5a287c3bf88690d4a644c1738275010e3a24540c4ef0d4a41b4a7783d30b5e59241649935004919562a78869150258dc19786a500ee4c9432a869ba0b2092c34d4a818a9e21a43b28a812203112c3654a818a9e0cbc35286550682092cce283688cab153c3b2832f0d4a01dc1d99635046257243a1910111ce229cabc8a0d16665474a3198ed2bb2285a247c54f10d21d9419786a500ee01ac32a965d2cae4c94155848f04fe644c1188a812af215bcac54a8180ee5b7c3b588e7114e55e45068b332a3a124ec769674891f153c352832f2cba4c9415580b10542595c434806b0caa112c247824d15021ab424995c900ee2ec43b588e520d2239c45f94ef0b5e0b248ed92612e5e2cca8edc19f33a52a06247854f08961a94197965d264a0aac058886900d619549058445092601dcae48bb10ed6239c45391412c920f4c23e859b046223e4abc8a0d16662d4ca8e8c972b11123e2a7844b0d4a0cbcb2e9325055602c4035865505320b9c045801d08fa19742a78869091e124e0be935b2af1123e03b8bb10ed6239c47290692b92216c453854f065e482c2cd870f09a21a94173807510d2124cabc8a0d1666547424798ed08c22a022cdc19f2d46166c39a8fd08927216c03b8a0d092618bcc768a7323b62a24b5a8a2cad47067c2ce565d8a9e0cbc35284ef0e1e5974b46d7f30dd64884b2480ab07820ef40d1935f1d8959762a78a1f0efe13bc03586550d4a111436d80b12cba0934b6b99a51fa20b5c16484a8acbb13bc035854f065e1c3c32e8298acaf006c11f984aac93008400c96e320620aac0ce80b084af095c08c935482970d3c28d814b033a03e2b1ec8b90cd52f465e88bea99435974bbb4ba98e8a2ea25cfc97b0ae62e7a3f2c7e50b663282b1bc8270cca507a2a7c54f0d425984b19ce6d2c9257c2b01cbe90ae6262a2a7c54f2bbe199489755f7a90a5d42af8c34f2be12b7e5038adeabe3094c86380e926a9577eaef89ff07922912aefc3cb339d28be5c883cb145d54f61a7953ca8fb0d049cf541f9d36676a885c43308465f7a571c3c915c5153eb3099890a9d281e1e58a0695bf29341e88adea0fb0f2c1e489ef13f627dc1eb96028a9f598403b910b0a9e577c9b5947d089641f48ed83c92a2a507c4fa51db948628e451d91db1479153e885966100ee577c1d6854f20fb2934503c3c9140d153e2a783c913de27ec1eb9603089627da2a7c7431446290449a907d0aea239443b844b147a16d4099854ea217598403b910b07a20f2c56a8adf2bbe4daca3e989b08962b348ed8acea8fb0eb41a084f7333a58f4a3e8fd11c6a0d849079377040e5884c8b80690531442eb30807707a243141e58ac715be577c1d6894f20fa15d447788a1221616d42258aceabbf0d0485b97ff219203a4ad7c4452ee1456e1a090b72ad6456c864556b868242dc98d83bcaa63482c38784510a8152fe0248024a27b0d0c89e547da6c213dc3cb999d0b4e415c88a951aa89765e4387541fb09227da9fed22f26f23142833d1fb20cd2ea63a3874917513fce352832f1fe655aa9bfc6a527f94c969bf82e0a62b032c171515f877a457c1e1447f88fe66f49b0528da83e5baa807c73d201d498683694bf32820f5c64b8bb4a3fb50049a25123999e16c4658447f8342169c28895130b3a173423f50d18e861e32822c04b02453e3e12992609dcb0f5c9be4c8586ae567a602c4510e152db61eb959a96d71e5ca3e4b6585ce3b8438a4b0daee24d52579d767171d2b5e3108660918b38d4302487381520cd234dd633053110ee182829c840b5f2c0914149904e199c639413f853e0dfc14c407780ee10ec09f820508624a9c748863f029230145b28077027e10c431f843b040a3a44b6c463f84a61872102c13f087601dc4398667040a10c49538e91180a2db231ed05b0a7108161a882048c374e04b2f85130a2a5de2231c43100d6494430d851321a1081609f807702931d842878431269e661cb2f90d127021e14399863d0c7e512cc13413f887601dc10288c5027e056c231952f04a61a6c5a68b511686199c2b6814916911a6e03b8c8508c5052603b952f04aa4a9c34d86190e7609ecb638b6b0d5a) (ReplayFast.packedGroup 6 0x103440a84a3010e116c091867d01d25a1a617c25517621da4472906912f22a9c61784ad895a5aa252ec2550ed25a1452e93e716c6104cb685685ad0a2a9a52ed07714ba0f2c5f8889f17bd297652e81ad14d95a1612a87692d0a295c1e58bd9035a51b252bc25514ae06b45334c2f91ca21dcb4a83cb185e2fec2c28c06ada32f6c1e58a58954f2a9c1e58c2aad0b2a5c1e58c1aaad31aac0429568895b1aac043804b05ce12b41899684ad53048c01080e931ee6204cb55695955625145188a7721c22a12b45c04b08b15946cd296949dcb1b2c810497997621d944db89ab12f25ebc77297b6ac17012c21f5595a31661c4476551b98764e02a7ccf9307e240d2662c15f1e790d0e1a198ff198a5f7a475cf571dfa3e4c4758e66a99f182c365544f8e921d9c47687a911ce22fc83c86110d62513cc5398fca8db2fac83b8bf0a1e30d048108f3d31724e84bb04d75826635d487852eb86821114b2b4be397c62f82886c3ad2fbe5b427cfc3410e7e50a4308823126aa511408f86210e6e416c13a822f2eaa198266cc4ed08564de422c8c5122ae129261dc433084663fc82d951a96c31114c7f453f8a72150428998fe884b2d84a7c425584aa3e7a198ccd92d525a2a12ac2550a7e094c1a2836901f659d4b2e833100ee51b4466913d0e926464748840d084a03a40738b631876497c4db959e98772d8cb058c73221a565212ac6670a7e094c1a2836901f643bcb3a965d066201dc89e82552bbe6464748840d084a03a40738a2f0e9230ec92f93e91366533c473886f219a27f64fe8be8a4bf42942e9937698df0f2c4a14c3b8cce05243b588e711de21bc450853318de268c61d98a914c90956129913d06360954af881228a7f497c198853f25d60f2cb1a4bcdae32508229fc0770a7e0cc492f8bcd1f3e2334b28824b2d6e4d5407d844b136e1dac473886f2dd60f2c4c78bed2bde2ff2b75ca6914f250844a351e1ac9e478292fd25f0cce19a419896eb31e658d2b75c7491f3e14fc897824b222e4d5407d96b7089626c43b588e710de5766aec83cb0a9d5ade12593550682169c1c79445261614e4310842331fe56f613a95bc8a7f14fcb5b946d866201dca3656b78a7e497e03b8669145a0f2c5c7453f8a7e497c7cf83312ca3445c466525f9f3e14fc3348b41a22e44ba29fc53f1682497c332833129d32a841e58c24a4bf0cc45a0853f324a58d25a0c53f1681327eb5b91a296830cc4b1a86670cd263ca29fc53f1f3d294e02a829a8c2b594439b454f97ee663c5f3453f866214fc3a4844b0a9e1854466960b04964d5407d876b11ce21bc52983cb16824e4453c4a5397da4e445fe46158e9219a42a4876b11ce239443788770c2a298c4a094e914e5185633483cb17ce2fdc92f89888a7f0cc42258a530b5610ac30a853f2dd6418229fc7490cd215243b588ef0fda327c4a08a4314e604cc0fc853f0b75327e3a486690ed623bc3f683cb07a226245fb958115aa04cc29fc17101f614fa529c331089618543a4876b11de2284b758669193e294c1e58bd4add723bc45088e520d2582cb759715131e30ccb5f8a48ae2b0f2cb5a8aaeadd72ff41e58a78ac17634c5474c9f8cd21524cc8960b2b011856c8786690a175dec64f4377906604cc8788377042a0be4134880d0f3a185428587a0a0d71ac483556d9849244f2b68d89f003e5e52b46c11d28552e7e2768b9eaceb094c1a283ad06c533ce67c86651a0133b66798ced19f24e6635f906a868b1ccc1a18345084a5c5a16cc2d927315976218863ea5d730743328c24918b172c975920d118a11f2b27c155316e1454a8d49d5ac9e2752a74c13329d1595e1d698592ffd32fe12e8cbe892306bc2485635ac6a199cc8555bd855e08ba985d30b20b5095612a8cbeab1b298c2b28a72936f56346328573136d3e7eade8667290a3e7c18d9660973f10b49994977973e15bc2ba8976ab7b0cc4ace83312b7958d6550866515312f0e03b8bbd0cca2f0ab18c56f0aca2d52aecca63331e29ca656cc7d0aca32b2aeac3cb145954c62188e90aa3b494428993809f3f0cc47cf5485abaa0f3cb1853e9ae2a2fe29adc19301ce0642985c2af27d1418ecad896e9f3f3a1c2494eb1af2e2ff236dcb57078e2fda2a7d0630cd23282198c0770a9e0cc436d8eb1065e396434d84ef1f3e48ba8d6c4312de13ac62a786db0eca01dc3528331065e3ac438a870f23b61bac126823f20b652143bf922721ce4d6c9929221015a46b4985535b8e7a4a3c21587632f963caa985c0210e7a0d3c818873701d24d143b14eb18a9e1a9436d832f09de3ac427d84eb24424c92965c2ed31554a3624499b69d63153c27786db1fe613ec19783310e7a1a9403b876524161bacb2b9325049a416c91390590a76404c87383b32f960a749658762995307648d64b538cc21144bd0493d8c5e631236dc33127fa153c19886db049639641a0838f288a0abc22280248db7153c1978b530e1e1b6435686a50e2a1dfc36d8869066201dc3b28eb1049a08fc82d90130766112c913834f322e0a74034802108fa0d3c10580b12c8e59240ce8fd107a632a449e928d206615d4ac4528da0da5722913d05b2026048401284231e55404e913853a9d631974c894b538a9e13ec19783310d4a2d4c1258341071e612a5a9c0770eca0cc42a786a509f6))) (q (q (ReplayFast.packedGroup 6 0x1b0c47787ed11ca21dc0f690e283ef07dc49a41e58ece239c4539457081a50a401d88bf263223b445a86c10d8623bc3f68f332c9e03ec8f081e52861478649a81331e7931760fa813101fa5aa412a8915225e2ea43b388ed116a1b0436188ef0fda239c45f88a72852515c98c8231007629dca4c966094ef0f2c1e4892e922b0f2c1e489f683eb25e4098c0fd2d522ea412a876711de1fb4472887711da22d447388bf114e29dc30986c302622454a149457263207d401d840d12421b0462e8e5d21c707dc1e781e5165a03ec8719359165531763b283b323c258444af4921af4a2ca248ac2552d5203f453b8131092507d63b282552d5203f453b813107660f1c0f381f5041655cc7ba41f5a3c20f2c49841e7878e608a098cba90ece23bc3f6824b288a055409881e7122a262409981f504960d4477997e31e22307407d8467242e64440b9491584962ea43b388e520d2239c45f88a72852515c98c840d007624540f6834112274e7c4c941ed8ece23b445a86c10d8623bc3f688e510ee07dcc3681e5826631740b981e503da470a0fbc1331482438c51f935901f631740b981f703d2470a0f3cba90ece239483488e7117e0d049cf8c008263092c5d4876711da22d436181310d82248409e944502aa1d9c47787ed0266079c0fac20b2b023c220f3c1332fc63c4407d8c5d02e607bc0f381f5005a244c8e1492197521d9c47688b50d82092c36188ef0fda239483488e7117e229ca149457263200ec4909499079624fcb5a894aa98f48cc49b5499b0da434e0998c5d02e6079c0fa91c28d83184c360864c92431d9c4738915914e515c20693811e661cd408f89148263092c5d4876711ce248444583cb0ece239c453942928ae00ec45f931911da22d436188ef11421fb449d8a7131824d5407d817102ea04c42f99a1321a51b0e30986c32931248612588a72fc6222c08f892128ad29de5998a772f52092ca22815504aa3cf253bc24b06ee5d3407e8a7713920f2c637c2552e32251253bc24b2d525f8c08f9461124310349c08735122b5ddc9c2437794ee0f2c5fd40fdad525214aef96a9175209543b388e7114e2394bb3891511de1fb412593e918de29144c58921183250a4a2b840d0076531c07d80fd06d20cdc1bb54c7826631740b981f100aa54746074c6f84aa5aa45d4876711ce2394bb393e9049621dcb9d94c718de42daa63c5a30b4e0f2ca63573b952a5cec4e84c6f8496229ca2b840d2ee603ec08f977728ca3174637577784964e04a8e905b05160abca475767953e0f2c6115761ab023dd2bafc15502ae007c05582baaeab4dac50056b7a6d6293ab08d32f09fe14f4c5b83cf078e3c8451e81331269531e5458a751286438c5414ef38d4a39c2547ca4903f22a3a21ec6a9303a531c322843d1de55606b5b96112b023032ba6c255152e274c60d8cab2e7707bcb8cd86d18b94ad69bc92b4a40302d490043438e6a0d0ab2bc3412cad1c5e2b78716a2a7031c8a9540d8ad2503203cc0b500f11136259844c88171cc420541ff818a07fa2e9c5d333455c561819090a573036495c54138716504a2c5c74d0b155b3e1dc96ce8133014c04c56eb896266ca9dac04f27693fe60168ff89f5702fc7d554fb80a25ff2151c2eb0545524617894faa56b16accb65201806a4ad27eac16d1fa91c4e1768712811f0704047444d83821132205c40b292132d634f9964936726cc65a41ff838207fa407c1c9101d0bd606c920084370bd410d47d582da1f52b6cc3cd158d5ade521894103f22a22b54ccd92d2b0954b42c76507664082ab9d5731416257c0f88b2caae70f2cab98a14943b282c50e906b144157c63cb96b8a36f46dc2b7856914bd4baec5b983902a933669758b64985f03ec0ba4b65889619f252ec3cb127119f65b2867d108333647cf856d2a2919f633e8b65108209546178f9f218a2974a8ac93528630f444a750c594460f445635045a18a29027cfcacf07a228f2617d07d140d2b2e3088aca96cb092c33e876506824d5461786cb071e51143108b6498e309546388ba3208a2692617c25504961db4473886f26aa03ec421867d041630bc7cf9431331e28ec5f28b87130607c462e54318416261451e8bf503e23e4a7cfc86f07963e7ccc78a61144e24e4822c1f918b93e7e1e5893b14e23e3e0fc8f92985f0d04125838f288a18849aa8b65ab7a2d82565c50130a25cea33ec67d15965ec461788410cfa2b2cbd88cd92daa25e42d3825527ce1da420688e70a72229c45f8b6499b30f241e5892f0ada27da565cacb1f1e19f4897867d0e7e2b2c73988cd12f23364420834104aa3e7cb6a876720ee2b7a7cfc3c9079627dc4f789f520c21404ba64cd9959619f466c4acb908219f4565884104aa25e47cf912f0c2e094cb6c971726aa57c48224f9f94023e7cb6a81ad21e32b341e88a3a9f3f18ac1e483cb13ee5454a1889f4959719f45658c2fb31a44ba565c67d12f2095456596d50ece5a84473840d114e22fc9c08b658e5a3e7a565c67d04aa0f241e589ef125e27dc52ec13321e128064f98a3907a22b2a4f9c3c913e525e64bc8ad907a2291a4bcc3c90796280233ec24b0e7e4d5433e86a5065e39cc3cb8b648cfb5adc18d884304aa092c5d8876911ca41a44bc88e7117e21bc9aa80fb0682576452e86ab0b5213b461793e70c22) (ReplayFast.packedGroup 6 0xdbe3578e76836b3e4c76082d1036a27c211ac36f046a3364079928f0d360f2c54c8417a0d621ea1b7c23504aa03cc66c87490ece239c4539457081a23b494792c90d361e141e58317862e41ac55295ca862f2abc9cc8aa0846b09543a4876711da1ea445a824b19b20d44079823518320c5c7798c210dc2307435b86c11f5d0c5e105958118321d243b388ed0f5222d41258351251e3d6c34d86c1183908d607982550ece336411a426397ae1b44b68423591ce229ca2b840d23fe4a3c964934d023e08d434d878511ca41a447388bf11da098cc38939f1849098e1058c171f2508d622197de81fb2a1c59a40f3846a03cc5d580fd174625f48ee8a30846b03cc18b8af5062e08d413182550cfa2ea4079876711ce21bc07e895115cd0c5e079837701fa03cc11a867d04aa2ea43b3826304a60c5c473886f32ee3a4218bc255134a2fac18b8c6284c703cc1318978862f4d5453380fb2e4d098e07e80f3046a19f412a8ba90ece098c472906906de0c5c6598cb929a232ea18bc0fd01e608d433e825517521d9c131836f11ca41a418b89db13c653444f3431781fa03cc11a867d049609545d4876704c60c5c28088e510ee239c43795ef0266152c2d78a9714ae31bc0f197b513910dbe18b825517521d9c47787ed11ce092c1978e5910d2416414c8fcd00aa1b0c79e836f06e240d420b83b5136a328c1b481f9185d105e280813311ba276c30789d2862f09545d4876711de1fb447687a9116a239c453824b18f624ac4d28c631906183c9aa80fb18e221a464583172cc6552c01d90d30d721932131c8e710de2fac4c68bfb2bde291a11ac0f3166507b6859930e81e707b407986bb046a208c0f6825504c619f45d4876711da03cc40286ab082e0f2c5178a33125e28b2402cba90ece23b43d488e7117e21bc1e58a2f145224cc5198a250c2657d4bf34235904607b412a82630cfa03cc11a86ba882f094c877423597520d4415e824b065e396482c8fad1f9a3fd410a82ed04ce20344028237046a105cb50482383da03cc07e87af8796289a131c0f303da098c1e38b1884c703cc0f68263104625743d78932904747741e38a08868b0f1cb6d426383da03cc07e83c7162d03ce0f682633162098c0f6906111da1ea447388bf114e03f412a88230cfa03cc475888b122a4184473886f1d220d14206972926ad222e33e906111da1ea445a88e70e920954445899527d20f2c53c970913ed265635583cb14f229d4539892f8d5e572a445c25511161844b368c4305823102475cc6518c2184cb848467242e2b841508313049648cccab8c370d5257d4a2b8c5e81e7208c07986550d4258ca079c0fd03da098c475906111ce0954497888b117e18441e5899510d203ca4caca7104163e3a497c3cb14e659b452748eb8796297a411c26303ce07b2131c1ed20c223b43d488e7117e21bc45380fd04aa5a5433e882304c623ac4978253219a663c20680fb19a924be83088ed0f52239c3a482550796251c4a189412e12119c90b90792cda24bc15083130462531a4a8c253068a5a9c1b448eb9346269c309970908ce485c4a882a10626092c9199957132a1aa4afa94571341098e83088e710de095452e826320c2239c4728749159604f2131d97704c5208e099969506a207b412a88231e7a055c9d098b531720744a7c88eb05263fd24f7c3cb079227d2411d2eb1e49098e350908483db09540f68b8901fa2e1c4ba96d50ece239c43795ef144507b6b5496d504aa1d9c47688b503da098c5fc8bfd063f184c160c6af0c99098eb4a81ed2daa09543b388e710de03f41318253063e2fa4160898a863f094c87796d50ece23b43d488e7117e21bc309831f1306263c4c095f521990c7e129862b06a25b543b388ed0f5222d4473886f063e1b047d6431f84a62fb4160c3451799098e12a876711ce21bc1318be9131657bc522426384aa1d9c47687a9116a184c18f882308ce1abc90b96770c9e031c13182c11031208e12a876711ce21bc5f695ef14911b0e0aa93a1316a47e2360c6130d86119c35792172cee085c46880c7063a208c11b463f84aa23944738bed1596307218fc255131e1b444c441f7879a253a0f6d6d504aa1d9c473886f01fa1d9481083b303da1a84842840d0caa07dc79e8f9f026643344c141f784a6602c39998b906d107b63b2825501fa40841d996d50ece239c43788a703ee07b4206945713122fdcbf38be683ef23944738be918322b2c5fc41ed8eca095481d902107665b543b388ed116a1b0c0f68f9f04aa1d9481083b320765b543b388ed116a1b0c0f6861301fa631c328864d208619d47ef975f1e7a04cc1b789830a0253120f6c3510dda0af4125832f1cb23eb47fa905900760c7c7e6882504c6595207ec13101fa07b4c1981f703da03f4b5482550c7e28ba35dc3cb079227ba31fcba90ece239c4729069117e0f2c1a0939f146d07de0f680fd03eb0f1c1e58a0883db03f4b548ba904aa1d9c47388a712ea2e4c5c48b8f2852515c118840d03ca288c0f68b8d1e66047c1e88ac72eee42da0f6ca2304aa1aec2da8b9883cb569c58a40fd81fa04c62188e910c7e598207ed6a91752095407e813103ea31747cf912f0ece23b445a86c10d8623bc3f688e510ee239c45f88a72852515c98c8231007610340f281f728621d9c47688b50d82)) (q (ReplayFast.packedGroup 6 0x24e42b2893a8cfb095404882c1027a15240f38749130626243b493e7082626049b5898f20ee264a2a4c7651db20f2c21ec9830ade261a09ec1e7087a1524160874904aa19f43b488e7114e1fb48ff840d28ae04f23f6c67d0796152416081e70e92095440289408cfb1524160874904aa26243f6854903ce1d2412a88048a930b040f3809104aa152433e83cb0e921da4472906911ce22fc225834112864e7c4a5467d8796195649f8569127515264c38569130a1d243b488e711ca22fc834844b0682244c4c542c183ce0b0443d8549012215cc2b6874904aa1da447388ed11ca229c45f87a920d219f45b2865511d6233e12c86a906824d54736991901d2039c92f467d917e024418d960306824e7c5f842c1812219f43a4887b0a9215cc0f383cb04aa1da447688b514c618445b2886914ca0b04534467d90f61524048857303ce2f9c048825516ca21a433e960290f7079c21e88cf07961d2412a876911ca41a447388bf114e15240f3892523fe112c206945710f6245c54a49258a9202442b681e70e9209544028a72919f079c21e8749012215b42a481e704aa1da4472906911ce22fc45388cf23fe112c206945710f6306448bd10b273d233e12a8bf7100b0d0430893e720f60e3c2068231216e2d94bbb4549812215d42b985490da329841e58be48a9302442ba856d03ce0954368843d0e921da4472906911da1ea447388bf07961524538861127ce4a3c1a08a5108962a2c34d95f5273e33a2368c0910aea15b40f3874904aa2fd421e8c0d251e1da4472906911ce22fc2258c0f0d361b4440241e783ce3974445c3cb078e24c20f3c0910ae655e444580910ada233ca98874904aa1da447388a703ce24568ff840d28ae5aca467c88b012215b446785a7330e2482467c88b012215b412a874912421fb4c7d488b812215d4ac5482b87965902411d63f14811fb6c3f93e68edb168499f46bb83de2a3a328c3cb128d0d16ad5911f13050c7e5948b250a422c9a048c091306202442a5825501220d14b4a8cd904960c7c3548651145e0f2c51993172c8a485a328cb91172a578c357931711da0a843d4943905c10c7e04883452d2a336412a831f171e2e445ca86110e8a578c35796a111ce23b4ae588bf0f521aacafa8b848a971aec862431f8eda23b445a83cb145e28cc3a2831e868b5a5466c809104aa19541a2876d0796152c516434599b2195412a8b91171e152ca2f41e583ea0792079c34501e504bebeb8b9881e75b6458a409181e60244097865119b209543a4876711ca41a455383cb153e534455544ad87962a7a079c09112f202444c682550e921d9c4738a47166633640978c2b10de03cc12584ad087a2fac0828533081a3a42256cc23148e263412a876711de228447388a7183652b420687ed17d606b4ad08bd9180e16941a084ad26a91fb68ff8c11139266449478bd8825f0244097897882e35e4c60d412f812203cc0b88651025e21a43f6480d96d2048a3f6c24b227a0cbc35282e71cb209543a4876711de228447389c910de0f2c5338945151a4d54b9e85f301f6010c09185af09a2508c787802101d21c3c542950b0b3d04be3288cd90caa39641258171065e09543a480910ece23bc45087ed11da22d447388a71de6082c4e483cb128a2a5c54f8917025e2a32328c091166505c619782550e9202443b388e710de03cc4c68a471666336472c8655183605c45f581ad33162f6460388cf244252820b8c32f0122263412a87490ece239c599824b19b2195460d8c231cb2249447788a10fda23b445a88a71de630444e4820b025f17cc268860f27264d5415780fb31fe05c40ba83f7025e4f343cd86508123024412a87490ece239483488e7117e5a5466c826281231d2440680912d2a1aa4445882319b20f2cc8c90850e6610349ab80fb0096567c9958b6310562992445c82301221aa4b4a8749101a3364c8c90850e6610349ab80fb0096567c9958b6317d220ae0749687262d208e0489695087b094c21e480d8e925a5404882532de21034c0587330caa208cb3c880d13dd208eb4a809104a65bc4206980b0e661954b3c874921e220361b480fb2b3d105e5d7882b134d0c5e12a96610792233466c82c113fd024604882552cc23364b3087490ece239483488e7117e098eaef947d15bd024613180912d2a336418b841719d90c5eb4a824b19b202441318e5920b20a84197906111ca41a447388bf05320c5c35686c188aa1c3a18bd5ed0cf2184c678409184c6418447688b501221d2412a8611035a0f2cb428cd90a961b0435583168d8329541608a5884c71d2412a82630ece23b445a98fb19b230643098c210a531afc326426381221d2412a852919b21b043a481ad0e921d9c472906911ce22fc47682630d562014a2797ad2b952016612947d18651b062a587668a5302443a482550eca0ecc3b388e7114e515c29181251dda56ac294895f2426282a048c0910d821b0e4f790f08d830244b4a86c133c2418466c82550a960f2c5b1906b14d91b06048969519b21d2412a8be70ece2fa42a5867d8da22fb22a5c8ed04960cbc72c86a520b2230c14b82990d5a08d622a954281235a5466c823501224184472906911ce22fcaef8341273e281a048c2350e9203cc12a876711ce229c897928f28ae50a420691ff269a082c08f80910369) (ReplayFast.packedGroup 6 0x1abc160431f8ed2239c43797551f3e1484878417181fe1d24308825520f608c49aa80ff0e92184412a907b04621da44738257021202440b8831f17fa41dc600431f81221d2408480ff04ae09543b488e70c2241ec118817101f609543b488e710de663ca368b6282e303ec444886f0c22095427b876d063e237419b8363030a61f430285af17a23cbc0b8431f97e62f8a12bc0ff0212024408e85a70a761504c1d8749081a144c27f811d04aa1da49f388e71486300c12b84392b4644bc1228d2e84af222442d8bd508c2124483a40ff84ae042412a98fb2cc20af43a4876911ce22fc43788a711ca184498c93e72852103401d836906ee282c5948919063e2c9c07f85a909da1aac280841109461e8422d833b26265e7c3cf82f72ded0dde3a489130ed10da6437874911522ca4cc78b2684af042412b809084b3184431896c50f41095e3a482550b4e096412b966084b3150420693e731f5095e3a485a7023663ec9f3840d26ea14e443d905a836b096485b412f875a50d2084c12f021206ceb3a809082fb0474218934b0a7a521c3c287310a2a41fc321412f82121d24048825506ee1da409788e711da05f40d98bf717fa3e7c25686ab30e230020d9c2550e9204bc0be81b50ed223bc45088e7111221bc31f8369181a153c897919701f606cc12b8c0326aa54ec2f99991048a16bc2688bd50d5616949af962b00490da63a4825506d10dde084809104aa1d24097817d0ed2239c453837717ee12b4a2b9429068213bc206823106c64d540c3845886ef1d240978b4102fa1d241b4c76911ce2394565911721e106d63b488e511ce28f45218acb147504be3b488e71112229c08e983b0cb604bca1481a991d608c419b836882131d24048825503521da447687a9021206d40be83772bc2079c5058b2d16522c9c59a8b310a020f44b3b9317242e531426c833b1031079e19c9579290a0f3c0f394c486ef05f43a4876911de2284473886f141a5984abc86a908c6282c5968b29166a4e440d99990836b02440d4810908623a44b3041098e9209543b488ef1142239c43788ed036a05f43289661119e282c5968b29123624645978b2706ee2cd4084970f01fe184428086ab082223740d9833b2b9654ec2f9879d0d6a1acc2db84d9234906d612a81b50cb64de441c966110f6568a0dac7490ed223bc45088e7114e28340da88c5079e56242b48a3c836b124c3089457081a4dd40da8b2d165256744228b2a836b4cbc1e78a3d0a1228fa0d4c09104aa06a40da874902fa1d9c47386a108c62ca4593970f081a5094b30446382fa1d2419c87ed0c825e920dad84508c506a63a48255036a1a8c27793fd02fa1d9c47388a70ca2233c5058b2d16522cbc5939457081a06a40d98b2b2a7616942d7931f0945233e467969a8ca321bcc7d86111152194459648a986720f3c46e957903cf140451e41b58e92024412a9661036a22a40be876711ce21bc1bb81e70e925a6c0be97529227239c467c8a706ae50a2454c2bd0dda056c035832f119e22a4462874906725734475c611114e2374a2b84ff25a1233e77e8e671fea00ac02e80bf0f721e9419241b58e92095407d81b502fa079e3b388e710de63ec18f81e70fdb0f3c51d41b5812209543f681b5030a4082462cb2d0ad22ca2454cc0d0ad22fda43dc34d055e20161e199a501351fb6b30832f0122046c08a82550f5e1a943a49227004a482c3568445339a184c32688b1309e63ea3d7c023065e4504352995c836b02443a482550ece239c45398fb0c2250a4318840d02b6095403593331cce3b84b0e81b51d82410c15e928c8c8321bc28090cd0c82237233ecf3318760914bf14651964e4e4459444ad97a659b45f04377863e2cba0f3c76711ce21bc0d68171b31e2f4a09ec5111de2544a097cbd5181a2fdca178c02812304bc048898d07962512048c12f012215cc09e8beb0796299a09ec13d012215d4097817103ce47fc20685a70896661c256946107962a5a0f3c3cb151905c60978c110896169c8ff8c23330e05c209ec0910ada0ddc097c12f027a25d41e58932825f04f40488573025e1ebc5c3412f812215d42b6813d025e1fb40f3867d0ca11fb65c48b8d0cfb169ccc3412f812215d42b6813d04aa04bc0f3865123fe103422596df27ce5752328c3cb1455079e2b683cb145104be5c48b8d171e47fc947844b081a108c5c2812f118a4db45c5413d827a079c53b81e7132604f44a782552316239c47288bf20d20f344af8341273e33644c541e781221d242b9865104aa1da4472906911ce22fc0f3813d0792283c1a08aed273e33645724651812215cc0f3813d17e21d2412a876911ca41a447388bf11520d049cf82c199b22fa20f3c1e7027a29dc160454987920f1c4a642c1827a54540f3c13d012215d40f382c10a92169ccc386508583079c04885750ada04f482285a7330e3e7a0f3c13d0e9209543b488e7114e0b040f38651812204f442042c181220b042ba813d0a930f2470942c1812215d42b6813d0e9209543b488e7114e41147cf81e7a3fe1034a2b912e827b02440f382c1027a19442a4867d119e1fb233ec09103ce0b0409e86510a921d9446797b68ca304f416081e70e7e024412a85490cfa0f2c3a4876911ce229c47689411272184466389370d5616a4af8894b30e219423f6c0910796)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x46620684108213005c94780ff802e1d2412a8109023203fc0b88769079627cc1e488cd11ce27e445f84612882112caef40ff802e2b0407f411981fe005c04881192d1a04243a4825502e21da447388e5117e41a40d4873f04c60d043ae96052de6185c1ff804d049256b20d4c74904aa1da447388a713e627bcc9d85ba82e303fc00b809102325a34084874904aa43c450098832cea44ba08cd6610213024488b8749021209543b488e520d20464097c3c72b3a5c34ae44119823204bc07f41198122445c3a4810904aa1da447380ff002e04644538914823355e450687490ed2239c453993b2d6504260b881b302e2042407f80170e9209540d4876911ce229c08c81b517aa41dc5ef41b591ce229c08c88bf158206d4c9d8c0308c251042258c18836b51b45f341a982e2042400b80ff0e92024412a876d09ee174cae688a7111206d40f381a917a9079ec9d8c0306825bbc0ca9376836b2f9c0d4c34128524ddc118809b26a905c608480ff141a05c4c7d831b290a21a407e817d8d52119c90b82a10626586a0b8d5790e920954c41411997da3074c9d8bda821303fc00b91ff081a0244b4682552e6a10c4c7d40ff802e024412a80ff02121d24b30811907960f244fd856f21ea27ba08cd661208a15bc878850f023a62749a7840d27ce44ba084c491057a03fc12a8a0d02120f2c1e3882b0ade55e408c9531142d04663a4876911ce22fc45389090c5618449f3942903521054207817c821303fc411856f2af20424a9898fa821303fc411856f2af2005c04882550e92143c92393e7081a4d349ba811510f64f8a07fc0170e9203fc83088e711ca41a408496610e7e0d4445f888910de02440ad825507960f244f989fb0682079c46690f513de06b40b8912f13f21a8408c851704ba43240d0950f04c5042624880ff0e92042412a83c7105628340f384632b39042615e80ff04aa04220d4c74926ea10341e393e72afd042683088e7117e1d241e583c7141a124c484861102125a8483c840d0076103c9ba817d94261184ba182f682e3140ca1194f12dde11842c1803901c6071ca6d810c81ff024407f96752cc2024407f81710e9209543b380ff2a6203fc18d9485141a23b43d4874904aa55e412784631d223eb42068c85165a0dbc59a40ff812203fc0be912f0e920954500904520f21c5c11890f1023a4d520bec49101ff59843a4825501fe63ec084d579035a283207fc2bd0e92095450684932d4210349ba87492d42103c83c803b0ece239c45f861111ca03fc1e789191656118417b850d067a1e8207fc7492d42103c83c803b0ece239c45f8611121a282c51f932f08c2143417b4017812203fc00b81b502fa042418f911706d1042604880ff002e06d40be81a904aa04241b487490ed2239c43788a711da0f2c1f9958d0ed223b49f3852b086d0fce35583cb2bb210dc2b283f314fa61c453c44378d5629b49b5987116c50c7e08e843729e906a608483cb236d05f607f81b5095a024400b817d03520c7c1b4c3cb079227bc2b289f6863f0474cc2417d895a06d407f8ae30352005c0be8090835312b40da80170e9203fc12a876911ce02440d4831f13de229c1e5836883532b8c3a482550ed2239c08e87ab0c2206a483d44ad802e124688b809086d315941b48a4e863f095408e97e3063e08c49f543f3ad6e0da6c9d8a72836b024407f8017036a59d41b44119a6aa03ec08c81130a664cacaeb4369a22e09542dd87490ed2239447383c9079627bc56589f685ef4c64bcf931305ee5be218fc11d0cfa16ea0dac01721ea0242084c11d0cb5005e18f81b5002e03fc048810906d20f2cabc856514210da6218998506d24e0212bcc390ad230da0dac1b5002e03fc12a8091063e095c350902124920a34a618ea0836b06d400b90d92cc106d6b30801707e606d43a480ff04aa1da4473886f1d2210341e38491219a2d5459e81e716b512465a28b3b03ce2d32231c31b1fe510e6216841189de4cca1f9c0170eca476cb3041b581fe0c7c0da8257879628720dac0170e7606d42d395f12cc1079e26b8256836b0c7c07f825507961d243b488e520d2285450896b51441005e07f809104aa06d40f383c7002e2d5c2b28b46802f1d24308907b27ce00ec3b488e7117e4c640ad801686ef58c45a185691689079e0da80ff04aa02441e3957f02b61d243b488e7117e1844b509079263200ec00bc7490ed2239c43788e5079655e44848a110a021044cc780170f4106d607f96b304aa024407f81e7036a169c3a4837727cd079e0f396b301fd079e0f385a701221d2412a96a106ef10349c0854106d34dd42899661067721eca0041e781fe09540f3957d063f0f1c07f41e78e925a841e3840d079620ac0f38a1084af0fcc9eb41e7a6ea503450941b5878e04261e5882b0ad2284207fc0ff036604220b8c3ad036904260b880ff04aa04243b296610d520c6c12794850dd60c4c90b81e72b390426048810901fe169c218934b27020454b2f85132ef105c6048810902e23364750417181fe0424b30812f8f2e4dfa07fc17117ee095c5f382550e9215943b388e710de663c07d80ff012204bc89742c18b521e5c27b91b90946286c263923082e3184412b80ff02121d2412a876920f6239c1188171063e0b047cf986d23bd0b063a4861104aa41ec5f68acd11a2) (q (ReplayFast.packedGroup 6 0x182a518c11f12f128bea3992dc945b600c19a463d823e18f2515d7dd2515269e4d3897f13d60f5c4c84a29a0423de40b28f24944b172c8b24a1b936626dc4d586b7143528760578e4f2cdd286e4db89b11cfe26aa50bc0af2c112856cc1879e880b494c1889608847b1014ada9564846f08dc003823c941f029c05486e8940f0c1419a46158c2a209a202cc91221e32321c1d59f0d850d961b2965706821cfc1c1877908090da61b488c58792390a1c1c365222e0e0c1b2965706821cfc202c443080a23124fac319286d27ce61a89ef87962ac24f1c403088246aa4efd96305c125f67d1902b0c5e40d24a6d94d191d0e0e035909f314239f44be928b24c6463406c925686cb0d941c18341216e5ffc49b938504a263444a683bf1fa2277c4a146b38d662b7c57e83d11e95277e0e9867f08aa18124edc5a12c5526e64668669225d26d66658c7d2b422a6244fc8cd225e280444f86c2934f27a44ef98ef13ad265658597aa926324c4a7946c1a14a111c22a953723550846276869d04210e0e3608383216e0944129824b04620d941a097ff31a20efc8d088e987a61bae8978adf119a2074aef46c1a13e0e0e85b824b0706250a30ad6372496507a1c1c34106ca42dc12897ff31a20efc1e986eb0496432434c83c3129a3f4405680a522ea24dc129820b0d8219fc147838315d6114c22a870f0f3e4af43bf91cf0c2a0f445614615ac6e1854a4d4383824603b4c6884f3089e082c33f82310ac2114c22a87410e1e1e7c35692bd32e60e0c474976320da320466795a1153923a656f95df14021e3430788fd11fe229c47486372c86104c4f78bee8d831b4c33f828f0d811bae85b825104a6092c1b283412ffe253409180ab015a06748ba8941077e0f4c375897d0dd2250c118820b08aa26544d3890d19d623ac35b881d2b023d9c7cc49a78ae6209ca0f857518e6207463b4995a0420fcc4ca87ab955a0f2c61846eb868242dc12883652ffe048c4a6819d077e0f4c12580ab22b645d407d82530482082c39f87ab0d96269c8108f752b02509c3348c1713521bac4e649a78d96082c81089951eea5a244d2c1f103de30524d1cc8f19ce32f49c48d08932b082c4ca86692ec126561058f751d5e3d3c0d38a8e930b198c4f4497d8156250471c4979a0b6546a3e6c77f0f990d9685b82510496090439f834106ca045cc7f905b08464dd429c893b0efe02ac84a915b246e1cdc22184450ec525464e681f3132125361a097ff31a24dda4a5cbcb026632f24a3c67f128525164a483cb132121ce0578872928729dca8a4427884e62bc94c49418156029419a493b83464dda49bcecd249a0efa499d46513150de61bc95dd032124c667986670cd233c2497d195199d16c62d8836e925711c495449258ae6273a48dd26127152466453954a922f209ca30941e922b5b9c2cc4913a5be0fca486c9df190e15c4671490999d627aa475d48913d12346a0f9183104d0c5e62b8cf719fe0c5c64746438c861f9672d8f7902c63c922d8c8d10b62198c64b91228b631f9466985b1196d23464688663338523463f28ce4919f0f4455648c5888a101c3b18736915331ac7418cd70b62330244ecb1115fe2ba487e8afa90b75b7c3b448458d3a174a40cc6b10f211fe677e8cc51ccd1f1e7b6816902c63b3a3d5c61f0a311e7e34c87148a3343b428c80248f3b399c79e8f931d823d5c0b192868edb3a5470a8e988dd74e244dc46b5b0a638ba359d17d162510debef84368ca31764321c9ad204919062d584aa8c7f160464a463188e2443230dcfc102ce3c5230bda01238602d47564615a036402c2458eb28ba7003c34845d1915a54a22ddd2370d2116de7c98e6702c63cf22c1c04b040914a605b91368a433e6c74e82c71f65143624b962889e7008400e8122895b0d049aa90c700966342248c73f01f60d7430a4467805600a40044463817a080221ec4c10c0d10e67268e6a884b32bc66685bf19f50fce21290531fea1bcc824436f86de0fca21bd8ff06c910463a6937d11fa21bcbf3440f8d5e45521f9cca519d216fc3e3436f99361fe43e3433d86c60d940249098821310c465f95172dea1e141b08108863f198c18bc60f28910bde3b081472a55098e27b8797268e415c8f7425d8862186a124d7810c09079e3098528836b13b4999417d914e22fca2b97132f3d04f6288813d07fa1672097d3ab0c425fa208cc43d0aea15cc5f24017802e152c248801703c903fec6384a2802f03fc00b89788213092479540ff8922005c59940fd913a621a048c5650359005e04880172cea03fa00bc749002e09543b4810901fa0f2c47688b5225e184418b41098122445c07fc0fd002e09543a4876911ca41a409740fd812203fc21c8017012203f412a96610b761d2408440fd8122445c12a809101fe005c3a483cb078e285c08c93e6802f03f40489675002d03f607e912f0e92024400b825502131da447388a7226250a207ec091222e005eb3080ff0212005c07e95e102fa521200bc0ff002e042412a874931f603f4355876911da572c357844b290906ce287917a821359840848091087203fa0d4cb2b02e30f3c51f4109802e03fc351874901220954084987d0f2e13cc50d82030b5e17448f587110d5a63ecae4878b11862402084c10901fe1d240488255104663ecabc856f2d42) (ReplayFast.packedGroup 6 0x6760ce88eb15d624341e486630d6e5f3482a4149adbe0524179984d040905263b581490ed10bceb6f88e520d20bca1f5d05b31fe1cdc2218762863f2804aef8afd0826140caf394ac862f13b418b98d126ee0efc1e180a5015a3f44a288604862f012c021821085e7250c466854b0d86577c8c794d115a108be18b8a01063e577a102c9430d8615cc44f419da7de577c57e9591270e508a08ccb01079204620cad78919ba29b44eb8c1f03f2246a07bc0f704960d040ce935516c206520cec6232b79065622280f704964d542258365075a17441a0819d002e0ebc39f96af032a0a1c13c93cf0cbe195c1798583040a42a402182e70efa1e14355961d0b3628149bb83eb0b2234cc365897d0b1229cc2099038832b06742248365075a03dc125834126aa1db4ab182ab05420ebc00b844b2d5e03ec2e8822f0df60a6490382d509220f4c1df99a7032a63445d9804b2efe20545398a05082614c443688872dde5af2248c365075e067400b849113e51bee031806908aa048c05896491fa245c4302449186ca0ebc1d6819d01ee092c225834126aa17443b682a10556558c117829906260cb49038fd1002e1eacbc480170df6048cb2494510922181237dd789002e012c22c849189a2296437d422f81f6005c365822f0b1212441e983bf31a2018c025829908b248acc04904f0c5e5a72248c0170922268a3b6c3c3334a6344903876c8b13082c60b8a5d1e11124600b97892e8a5af2117c0172d5d03de1b2822f06b60a44128824106c208c40ce83ad075e432453281951d9a112c44e80ab143a1114bb8953d01ee178c8598587002e162432d853d12f210344548491176629cc9f08a671a0d124600b88c50921162600b88090b12181244ed31b2ca1202610588088b13005c2c38a05101213b44ca8a0115fa38b42c489e490131b2c4548e2d14aa41423b6c0630531161e00b9762845f06741a0835d06ca0eb49aa8017075e1a5c08b811f0eda08bc225872d14da0f4c1de82a1077e065434b8937002e20e48338a731012587422a845326ea4e0474788a9176629744a5858714cd202600b8299128224ecb0e93270b5e25441e88aa9146a2ab455886112ed11a5e86190c70c43634403182992da629d41de42b5a64e24ea117c19d113a0d941d6834106ba1a5c9aa8117023e1db4396883920ce188449b844b002e0ebc39f844508924b74c7f822f056a2564034829308aa114c9db937527023f444548951119e202475382d11f61256614c8a752122250c4ac816f02ca38aa4acce3b02ce3c1a44ec365075a0d041ae869726aa045c08f876d0e5a20e41d7873f25ba419c49b844b06ba005cb0e8a01113a0a6422a845307e6252c755489d866a29d48178eb5090e40b23b6c621332e297c56b4697a6aa0d0486184ad218e63440318459066a0a621aec27921be59420cec95906ba067434b861f06ca0eb439f834126aa4f7412082510ba2416c96e861f26aa0904128905b088a1124bb8953d08f61a3c3c2853a8d2f0d941d7873f08563ccc3b6451981b628b20cec365075e0eb41ae935505221cfc30f834104a2090428c85d1113a26e41418e6f09f2067436e99a5132a0d041b283af075a0d749aa82910e7e187c12882410a32174444e89b91cde0a0c0ce868114c5067627493550c3e198422297712a7a60840ce8697056e41c24dcc20b0d9638b444f89449227250c4dc86b4913b0d941d6873f0c3e0d041ae935504a2090428c83af132a1a741b283ad0e7e187c1a0835d26aa094412085190ba20a34148889d09da16a4222977112260fcc4664913a5ba03dc9bb83c3014a4f0c8e7489d841628fa248cc3517fe5d1c605435d86ca0d841ae8491022e27a42228a4e89230d94248829300c60d741b0861f075a0ebc39f8205024663443ae889d25f20e7c22a80fb26ee0efc7e883d322e218143658913113e268a44ec49108aa1244229873f06ca0eb430f849100c6081439698d131761d74149806906c20ebc4ac812301f6022410884a50d96176422d8913113a0dbc75f476d8f322942248c36506ba0d8424889e90eda27ae21198fe93d3187c4f4476d8922012c4ac836506ba187c1d6873f09e6430c2c198d1087e3af439698bb146d12463b6844b06ca0eb41ae893712b20d8430f83af0e7e111422c84ed066a0a6413a827905e628c483890a9334e0f4c0e98995113e12444f54a79936e5ee253bca4b07a22b72248d7890e5a250c2a586c3092221b441988771aea2bda502ca0514d529d693892d6946f0d941ae83610e7e42a41798299128228da3b6c95906ca0d741b083ad075e116419a829904ea116419a820b126e187c39f844508964f14179865f31fe1b2c85482051d02010c44f876c94e72e6c5ee83d718b10cd606d92d72e060cd24f5c9eb1626342461a83191c4d29b660f8bbf07ae33ea534d2070531299e61683d7179129960578a172c7527a613a916892b30d0430f824b29fe248c159832d334a1b724a4c94913d22644752895894c717e451f494b929627a2530c3cb146929766608a5d13d5297ec14893a94bb04cc5e74a598d625af252bc3cb155129564f289e90d6227aa502c3cb17dd1db64a1949f0eda389c1668951940a0f2c56e47c792a2252235ac7c70d6a3882528c5ab2451293ec7f8b0c947f38b44a14a3781364dda519d057040e))) (q (ReplayFast.packedGroup 6 0xae408480f706ca0ebc39f82f326aa0944146905b0e6e1d8c9a284430efe293c3cf814b32f106b61b283af035a4d541188109040a0b120d6c0f70d320d941d684f3035a4dac92484f70526582c22c41ad86ca0ebc1628365075a042411a8119035908d61b2836101ee06741a086d72ca21a2c08490590d320eb427782df2d6208d425288272f26507a16fc2990e2a455ccca4235adbe03ec36b96510d165ac4252840d0705067607b8365075a067412996f12a5e46b489e84ac833b0d941d782df02120d941d68341045e03dc1d786992cb208d4118836104820944146843524161c3c2689007058a5b7c30a876b11de22840ce95810be627145448cdf18da52a4661423586ca03dc9aa82f3046a11a2179c10906ca0ebc1ed82f2835b5b7c89795df0d86280433281ac88d34d54084834106ca0eb489e91d905325ac427980f7075e11a4b0580f70d3259641b283af075a0d0411782c5041644bc08c89430a623e0c73181631e6114c61058943293e18bc2db446981f61a64b2c822f09de3b1c22c870b31a2048c206944726ee03b492b8fd10ac21d041628917070510d6128953d2ee248dcc3d435da18e052404d419593222694525410981ee66240848365075e0d041d6873f06ba092c19786a51cb221a49aa82e70542010c20286ad0db2112c0ca930b08d20a649fe92f8832b082c00b822f09e61b2cc6881230b124ddc1df80ed1fa20f4ca02859f115206547c8879113911016ba8870f09de3a2a1f5c42b31210d760848365075e0b7e00b82c4829302ac15d99a4821303dc1b283af301a4ee43698e33056e052408482c592a20f2453b414986820a34905870f09de65e422290811fa258acbb8410981ee603415c935516c203dc7198adf01ee1b4c22586992cb238cc83e80f70da6112c5d88365075e1a64b2c83ad0d961dac47288771066239c437935509e603ecc0682b71c664ee4ba78647068208bc39f854f02120a4c1438449241e3f440a488f91f96203c79d4149b11a1cb4b5886d30d3259643b588e710de13cc07d844b02921c1c22c840d009614ccc68859918b5052636986992cb2082c22593b90efe667cbb68c05210216343ce8e7b31864112084c365075e0eb407b86992cb21b2c07d834124161c3c277997921023f440cf99a70b320f4c27f852f13062e1c6ba8be081ef04241b283af058a005c07b8c311a122f2c68291cb19fe57b430988fd117e4fb4b7e82de81ef0524162801706ca0ebc4f780f704a60d74218861c86bb042407b814904a64d541a082c506ca0eb41d7913d080a476421a83ea821303dc129935506820b141b283ad063604241ae869688730abc16f4405802e63441df83c307a60a84202959111fa22fcb6e8a56880b005c1e58aa287d70d941d680f704a644f49aa8341058a1cfcb8b90850e621cac354862128210526162801706ca0ebc6168149184e184c61a8b970e9e03dc129935506820eb41f5965d227a476434b43eb8d62094c9aa83410d520b7c73682a101d263f4acc83be82930b1400b8365075e03dc18d8add002e0522162d74f01ed05261e88a4a81ef03dc0a4801706ca0ebc8e582c505be0a841f58d0519fe33dc6188bcb1a121d2c5b643eb86ca0ebc07b8149058a0b7c150801723960fac4988d071a0633ec5e786132e5e1d4c46088b30c990fae1b283af01ee052416282df05420af41a0801723960fac2028439002e29843a583d72b365af221ccbc519fa1d3c5b6440599ea33bc5df86132e1a4484c7e42df84964d541a09651014e0c9c9198e8b05bd0fae00b8c2d184e307c5cb89271252198c1f588fd1202229c45f87a92a965b74b3b97bb0df10fae9cf95912b7622fc1ef83dd11a659dc88d86f8858b005c9f78587002e4fc44628c2d058a2b720a4c31702910c7e20995e7198d0c5e1a0824b056653fc193965082930d941d68341045e03dc1d7814907b60bcc18f9355046209041288291134e25e4105831687b70d941d68341045e0f6c9aa93592a7a108cbb843db8a220f6c2d1834106ca0ebc39f8361022e48dc39b8763259227ac8b482b904e2594218fc14906ca0ebc07b83ad068208bc179935504a209044bc820b0522244a179c3410e7e045c08f893b246e669415c83ea82930d941d68341045e03dc1d7814926aa08c4148828d080a152c2988a052ec60bccbb189a70d6a42cc71a86e92d12041418f88cd09da10e43fc816702da3b3a2a5d35504a209041b283ad068208bc1d7873f0b4254f4c1f8a250ec514c6b6f8531033a58d4c8689b513a914c63b4849191ce233489789192bbd10161058205134e0c5e35a976305e71eac33195de845f3b349bb81dd077d0816897819da306577a0a4c34101ee0d941d683af06c20524102819d05e608bc9f242f380c663449bb8fd1126e13cc056812313b611ec36083bf07a603ec1178a052ec65e24b47831f189a104c298886d20d21acc3c7419da18647640ce8298845f13cc49b8063024663449bb83bf015a3f441e989db113e11ec3608a1a840b0d941a083ad062d052656f836506820eb40a48293033b0cd453a83bf2d1663420a4c365075e1cfc3cc83ad01ee03ec0a49763140a0d0486191d906c20a64031806922ae63449bb83bf015a3f441e98405033a613427e8205119a082c3318f6728ca309a102c20b129208bc2b8940b15d5) (q (ReplayFast.packedGroup 6 0x15acb5f440788262bc2202c0a52e390d761ae8f8087d302942ed43db938211844cd43afa0ca57742b043ada5f24bdc0c543a382924d521cec9fb13f2435c4fb439584464b6a16cc04505b10d9632a857506c90e46838860a822f045c6254383ac4631fa1b1c38f06c6091421b43658ada29c21aec35d0aea15a44a9435d92ae15b4577433d9eba3c4c0b18e46856b337454d81f3183d094e94e9186822f158c62240f7952229ac2b18a7a80cb019408b80f710860e8c84f82c484a331d42098c4a84830acc402419d8996495a08bc19d0e7e0d0485b824104a609441b282b50ec2202c08b92d30c51045e1a0819d06ca42dc128873f04820ad44058761022e4e14032983f03420f0c346941b0efe1dd416242b5833a0d941a0938500ca0cf40ce90b706824e1415a836504a608c403282c50eb623a4b55433dace20b1215ac19d06ca42dc1288241022e147c1a0873f067a0ad43ad9697307e18940d0996707d21dd43bf8914867b06741a0938500ca1de41624117833a5ffc1a09385216e0944129824104621cfc1ae811706ca202c3b09237029a4d441e982b50ee61baa08bc19d216e0d049c297ff04a608c415a83652ce21d6c08b8e45013623a41df4117833a42dc15a97ff048209441a0938506ba045c1b287790bb21d6cb388253067a0e0c10582850c8616c47918942822f045c82d92372d2e03da15ac19d06824e1415a438386ca0cfc19e839c86f310c4b2f43698b4e0e0c8fa436780d2037218bcc7f0ae2337215ac065058908d634886930c4a11ea032c065108603da0cac0251e1e039c2b04149996a010c73c406580ca421c0328253028754bc00b4065833a08d40328cd906ca1d7c13d988c80cb067407b823500ca0cfc85b82412ffe43240748251004a050c87983af2bee1104caa4143833a03dc11a8065067e42dc12081492ffe43240748251004a6344afb806b327a11040584065833a0c5c12081432ffe065411a8143033a5ffc18b8251048203dc19f873f00ca202c1b39237050213bc074870f21ca0f0a032c14300ca08d407b8077033a1d9439f8e731dc9050e18b8251048208d407b819d056a0d9c0a1905b2ffe0904c7f86250d321cfc4f58369053a1f3429c43698d320de43bf8a15012a0da21bcc6990dfe0da6c63868e8287067407b8317056a0d9cbff8065046a1a6403b87650286090434c828f06d2582c916988b0c4a1a3c36a870524ad0da6147869908b24944c638407012a1a3a1b3c25104820cfc39f876110160e7431298e6856b019418b8251048208d434c80f700ee0cfc0ce873f050a0d9c82d97ff1ce210dc08b820b0c4a517439b83950fca194434c85a3056a459423c96a30daa17821b3c317050203dc13b806504a2090411a869900ee0cfc0ce87650e7e5ffc0a1880b246e03a41df83c307d24394a254143a4923b92032c06501ee0c5c12882350d320674b2b86312a061b541b48143241e0d9a1b4c28106cf13bc922842132e1019607b8367033a0eb4032436786ce0084b2b4065862e03dc1288235033a0da408983792cae050c1c886d51c22483c032829c872348dc0a186990b761a3c15b847516110de61b48113062e03dc11a827705020a141bc86d507221c0492b43918d321cfc9b987151d4265e42d683e9334d0de612892372cae0a1412082350d320cfc0ce873f056a1a3ca3c839106f20efa1b4cf4301ed0d9e1b3833f0e7e223c139923710150ad691b987b004908d607b819d056a0cfc11a8761220a63d4120836906ba168c1ed4369833a03dc15a823531ea09048828117067e51743128a4e846b0da4420823487b7045c08f873f004a0ffc31e4369833a43cc15ac0f7033a0ad466c827b0ebe1cfc30f93b32b5e42da15ac23501ee067439f8369056a0f6c3b090b72ffe094440643dbad22109a15ac0f7067e1cfcb2b82b5049608d21b4c23501ee0cfc0ce873f216e5ffc118824104a20da41ed84270ec2202c7879237029a4a4c202945526a20e74223868d0d06548414285f5214e46044a344278eca26ac4d897b72f5626dc4fa89b2880b03dc11a819d067e42dcbff825106d208c446883db09e60cf4c689293087e0efc15b83e904961d841ce9071050a11621edc369033a08d485b97ff0482094411888d10eca13ccc68996702560f4c4d589b1136e20744d94369846a03dc19f873f033a42dc12882412cae1894405824b8eca1b0c1b485651f3d08d607b833f033a092c11a875f04f6336430f83ad32450ebe19f90b704820524ab582770fed0eb608e910487075e045194317b1ea03da125c0f7067e0674125823504f60cf4b3d423581ee01dc0ce90b7046208d43a295de85e7183c327424b81ee0cfc39f965704961d7c96942df899e46aa125c0f7033a42dc118965700ee0cfc39f824b056b1d84969424ba6a608d62488766840b4574251417d8dee13440be41ad977a199c5dd419d874603da0cac11f31fe1a742134109934a06540fc8a9081ef067407b81090d36067421c824b26aa0814c7f8109068203dc1b283af0e7e4a3c0d6922e840b0674125935501ee1a9419782e700860c5c084834106ca0eb4c689377077e02b4bf98404835b1d8ca3c419d82120d941d6819d040a5d3c0d6420586823c1405780ad14ca1324267889d003e0ad489e41ad833a0d0407b86d72ca21a240d683412ca2) (ReplayFast.packedGroup 6 0x5b40b08e2a904f3c6c1f881631ca1208e41f81212fb66352261c4c30dd111d687784748eeb1cb43ba481d803e006412f480f80ee41ba20bc417156e1adc846480d9ece3e347cc86f31ed5202e41f948690134c5499247f98b6643e4a1144e58886500223bc4ed0b5247d423b905709ca178a3fbc5a70c151b661a586d88fcb631c99347cd808a48623d7d0e928451e7e0f78a708f3b4b9cbb547918d3238443854421a72243dc210478f8e6a0d2c9ca81210a750d9e042836689cb1a74054846d09ca473a3bac7310e6a5fda3b9cb810cc62df23b6d35d27e51d9e1a393208ec716d48d7474998620f1c5c0474196de55645a7471da91e14e238dc22d13bd1c5ecaa96488e031ebc01242058b56081432046ff8d3a4ce423982de84af30fc12b46fb8092097a1a4c3491e911bde3a196388dd71b749dd46e3ab622cca36fc70709511b6628d94b6885f021c217881482fb1ac40be46d5a73e2cca361c8392992196a360d05b20251ace032842b1072196c40a81b528e11aa68e391ba8d2762d4800467784be087c93342df85be1a3a32fc471004917ce15995a50cae4fdcb7145db9cae66dc75745cd9cb666dc759443988725bb223fcecd0ac10d6622289e282e301940b883591d0d0e8e159847f0b9a0e8a1acc01706b205c433294848b9b195c1a7914083cb11b4349417183ce005c0b885cd03c911fe15994ff1cf2195c04396d72dc6285c23f45cdab921d243b488ed0f525984ae782b30cae161c73f86f907a60c4c9908ec50781161eb3086ad0d6e6184a4243cb879e0f1c5114171acc2161c2e685db078e59842c385cd0796079c2ed9589002e1cf42d585f307a65724a6585b302e117ce1598657308e4c841e086ff1d89176eaae876911ca41a4ae480170bb60e7400b8b2b0be62c522edc017073a2cb21e5c5cd0b0e598400b8e332dbe1da447388ef11420f2cae496df0ed2239483483c7002e05c431c85b33212176ca6543cb911221bcacb8017073a2cb45938b2b0796282a31cc3cf148117360f38017010659822c3c1e7002e59842d4879705665ae4c0787292ca1152e1599650894b16bcb33447789da16a421591f527023ccc30596cb23021292234c84724351056c8485872885020e23983e52d4a1cc404143cb8ade52f4a0e81a526c50e8e15998610dbe59420f3c065141a079c1e381e7002e0e761e5832883cf079c1e7839d0cca19a412a81e7166a2cc4719964a873b079c1e78b3903ce02441188017079e462c8c18b3111ce23b4b2588a70f5238ccc3082b30c72573c35686df081a104c73b96512af2197c59641e7949a1d0c048823103ce095483d86111665079e04882312306079c33495cf148a0d66719966083cf024411891830e86462c83d88e70c1a1c6c38e88a7105e222431c840d0826282c1e6835901f628ec9ac8f33269a079c1d1839d0da6248c4f8439da316239c44481e7073a0f94491845b0d5a510c47d8a6e874727fc54183e508b6510a0f3c9fb14fe4fe4bb783e482931ecc02e409180ca02440a196b300ca050cc7d809181220194506409180ca0e8c03b834702920f1c1e583291666079c5088747012211a420a882a88d301dc04895790e7a59842d395f12b9e0ca45998611068e572435886b3142611a42e6854a83cf05241d195c9078e0f2c194834700ee1aa20a4c3a3068e598403b847712421d1c048957902922ccc0f38823082b15a4b508767082a5724472906911ce22fc2b485b50b0a4614b49885707a64e6c98941e7ab9201dc04895790e7a59842d395f12b9e2ccc30887470d6219dc35981a908d217340f394848d6716fc44640918e8e024223bc477104659841d180770e2e55e40a4834700ee5724354c44b0a9511deb3083a300ee11dc59995c90e864f9c206841323fe55e22e6c73d0a224cec4ec44d7a72a489a23bc3471cf232d499e932129fe11fc00c81d90346641450c85cd08ee66ea1cec9fb073a135c501469b8c3e5fa21d1c0170d3628341d18a008d37019400b966129fe0acc0a483132af2104ca309485324e38ccae486ad2b9e1d0cc2a4697a40e53fa0d6c077035919de30888b11166229c45f88d50cee515a344c27b00d60a6a341c6f33109197e39a9380827b168c09e42f986e20be2205c4c90815195e312892a8cab144cc0845c98b924dea328c5a72999193e3aa8d748c9b0194c89464380ca497231ec043302d02660e394aa806f00dc04c4631818a4662311c3f92dd5188602197f88107020c94298688c3b16bca9642f985f24b82151c0bf054511fe066996e88d314442d1847e82930acc65a84690292006400e935908f61cccaa0933c88f70f9450c847a81fb229c07e46159fa217822f9d82b3212176e1e986ad308d174659f8413169103f620980fc8b63104c31c45ad89f257920a1c4750636050c23a96f32a5e5bd413d96c7274e114c50382988b3f1d840a6851b2e45163605d9132887b10f43054589af6e0f1c4b145878d5a61722a5d18b11ce23945999711290911d62c18065028611d421a854a8b070194ae4454f80ca55e22a5d18b11ce239445f90691666572460494848a6746fc59c4531874e4082256c5e1300a133c3884491af9267041cb44758dc61104234ccb5008e39e2230c1db016111060329660887315bc4924437a9260efa21ad52f04a9109e2d085988843)))) (q (q (ReplayFast.packedGroup 6 0x3f040688f5f0bda034c7db80b324ee1f1443584e112af1bd47e2495381363d1235ecfb71f361af48cd94d692a33d144a5d8e11f79250e066829c922f12d448b400381aa3efc7e180031277179c7e047d181aa3efc0598fc527921bd49e046c580521ed44a146bd9c9266fc7cd400381aa3efc7e184b300061b147de84030d7a3a7406480cd1c923edc17882eb0fa23f1c7d988652ada1ed424e893a8d7b3f0c06a8fbf09661af43e087c50f6a21ac3e88fb701ae034c4a546bd9f86000c3628fbd08061af472480d301a23edc7af82f105d63f1c7d9956d0d16120c62894d729c216947cd8edd31ee087ca5f46bd81aa3efc25989511f6e035c35e49518fa2219442ac7b527911af63628fbd013a03547df84b3016636b47af88550f621edc3dd8891100221ac26d84df090631542bf85c50b8e150c35e98c71f8e4b747e0859530f225260d38f4490ab25247af46c581aa3efc259893310ca218c3da88550d8a3edc06680d701a63a744a5cf5f1c92252601489438fc63f02362c0d51f7e0bbc1758fb91f661b1474e89431f764f244a3c4531c91250ea86858107723d12362cfb301aa3efc6d680c9019639247af805f337e53b40ad91671f363b7416b86c4927709f47dd493381aa3efc05984db090e3a7406689331f6d000e06a8fbf1f8612cc2008e9d019203340658fb70fa239247af80d51f7e02cc41b804f10ca21843da808f000601623e8c0d512663efa200c0d51f7e3f0c25980b300da100478a80510396228c3e888611132136c24184871f7a31542bf85c5126f15147e0440181aa3efc7e184b3016602a405384011ebe0344cf98e491f6e00a402d87bb10d624ce90f8fc4880301b406a8fbf1f8612cc2008933011d100606a8fbf01661ec443084db09163eec7e084531c9200a42004933809e01a4724492f9dba24ae4778fbc925306c489c9842924f11447dd48ef834e3d1407494ea91a755347a248a1b36e535c15e82c31f364af47d940d581aa036c14e483782de3f02413cf5f1c92459c0b491351db91dce4cf81f312711bfe6ac87868dc71bfc39392288d5f4b9c99846a180ee532a2e8ce352166563c91280f88aeb234c4994435ad0610d226bc3472981123e15582e2886b01945be4411a8c605c4a52437b8dc20c3c82c85d286f30194434966084e301945994261807a12842fa42438b2662520f7c28705160a0c21a81ef06f60ec41d4824300ca123c2ba905904c22cc45b98b7b07922af458e8b3107ae2d2491982e1249e17443be8b3308221dc45ac426180ca123c82c827106f20f5c1e482612e5653fc11386e10dc609fc8b082e91f4a3facc568e6084c3416413094d111fe089c41b91d9066e433a1bccb2f0cc62cd2138cb1b0cc62c7a121c37b07520a0c82c822723b21ccc1a7824283df019421a81ef050609c41bc833084e310d41d4905907620a2c03286a109ae089e13882272ca1135e13f86af21d61dfc8ec8735069e135a357c0af0e5a1d6441c961924ad1a8682c97832fc2169c396872f272a048400f80e90d3345841e2457592d225ac331896e891f2dfc5c1866316f111d63c986a126c910d6143837b30265ce41d48065086a13ecb3090590d4a4c9221ac9190e1d0dee0f7833d80ca5742198c77316ed07be032833106f62de40f782f3874e05c20f7c06506622dfc130876506f62de43a28283067a1da447688b505e61ab459c828705160ecc4b9837f070a07bc21a84752f362e0a23ac06516fe11d459c44358d5a1d1419e876911de228459c8435170611d61e486af158a53fc599443592e62dc42ba93290e1d0dee1418474867b10d4880433180ca0a1c141833d04aa10d48d180770d3241641bd82e106610dee03284351d1201dc12a91a30d321d94332848f15750cf63a18065050e0a0c130876911da22d449383a706fe0dec13b833d23822ccca97882712be2cbc17986ad0d6e2cd434c870d0e1e1e5c2688b2d0aea435459583bf033e4b9c048482780ca1d0c3b488ed116a4704599806507390cf6032948483df078c41381f903de0cf478d95831cbd249e3a1876911ca20cc1309059124e2c7459890cf066e457a493c0172a5e41643a1876911ca20cc8348261124e1a644958b2f163657b486786ad066e24a4348492b802e09843a1876911da22d447290692a5e249c34c905905e61ab434887331253189c8ec492782e22cbc58d94d116e9249600d98e892431d9403b83b2923701c49514919a78a008ccfe49178dde137248ac57f0bb104d6070813492270954837490d84aa561a484c2b30cf503de8db80f6916722cc4bb8ba50ae22ee221cc4391211054e0a9980702a1045e08b8c3c9207032cb234901ac3a1864a5a48fb85da535247cc3ff21fd23a63be8c9891ab1e14adf48d382b6633ca3281f1181d1aee54781f10d76304a24cc49924c232c2468c4eb0f21233e0b281671c7d193610f806504bd0f9699e873307c9123e197848f0c9923362b185b50a02240a462c23300ca2c82459c97712fd22c62ac85530445222644f97872a19105647388e5111241a420a489f8962121447b489d818e20848e982bd0906607a447c02f00b25f4c05e8f60893349844974497892e1262446d0bb141e558437448879c5a392c4438e3d02d6388a443ce4b1c2e3862421c9cf12f60f5c4c34841b18226ba417c9bd1c3a) (q (ReplayFast.packedGroup 6 0x1c1158f5f000602940648e9d00ce069c0d88f451dba03d41a081a3007e4dd40944067800e3eec06a8fbf01923a74001800504563d7c49492770f7a1fc40339413076e5e0478a97bd1e89019e06a8fbf01923a740038fbb24ee1f0c40080d31f6e000c002822b1ebe24a4399872f016602946d68fb907e2019c51e81fb2fca124478a81331445001e7e085591c92032474e80d31f6e000c002822b1ebe24a406a8fbf016602942f686bd034e1f147a28fbd07fe12c42c683bb0002001c40f8fb28d7b156472486bd07f6241a35ec0d51f7e1f441158f5f000600144948f7f0ffa1efc2f685591c92032474e80d31f6e02cc944807b0d7a121c1fe8fbc925306fc0de8fb9123b504c78a490781923a74001872f0e6a36b401980311f363b7407598408fa308ac7af800500061ccc39780a51b5a056c0b297e51e2915661158f5f01aa3efc05280550852156478a81bd1f8217b40a987b70f762004435923d0fa23ef43e289431d391f160d887c48fa303547df84b1126516b68928f448ab301541158005000603c4ce081930006001405280f102b20cfc02597db084666c2214c22b000a000c399872f014a36b40ad97e522cd08ae00280030e661cbc0528dad01a239242d685591f7602a405393f51f6e02949878e9d01a23924001872f0e6a03547df8dad254a1ec48b784290906121c7de83fd04865bfc7a286730d7a238c0d58edd01d6012c01290ff04563e6c9d28fb28d7b000c1668f9b009a5b5a214d2a50f661efc01480030e5e1cd40598dad336e535c03d82bd07fe3e6c7a2804d0c8606acb6b8429068252e476e45598152029c9fa8fb7014a4c3c74e80d11c92000c397873501aa3efc0598dad091615647a286bd256e66dc0d582bd059a3b747cd80eb009243fc32183f70c5652ca35ec0a501a2392400280030e661cbc6d685ad82b65f9430d4559814a029c054930f1d3a03547df848b27ea3edc0688e4900060ffc23499b68a5315fc3e8446988d2186a1ffc0030e661cbc39a8dad05861562002c00301aa3efc2a180051f760ffc2d68e492fa61ec43dd87dd108e21ac2ad8fc11e2a14a49718fb91e8a650c07a8edd0d7a3d7c469cedb0afe164c3e8d50d1f791af62f6889f2a9a3ef22d6c3ff000a3eec2a1800301aa3efc05980d3019203447db8e9d1ebe01b4245855b1f823c542f68051037a24a4a488edd1f8e00fc2d687c10fc2220497185771e8a148c1a0956e8b5b000c39780d51f7e36b493b92e9034e0af41618f452d9e3eca1ffc3ff01a23d7c2ad855d9f82059478a43ff9c92156c30d40058a8603547df80050142027c2588fbd0ab63f0478a84531c92186c7e280030e661cbc39a80d51f7e02cc05480a5014e36b472483ff1ebe4c3c9fa8e9d1f6e00a437a826f315603941618f450ab3581c7d943ff9c92054c3d887dd11be4b8c06f88d282a746f472440059f82001400184531c92054c0b7861b02da3d7c1c5923b1db9054e0028e4902a60ffa2a9c0650251054e0a98f5f0a5242e43db91bc8a53150c294800282a7150c00180a9014a029c9878e9d254a1ec43ee81531e2a14a697183b71e89054e001838b24e1001605480a71f72001474e81531ebe03449fa8fb705de06bc0e483fe88d3056c1a38ecc835f3924014806d0166470a0a9cfb91f82054c72480d31f6e0fc417781bf000a3a7406a8fbf0bda06bc0b283ff8ab63c520d7c06d0a5224742d6890682a706fc0028e9d00da000c06a8fbf0166013c0148fc10bda05bc3f187b10f6e228c400945925de0eec7a2400581aa3efc06480cd019639247db8f5f07e206fc8a38fc0800703547df800302a63a740d78fbb07fe00146d684b509623f1c7de85530ab21274a37400582a63a747e084691c92032c7af816f01aa3efc2f680cd1f6e00144ab92b0800b00141ff854302a63a740658f5f08d239247e080030166156c78a81bd04dd0ffe0d78fbb1f8211a472481531d3a032c7af816f01aa3efc0668fb700060fec95f86471f8a1bd402f87b90f4a22e4479866f1f7201dc93841af88d20354206845882a711a47248fc1000602940a9815b0c3605b476e855b2fd9054e0d78fbb02a602a400180a712563d7c9fa8fb708d2392406a8fbf254a66dc3d887bb057a0b34161884710d63e6c7d991b526363f1c339868b27a63ef20d7c1530152000c053892b1ebe4fd47db84691c9203547df81af254a66dc3dd82bd059a0b0c4358f9b1f6646d498d8fc70d161f44167c4b11f7906be0a980a90006029c4958f5f27ea11a47248fc101aa3efc0528dad02b6186c0b68edd2fda039c2ae855507fe43fc35e41538152000c053892b1ebe4fd47db84691c9203547df8483090e122c7de8fbb07fa62fcc6f82431e8a054c16781af11c5054e2348e491f8236b40ad861b02da3b74025815301ce48da0a9c0a50096039c0a9492b88d239240148fc1000603547df85ed0fc605bc3d987b70f761efc400886b25de3d144978fbb1256120c243894a925703547df80b3014a538403d84db1dba12c4495492f88d239247e080290fc61eec43587b30f7e03547df85ed000602942459277113e538449747c591de3b72234cfc1000603547df80b3014a03240688e9d1ebe17b42298fbb09161f140d881a71dba3d14477809b1f7a15fc25884692a191f160648e9d01aa3efc2298fbb0916) (ReplayFast.packedGroup 6 0x57e16c829a82a700547df80711ebe056c00081531c92057c1048fc102da3b742768e8c82bf054c724804f002a3efc24f8fbb00e23d7c0ad81b9039e07540e981d11e8a3f0c7dc8f1500de057c76e82db1d1a3edc241849b017e0bbc7de83f9096e1f247e94153802a3efc0388f5f02b600f497c806509da3f043618125213a3b740b08f14802b01c47af815b0002065c103801500e23d7c0ad81d303a20e5c0a992f922ae1de435990d900ca10440928edc82a701c47af81d102a5065e03891c91ebd01f69fb829c802b01f400a81538c36392200ac01501ab114c7dd40cda1623d7a053c3050992489204ecc7311d501f60388f5f03a200048a84041817666ac03d40159d3a0054724848b04fa1ecc3df927707a2236200ace9d091600d403e8041007e3e6c76e8fc50c5e02747db94d7293a1f0400a9862813b122c01a80711ebe032404e884d083e14ac7e0409d891602ec0388f5f02b61f04432927709b606ac2f287a31e8901f674e848b006a02ec7e2809d051e3e6c317807d1f8e1bbc48b8865109a22dc20f86710ae63f0203ec0711ebe3f140ad809d1d3a0a3c7cd80a70c5e0194245803509a236b4c17807d100e2134a8499eb083e0fdc00a8fbd0a4608e411d8521020e542c76e92df199101f6245803501761f0493b83d100f9032625a84b31f8e60bc7e140a780e23d7c00081cf014e12bc25a9207241e281c7e340a780e23d7c0e78fc50c5e122c01a80bb02b6029c11585e523d1029e0388f5f039e019420684d102b6000410485e50ca2136cab788651dba2134082841e813b3f140328e9d00e23d7c0ad80011f6e0a5c04e98371e89027637a848b017601c47af815b000202748d984e109ba3ef42f284b31f865ab440d409d891600d405d886510c621343df927700fa06ac15e82c31dba3ecc092864d0a4618ac20f407180e21572047c48b228901c60388edd02d63f02038c8371c92056c01f806781ce001e0328120800b01940924003890e136a000c0a500061cbc0338f5f00023a740648e49000a056c0b488271dba0cfc0218822800b000474e80c91c9203347db80051f86019c7af80d51f7e02cc03880071f6501c602781c1096647443da91bc800f000474e80c91c92013c0668fb7000a3f0c0338f5f038203547df85eb0966000c399872f0e6a02cc6d69607076a3d147dc806f07e2636a000c0051f86019c7af80d51f7e17ac25980b300da01c426d886310c2219c3df8801000e07fc03d8001006600a40478f9b1c920a3c7db831500fd001e04e8edd00ce3d7c00380a5034e254a038c0d51f7e122c0388fba813b03547df80051f86019c7af85eb096602cc01881b104563eec038975d00f501c600380d51f7e02a4241848729023ef2033c0051f8602a405280a7261e035c74e8fb700ce3b7403887f5013a0ffc7a281c70356038c0cb409d80e21f0405280a701524c3c74e80d11c9200a400380d51f7e02cc974950100fa3eec7de8483290101c60338edd014a029c054930f1d3a034472487b5254a05b47e04067800e00147e18edb1e8a071c00180a5014e02a49878e9d00da0344724802901ae3edc06a8fbf000a3f0c259861705de0bac7dc83b51f65001e2bf800700ce3d140388e9d034e06ac7af8edd01a2035c04e804905290276001857f000e019c7a280711d3a06ac76e80eb000a544c2a94071800a000c2bf80672a263d1400380cb1ebe069476e80eb068266d2033c0d51f7e00147e184b3000602941db8fb907760d1c0e68fb300ce3a7406480cd019639247db8f5f27b217ac1f8880108c6056c413406780060edc7dc83bb1f6600147e181cd01aa3efc25980b300ce3edc06b80d31ebe392402786c53395019e001800707763ecc03883b71f7251640028fc3039a03547df80b300ce39240688f5f0bd6054c1f881b104023b740ad803f30b5019e06a8fbf000a3f0c25980293401001e06a8fbf000a3f0c49d80071d3a0014033809d0801019e06a8fbf000a3f0c25980071d3a019c7af80d11c92035c7db81fb000617142a1838b1e2a504c7dc82ef035d07ee42a889280cf03547df80051f8612cc00180b3014a17ac0e081fb1f72019c78a838b0b8a226440181fd02ca3f021c5c005126e3f0a115c48b2eba49da0fdc0051f8603547df80071d3a054c0ff83f11f6e034c72498791f81054e0028fc3038203547df85eb096602cc3fd8803112221ac2e388f509b61e2437684871f8e4e9c7de868b28b21002003c0d51f7e00147e184b3000602cc05280c9019a032c7248fb71ebe013c2f5800700ce3ee41f882ef03fe1fec1368605123d019e07881c128260e2c2a181510b8a056c44c880303f9001e06a8fbf000a3f0c0658f5f0bd603240598f1522ce1c0c3ff87b502a5001600180d51f7e02cc002822b1ebe24a40038fbb00ce3924214888f005e1ec43d987b70fe21efc40084911e8a07ec93b805703fa3a742f280cd07d23edc2bf83f103323ee4072891c83f70014bc081fb1d3a08ac7af84911e8a069476e8043000603ac0038fbb00ce10a406a8e49111e1ec44238fbf0afe54347de84032fbe4dd4cda4491800e3eec06a822b00ce10a4724888f0f62211c0018fbf014a03d40d1954d0a5107ee0038fbb01aa08ac03384291c92223c3d888471ebe000c7df80a5034e1f147a28fbd01ea068c2bf950c80cf))) (q (q (ReplayFast.packedGroup 6 0x3eea038d2a5016a4aca030c3770e81000e0308003000201c424d8e8a80e301c40d98e49045701ac00241b39d3a005495287b10fba01540018061097a06cc000822b003e006401080e701d23c547a292e30a86294c032829d04fa13f4480998084fb005402a81b3090666dc15e825f2bc24942115c07114a60194a8f406180c209f474e40619f8a01c41158179036639247dd8fbd07f2000c00a9201254a02d424487b1336e52cc42382bd0c5618bc7cd8049213619347af8fb3034e0b0c0308f451f6e3f1c0eb839284fb010c038822b01ce154a115cfbd03663eec7e28fc10456010c01f80491d3a39247cd862f296108ae78a800300e208ac2a185451f86130422a827d253a064213ec4f30d96427c227422b845609f216dc48309124be474e427d9e2a06cc7dd8071002a0004724802f04761ec43ee92e31e8a6344aab81908477392400a805c83671144001413b893e3a72001c0711f7e3f0409d8fbb0096000c2f68f5f21363c547df813b1f76000c7e085ed1ebe09f40d98fc3099608ec2a197c684fb00540508097096a12c426984d501923f1c7de8fb708a6392402f87b30f721efc3d288a10642469c74e400383663f0c09d8fbb1f7e01c46d6800305b63c5413e845301920a7216dc04b01ce05dc91d9477024e1d8419f92c10aaa23e213ec1b31f86000c13e854309965f1a13ec003047706cc7e181d502763eec7df80150002114c2658e49018202c4174940703cf555c7a2400384563efc7af80c503663f0c09d8fbb00960054724823b1d3a079c952820703221eec0ef886b11de3ef425880028477031400a80011d1608e6241849d1f7a12c493e4207818a005401492a50f661edc3df880100f64f2c977848312a106ce7df84b31f82179c09d8fbb009601c40d98f5f21363c5411c8947002a081a11cc545039600543ee88912a7217147a2857f1db5081e06091d6836701c40d9800503c650ca0f3c071002a63444a4893e836704ec7dd807101ce079a09dcfc11f7e01c400a81b31f86179c25982071ebe04ec78a81791c920826be987bb10d6046c47b413b8382031425985e7002a151411c844d0b8a15fc09d8f452a721f9c435820882770054074811b0346136c0ec886529f63ee43f083dd027508e6062889510ce082608d84da840f3efc0d98fc309663f042f380150002081c78a85450472072c7a28edb039e15fc10485c50306224c72487b52fa508e60d98fc31f823efc1038f150a8a12cc2f3840d00e200540e395390fce42e444288990f6e15ec2e297d30afe16047248fbd030631444d78fc508964a9cb1b4207800205dc94841b38002081c7af81d50366060c10741b38002081c7af82391e2a07547df80151c925f4c10487b10fba211c4698f4525c6450c2a1836d036508e62ad9476840f103403882071e2a05e422c4207840e3924115c06b00e20012103c12d03c601c402a8191000907fe47183c900ad046e00084830916046a0f3c0653361065e2f685e71ebe3f0c26590a082373a2c74e40719f8201c47df8523002a00047e2819702364a3cc508e8b1d3a110ca0081e711061edc9528e4908a6060c9ba92c91ebe1e142f694e503fd079e2a180151b5a15dc2bc85e7012222c47e1411b8236172484a877703ce1dfcbd0411b832e047408a811b1f8a081c218932b254e52bc12a885e840f065c03881e7266507fe97c8c551d52312c1158c4683cf065c08e8fc500e23efc00a8001085614d429b842323ce114c74e8e4901764a943dd886b03ce631ccfd8fbd1f8e121c48b41e79c92005495287b71106404c7e08523000236b499d81b31f86179c2be81e71bfd06ce94f8a2a832f3f147e080711f7e005400081b303fe10c41038453032e08e42f685e71ebe666c7e14239938a2734115c07703cd065e84f8197033a1f92103c071036607fc7e08fbf0a4600048f38e9d0a8600542298e49254a1edc44185770bda179c7af90831f8507fe7e08fbf002a3eec22c937518aa3ef424289970bda179c7af8fc303aa632a0d9d28f26f2065a0a9c15332be275a0a9c665130901c62288fbb02a63ef41fc80710a4600540008e8b1d3a00d4244841910a21eec9528098832f00542ec89ad1f85054e038845126ea3152038c0710b56120c2918015000236b47e0842b1f7606cc8bd93750e5a1cc439a84e308aa5c947248b53005e054c0bb90bf247e3d7c7e197d50bd21f8c3d987b71096220c20f81710af9054e724802f1f82005478a92a10322428c76d8fc31e8a151497187df0fce212c442841f02e215e2038c20b1ebe10ac6d68fbb22f64dd428780ed0eea055478a80710133115472440719f82120c291802f0fc61ec43d987dd1096106400988df0a8a17647e1401580e23d7c0ff8e490c363f040b68edd247600547df8001032e13a4caa80151f7e01c47af81970bf63f0c27685e5040e3edc0ff8e490c363f040b68edd28ee150c91d80e703a2054c74e80b5009e056c7dc91c52faa0bbc04c420780e23d7c0ff8e490c36074400a8fbf0002081c27684e923e24fdc00a8fbf00e23d7c2fd8fc30bca07fc724861b1f8205b476e94770a8648ec07381d102a63a7405a804f02b63ee48e297d528b20266234842718aa3d1404c8fbc840f01c47af81ff1c92186c0ad954e83ff00540fec4551f7d07ee1858fb2835f049409080ed0a71) (ReplayFast.packedGroup 6 0x12cc0cc8f5f014e5c547e38fb9039a246a0d9c10d036607ee724801511c506ce0d98e4900063b7404780e11e2a038c7a281d71f7e02ec0188075002a000429091f100b21ecc3df93cb038f13147de408f80063b740188015021a392404792a4821b114c009408f821a238a009cfbf1f7600540018edd1f8249dc3e087d7017614ac9368013011d01067df80bb00063b7401880151f8201047dd852b24ee023c3e080130b8101063768fbf00063b7401881c71f7a121c2588040838f3f043768fbf00063b740188015038e3f0c2f384b32562251a0e3cfc11f7e071c7af85ed040e251a0e3c3fb128e01e60018edd00620054952807109063154121857f00f23d120d9ce491f360054bd18fb68333000c76e81b10bd6081a036c06d00063b7400a800101c2072c8a497fb05d21f7cac787bf29c23d7a03cc0031dba06ac07187b10f661fc43df819900063b740d58001038e07147e18fb9098e51449fb8078821b1ecc89483cd0219060e00194ed1db9048e0018edd034a038c00a8fc1024649b40d98e488257000c76e87f52471048e0018edd037644b47df80bd1faa3eec2ee857f2249046e2bf85dc81db030c904409b8256109c227872d0cc1001600284531f7e392406080031dba00ac2f28015000201647e287b10f6e1eec3ee880110d6026c06484af096a02c421d8fc68193000426f921f0dde3edc9018fc681373f042f280031dba01bc7e18605277a074478a406f80063b7400a81df03aa076c78a8f5f1e8a06943814007afa6471c44f400580063b747dd80391f7e3f0429580051e2a03840378f5f0c0a06f42658ff1034a3d140ed800680df001478a80031dba3eec7e0852b002a01bc0ea82031f8615144ce406fa666001478a8fbb1f82000c76e852b002a00044ce85451f8a1de47e189a90bfa095495387912eb22682002c00521621162003c5e30afe164c42b8fbc800b3d7c7dd8fc100063b74295933300063b7400a9801127206947a240038002000c0378fbb000a3c5407380071f7e046c04d81791c9203241048e9d096612c402188d7336a3f0c7de909b0246156c20183a51455026e2d391ff0a724dd4a3b860503be4452003c06f1f76001c22a8e49005e08ea003c7b3109601bc7dd80030002115427684f71c923a2c7e28779005e3a7400383f7080611147de8489189e106a003c455000a3c540738dad000e1cd439790ff0535001e22a8e490002000c2768e8b1d3a02d402787b710021ed43d884bf000a3c542f28015000e3d7c9778f452bba4b3417480ed1f86026c2de85951f7903b62ad8ec9257e1d7c1cc409b800a3c5400192cd05d2039c0eb99052bba00040038f5f08aa39242768e8b1d3a02d4036804f1f86165c0e0961d0f960adc25d969f077a32a47e3400783a205dc2fd85ff0c0234ca002c06f1f763f0400185e5002a000400280e91e8a001c724802f01363efc11d87b10f6e1f7440095391f8613b42fd8e8b1ebe4bbc74e409b800e392400280e91e8a01bc7dd80151b5a0824be984b50f623f1c3ee92df0a864b8a003c005000601bc076938104550016096809b1e8a00140038e49007e0194b0740079ebe01bc7dd8fc10006179400a800100aa09f40c887b710024bbc74e804311ae3a2c09181210caa0d0c1b1400580de3eec00180011b5a00147e185fd03aa17ec2fb8fbf0236001c72480c904123a7425a88d71d163f1ca3582dd2a7e66d438e863c800f00fc0c18006800b026c7a28fc10006179400a85452a721f9c85c88850f6e15dc29181fb1c92060c00241fb80de3eec001801500025f4c9528fbf1d3a180446b8e8b28d666d204dc05100de3eec7e0809b1f8615140e5833f1db64dd418a81831c9207ec7df84b3041107ee0378edb26ea0c540c18e49000615fc0e785e5002a00046d684bf0c02563c17481fb246a17e474e806d254a02d43d894032e923ef425d8403092e61947e341fb85d2000c2f280150086012474e8f9b00da4a9405a87b12e9245bc25d93ad03f63f1a19fc09b1f863f042a2812d00de3eec00185e5002a3d7c30284551c92064413e87b7110615dc2918314813704b4037800303b655342c8809b1f7a4e042bf8315067e064401f8552867f01bc7dd80030bca17ec0c18fbf1112392218ac1250246012485b427d805e1f8a037c94700de11447df406f84fa3a74014805500de0fec00185e5002a4a943dd886b0192120c2438fbd098a3154b0e831525621bb419f8fc70dde3f1219fc3fb0bca00047e2921f1f6e281c8a0829a862b000425984b51f863f1c2e585cf0dba113a064c015254a1eec43587b710021ecc3df80b50006179426d84b3096a12c47e18fc71f7a55344508f451f6e4bbc0648f5e84fb005424f8fbf08a6392406086a904f901be00185e5000201bc74e8e8b093e08e47df427d893e3efc0008e8b0006179406082ce847300542298e49018208e2037c0e71e2a03a47a281c300de01447e080030bca00540008dad08a611447248fc51f7e02d4952827d0f62069c3ee8f5f2a724b8c7e1854303aa132c96f80b11f8e0ba494d42098006179400a820885d7115c72442cf8906127416784da840f02d400a92a5040e1edc7e188012e0d01e67d980791f6d09f60e18029016a005403892a50906121c3d887bb1f7a1fc443598e30afe5204a6c84af1f8e1bbc26f41b388ae)) (q (ReplayFast.packedGroup 6 0x232053cfc3099e3f040f180031dba00546d680c5016e030c7df8e9d1f6e00f41c987050942077c7e2828f031a115c1308f9b0c8a3eeca04862f0cb614ac4d040799f86011c7e384cf000e3ee40df8fc1000a3ef403980031dba00048d287cf11461efc3d287fb01363a7401e8079034a02247a282bd03b602c4182914d1f6d01e60df80051f7a01cc8d287bf11461fec04d8e9d0f96213400a80ed1efe3edc7df84571f8a01e47dd409b837e000c76e80150362004c98380ed057a02547db408f809e023a023c0071f720bf40df8fc1000a3ef403980031dba011c724804f005602f4047d1190fc5011e06a80071f720bf40df8fc1000a3ef403980031dba14ac0208e49008e01440058f1505b602360028fbd07f2000c76e8039002a1064424884f108e1f64232810f0afe0694aee8f44808f00147de80731f82001c7dc81bf05fa01047248047018a07f203cc0051f7a0fe40018edd0a5600e420e84190c5e120c16c8f9a808f00147de8073037e0bf40208e4907f2000c76e852b00721f2c42682db0831010602780bd223209f2003cfc11f86078c001800103c2001c26093bf1f6601047dd80471c92064c02780bd04fa1ed48558fc7123606ec0de8f451e2a03bccaa92aa808f1154003404180063b74003849f1d3a06c402040079f823f0c0028fbd00063b7400a80011f7e004c06285ed1d3a42ac7e380791c9200ac00387e325623eec3d887bb0de6011c8b7886b1f6e0b3c04693fb05b20af47d98f9b042e0a9203ccfbf018a3f0c00090ab1f8e07840028fbd099602c49df83031f663edc379862301a9004e0018edd0362004a038c0010dea1bbc7db90ad1f8d01b6a6f85d8800b01b474e8071007a029c7e180791e8a3f040018edd002a0004045849b093a53d47df8fbb0bce14ac04785770afa150c2a28765000a3c5407b909d034a3d7a047c0031dba038c00a887f10fa44a43ee926d277a06940644071814e3f0c0368e9d08b601c404d808e8193033478a408f811e3efa053c07900da3a747e080031dba000407080a70a560322070c07900da3a740018edd000200e4064cfbb093a4564b1398be814f000c76e80791e8a01b474e8015000203247af80e10fea1ed40538b5d1f75029e000881b014e01e40368e9d002a03d472497d3253a3efa07ac03d22ae4be4155846f2dae0f0a070c1d50002206c053857f00063b7403c8f4501c601b474e80150336027c0e181c51e2a3ee485583031f8e3edc9ea90b1041a3efc72485e50de64ac2053c4c700f23d140368e9d1f82000c76e80150002520c7dd80390a5603247af881b014e3142064c0e3034a537491c40a78ce6000c76e8fc100da3a7426394831f7614ac01c97ff00f23d14071801500020ba415b8fb3014e043c3e9916f252e03241538fb90426085c15e90ab1f3661acaa240a780da3a7400080a701160074c4a40a780063b7403c8f45034a3d7c0368e9d08e2029c39996d71d0a00f40228294814f0adc1e2933d06061f348ab829480f301b474e800100f23efc0538fc3098e076c05882e92a9a006401080f50116022485a932109060af485583031f8e3edc25a8682819319cc17482b705523eca053c06d1d3a116c03c8fbf013600f47e085e70966000c76e801500024be4241849d1f7600e429580a709b621943f0884d11024ef420c841f0afa3c541fb8171098a5fc4bed8398814f01e47df8fc100da3a7422d809b25f212747dd80031dba14aca7a80c71f6e2d2c1b5957881373924060807080f301b474e845b000236b425e849b00f23f0c97c808b23f63924038801d017a11f47af869f0bf2555a03cc49b0b26076c1218829003a1894046869f124617d48bb406d9f82000c76e803100da3d7c05b81b1014e004c7e180791e8a164c2ee8fbb0a5661dc78a96cd0bca541a03cc06d1ebe000c76e81b100263f0407181bb02561f5c89581231f761ff42ee87f32f1501b622d806d01363f0c0ea80011c92000c03c8f450b2641940d1987701ea063c2e840798806000c76e81ab00f101b622a84531f76131403a8fc100063b747df8013091606ac7a281cf21623c540368fc328ea49ec2c982110bbd01b605d84b30a8a01b2053c45b0136000c76e81b108aa004a04dce49016a01c2047c49b08aa392405f815f1f6d01c67de8071038e11647e080711f7e179c72484b3002a000c76e802b00b21eec43584db090652042bf8e491f823efc0018edd002a00ac02c87b10fba4ef478a807d0f7621ac2f384b301923f1203ec0031dba07440eb85ad1ebd01c67e080031dba39240158015011e01c402c87b10fba214c9de8f1508a212f400084fd1f82000c76e80151f7614acb0e8c5526c201f47af81930bd2267a03ec6730dda000491282e90dae3f1c25d86cf0f1201f47dc407180063b7401580150002120c24d8e9d00e206c40d581e71ebd023e0018edd1c9200ac00a808f0906126c74e81b700e1023e2f284bd0b5e3f040018edd1c9200ac00a800100b21ec43db87dd11064ef478a84511f7614ac2bb857d0a86587462a8403318e15fc7e2861f00ee4e847a2809b084e449436e971f04063d7a020c4510027043414e810d03f60af47248013036601340018edd011e038c7a280e11e2a002c06f80411f7e02ec0188015000201c49528483090e1ed47de83fd2c5e090c10f8fc31f66) (ReplayFast.packedGroup 6 0x462c47388a726ea103412a9835012103fe13093790b4a1d9436584ed1356092c4d886a7085a578407f424b8eca1b2c12a918b11da092c355987114f2098c5b54261a6f25eba081c10304c10a16afe801484c3019400a95fd086a198c3d5410382a6019400a81032c6906b65e186690359097e4a68c79328d054e0a989dd13a219a421a400b80163c0a124ce412b863c32121c773130508ee026864284731e4c3529624846f085c81041ed9c6a07b2115c5a7187614fa10bc0650765084e03b876884230f1c49a41af835e1502104c32f16d5050e9a18142840f0d8496c42059cea239a0fec5632ee907b60e781ec81db06fc07641fb874e1a22006c0cf001903de07880f683cf0e9c1a441e3b142498a0e3c6a30581071674d8316838718941ac41b7b0be1c7caa441b3a68a1dfc3b841a3805a5f6447d4199849e43640a1419780ee462a0c6c24f08e9060ecaa8766814f10ac94784ed2702029c474851111ae460412441499dfa3fd47338ec1206a05247c9415fae5a1be20a4c1b125e104ee03b8015027610d40838152827701dcca3412b868a282a066c0cd1591048e30c9856821f01941e7807880e30f1c4c5406f878e019403c40478eca011c03789730eca01c2039c5a9212d011e4b9804712e101c64b8895f00e2043c039896b230608c40484073856625c4719992712de1ab43348072821f05c40418077101e1a844b2918b0d5a16cc47298611246259c834896b0e4a39ccac8896e821b0d84a8f40f786fa055207ac63512c103861ed89e481bb0d1c21b40c980ca0324b3040d58f0e1ca41de40cd918a2efa064c6a30b4a0324066859b01aa0cbc06e82e705c20214155953f25ce1c4206ec0cd0d46169406a878727a2020c2cd80c92d76037415582d70d5d037619787290d460b8c1de808521561c44273995501c5035603280dd0ef603342d280d50b36038404196bb010a02c4b4f80e3802e5742070c32f0192139c267870e81bb03342d2877b01aa021c06e81a10b361a8c15782ab004a4b9c9af40dda61a1cd4c8e851e819b032435185a50b2611ac06e80cd01c21e1a066c729065e3f441df83c3277e021427a80cc81c30cbc06e846f0d46450417398bd010e556a06ec47301925b2c237846b0b261694351801f00320d3ccb38fd107864efc8f582ab010a13d4173879d248a1dec3cb8b0f01c21024c038761029a037431d839505220a14b3e40e18f2e0d3c7e880190ef62c3cbe398070ec218ec2258394819303242d2962b0b2e1c9c28e80d5010e1c0206ac5a50b361a8c99886df091e4b9a066c6a305c60b9cbb582af311503260418065059103160328b1e81871b74c3040b780ca2c62053d37908ed026e0828103162d026603b8170811f140c20a408d84aa4f9a044d60d0112584c102407d8086580203cc88b12bd01c61e983d700e101ce4b8906f2f660f4c038c76712b901be2a4895e808f257c2a482552316239483488e7117e229c00b8b33068e01bc023942912d20c6c9cf896a80df18443098969063625aa023c01704aa462c472906911ce22fc599806f0d5a011a037c231057a005c1a38255231623b445a88e7117e0db4599895f00de0f4c1ec83bd054201c44b586bf23825cbca6a94fd046d01c63af827b08965932037c25523162394834874316664df4489896f0d7e0cbc4b5827b0e1e115414c4047a1a219e41e996c08073008c00e825e802b468c19840138b5253da005cf631c6d001e3658e06800b18747cb96e4800705ec8474001800a3ef40038f5f00023eec2288fbf001600540098e4900063b7401580011f7611447df80c100b21eec43580051f7a12c47e28fc1000e3d7c26d84dd0bce3f0c0ea80708003000c76e80131c9200ac00a814900063b747e0852b002a004c72480051f7a0fe40158fc51ff23e6c000884b0832120c24496471d39004e2298fc108aa3efc0028fbd00063b7400a8fbb00720fe4242852b0832215c424884f0afe211c44193d30ce63f1412a857d0af217942a181968017120c24392fd1d39001e003800b1f7e17ac06280051f7a12dc0018edd00263eec01c83f9090a136c432884d30de3f02009c00b00263a740038fbf0bd6000411c91e680173f040028fbd00e6002c7dd8007096e070402380410131011e04c82e9000e011c0018edd000212fc7e093bd1e2a02c40028fbd03ae622403e4047a1721edc0c1400b9f82002c00381c100063b742f482eb00561f8c8b5923c8017000c76e81b10275001e0028fbd000e12c47df89271f8600147de800709623efc25c8fc71f82000c76e800b1c9200ac3f187b310961ec48b780010a560fe420c84830912117c22e8e9d224a3d140ed953f07263ecc7db93a52c8e3e6a005c0051f7a001c25881fc800f011c7e380071f7206fc7e08fc3000a3ef403980031dba00040058e49005602f43f1808f0f661edc17794590f7e20047db953f013601bc0ed8e9d0bda3d1416a8fbf034a3f548bf8fba8017011c7e380071f723f047e180051f7a000c76e8001014e002c03c82ef28b23edca9f828f03b63e6c7a280e3034a023422b8fc51f7618bc1fc912b083a21443ed408d80063b747e180471f8e00040038fb9014e002c03c94592a7e076c7a281a501c606fc7e08fbf1fe20352005cfc1000a3ef40018edd00a2002c78a84551f7e114c7dd852b090a))))) (q (q (q (ReplayFast.packedGroup 6 0x4d3404680e30092048407380e9107e044c964877f0ee2085c8ff820b26ea4a3c01a908108aa038201ace91011a044c964877f0ee2085c8ff820b01f21e142259375251e0af462a814125f21c547548c4d1d663de480a82372016406c01a85ed0b190506947937501c631549a6808d0092048407380e902264b243bf8771042e47fc10580e18cfe0f9407040f9a69a4dd404680e306be0b4c40240e1842e082c00b80e102123dc2071d2c90efe1dc4947814c811b03e404692c90efe143cc4e8113282e038a07cc08d26ea4a3c287844301f23cb2046c50f248e4a3c211808d0296169c2d1853701f20504103957125fa463480293f52b4905060a08024840f112c103814b0b46023434f8423251e42941258c55088e0ab4374868e840f4a3c211808d0296168c07c85370a1e491c01281412ae2108c2879247251e02340a585a301f200940a085a7231a5204159869f24fe08d4404982f214903e634f862701f1052e046869f0846143c923928f23fa0ac411f89de81f30ac4125408d81f2108c287924732d2108c287948d084647f404684230f0a14dc110814102964634ab8414b8282143c923928f02960eb490382e6811b03e421184310a1e491c089873d32d60454225808d0eb2005c19e414d81220cf208ac207004903e62118453029a03e40e981dd031604548a040f9829a114c2238423047e143c923928f2eae27643609401004a177c0a09893031603e44819551077250b20a6d28f029a108c28792472dae091c3609401004a1e140a080f90772277a123c447251e143c92384232dae114cb0e873d003e0abc1e192751d3e29a20a6d28f08a6587421181d303c20774993833b0315044e0a6811303ce13920a6c1132a620d1c0a6945d089601948884113a51e54c41a3814d0ec2143c39e9345048e4d34a2e87850866044c807824e844308849a6424f8c520e5400d871a829b0d1c0a6424b8d2252ec34a424788464d32110c433004905360a6850f269a1d8439e81130866619a0a6c76100ca517431386250d3e143c39e933d05665004074807d21fe0b92089c761029a088428d85610226111c22882470e7a48b4125967f0f061e0436c8021216a12a40ed808501620f9cb24424b8442091c39e922d029a1d842288019088e146c225856102261b64125824f0f061c943bd878105be539ca8385f30c15093e1979896849759fc123c14d0a36044c36c87610ac2076c123942b26c2167a123c14d0a36112c08986d904422c0c00c801f004260943b08451088e15840ed834b245a091c321982d304e481c125836732a9092e34e81ed0416429c3469190848f112c36c8b03088e076c34b84408443091c032842d0441044e3b0801f0a36112c08980e9069600841258065024a1cf421898a5267a0e52125c11300ca0494215822181225c2cae8410982121f1a0a1c5b7119e050a089c34b2df6088408982478e7618eca914113829a007c11087612e16114c28d84470ac20084a00811302b66294cdc82832a6a5efc13b82bd0906078498785cd00ee5742110c3a7069605349a880210032387c00f8761032a132c22981e126b602c406b829e843735343c342078442087caa090ca807f150401f81ae838f16449ca96010a7503deb8f80f70e6d065e26588e0828738bc0b78f0a813764b404d8a27020e282209ec4cd232503fecdc9250811b007c00c90e72b59012e9378206808f011c10d8017287e012cb30821b011a093c0a1408d802e09543a3876911ce229c023821b287e124c59994290462071a025c0470436005ca1f80ff0b4e09540258743032e239c47288a7166604f436d808d04b250a4206835326ea4e047998b670a260cea09ec0470436005ca1f80ff0b4e050c09e824704b61b02025c21b008e30041e3804b16bd086e032821b0aca55e210dc0650435071e04886ab166603fc12a95c90e86565404695cf081a03240e3421b827a086c07f825516661b6c4348eb1045608c404886ab2b2a5722115cb330c222434ae4421b8456024412580650435092e2b2854e845703fc5cf80468437093c09ecb67079a2e7207fc06501fe0474097d823165104761e783c7147903fe2b4958a80970474a298016808f03fc023812f01fe097402380ff0096124c115912e825f01943b2850b2066050c1e6824f06b9011e1388261057a03fc12585a7027a184400b836d00960954023874323161ac4b6196c911ce239448988a7117e09640e683ed043663f2023c22b008e2d7c1e3812e808f15b43a3804713861da483d85090e3108ae33e887b0455098609e82612b8e0f24097426184aa012c07f8017027a092c13082630ada2554be0895a84c7095457c8ab90e8641dc8c542618b4e0d441e683c7159e15b43a3895512b61da43c78584827b04f4125c365079e0194819413d8c2203fc12a85a7027a5e9c3b4907b11ce2394453825906a60916032959c827b1e5c07f804b09ee0da2097c9930ada300207fc0650eca1622025c04b0eca1b2c4d5824b04aa03fc1bc8a7881ff462c47290690e861d94b61937d07da5eda025d36101fe4dd409e80e90096108c2188025025e04840488245225d04be9ba842326c203fc09e80e9081a012c288873d0496095400b94572fb604bc45588ed2f89092e07f97af26ea10c4130824b13ce15b465d4261995615b44e9424b84aa) (q (ReplayFast.packedGroup 6 0x3fb400680311d72033c02b923f1dea40b40338f87008a3f6c15f87cd1f4d019e04b809f014205a4a7687b10f6e20ec40082010b720f8a02bc2bd00623ae406788d680630af416682c31f4e4c747ed400d896e000c8088fed095e0af400680311d720b347d380451f0e01941528ef501ce05ec96c404583a263c2018c681061643940679305244a075c7c38f5323c63bd40bd804300cd003615e92811fb60b0c15f8eb91f4e0114c81869d00ca19da001c097013e0af40068dd3000619cc3458dc3102e0b0c6d282a91a7d000e6e98de10e4a0af46288093250634fc1668003257a3692006c5af001a00c4b0e84ef0dc100c6628920d057a024c257840300aa194c32c80310e6a50140eb82191fca3e7413192f304c20d6c77183b702925cdc12a8e5280635874329865918a21cdc2ca84f1247e0efa006c4af0806027c15e868b0d0e00c40ad8075001a155c03d8fe502fe05ec1d3846727423b4402b955e80f701540ac400d80f600c434582bd25ba112c228800d1fca3e740bf817b06fa0d6c771853d27423b4429985c3147901ee25784030d0e01d4018815b0d16015404b82bd08a2631c953855f23761edc400807b06221b5c077815985520a62077c15b012e027c7f2817f02f60524b9b89310b720804aaf407bb18e05148a59979141d01d6187865d33fa0e3471440318d0e1a2c25785af00ea3f9403d803101dd01ee343868b01b2074403d86dd1c2231549ff84fd04c2109a077cea31f3a3f947b482a501dd01d615e800c8063027c25785af1fca00c403a807b1d32056474b95051ea23b320accf9d23c603be9568ee280f703640e882630dd60a9a03acf9d057a3154130951308a23adc953930303fe1ec477187f100e900c604b809f035631542288002804f09c407b83c9096e12ec04b84af057a16bc8208e0900f605647fb80270976408c2d784b72082056c0bf817b1f2a3bfc018800d1d85009e8118027052a3e52013c02701de039c7ac91e31dfd009e0f9836d070a0df41c48fcf004e1cc433093fe804f1cdcc33868d004e496c7f041f388060af4766821702aa3d643ac855723c63bfcc7c90ff2f19056603d84bb01ee09c42d784b720820f2404b84af204605641468faf005a100c143952f1f9e07cc3be87850d3a1a1447094091fc2181c92d817f045b0db410b41f3a0a60af428c861f0d1a11447f0903d058e18bc7618c19183a126c9b7866718aa07cc60f41598806036c25d84af0e122384143832b241e48940eb8f951eb2478c77f817b042e623c0a798c680f712ec07b82710b5e12dc82083c9057a024c03d8fe11d860b1c1618faf1fee0a34811407b8b5e12bc050809f012e12ec25b904102b24a0c15e809308063144b0e93ff0a1a166424184f101de075c8118ec3258e47c4014807a82b30af40ac8e0904590566396875d0ebe4e84a02802300420aec0558158845b0af486f8237045a408a11bc7310cc108b6201822d057a0aec18496d32506024c240847d280a06842418025004e01ee761903d1fee40dc16693031f5e1ec43d992ad10761efc1f0807b06da467c11b427189763cfc25b8f3501ee015415e809504e23c6210cc30b055507fe847836124dd03de1e484b31e6e12dc25984bb057a16bc80b904b207e100c07b85570abe086415681ff1ded0ab66fe82bd01ce43fc7d482af0e6e0df497a950b05590abe15e90e5055b3f7415f82c71fde5ac475d41ff896637f425b903f0976412c04b85af005607fc7c482630e6e43942058fdd01de3b34465836d24b63f220ffc02b0966025c04f80a102d24ec402b87b10f6e069441d88011eaa0804a8281fe843312cc07b855f0aae37f425b903f0976412c80b8097013e0284257815b02fe05ec7c48ef7276208643d887b725ba1cdc41d880128ce1a1caf48201019216e437283e3062240ba10cc02b0966025c04f80a12762015c3d887b7034a20ec4008f5504020edc0ffc5b907c640ba07bc4b3096e40fc2018dfd0976412c80b8055012e631c0ff99fd0c8e1964329902f1f92116407b817f02f63e2477b82a51d761274a1d40f79bfa600407b8f5506da447410c8fdd257a3ea2155c68b324109c61388f1705860afc74a8f11055301140a642a7a7fe386cc6342a582d200c214ac0d923a901d669f857f04c226fc74b400380ea3e741618fd926ea4c0c3d887f1052a3b8c0738002852b15fc6e1947f1e8e09840ad817f00623d920d5c0751f3a0b0c0148483092a0f547ec93030f661efc03d95dd255a3d1c0d58ee284e31a2c95e976484c70df4078919e83ff0e040ee9413145d06c637686470da609543374031836200c40e081fe84c33b34c00837d28b502760a9809d2c6e0714331843484bb529403b841084b71c7c860425984b23f9c37a901c84b31bbc3788fe2849f1d6c1d5424b86024164b2842478982118211fc9b1195d08de7ca8eff03623b0a11ac24902ca05bc7184221824a1cf4c724207840e01944854207879e243a0f9c5a129ed065608386d0829b126c9b3414b820a01e20a0c3c72b3903e61e38b8481d7019415e966081c7354c6a586f31ab5023652d8bdd03e6312a01ac44b011a019401a843102260386ae8817109250236032808d0ee21dfc9a28925006a108c21987710efe4d143ac850f0efa10c4947873d004a065407580e92f96589c127403580ca) (ReplayFast.packedGroup 6 0x1fc17f969e80ff1e0c3bd90910721014e2a187390e7a1cfc10b81250201010639c80330e7e64c4223920710bd00ce00d80330e7e626400d80530066010411b88ed0f52239c39287813006174c04b80951a82023c2f283130e7e574c37e80a300fe02cc55e82d1055902ce00d80530e4a1e04c0182b30ba501fe05d84b5079a0f3c07e975d00fd028e39e873f16920f34051408f8e4a1cf43c098030ba603ac04780a385662b92047c171040e239c3c187250ef61e0439f80a32b3a340467080fd011e314c3718cd0814705c410388ed0f52034c6dd83132ba61bf417d812702e1025e019873b0e7e6522020c73b003601dc0b8873f193d00ce392801b00a61e04c0185d30e761ce401980410cce06b403b893120b2033434784c5012e36f400086c90d8e0a341498d991a2e00b40518159013e36d405980bd229665846c140a383720f7c05892711b5d025e00d8649012e028a066c73b00361cf439c893100ee6534392878130061e0c3bd86e9272e1324056860928d2332c66d808f0529028e39f873b2346379c701828d052636a469683cd0b1d025e392873d00361e04c01873b01b6130c347914b1c125df4c988270808300cc392801b00a61e04c0185d30e7603349e18e0f01a636ec17d809701b6452c6fa845505ea06e47038d2b1b2a010435c86c719f1025e70093c31c1e0bec39d87451bca1da4472815f047a0ab4325873b0e7a1cfc10a80a30d6e2dd463e9681052614142838d2b0182025a051c73b0e7a1cfc5bc8c8105265a0469585050a0e030401680a2847b2f0435b8bbc82bf3804093c36d024d052610a92c324b1049e6f282ad05265354695913f005a1ec4cd640d3850e3792066c01b0e4a1e0402991ab099a1a3a019c7250036014c3c098030cca00cc70784cd0dd1025616a80948067006c02986650066239c11b40338cca37943c087253006174c06682d505a635040198da6819b229c3328de50e7e02546a0972b2a9600ce019866505260a1c6958dbb016a0bec10a805b0f6244fc133836d02e10256392878130e9014e00d873d04aa1b84707823d06261cfc0298b3304aa1cfc00b820711da1ea404a815f2b390256ca883cf081d014e12a873d0f061ca43bd87810e7e014c35f80171bca0a1cb7d9179157e1bfa029c73f1665006e00d812701a60cac15d401b824e006c197873b0e7e0a4c13f805302e259ca029c01b024e0a4c13f828f015a1ce421a832f0dda1cec39c8d9d0002379402986491bce02546ef80cd04ca0a6c6b283711bb649ac9fb8de30292361a14dc5430e7a05e4080427f8e461ca4bfa412780361c8c3948739024e09fc21a8945056208c414d9255056e34ac16080ad029e35c41d0816327ee3652160c32b05850ade093801b0e7209fc21a8945056208c414d925506560adc68b82c10587483c90a84cd27b50b063918729015a053c1d08d6127ee058c6c142b7824e006c39c827f086a2514158823105364954199832b056e053c15dd2151b810ade39c827f086a192400d8127066625141588231053649541b6832f0dda150c391872907420adc6968d0f012a42ac2668d251a52483c9fb81d91a26344447a99f528f50ade00d87290e46049c39c827f086a25141588231053649541d08333065e1bb415b8d73012a42ac2668d6b1ade4fdccdf8d5d0f7621ac47a42b780361ca439181270e7209fc21a8945056208c414d925507420cac3bd878102c60adc3858d9703a6485215bc01b0e521c8c093873904fe10d44a282b104620a6c92a83a106661c9c855856085630cbc3918729055a0ac492a828d1a2a36643248da9099a483c0a78d5f0742058c0e98d808563150c39d873d0e7e0a6c40e93c7020109fe00d812704fe1cf439c832f0f061cec3bd87810e7e0ab403b8217053620749e382af8822086a156cda7051a379213fc01b024e0ccc19587290e4e08c414d925506da01dc6dd8d2b04fe37049ed91b132f909fe703870505ea383c6ca82fb017a05bc9624127824e0cac39187290e4e65e40a2c14532b1049e093832f0e721cfc199885f27b6005c70881450e461ca4393995883c31cfc39c885e824f006c39496fa80370a2418082870666006c0f0827e8037150c00d82ad088e483a00dc01f00361cf439f8127020107863948727088e02c4cbe814f03c24d42156d96130290aae082842085531ac446088ff273902e605c82cd06390a9e03295f2854b0d34b16429582e22a043b582718eca632412f86670ade336a136c2171bc9098e032849284af458c43683570a5d03fe01c80fe822f095c08b4261aa8a1bec004418d831a110211dc24703b642ba11bc20710b5088e472906911ce22fca4286d52b910836802918d2b1e57ac1064057818e12cc02b42198cc6183c10388ed116a534a109c0650fda2c9a03ac1bf05de03b44008074840f019410380772316084c3a38b5f078e1bda103c2130e8a01dc8c5844b18520f1c03b80652dd107ce39e822304761bec29e4041840e01020ebc207113906ae1038faa806f081c01b41a9840e09b20acc20734010526103863081ef081ca4840ef840e44ea051c2072769027e10391c2812f081c3cd4093840e4e3a03dc20723a501d610380a280cf081c4514057840e1f3a018c2071041009e50b8408801b0f1c0d44003857a0f2407b8271004e025425b82bd0006))) (q (ReplayFast.packedGroup 6 0xe1c6e240b5830a1882051c0070e7e016c3f1805d016a36140ad816d0c42352a046c0b90072001c6958dd71b4e37bc70380bf005a11446fa844b00b61edc3dc88010f4a023414c80a304f219746ca9309019902366d3802d000e375c05f805b0f721e943db888310021ecc3df87830ef61e042f284ed01a6023437f852b02da02442be408d81f602342fd94771c1615146b8408d800e375c0468dee81a7369c0038dd71bde1e0c3bd878106aa1bfc0698e8d011b02346ca40d39b4e001c6eb873b0e7a1e041738d41059a535c2038ae0817302e401c8d2b1b4e001c6eb80cd027a1b846e28673235103360038d2b1bae369c6f78e0b1c1e02fc01682ef039a12ec04f40b5800e02fc05a8d388183001c14c40b9a53a001c6eb8d2b0072369c05f845100fe365402d87b90f4a0a640038dd71bde0fc417787292a4e02e46e28d41060e033c12383be814705bc05f873b0e721cf439f81bf07e2453410082130ade023c15a408d82de02fc39d87390e7a0bbc0df83f10402084c05c85e50ade028c15a808d0a4a18b418f40a39bd234f48a682bd23f501fe03f8d2100763452047c233166d00e62288039011e025e39d87390e7e01161d380e08073011401c873d0e7e025c0928d54812f1cec39c873d0e7e0972022c039011e1ca4059804500de34341aa81610a86343cc0088ad077d01be39e873f0249011605980070e761cf40b380450506423c0ff80e7057a358c6b082ed00dd0116059816f02da059c3c1873b0e721cf43938d511a863514017828301b24b540e88d49012e01143658a7930023c042fd8599019a355c3318424808b074404b87290e72112c21a86491ab601141de409780ee5df4225815680df01bc41287b500be4c0c0b38d6880df02fc39187290e720c84378821700ee0e844a2816702de35cc8f28d5c8073023c00387830e761dec39e87811bea34ac6eb8e07005e02fc01c86ff050636ec17693010f621ee43d28097211e07fc07382bd1ae20c740b3806e812f1f7489f8097000e375c0bd8d71050636ec0c28d9511b60db405f815b29c637bc0de82ed009e1cf4051813701be0432051c5430a8a631c7058dfb24d64c447074097800e375c0bd8d71050636ec0c28d9511b60db405f815b29c637bc17687250e46191c33082690022237c2a2926b1c1500e669580071bae02fc6fa802f1c0e023c39d873d0e7e14ac0b6835500b2150c3d887b3227e44a404b8039050649446dd82130c8e0bb41348011078e044204bc0d31a5637d401780071bae02fc703816d00b21edc44187b310961efc1aa85430a5612fc04787250f020af40519251318e0fdc6fd841925f6120c6a080cf05ae13f434a85e5012e15f2051c0071c0e0d542a18df50a5603ec6958dd7017e00bc323844501b61f540518d710316151494e8e0a8147001c6eb80c102fe4e840518d9481b7037c8a040d39c0e34ac0b68df50a561cf439f80f4819b001c6a5836d070a02ec6a440c182fe1cf41b68385070202ec1098daf07e2360a047c08f08a2377205dc2ed338e4c02047c08f000e1e0c39d877b0e721cf43c0873f1b9234746f382f1005e0a746f2821d0de262ac15e86fb04363784295825f18fa323ccc98170811f001c14e830f0cba130a03fc02f005a367a01ec03d0299014e6508382800f1cec39c873d0e7e023c029807f0526001c05d812504ba3514686816f1aa902ee3c1877b0e7a1e0439f8d951a5605a400dc1250dfd001e149873f003601e405982ad1b2a34ac1e780070bca00b493c84a71ae206ecc008d7e81671ce44a2809580ee495203fc0530e72023c6f2809500fe34746c387830ef61cf43c0873f02d2033204ac01b0f061dec39c873d08aa533c6f0407f928a01dc03f4053811e035c05980db00a6112406b80b3011e1ce406d8de5012a095402984af015e10d407e800105020a246ce8d1d01a665e41078ddf0bca66fc06091c70175034e3c1873b0ef61ce439e87810e7e034a07ec649099a379a029c0530161036e391872903a607441cd807e812b1c943c098030e721cfc04780b31bca035c3c1873b0ef61cf4058809525fe034e08180cd824a086a059c08f050e02ca05dc739086a1cec39f84df0dda198c14240b38e72085c06b87230e52551c96a83a0800f1ce439e8006814706946bf4095815a02a4468408f803601ac0478095327e132c05680a90f061c9439c87810e4e112426284cd0b2e4c1404b88a92396383204bc04704aa381a04ac0ad015202bc274944d033a4132047c08f240e59fa047c723011e0e9c722408f8e761ce439f80e080ff1e0c39d877b0e721cf43c0873f024a0aba00dc44b0035014e39483032e0501063c1877b32c264aa019c73d0231006e00d807f0e4a006c3c0803300a602541568de5052634ac01682871b76010439c8e0f0d1e0bec262808f04da0db40af814926de02d46a040958e721b848e58e0e811f056c6f287390066006c2a187830e4a1c8c3bd87810e4e422470791cb2356017470387b106aa1f7437f817b1ae2158497195071afd014e019801b0e461ca43938053011e495422381e1028a481a047c739086a1ca412580010c92379c03fc4cd2111014e0298327065a010439187290e4e111c058814f0a4e65f4a9092050741014e39c80330e7e217a020c01b0e4e01040298ecb00fe0cb419395da80ff) (q (ReplayFast.packedGroup 6 0xe9c9358dbd05e212d48a993a303d6027a026c73f24aa0e046b0816320c5011639e873f00560232016c07d0e7e5674003803900822e84018804500fe00b402d87b90f4a023a016c73f005600a40168d47016a34d2022c07d001e1cec39e80451b76013415e809524aa07fc03b99331a91025601c800f1b6a01f4003804117421cec39c873d0e7e056c0c291bb1a9236dc22c87bb06aa488c4358543090639942f284e0809b01f400780451b7600e46da800700822e84018873b0e7a02540ad81852376352422c87bb005601341fd886b315610fc0509268812b1cf439f925500ee64cc046c1251a91011603e8007007201045d0803105da01fc19088250f6a45b48dd871302b6011203fc73f079a567203ec007007201045d08031001e0004176807d02b63ba48dd407d8e7e56743c1877b0f0201bc10d802b079a4b2a020c0410e7e573a022c36d24a9010601880391a4a1bd4695403180621cf439f8125008a01f2018c041006101f639c873b01c1011600383a71b910106003873b0e721cfc0228dc88063001c6a5873b0e721cf439f825d1bad00562b28354801f010401c80070e761ce439f800f1ba2380400a80b3011a00c41198cf70632307a018c0070072010439d8739001e380401882830e7a1e0439f809505c241641d3813b00bf04946a940318072377c007c007006201043c187290ef61e0439f805f0146003c15e807f20b20db409f83a7070a0efc05c8dd71b4e37bc6b882cd0392350403e81ed0dfe1ad409a40b9800e1cec39c873d0e7e02cc09d80b9024a352a05cc73b0e721cf439f86f519ee5e3c0928d4680ff001c39d87390e7e024c00a80b300fe366c37a95fa80ff02cc1e4807e8127001c6eb8da7057e3712007c0a300be001c01c80311742010439d87390e7a1cfc0079059027e0e9c1c28093002a04ec06080b922f2351a060c0070e7a45e46a540b9b37e1ee43d286f5011d024e00380391742013c6eb8da71bde35c401682ef0392024c70795251bf612c404f400f800e01043c0805f05c202540078030812b1cec39c80b3160d003e00387250f02375c6d380951c1e0c3c00740a380be001c01c80311742010405190591b9236746df80952352379c33986e08147001c13b8dc91b3a0b2c92c87b90f4a001c6e4873f0146001c6e487250f021bcc6f3813d001d028eace808f878e0c9203fc73b0e721cfc0478c1e80bf010400382831b920a0c6f280b30dea1cfc39c8748806300c41418d1c8063010469580b30e721cec0038d1b0072349437a8cf7125a1cfc00a80c70f020a7c68a80cd2f1e08cc17382e129ce4164691813f070a12c468f8d0f05de0724018404180be010401c807f0cba380470780951b4e0a0c6f24095805a1bcc17882cb315501fe0208d2a80bf01040038dd68083017c00380410506372202fc05f000e010468d80391ba2191c6cd99bf0f7209ec45c809480bf001c02080391ba21bbc32e8dd8808300e402086f10dea197470140418082191c01c827b00be0bc403f8283012a001c5d088bb0f76496432e8da880ff017c178865d1bcd017e3238041007209d413d873f2b3a001c5d0873b00fe023402f829f014622dc45d88250f760c84cd693c9057a00ac13040a38c8e025202fc73900be025633781710cd5017e45d87bb00be056c10b408d9b460a0c6ef407f805a4c04c5587b9046658f2020c0391a4a1bd469380390f061dec39c873d0896112453c8e6520ae64bc13c80b08073001c39d87390e7a00e404684510082346c69380cd053201fc32e844b1a5a1bc46568cf680ff00e4003808d08a2010468d80cd05321cec39c80b319ee1bc40608d2c80830234228803900fe001c39d87390e7e01046e98d9b1b9a18bc05187b911720a6404a8015016657f204ac7830e761c943bd87390e7a1e04323865d088a112c13c866d00a641c412a89b109da668434785cf3129010601c80070532010401c845100fe02fc046805b0f7222e439d87390e7a0254323865d089602e43788da91bee18bc336805309da024205cc6470cde19ac13d8170812b00e4228807f017e023402d87b90f4a1cec39c873f002a02541e39a0681671c943c0807704aa0decad94095807202540608da8812b023401c80070e721cec14f804108a201fc05f805b0f6245bc25f87290e7a0e1c04a830720b20dfc9d48385013a02cc1df84f902ce05bcac78d5c812b03046e340418072114403f80bf011a016c3dc88b90f4a36946f8862f008237e405c8095019e1bc470493cf2a4a19cc8d48dc2819f1cec39c8cf7102201dc82c8dc2812b191c32e866b0de23822020c0391b4a02342288df10c5e01fc05f805b0f66212c25f800708b652c41fc8d3f0836033c24184fd1bc2010414c83070546370a020c7830e761c9439187290ef61ce439380b10082034c70299753342025421240d38e523f42066cd150c5e3482060c30f098502e601c80c0811b12fc70380b91a56023401c800708a2375c6d3807f017e016c3d887b30fba44fc3df8d311b76034c6e291a90ce64f3c0668e0f0cea37ea069c30d1b4e001c6eb80d301b2033c6ca8d410772204c0d38d7e81a7484495d9451258e382c6b881432a7235fa066c0071bae5874cd4848329ae350205cc03908a201fc69580071bae02fc02d87b122de191c0468da7000e375c09f829920b2) (ReplayFast.packedGroup 6 0xc3ccbc90930452344c83989ed304e01dc0668c1e8037003c0038451312d004600184cb001e1bb4003877b0f0200b400d84fb08a21c340188041002237a46e68d69017e059ca7191bb1b621ee418787a5212623cc6c54011805a006c2288031000e00e46b181670006132c00784fb0f021dec38680411b9600bc02e87b10fba44fc0228dab25da004437340458036001c0168d63001e1e043bd870d09f6000c1879979212608ec1148d851aee41cc1b6919c807300bc00184cb001e006c27d80070f021dec3868041017e00e402d404186222c1201cc7b9005a006c22880310072003c00387810ef61c3418784fb0006132c05880d3000500e63d2800f0f021dec00186ed007236bc47982531b0500e63948723074200bc00786ed259600e40ad816724aa359201cc0bf007235c4a718dee80731e9400786ed017e22e400387810ef61c3400181b1007223cca7182531ab900e615e800f09de001c39d873d0e7e0a6440e80ff0a860d54a8f8d4e8063003c00387810ef61c3427d80030dda37c46e98d6d260602fc3dc90ab0f4a37ac4798d9126124ae4187815b29c636da016c00f000e625c015c0030ab6077c00780070ef61e0427b84ac80534b3c6864003805a006c00780070ef61e04228870d000600a4188802b1ad237cc6e68df10396151405f997904de07640728d7a8057001c3c0877b0e1a0c4439187270ac213ac27784f709f61e0c1359979037207642cc8c55005637546b18dd31b0a35dc6e785450bd218fa015c4ef0f061c9c2cc8c55005e1c8c2b080070f021dec38693030f621f740158d6d1c0a36446fc8d7d02c612dc8ce81ab06da24646db402b8e7a13dc277873b0e72014c08b84130a9d00a639187270006158400d8451001e13bc27b8039005a1cec39c873d005200ac6b38de91bd615140298031022e104c1d3817118cd00ae39187270006158400780070f021dec00d870d08a200e4016802b1ad237346f880bf02ce00c4a7183a7123236c2015c00f003600b422880030052073439187270ac213bc27b804f000e1cec39c873d005e00ac7038d711bae15140b38053022e02fc177841300b231a436887b10b72019a015c00f003600b4228800300521c8c393856109de13dc003873b0e721cf40158d631ba61514029811708260264633402b805a00bc007801b08a2000c01481cd0ef61c8c3938561000e1e0438684ef09ee1bb43c1873b0e7a1cfc05f82ef2606528c04f87b9057a12dc45c81b101fe631c6d085970c5e1262014c7230e4e158439e84f70dda001c39c873f1baa38146f98ded05de01841e694a28007003c00387810ef6006c386845109ee13ec01c802d0dda48fc0018dd51be637b498187b90f4a23ccc398d928007003c376801b005a00e427d84f7000e1e043bd870d0052000cc398d888007003c376801b005a00e427d84f7000e1e043bd870d005204b40e68041005e00ac6e980bf05de62ac001809e8057003c00d84f709f600e401598731b2900ae016800f000e1e043bd801b0e1a13bc27b84fb007200acc398d84805700bc0e6812d0dda02fc1779303013e1ee425b88b9036201140bf802b1b1a0d542a198c6808b1cec39c873d087258dc2dc82510ce1010622898731b1500a62288007017a00a46e68df102de48fc8dd8de931ae1ee2014c0070052374c981923f0f72635c6f54029800e1cf439f85e902de09f409c86d12af61edc0858801005201046a583f1247e353a020c73d0e7e05ec0924039805a006c00786ed000e1dec3c080391b9201046c384fb1bc211446ee870d04fa1ee491f87a511e6376a020c00f003600e46f081d101b21e0c392877b0e721cf43c084f709de13ac1078177043604042a1922508a237746f299990a560954b0e99af192500e639187270ac2378c6b2802d0036003c39287230e521dec39f87271bc2059c27580310322063c27d84ef1d1a34ec95287b10fba54e46bc8edb2b1e65d4ccc82c8805b006c39187271a5200b46878d270ac215141aa8d0d001e00c439d87390e7a13dc0298d1d030a344c2f482f3194d00b600d802d1a4e001c68d800f0e721cf43c0873f0062150c1aa8d0d01ce5c849e38d0b05ce345416684f715d500c639c873d09ee1b2a016cd1d1a52006c3c1877b0e7a05fc0bd8d271a26181c68685e90da214ac2288d20805700ac0c2817b1ab900ae6a2817f1a8500a60e084628037003c0039896801f003c04b802c801f00e439e873f0036017c007803900361cec39c81031c01003e01c800f003636d401680410062191c037802b1aa5006e0168029008200c400787830ef61cf43c0873f0dea01143238dbb003600ae39c802b045a02ea022c03100521bcc37a802d000e00e40208ba1001e1e0c3bd873d0f021cfc6dd8e0f008a1ec402d802b00350116176804f008a382c25981a9239a019c6f78d7f039654146b84045a27e133c92a836d23ee464c6e2402d800e003c14e4029800e003c14e80310072003c020802d00521ce439f959d0e761cf4022925506da068c0268c31042630744c78077040e041c102404d8e7e0502022c73f2b3a001c01c8041174200c4007802d00520bb40ad91bb32a61ee2014c007174236d46c1804d005e00a40228db11a6e056ca7391bb1b6e36cc3dd85ed09624aba026c05b0f721eec3d2886b11e623d46d78db9009a)))) (q (q (ReplayFast.packedGroup 6 0xf4cad4957a809f16940b8820711ce019400c8b33088201dc47687a90d560324ace817d2b2d0066220808302e20064220832f0d560accb4f96172b4a19ec04287171c22079200cc06502e2567410388ed0f52239c453807708820acc1a3969f2c2e0f0c04186571212419400c8003108a1834319823124660c4cae985872b91013610388e520d201dc40791072b521ab402f40438b2e0032016d5130019001ebdf802d000e0bdc101820711ca41a43b08065074e0c8c1a3934107a6160c88385af075e598499e8222805b112c0038061231a019c1a3802d0196035c06880d92b4a013415e876100ee056c1d3806f2282010c0278ea90b9901beab4809080cf079c003406180ca0184241800702b60e9cc16806b230201dc07585cc80c301840038091103a547cc164061800e051c3b08113266e143c0ea972330765064947809080bf1294006405d820a3a4c2b3966a80b70f1c1a240598ae2041c3fc4057af0a4fa2029ca3d00ca0f3c594400380061a6a027c00328f101360018b028093000c739404580064dca021c003275d010600192dc807f000cb5c403d8006587a01cc0032a2100ce0018706805f000c85e401780061e1a007c0030e6d0026032800910721cb43bb80090762002441c872d2e62000c004865b10721cb439898e500921454492863d0b5610ac01f928f2482144c95a83eb0c82494484f800f050e0e7cb3040118eaa45ca007d8eb05320b9428c4009a6f210ac004865b00224e0432a86ab102a21ec28a800f0c79002601780090d3a005c00486ab058900269bc928f0bb200bc00488a90066085c084820b1eed003e08f85ab31fe003c43d80888013000c2d58787005e05c49bc800d251e1e64917845b002e003c091975b001256045da940f174d00ce03286550cb60cec42f4031899601b2017d28f006201dc01980470a62019421585ab005e00640d7402f80ca196c2d5842b005e00cc090804307d658542554033806613c42718183088100ce21585ab005e0fac251846d088202140c14031ae160cf2017c0650d565982016d95509ad00ae07d95f880531694006401b83fa5d0200ac00300e50046053865a801b019400683cf2b8900360068a12801f189c00f82b9069a0a941ea954080130db4003c17104c5000e0018455000601ac39e873f024a000c0358009000e1ce439e877b0f021c4400780110a8629e407186cb209a1e0c82b80690e76132c058801b0206383c6eb86f31c010046001802d001e002400387830ef61e041aa81011ab6354407182910516351c6a4893d0dfd003e00480070ef61e04386800f0012000c39d87250e461ce439e8e0700d605e46f08d5505161984081400f8012001c3bd87810e1a003c0088d9103aa000c06887391c0e015439d845309961154058801b20ba01ac08181531bc205d414887eb0fde005442c88f0803700243928723307900460048e09000e374c70386f11ada01441788003037a114c22a8df11bfa12d407b848b03ae34fa007c00308aa0024003877b0f021c4439187830e4a1ca43938e091ba635b42b086031c0a37f417884bb00a2072c02b86f3018e225c1b79975318e191c366807b0ce63f5a004c003001e0a4400480110e721cf439f801b29490056003877b0f021c5439d87391ba600546d240098022000c003873b0ef61ce43c080091ba63694703845508a61c5400acdfd1be21bd43178cf680131cf439f801b024a1e04003801505ce006c00887830e761dec39c873d0dfe002457597ab2492112c58340158e72004400d89450006001c39d87250e7a1e0401684cd002a00a40378d471a9618bc63f81c50ace492411f8cf708961bd4370813d2356354c170803c8053000c00787830ef61cf43c0873f0dfe02d40bc8d9502ca35c200ac003001e1cf439f8d51016a05e46c581651ad100260038d471a960b340044011801e00a4008802b001e000c00a82910312001c39c873d0f021b2c019996105ce0b84266830b261d00ae0018455209900460078003002a062406886ad0b5e075401594ef2b26004412a402b800e1e040078003002a0a4406881d52a7e0b840c4873d0e7e00ac490809312b615cc576402b801e00a6001801503121cfc4908e06802b1cf4356873f002a16bc014802b2b26006c55b402b801e000c03b806b24a900a6014800f0e7e24840154029801e00bc01480028057003c01787830ef61e0437f40158006115400a4029830255c200ac00f005e00a439e86ad000e1cfc00a802b0062374c6c88e051bfa031c25995550da255ec41e810b12222a4c03a906c80631cf42958d8f0da100ae017800300d61e0c3bd87810e7e248437f40158e7a00ac6c786d1005a00546a8402f80061cf439f8187024900b622980028057001c39d877b0f02374c6fe95550e2a381c37a807702e2336a014c7830ef6181a007c00f000601ac6f08de50006001c39d87390e7a1b2c2258455312e027200dc06b0005003e00780030f061dec3c0860b20ae180c068953f21560352008c6dd2ef9003e22a8003800e004468d80030996003c37687230e521dec39c873d0f021c54386924909f600ac0208d271a1e347c00d8d1707420dc4459815b053a0be441288f31a260754c7881850052346200dc0111a56000c265800f000e1dec3c0871509f61c34020802b00361cec39187290e72) (q (ReplayFast.packedGroup 6 0xf207ed8a1007903de8d0803c81eb5f8401e40f1a52a00f2076d109007903ae9b4803c81cf49cc01e40e5a13e00f2071d78300790386c51803c81bf5e1401e40ddae7200f206dd335007903663b8803c81af490c01e40d5a1ba00f2069d0950079033e875803c819b1e5401e40cb8ede00f2063c75b007902f63ac803c816f1d5c01e40a98f2600f203ac7770079015e01e98a300ad00de1d8803c80430194abd803d0f2a018c1d883a900f201d404e92430ee200841eb80530266159c79b98d91e021812010c03d00c60ec403c83a9163a02dc2b3904903de3f24324904b33f6133401083f72bfe495c0aa8ef705223cdc01b8fa8813b084c1eb8b1680eb00f43ca877100e9024e03c81052a32026a03ac03d01821e54921957500c60ec403c83a906f20494519806f00ea041404d8a110266159c04e4075807a018c1d48ef91dde3bdc0f78a1724a6159c76f8efb0c924fa2031c03d0ef2016c105803d019602f480c80a900c61de4c50805b01260194063808f00ea0482065c03d017a40643bc98a100b6024c01680c6817b00f47b980cb01521de4c50805b0126019405e8079081217847fe81b903b6077c7a68f1f01ca066c3fa87f105f21fec00082891fc60f3c07640cb807a5c2c01e87793142016c05e8a171ffa210c60b98c309964062054c03d0ef2628402d80930151031e01e8065017a016c03c87793142082c0928f731dce21041218c170b6a559a054c03d3142427c3bb9095033a1cb4c63877f0085016e01e98a100d6427c92b80a9015a016a049c0bd012e024a05ec03d018e39540ad98a1017a032c78f8167202d032e01e970b1e0102f60638e55017a3dca063c03d00ca031c7b9815b202e05940b58f1f1dce039cc6680032e1662da064c7790079031e01e8779239102f60b79016815f02b405480af098202f2061c03d00e6005c29c84230006490c0cb808bb18e022a060c03d2f0a02a427c911280bb07c4155805d164502fe0ca957a80331924a45997b003102f68a5808a81772d6c59a8b8301222c7a05ccf27204e151481140b5a04617a481340b3938e27842da93e8812f025cbe889ce812f16fc04b40b1a7d22edc2da8bc6814f01c4c5b971f0a7502962b585670da1028e37081c333f5025e2d989ae80e30194b30803d0efe43ac3969095012e169c29b85ab0006114401e877f21d61cacc8c87570762082c1d480650472028c92b80ad02ae221c03c80712b920f1c0298987131e1d8c4c440a3a5f20a4446a4097807a000c29c917b0efe019405183b11016025c875875724a24be446a40a3807a1dfc84a4097807a0a44875875724a1024e48a90188117005c04940878156440a041c82d2bf10206209885d091901eeaa9807a80ff159c3d790e080fb14043a687a0800f16bc2d98006803b0acc1de834d069e611cb5284c9078201f4040807f003a021c32f401d81160074bce408185660ef41a798472d4a13241e0869f018663748448083264901f615983bd069e0f04b5280a50102637403e96d6811308bc0788150806b0d0404b401f803e0d34865821f334a6372001c065011200d40014097b34a63741e1408983661d64b9b808900ca1d643b8877f2592114c28793950b9200d40f9844b2e72025c09089250e6603a4051894126ed028e8ec829881433e2c7c285811e810226032970b0226000a011c01f0046189c044407b80f6181a044c025057216ec34a84c92f3901ee21e808880ef01dc03d80b0813f03a4c6e409d8b7e096c3d3409980ce010a04bc22103650256b85803c812701cc02140918ad616d41eb81b6811f005c039853a811b08d41248f3f02c639a2044c57f0bc500362cc800c810b1674006408388e6003203fc19f001901f623c800c80f7175400640778bae003203ac1a1001901ce2d1800c80df168400640678a2e0032025c3610095013e112804e80c30f1c1ce405f8ac61db202dc24f03c5013e139822680931844296872110e20cdc154403d80ca00f2023c06b3195000e001885e807b000cae840198cde000e032800309260664b3040178a220032003d14f0019000e2208007002e000c39885130a2211ec0b88077040e239c4538007012208c4a148b33000e024400b80030a221454289873508820e3c08a4003800e0244118801908820934032817100ee081c47388a72726521401e800280330194115401782e2019403b820711ce229c00b8231000e55e42d88a0c802f0244003c171040e239c03b8019009e03ec73a823100920d44220862b00b6001c02f85a500d600248bc815b0d56120c15e87650106005c0238799085e06d4094956f0bb61274be7405f888205c4024820711ce01dc00c804f01f639d411881fb06a20d1c1208222809f05c4024804f08820d1c99e80832bba0e9ca1e405b865e4ea2027c04902e201dc1d3982d008e4082026c1072aed012600c8171009a002402483c706a2081c473886f2b9e56e41098219331e52142258052809b002402d801880930024024837900320d440b88441009e2adc02f804d07a61d9a02fd5670da1013e00c8171040e239c03b84411cea08c44dd4049888221a4277800900320d440928171040e23b403b84410d56082c197870f0d5a230c4b689c91dad00660b8820700ca0064599844100ee1aac027800d068e572411195950ebe09ec12280dd0092) (ReplayFast.packedGroup 6 0x9c01a806d2c01009e0058071007e437c98d80330531008e15c927e803f000c045801f015e000c0ce401f8016000c30a872f019d005e0058016803301c400580750a72005e39680ce801f1fdc005c06108a601cc0308423086601b40258003012a029c03281310efe033405880a9003e0f4c50b8027020e005c29d96d70072003c017804101d2183430f802d07865014150800b0112573c4069581182e01ac4e485bf1031002e032806d0046050c712808d00161bbc050804f182e16fc035400b8d760064005404f82060282011c079012e0f1c4c98975131e5da44c64017812a007c50b810700c2108c219800901521df43988515002e0094011804f1c9e040200fc061084610cc032806d0efe02a48189601011e14ec803801f2c4265a40278941053101ce2288061812a00243bf80cd015214e439a806132fe1014b10937680c31dfc032806d035d00ae0fc83f52659004601580110d6e1ab404a8065172a03b4079401180ca00ac00886bf0d6e1ab45998b3501da2ad41e8832880571afc0328061166500461e38011079a02e430783390d7e1adc3a586ad00e61e241b880830056237443c855101ba014a039c3c7002219241e680b90d7e1adc35680c3106a23f43a5833906ea04b4307836d21f616bc039821300fa014c05e80bf09fe158205fc74b22c6037411880be80fb183c19c874b0a02162c03e825680e743ec1ba800300a6151c2df9127002e01cc206853881870f1c0088649079a02e4307833906da1afc35b874b0d5a229c46e9393046202fc015c0a901ba00aa05fcc2b017e2b6a008c3c7002100ae02985090a02030c1094011879a02e430783390d7e1adc3a586ad00220dcc41a87ad11ba241427f802b042614041e7805301ba2922015c36d000601c401580530a7208c48c2845100ea039c56980bf1821004605c83cd0c1e0ce435f86b70e961ab404180a90022084c03880eb008a2b62008c0dd00a6140446e8835002203b4036894e81070f4c615984715b500ae307800300e2014c0158637081a14e42a084ff01f64874041402b914a22bc84588310056023a05cc3cd017102fea7f984712460accbcc8733334902e635f86b70d5a0f1c05c8c1d01da2b5205cc03d1856561456d40b7812a4f7a05ac571017d01d6036804b841603d42118003006e01d42278451257e03c485d400180960002059c28b000102c6065800081470a4c0004089851a0002043c291000101d60c28000806f000401b80b7019e0334105406d806e0002035c053108263043cf406383ba0222023c74d0a0216d4a4b40438c1e02a40298987042614043a888dd082659943518980800b2adc04d83d7068a04ac0a582128003001403184bf008601ac80f9021008e025406480fd01ca03dc0369253316a02e48118f21000219249f480b1026602ca036c04300d6407c810804700ea1cbc04a80c901fa039407b822f077a41648c996e100020424811406b80ea1cb4069877f019203f4002806301ca1304c63806c808701d439780c901fa0014031811100ca039407e80c9010e028c03580470a4601d439680d30efe001403184bf318e113c02195ff012e40242958eea8147148c0528571269101ae002845100c5011e0438523008e0194035819326b666c4043852301fa011c072806500d6064ca5c9250810f01d439680d30efe032407e800500c6042c07280f700ca02d48108113010e1b444fe810d0b6a028a05ac0750e5a034c3bf80fd000a018c03280b502274c8cc9c40b580ea1cbc06480fd000a018c023810b01ca03dc03280870da202d44fe810d204a04462608614821b084c051905f21b657ca05ac5e90b6a3de464480a39922198c153408780ea1cb4069877f000a4c8c031405b8b5e16fc0378031819a181a002c0fd012a1344023810b01ee0194064805b0062028c002991f010e02d46068663182502d603280c9000a20aa043c6931451001607b809509a200c40518087008e03940028f7d142e494c05c80010c9202d47bd40b9809e4582043c09509a2016cc6c80f701ca032404380270062011c7ff8f6f193a400478e900302ca1bbc4e540a3806203dc064809509a2016c02380e529d202e40518027010e40043779002817362d42ba8f6e814703dc07294e927d2034c3be810d014602e2086c4d100b6032402380e501ee04343778a28821b13444ee89c70dde0012018c03107a601d4397809501ca03dc1de905908a6499414e95c110e500c603a872d01a61dfc06480e5318e04340188042821b03dc04a84d100b6034c3be877f01ca631c25180750e56028c347872d0a7211641e980c9008e042c48a810d022604448059029202a0014adb8c4882270f4c032971b1ff62664052805307ae2eb2088c91509a20964377828f1f4240347bd90270c5e17b4a99410d80ca5fac81090230dde5c6a043c08726e1034693892e4808f032404a80750e5e034408680e5077e0ef40e79059008e5702086d2710419034604a80c901a249c48c440d181a201d4397809501fa042c07280f7077a0efc82c93a1039e043414b887323e50436464864c81a3032485d80e52d5a025407b909100ea1cbc71c80d125ca563c1df410b80ea1cacc8c844082131924058410780e2000c22792650a2614e2081d04702ca3ce201ec18d007904069c1803c81ff08e401e40138026))) (q (q (ReplayFast.packedGroup 5 0x1c0ad80950135001e000800708820254032800f1666004c07080092b925ccc00a8b1f162e2c64b82937c802b000403280072aea004c0708065012a001c220800f001200542b3942110da20cc43b864e802b004c0708065000e04ba004cb33003200245918b3916be159c28081330a5e21d41f796688013033400a80192e66007400f8b1500a62c942b3807f0a0201bc8f68009165d007e1eb81f4803b03141eb8b348027000400380652af6025400980190ae200340ad820b024a3b5200cc001013a2d42009c00102b6004c04a80d1000e0194abd81252aea15c40068ed4802f1bc4377802a8027001c03280012af6056c092820b1da600360fc800c801f0004220869f00ca02540ad82b3001e028c19380890a9639e4399834f0ba65c8401b801d00c6221a007c44105661a7c04a95a5001e004c99292710039003e22094ff010e019404a800f2b4a0acc34f8095003a49c450b93250746494a007c00102b6611c03180d1024a221a006c1f11415002e0328095162a04cc029400988260122003c007012a0f2a003d5b900020f1c10980070fd220b4436889b079e508402980e1001215c4520400980020f1c109942100a657e41e7835106da508c29794a70a0e1414206803b01c2056c0018a412b9e16bc2f785f109a2136426a81e90896116402a80a3016601a40b983f300ee014409e82e91f6a03ba001c06701b21dfc001400780021d3c1e3821310ee002400380e100a604cca0a4007aca600041e382132b12525402983cf001241a41a88007117a41a4ae78a470d625c042d785b30016116c04c877f01b1002eb2d979f148a0c6c249400780020f3c3a7821306a25614ae78a430b0e1e2c3c6800707a628e4b52845b0101002600083c70426159c2b8805301c218e2001c0bd08fe0032000c00b01ae01b400f80e30e5e031c2d3800b003210f4018934700060004935919300ca071c1e24003803e169c00c934701c61cbc005843d0062003c7e89207066900060988019003e003c00b938100da115c071872f018e035407a85a70062000c0328923038e24940008299016e1a62001c019003e003c004801700da587427c85a7000603d49ca800b087a00c403281c70242021403d96492cc1007e00b80710a72114c00f80170016000c03880cf0a76031c397802324ae02b404f9376804701c40058023004a011401180710016033c0638025004e02ac01f872f2ca2432401980b6804f002c067872f018e4dda012c00b019e1cbc0638009080a4dda011c01700e214ec004801f01d2008c20298dc804701c400b93950a72108c29d80e9004a002c067801f02361cacc6e80ab0046) (ReplayFast.packedGroup 4 0x2c00784130019003e04a83c717310036001800700220f1c05480d9012a2b1c029886900be2e32005c09501f1001e000806d012a01e400180dd001655ec0038b5116be01745104007800e608c000800700da01e4abd809501222c5c46683c90d5a03b45594007800e55ec005c3790005001e0008005165e01b403c8213000e104c592800301b603743568b39119a014a003c00300da01e459c80dd0002084c2b880530016011a002c03d000701b4001806500f20844087800380ca0004001804d000d000e0008003000e056c04a80048007001c0068003001e04142b38a10801f0004aba40098002084c2b380528007056c006800f0182000c96a8001001e17940ad800300120db40068f01000e03ec41790351e52028c099800b1fd22d7c5ad80570dea0c64331802115725d2c5ab400f82b6000c004836d001a00dc003957b002a034444680bb001e40d400b9036801b000c0ad80e10415000e00080070026038400180b52ae9000e00980e12af60024003800102b60db455b800d0e9e000c9c5401380020024003815b002655ec00a800f156e55d40489900802b000405a80a51685003e00082131672003c029401380120db400380df0002056c55b95750126105c0828a1100b6159cbe1400fb20e05749c640038b5e16cc00140098002)) (q (ReplayFast.packedGroup 3 0x14cc7d800d04260024b3086a5001e2f5c607801b1851003e00580d6801b002400380df33ad002e05480028013000c0038013001a002430780070016000c036800f0ace14042b18017002200544c34017800601b44c989cf10d25cfa006c0090016001c0068001000602a406c8753067201b41e389930086005643481f6802300444639790802702a406c811c801b000c05480d90016001c007800d0239003e000957880130004005800301520014036800701b20024b4c811d2aee00363a98501026662cc43c854c80135a641e38008801702540028af30002001cabb8003015202540058a1f01e5002e00383cd000e) (ReplayFast.packedGroup 1 0x328005000e0f1c00480010016084c0038003079e5984adc820901fe00fc0368a4109a200a402c89348013000c000800b01ba)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43450 : (runProg 6 (evenMask 217) (s43450,get4 s43450 0) p43450).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1_H4_R1.H1 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z13 := (m.upC 0 0 [4, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z314 := (m.upC 6 0 [14, 22] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z441 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z489 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z492 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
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
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z666 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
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
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z890 := (m.lowC 17 0 [19, 21, 25, 1, 49] (by decide))
  have Z891 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z901 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z902 := (m.upC 17 1 [19, 21, 1] (by decide))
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
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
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
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1084 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1090 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1118 := (m.upC 21 1 [23, 5, 53] (by decide))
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
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1209 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1220 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1221 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1720 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1731 := (m.upC 33 0 [37, 49, 1] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1808 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1845 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1874 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1885 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1973 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2038 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2091 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2093 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2102 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2140 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2145 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2202 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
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
  have Z2266 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2505 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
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
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2620 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2656 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2659 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2661 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2667 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2668 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2671 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2689 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2690 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2691 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2752 := (m.upC 52 1 [53, 48, 20] (by decide))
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
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2913 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2925 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2926 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2927 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2929 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2930 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3046 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3047 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3048 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.upC 59 1 [58, 63, 27] (by decide))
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
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3202 := (m.upC 61 1 [63, 45] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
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
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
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
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z4057 := (m.poolC true [13, 25] [2] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4093 := (m.poolC true [13, 47] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4261 := (m.poolC true [25, 31] [2] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4443 := (m.poolC true [31, 47] [4] 0 0 (by decide))
  have Z4449 := (m.poolC true [31, 50] [2] 0 0 (by decide))
  have Z4451 := (m.poolC true [31, 50] [4] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4461 := (m.poolC true [31, 59] [2] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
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
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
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
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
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
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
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
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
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
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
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
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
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
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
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
  have Z5708 := (m.poolC true [37, 41, 42] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [41, 49, 50] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [41, 49, 52] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [41, 50, 52] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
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
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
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
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 51] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6162 := (m.poolC false [9, 51] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6222 := (m.poolC false [10, 46] [57] 1 0 (by decide))
  have Z6226 := (m.poolC false [10, 51] [57] 1 0 (by decide))
  have Z6230 := (m.poolC false [10, 54] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6262 := (m.poolC false [12, 33] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6286 := (m.poolC false [12, 51] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6306 := (m.poolC false [15, 23] [57] 1 0 (by decide))
  have Z6310 := (m.poolC false [15, 27] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6326 := (m.poolC false [15, 36] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6342 := (m.poolC false [15, 51] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6394 := (m.poolC false [17, 51] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6426 := (m.poolC false [18, 36] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6446 := (m.poolC false [18, 54] [57] 1 0 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6486 := (m.poolC false [20, 51] [57] 1 0 (by decide))
  have Z6490 := (m.poolC false [20, 54] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6522 := (m.poolC false [23, 46] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6594 := (m.poolC false [30, 51] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6618 := (m.poolC false [33, 46] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6682 := (m.poolC false [39, 51] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6702 := (m.poolC false [46, 51] [57] 1 0 (by decide))
  have Z6706 := (m.poolC false [46, 54] [57] 1 0 (by decide))
  have Z6710 := (m.poolC false [51, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [9, 36, 43] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [10, 30, 51] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [12, 23, 51] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7384 := (m.poolC false [12, 36, 43] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [12, 43, 51] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7486 := (m.poolC false [15, 46, 51] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [15, 51, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [17, 36, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [17, 43, 51] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [17, 46, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [18, 20, 43] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [18, 43, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 27, 46] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [20, 43, 51] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [23, 36, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [23, 43, 51] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7730 := (m.poolC false [23, 46, 51] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 46, 54] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [30, 36, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [30, 39, 46] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [36, 43, 46] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [36, 43, 51] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [39, 43, 51] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [43, 46, 51] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [43, 46, 54] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [43, 51, 54] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [46, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h64 h69 h78 h84 h93 h96 h99 h100 h108 h116 h127
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u99 := posOk (f:=f) (i:=99) ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mpr h99)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := negOk (f:=f) (i:=116) (fun eq => h116 ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u94 := (R u30 Z1500 30)
  have u35 := (R u99 Z1765 99)
  have u36 := (R u100 Z1818 100)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u30 Z3183 30) 62)
  have u58 := (R u62 (R u30 Z3190 30) 62)
  have u54 := (R u62 (R u30 Z3192 30) 62)
  have u46 := (R u62 (R u30 Z3193 30) 62)
  have u67 := (R u99 (R u71 (R u65 Z127 65) 71) 99)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s43450 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3472,(R (R Z7739 u28 28) u116 116),(R u1 Z3 1)⟩,⟨Z783,(R Z4933 u78 78),Z783,Z783⟩,⟨(R u65 Z1695 65),(R (R Z5624 u96 96) u127 127),(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2500,(R Z6682 u116 116),Z2500,Z2500⟩⟩,⟨⟨Z285,Z3727,Z285,Z285⟩,⟨(R u84 Z997 84),(R Z5030 u78 78),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R Z1923 u69 69),(R Z5778 u127 127),(R Z1923 u69 69),(R Z1923 u69 69)⟩,⟨Z2749,Z6895,Z2749,Z2749⟩⟩,⟨⟨Z450,Z3884,Z450,Z450⟩,⟨(R u71 Z1161 71),Z5296,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2086 57),(R Z5867 u127 127),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨Z2912,Z7188,Z2912,Z2912⟩⟩,⟨⟨Z580,(R Z4827 u96 96),Z580,Z580⟩,⟨Z1373,Z5415,Z1373,Z1373⟩,⟨Z2310,Z6294,Z2310,Z2310⟩,⟨(R u126 Z3204 126),Z7458,(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3545,(R (R (R Z7764 u28 28) u108 108) u116 116),(R u65 Z32 65)⟩,⟨(R u65 Z845 65),(R (R Z4951 u78 78) u127 127),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨(R u100 Z1739 100),(R (R Z5642 u96 96) u127 127),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨(R u121 Z2547 121),(R Z6746 u116 116),(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u7 Z316 7),Z3762,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1023,(R Z5048 u78 78),Z1023,Z1023⟩,⟨Z1966,Z5797,Z1966,Z1966⟩,⟨(R u126 Z2809 126),(R Z6978 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨(R Z487 u78 78),(R Z4449 u96 96),(R Z487 u78 78),(R Z487 u78 78)⟩,⟨(R Z1205 u20 20),Z5325,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z2131,Z5998,Z2131,Z2131⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z7253 u28 28) u108 108),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u93 Z644 93),Z4862,(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1393,Z5468,Z1393,Z1393⟩,⟨(R u126 Z2377 126),Z6378,(R u126 Z2377 126),(R u126 Z2377 126)⟩,⟨Z3323,(R Z7530 u28 28),Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3611,(R Z7837 u108 108),(R u65 Z64 65)⟩,⟨(R u84 Z892 84),(R (R Z4984 u78 78) u96 96),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R u100 (R u99 Z1792 99) 100),Z5720,(R u100 (R u99 Z1792 99) 100),(R u100 (R u99 Z1792 99) 100)⟩,⟨(R Z2610 u116 116),Z6792,(R Z2610 u116 116),(R Z2610 u116 116)⟩⟩,⟨⟨(R u7 Z341 7),Z3805,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u30 Z1078 30),Z5205,(R u30 Z1078 30),(R u30 Z1078 30)⟩,⟨(R u71 Z2012 71),(R Z5816 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2837,(R (R Z7032 u108 108) u116 116),Z2837,Z2837⟩⟩,⟨⟨Z523,(R Z4745 u78 78),Z523,Z523⟩,⟨(R u121 (R u93 Z1268 93) 121),Z5370,(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R Z2188 u108 108),(R Z6094 u116 116),(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3018,Z7302,Z3018,Z3018⟩⟩,⟨⟨(R u7 Z714 7),Z4881,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R Z5498 u127 127),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2415,Z6462,Z2415,Z2415⟩,⟨Z3375,(R (R Z7593 u28 28) u108 108),Z3375,Z3375⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3689,(R u100 Z182 100),(R u100 Z182 100)⟩,⟨Z917,(R Z5014 u78 78),Z917,Z917⟩,⟨Z1879,Z5756,Z1879,Z1879⟩,⟨(R Z2661 u116 116),Z6855,(R Z2661 u116 116),(R Z2661 u116 116)⟩⟩,⟨⟨(R u1 Z389 1),Z3840,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨(R Z1124 u94 94),Z5268,(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R Z2056 u36 36),Z5844,(R Z2056 u36 36),(R Z2056 u36 36)⟩,⟨(R Z2872 u127 127),(R Z7108 u28 28),(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z550,Z4789,Z550,Z550⟩,⟨Z1328,Z5390,Z1328,Z1328⟩,⟨(R Z2238 u108 108),Z6182,(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨(R u121 Z3060 121),Z7418,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u71 Z751 71),(R Z4897 u127 127),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R Z1574 u29 29),(R Z5608 u96 96),(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨(R Z2452 u127 127),(R (R Z6554 u28 28) u108 108),(R Z2452 u127 127),(R Z2452 u127 127)⟩,⟨Z3425,(R Z7684 u108 108),Z3425,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3495,(R Z7745 u28 28),(R u1 Z7 1)⟩,⟨(R Z806 u78 78),(R Z4937 u78 78),(R Z806 u78 78),(R Z806 u78 78)⟩,⟨(R u65 Z1703 65),(R Z5629 u96 96),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2505 u108 108),(R Z6698 u108 108),(R Z2505 u108 108),(R Z2505 u108 108)⟩⟩,⟨⟨(R (R Z294 u69 69) u78 78),Z3735,(R (R Z294 u69 69) u78 78),(R (R Z294 u69 69) u78 78)⟩,⟨(R u84 Z1002 84),(R Z5036 u78 78),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨Z1931,(R Z5782 u127 127),Z1931,Z1931⟩,⟨Z2758,(R Z6899 u116 116),Z2758,Z2758⟩⟩,⟨⟨Z458,(R Z4057 u78 78),Z458,Z458⟩,⟨(R u71 Z1169 71),Z5304,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u57 Z2095 57),(R Z5872 u127 127),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨Z2924,(R Z7198 u108 108),Z2924,Z2924⟩⟩,⟨⟨Z589,(R Z4832 u96 96),Z589,Z589⟩,⟨Z1377,(R Z5434 u96 96),Z1377,Z1377⟩,⟨(R (R Z2320 u46 46) u61 61),Z6314,(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3231,(R Z7479 u108 108),Z3231,Z3231⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3550,(R (R Z7768 u28 28) u116 116),(R u1 Z36 1)⟩,⟨(R u65 Z853 65),(R Z4957 u78 78),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1746,(R (R Z5646 u96 96) u127 127),Z1746,Z1746⟩,⟨Z2556,(R Z6754 u28 28),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z322 71),Z3778,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R Z1049 u29 29),(R Z5052 u78 78),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨Z1974,(R Z5801 u127 127),Z1974,Z1974⟩,⟨(R u126 Z2816 126),(R Z6993 u28 28),(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z491 u78 78),(R Z4463 u96 96),(R Z491 u78 78),(R Z491 u78 78)⟩,⟨Z1212,(R Z5343 u96 96),Z1212,Z1212⟩,⟨Z2145,Z6018,Z2145,Z2145⟩,⟨(R u121 Z2953 121),(R Z7261 u108 108),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨(R u30 Z655 30),Z4866,(R u30 Z655 30),(R u30 Z655 30)⟩,⟨(R u84 Z1429 84),Z5476,(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R u126 Z2388 126),Z6398,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3335,(R Z7557 u108 108),Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3632,(R (R Z7844 u108 108) u116 116),(R u65 Z69 65)⟩,⟨Z899,(R (R Z4988 u78 78) u96 96),Z899,Z899⟩,⟨(R u100 (R u99 Z1797 99) 100),Z5734,(R u100 (R u99 Z1797 99) 100),(R u100 (R u99 Z1797 99) 100)⟩,⟨Z2620,(R Z6808 u28 28),Z2620,Z2620⟩⟩,⟨⟨(R u71 Z361 71),Z3821,(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u30 Z1084 30),Z5220,(R u30 Z1084 30),(R u30 Z1084 30)⟩,⟨(R u71 Z2019 71),Z5821,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨Z2843,(R Z7043 u28 28),Z2843,Z2843⟩⟩,⟨⟨Z531,(R Z4749 u78 78),Z531,Z531⟩,⟨(R u121 Z1276 121),Z5377,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2210 u35 35),Z6118,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨(R u57 Z3022 57),(R Z7349 u108 108),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u7 Z722 7),Z4885,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u62 (R u30 Z1515 30) 62),Z5504,(R u62 (R u30 Z1515 30) 62),(R u62 (R u30 Z1515 30) 62)⟩,⟨Z2426,(R Z6494 u28 28),Z2426,Z2426⟩,⟨Z3384,(R Z7623 u108 108),Z3384,Z3384⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z186 84) 100),Z3694,(R u100 (R u84 Z186 84) 100),(R u100 (R u84 Z186 84) 100)⟩,⟨(R Z940 u20 20),(R Z5018 u78 78),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1897,(R Z5760 u127 127),Z1897,Z1897⟩,⟨Z2677,(R Z6880 u108 108),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z418 65),Z3860,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨Z1129,Z5274,Z1129,Z1129⟩,⟨(R u100 Z2061 100),(R Z5851 u127 127),(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R Z2876 u127 127),(R (R Z7133 u28 28) u108 108),(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩,⟨⟨Z557,Z4793,Z557,Z557⟩,⟨(R Z1339 u94 94),Z5397,(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2248,Z6202,Z2248,Z2248⟩,⟨(R (R (R Z3093 u28 28) u58 58) u64 64),(R Z7440 u108 108),(R (R (R Z3093 u28 28) u58 58) u64 64),(R (R (R Z3093 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z765,Z4901,Z765,Z765⟩,⟨(R u93 Z1591 93),(R Z5612 u96 96),(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2461,Z6570,Z2461,Z2461⟩,⟨Z3432,(R Z7701 u108 108),Z3432,Z3432⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3503,(R (R Z7755 u28 28) u108 108),(R u1 Z15 1)⟩,⟨(R (R Z810 u78 78) u96 96),(R Z4943 u78 78),(R (R Z810 u78 78) u96 96),(R (R Z810 u78 78) u96 96)⟩,⟨Z1720,(R Z5634 u96 96),Z1720,Z1720⟩,⟨(R u57 Z2512 57),Z6713,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R (R Z298 u69 69) u78 78),Z3750,(R (R Z298 u69 69) u78 78),(R (R Z298 u69 69) u78 78)⟩,⟨(R u84 Z1010 84),(R Z5040 u78 78),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5787 u127 127),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R Z2767 u125 125),Z6911,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z464,(R Z4093 u78 78),Z464,Z464⟩,⟨(R u71 Z1175 71),(R Z5311 u127 127),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2115 121),Z5966,(R u121 Z2115 121),(R u121 Z2115 121)⟩,⟨Z2928,(R Z7211 u108 108),Z2928,Z2928⟩⟩,⟨⟨(R Z597 u108 108),(R Z4836 u96 96),(R Z597 u108 108),(R Z597 u108 108)⟩,⟨Z1385,(R Z5438 u96 96),Z1385,Z1385⟩,⟨Z2334,(R Z6334 u108 108),Z2334,Z2334⟩,⟨(R (R Z3235 u61 61) u64 64),(R Z7483 u108 108),(R (R Z3235 u61 61) u64 64),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3570,Z7788,(R u1 Z40 1)⟩,⟨Z864,(R Z4962 u78 78),Z864,Z864⟩,⟨(R u100 Z1752 100),(R Z5650 u96 96),(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R (R Z2581 u54 54) u58 58),Z6763,(R (R Z2581 u54 54) u58 58),(R (R Z2581 u54 54) u58 58)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z3786,(R u71 (R (R Z333 u67 67) u69 69) 71),(R u71 (R (R Z333 u67 67) u69 69) 71)⟩,⟨Z1056,(R (R Z5056 u78 78) u127 127),Z1056,Z1056⟩,⟨(R u7 Z1981 7),(R Z5806 u127 127),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2827,(R Z6998 u28 28),Z2827,Z2827⟩⟩,⟨⟨Z499,(R Z4735 u78 78),Z499,Z499⟩,⟨Z1224,(R Z5347 u96 96),Z1224,Z1224⟩,⟨(R (R Z2161 u46 46) u58 58),Z6038,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u121 Z2961 121),(R Z7268 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z663,Z4870,Z663,Z663⟩,⟨(R u84 Z1440 84),(R Z5480 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2402,Z6418,Z2402,Z2402⟩,⟨Z3351,Z7565,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3641,(R Z7850 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z904 84),(R Z5005 u78 78),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u100 (R u99 Z1845 99) 100),Z5741,(R u100 (R u99 Z1845 99) 100),(R u100 (R u99 Z1845 99) 100)⟩,⟨(R Z2637 u35 35),(R Z6837 u116 116),(R Z2637 u35 35),(R Z2637 u35 35)⟩⟩,⟨⟨(R u71 Z365 71),Z3826,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u30 Z1093 30),(R Z5239 u96 96),(R u30 Z1093 30),(R u30 Z1093 30)⟩,⟨Z2030,Z5829,Z2030,Z2030⟩,⟨Z2850,(R Z7064 u108 108),Z2850,Z2850⟩⟩,⟨⟨(R Z540 u67 67),Z4774,(R Z540 u67 67),(R Z540 u67 67)⟩,⟨Z1288,(R Z5381 u127 127),Z1288,Z1288⟩,⟨(R Z2215 u35 35),Z6138,(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨(R u57 Z3032 57),(R Z7359 u28 28),(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z736 71),Z4889,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u62 (R u30 Z1520 30) 62),(R Z5598 u96 96),(R u62 (R u30 Z1520 30) 62),(R u62 (R u30 Z1520 30) 62)⟩,⟨Z2432,Z6514,Z2432,Z2432⟩,⟨Z3390,(R Z7639 u108 108),Z3390,Z3390⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z3710,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z944 84),(R Z5022 u78 78),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1903,Z5770,Z1903,Z1903⟩,⟨(R (R Z2692 u20 20) u36 36),Z6886,(R (R Z2692 u20 20) u36 36),(R (R Z2692 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z427 65),Z3864,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u7 Z1139 7),Z5279,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2069 100),(R Z5856 u127 127),(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2885,(R Z7141 u108 108),Z2885,Z2885⟩⟩,⟨⟨(R Z569 u28 28),Z4797,(R Z569 u28 28),(R Z569 u28 28)⟩,⟨Z1358,(R Z5402 u127 127),Z1358,Z1358⟩,⟨Z2255,(R Z6226 u116 116),Z2255,Z2255⟩,⟨(R (R Z3118 u108 108) u116 116),(R Z7447 u28 28),(R (R Z3118 u108 108) u116 116),(R (R Z3118 u108 108) u116 116)⟩⟩,⟨⟨Z771,(R (R Z4924 u78 78) u96 96),Z771,Z771⟩,⟨Z1614,(R (R Z5616 u96 96) u127 127),Z1614,Z1614⟩,⟨(R (R Z2477 u46 46) u64 64),(R Z6614 u108 108),(R (R Z2477 u46 46) u64 64),(R (R Z2477 u46 46) u64 64)⟩,⟨Z3441,Z7724,Z3441,Z3441⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3519,(R Z7760 u28 28),(R u65 Z21 65)⟩,⟨(R u1 Z823 1),(R Z4947 u78 78),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R Z1734 u36 36),(R Z5638 u96 96),(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u121 Z2538 121),Z6733,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z309 7),Z3757,(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R u84 Z1019 84) u116 116),(R Z5044 u78 78),(R (R u84 Z1019 84) u116 116),(R (R u84 Z1019 84) u116 116)⟩,⟨Z1953,Z5791,Z1953,Z1953⟩,⟨(R u126 Z2800 126),(R Z6942 u108 108),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z480,(R Z4261 u96 96),Z480,Z480⟩,⟨Z1197,Z5318,Z1197,Z1197⟩,⟨(R u121 Z2123 121),Z5982,(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u57 Z2940 57),(R Z7244 u108 108),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z621,Z4856,Z621,Z621⟩,⟨Z1389,(R (R Z5442 u96 96) u127 127),Z1389,Z1389⟩,⟨(R Z2344 u125 125),Z6350,(R Z2344 u125 125),(R Z2344 u125 125)⟩,⟨(R (R Z3315 u96 96) u127 127),(R Z7488 u116 116),(R (R Z3315 u96 96) u127 127),(R (R Z3315 u96 96) u127 127)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3579,(R Z7812 u108 108),(R u1 Z44 1)⟩,⟨(R Z887 u20 20),(R (R Z4980 u78 78) u96 96),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨Z1756,Z5710,Z1756,Z1756⟩,⟨(R (R Z2586 u54 54) u58 58),(R Z6783 u28 28),(R (R Z2586 u54 54) u58 58),(R (R Z2586 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z337 7),Z3799,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u93 Z1067 93),Z5199,(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u7 Z1993 7),Z5811,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2831,(R Z7023 u108 108),Z2831,Z2831⟩⟩,⟨⟨Z517,(R Z4741 u78 78),Z517,Z517⟩,⟨(R u57 Z1239 57),(R (R Z5351 u96 96) u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R Z2183 u108 108),Z6058,(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7284,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨Z705,Z4874,Z705,Z705⟩,⟨(R u93 Z1487 93),Z5492,(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2409,Z6438,Z2409,Z2409⟩,⟨Z3357,(R Z7588 u28 28),Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3670,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z908,(R Z5009 u78 78),Z908,Z908⟩,⟨(R (R (R u100 Z1870 100) u108 108) u116 116),(R Z5752 u127 127),(R (R (R u100 Z1870 100) u108 108) u116 116),(R (R (R u100 Z1870 100) u108 108) u116 116)⟩,⟨(R u99 Z2656 99),(R Z6845 u28 28),(R u99 Z2656 99),(R u99 Z2656 99)⟩⟩,⟨⟨(R u71 Z369 71),Z3830,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1114,(R Z5243 u96 96),Z1114,Z1114⟩,⟨Z2050,Z5838,Z2050,Z2050⟩,⟨Z2857,(R Z7085 u28 28),Z2857,Z2857⟩⟩,⟨⟨(R Z545 u67 67),Z4782,(R Z545 u67 67),(R Z545 u67 67)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5385,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u99 Z2232 99),(R Z6162 u116 116),(R u99 Z2232 99),(R u99 Z2232 99)⟩,⟨(R u121 Z3047 121),(R Z7394 u108 108),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z745 71),(R Z4893 u127 127),(R u71 Z745 71),(R u71 Z745 71)⟩,⟨Z1562,(R Z5604 u96 96),Z1562,Z1562⟩,⟨(R Z2448 u127 127),Z6530,(R Z2448 u127 127),(R Z2448 u127 127)⟩,⟨Z3417,(R Z7663 u108 108),Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z268,Z3718,Z268,Z268⟩,⟨(R u84 Z950 84),(R Z5026 u78 78),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1914,Z5774,Z1914,Z1914⟩,⟨(R (R Z2741 u54 54) u61 61),Z6890,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z436,Z3880,Z436,Z436⟩,⟨(R u7 Z1146 7),(R Z5284 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u100 Z2074 100),(R Z5861 u127 127),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨(R (R Z2900 u54 54) u64 64),(R Z7165 u116 116),(R (R Z2900 u54 54) u64 64),(R (R Z2900 u54 54) u64 64)⟩⟩,⟨⟨Z574,Z4804,Z574,Z574⟩,⟨Z1368,(R Z5407 u127 127),Z1368,Z1368⟩,⟨(R Z2266 u36 36),(R Z6254 u28 28),(R Z2266 u36 36),(R Z2266 u36 36)⟩,⟨(R (R Z3123 u108 108) u116 116),(R (R Z7451 u28 28) u116 116),(R (R Z3123 u108 108) u116 116),(R (R Z3123 u108 108) u116 116)⟩⟩,⟨⟨Z777,(R Z4929 u78 78),Z777,Z777⟩,⟨(R u1 Z1666 1),(R Z5620 u96 96),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2488,(R Z6658 u108 108),Z2488,Z2488⟩,⟨Z3449,(R Z7730 u116 116),Z3449,Z3449⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3475,(R Z7740 u28 28),(R u1 Z4 1)⟩,⟨Z791,(R Z4934 u78 78),Z791,Z791⟩,⟨(R u99 (R u65 Z1698 65) 99),(R Z5626 u96 96),(R u99 (R u65 Z1698 65) 99),(R u99 (R u65 Z1698 65) 99)⟩,⟨(R Z2501 u108 108),Z6686,(R Z2501 u108 108),(R Z2501 u108 108)⟩⟩,⟨⟨Z286,Z3729,Z286,Z286⟩,⟨(R u84 Z998 84),(R Z5031 u78 78),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1924,Z5779,Z1924,Z1924⟩,⟨Z2752,Z6896,Z2752,Z2752⟩⟩,⟨⟨Z452,Z3885,Z452,Z452⟩,⟨(R u71 Z1163 71),Z5298,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2089 57),(R Z5868 u127 127),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨Z2913,Z7189,Z2913,Z2913⟩⟩,⟨⟨Z583,(R Z4828 u96 96),Z583,Z583⟩,⟨Z1374,(R Z5416 u127 127),Z1374,Z1374⟩,⟨(R (R Z2316 u46 46) u61 61),Z6298,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨(R u126 Z3205 126),(R Z7464 u108 108),(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3546,(R (R Z7765 u28 28) u108 108),(R u65 Z33 65)⟩,⟨(R u65 Z847 65),(R (R Z4953 u78 78) u96 96),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u100 Z1740 100),(R Z5643 u96 96),(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u121 Z2548 121),Z6749,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u7 Z317 7),Z3763,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R Z1044 u29 29),(R Z5049 u78 78),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨Z1971,Z5798,Z1971,Z1971⟩,⟨(R u126 Z2812 126),(R Z6988 u108 108),(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨(R Z488 u78 78),(R Z4451 u96 96),(R Z488 u78 78),(R Z488 u78 78)⟩,⟨(R Z1207 u20 20),(R Z5326 u127 127),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2136,Z6006,Z2136,Z2136⟩,⟨(R u121 Z2949 121),(R Z7254 u28 28),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨(R (R Z647 u69 69) u78 78),Z4863,(R (R Z647 u69 69) u78 78),(R (R Z647 u69 69) u78 78)⟩,⟨(R u84 Z1422 84),Z5469,(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R u126 Z2380 126),Z6382,(R u126 Z2380 126),(R u126 Z2380 126)⟩,⟨Z3325,(R Z7535 u108 108),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3613,(R (R Z7838 u108 108) u116 116),(R u65 Z66 65)⟩,⟨(R u84 Z894 84),(R (R Z4985 u78 78) u96 96),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u100 (R u99 Z1793 99) 100),Z5722,(R u100 (R u99 Z1793 99) 100),(R u100 (R u99 Z1793 99) 100)⟩,⟨Z2611,(R Z6796 u28 28),Z2611,Z2611⟩⟩,⟨⟨(R u7 Z342 7),Z3806,(R u7 Z342 7),(R u7 Z342 7)⟩,⟨Z1079,Z5206,Z1079,Z1079⟩,⟨(R u71 Z2013 71),Z5817,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2838,(R Z7033 u108 108),Z2838,Z2838⟩⟩,⟨⟨Z525,(R Z4746 u78 78),Z525,Z525⟩,⟨(R u121 Z1270 121),Z5373,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2189,Z6102,Z2189,Z2189⟩,⟨(R u57 Z3019 57),(R Z7303 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u7 Z716 7),(R Z4882 u127 127),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),Z5500,(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2418,(R Z6478 u108 108),Z2418,Z2418⟩,⟨Z3376,(R Z7594 u28 28),Z3376,Z3376⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z183 84) 100),Z3690,(R u100 (R u84 Z183 84) 100),(R u100 (R u84 Z183 84) 100)⟩,⟨Z932,(R Z5015 u78 78),Z932,Z932⟩,⟨Z1885,Z5757,Z1885,Z1885⟩,⟨Z2667,(R Z6859 u108 108),Z2667,Z2667⟩⟩,⟨⟨(R u1 Z392 1),Z3854,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨(R Z1126 u94 94),Z5270,(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u100 Z2057 100),Z5845,(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R Z2873 u127 127),(R Z7114 u108 108),(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z551,Z4790,Z551,Z551⟩,⟨(R Z1336 u94 94),Z5392,(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2243,Z6190,Z2243,Z2243⟩,⟨(R Z3069 u127 127),(R Z7419 u108 108),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨Z758,Z4898,Z758,Z758⟩,⟨(R Z1577 u29 29),(R Z5609 u96 96),(R Z1577 u29 29),(R Z1577 u29 29)⟩,⟨(R Z2453 u127 127),(R Z6558 u28 28),(R Z2453 u127 127),(R Z2453 u127 127)⟩,⟨Z3427,(R Z7692 u28 28),Z3427,Z3427⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3498,(R (R Z7746 u28 28) u116 116),(R u1 Z9 1)⟩,⟨(R (R Z807 u78 78) u96 96),(R (R Z4939 u78 78) u96 96),(R (R Z807 u78 78) u96 96),(R (R Z807 u78 78) u96 96)⟩,⟨(R u65 Z1704 65),(R Z5630 u96 96),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2506 u108 108),(R Z6702 u116 116),(R Z2506 u108 108),(R Z2506 u108 108)⟩⟩,⟨⟨(R (R Z295 u69 69) u78 78),Z3737,(R (R Z295 u69 69) u78 78),(R (R Z295 u69 69) u78 78)⟩,⟨(R u84 Z1004 84),(R Z5037 u78 78),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨Z1937,Z5783,Z1937,Z1937⟩,⟨Z2761,Z6900,Z2761,Z2761⟩⟩,⟨⟨Z459,(R Z4059 u78 78),Z459,Z459⟩,⟨(R u71 Z1171 71),Z5305,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u57 Z2097 57),Z5954,(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R Z2925 u116 116),(R Z7200 u116 116),(R Z2925 u116 116),(R Z2925 u116 116)⟩⟩,⟨⟨(R Z594 u108 108),(R Z4833 u96 96),(R Z594 u108 108),(R Z594 u108 108)⟩,⟨Z1379,(R Z5435 u96 96),Z1379,Z1379⟩,⟨Z2323,Z6318,Z2323,Z2323⟩,⟨(R (R Z3232 u61 61) u64 64),Z7480,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3551,(R Z7772 u108 108),(R u1 Z37 1)⟩,⟨(R u65 Z854 65),(R Z4959 u78 78),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u100 Z1749 100),(R Z5647 u96 96),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨Z2560,Z6755,Z2560,Z2560⟩⟩,⟨⟨(R u71 Z330 71),Z3780,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u93 Z1051 93),(R (R Z5053 u78 78) u127 127),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨Z1975,Z5803,Z1975,Z1975⟩,⟨(R u126 Z2818 126),(R Z6995 u28 28),(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨(R Z492 u78 78),Z4575,(R Z492 u78 78),(R Z492 u78 78)⟩,⟨(R u84 Z1215 84),(R Z5344 u96 96),(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨Z2151,(R Z6022 u116 116),Z2151,Z2151⟩,⟨(R u121 Z2955 121),(R Z7263 u116 116),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z657,(R Z4867 u127 127),Z657,Z657⟩,⟨Z1430,Z5477,Z1430,Z1430⟩,⟨(R u126 Z2391 126),Z6406,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3337,(R Z7561 u108 108),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3633,(R Z7845 u108 108),(R u65 Z70 65)⟩,⟨(R u84 Z901 84),(R (R Z4989 u78 78) u96 96),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u100 (R u99 Z1799 99) 100),Z5736,(R u100 (R u99 Z1799 99) 100),(R u100 (R u99 Z1799 99) 100)⟩,⟨Z2626,(R Z6819 u28 28),Z2626,Z2626⟩⟩,⟨⟨(R u71 Z362 71),Z3823,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u30 Z1087 30),(R Z5236 u96 96),(R u30 Z1087 30),(R u30 Z1087 30)⟩,⟨(R u99 (R u71 Z2021 71) 99),Z5825,(R u99 (R u71 Z2021 71) 99),(R u99 (R u71 Z2021 71) 99)⟩,⟨Z2847,Z7044,Z2847,Z2847⟩⟩,⟨⟨Z532,(R (R Z4750 u78 78) u127 127),Z532,Z532⟩,⟨(R u121 Z1277 121),Z5378,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2212,Z6126,Z2212,Z2212⟩,⟨(R u57 Z3029 57),(R Z7351 u116 116),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u7 Z723 7),Z4886,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u62 (R u30 Z1516 30) 62),Z5506,(R u62 (R u30 Z1516 30) 62),(R u62 (R u30 Z1516 30) 62)⟩,⟨Z2428,Z6498,Z2428,Z2428⟩,⟨Z3385,(R Z7627 u108 108),Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3696,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R Z941 u20 20),(R Z5019 u78 78),(R Z941 u20 20),(R Z941 u20 20)⟩,⟨Z1899,Z5761,Z1899,Z1899⟩,⟨(R (R Z2689 u20 20) u36 36),(R Z6883 u116 116),(R (R Z2689 u20 20) u36 36),(R (R Z2689 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z421 65),Z3861,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R u7 Z1132 7),Z5275,(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u100 Z2062 100),(R Z5852 u127 127),(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨(R Z2877 u127 127),(R Z7134 u28 28),(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩,⟨⟨Z559,Z4794,Z559,Z559⟩,⟨(R Z1340 u94 94),Z5398,(R Z1340 u94 94),(R Z1340 u94 94)⟩,⟨Z2249,Z6214,Z2249,Z2249⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z7442 u116 116),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z768,(R Z4903 u127 127),Z768,Z768⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5613 u96 96),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨Z2463,(R Z6586 u108 108),Z2463,Z2463⟩,⟨Z3433,Z7704,Z3433,Z3433⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3505,(R Z7756 u28 28),(R u1 Z16 1)⟩,⟨Z811,(R Z4944 u78 78),Z811,Z811⟩,⟨Z1729,(R Z5635 u96 96),Z1729,Z1729⟩,⟨(R u57 Z2518 57),(R Z6721 u28 28),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z304 7),Z3753,(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R u84 Z1013 84),(R (R Z5041 u78 78) u127 127),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1950 u46 46) u54 54),(R Z5788 u127 127),(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R Z2769 u125 125),Z6912,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨Z469,(R Z4099 u78 78),Z469,Z469⟩,⟨Z1182,(R Z5312 u127 127),Z1182,Z1182⟩,⟨(R u121 Z2117 121),Z5970,(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R Z2929 u116 116),(R Z7213 u116 116),(R Z2929 u116 116),(R Z2929 u116 116)⟩⟩,⟨⟨(R Z598 u108 108),(R (R Z4837 u96 96) u127 127),(R Z598 u108 108),(R Z598 u108 108)⟩,⟨Z1386,(R Z5439 u96 96),Z1386,Z1386⟩,⟨Z2336,Z6338,Z2336,Z2336⟩,⟨(R u126 Z3301 126),(R (R Z7484 u108 108) u116 116),(R u126 Z3301 126),(R u126 Z3301 126)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3572,(R Z7791 u108 108),(R u1 Z41 1)⟩,⟨Z882,(R Z4963 u78 78),Z882,Z882⟩,⟨(R u100 Z1753 100),(R (R Z5651 u96 96) u127 127),(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R (R Z2582 u54 54) u58 58),(R Z6775 u108 108),(R (R Z2582 u54 54) u58 58),(R (R Z2582 u54 54) u58 58)⟩⟩,⟨⟨Z334,Z3787,Z334,Z334⟩,⟨(R u93 Z1058 93),Z5193,(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u7 Z1986 7),Z5807,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2828,(R (R Z6999 u28 28) u116 116),Z2828,Z2828⟩⟩,⟨⟨Z503,(R Z4736 u78 78),Z503,Z503⟩,⟨(R u84 Z1227 84),(R Z5348 u96 96),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R (R Z2162 u46 46) u58 58),Z6042,(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u121 Z2962 121),Z7278,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u30 Z664 30),Z4871,(R u30 Z664 30),(R u30 Z664 30)⟩,⟨(R Z1443 u96 96),Z5486,(R Z1443 u96 96),(R Z1443 u96 96)⟩,⟨Z2404,Z6426,Z2404,Z2404⟩,⟨Z3352,(R Z7568 u28 28),Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3661,(R (R Z7851 u108 108) u116 116),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z905 84),(R Z5006 u78 78),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u100 (R u99 Z1848 99) 100),Z5744,(R u100 (R u99 Z1848 99) 100),(R u100 (R u99 Z1848 99) 100)⟩,⟨(R u99 Z2651 99),(R Z6839 u28 28),(R u99 Z2651 99),(R u99 Z2651 99)⟩⟩,⟨⟨(R u71 Z366 71),Z3827,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1103,(R Z5240 u96 96),Z1103,Z1103⟩,⟨Z2032,(R Z5831 u127 127),Z2032,Z2032⟩,⟨Z2852,Z7073,Z2852,Z2852⟩⟩,⟨⟨(R Z541 u67 67),Z4775,(R Z541 u67 67),(R Z541 u67 67)⟩,⟨(R u30 Z1293 30),Z5382,(R u30 Z1293 30),(R u30 Z1293 30)⟩,⟨(R u99 Z2226 99),Z6150,(R u99 Z2226 99),(R u99 Z2226 99)⟩,⟨(R u57 Z3033 57),(R Z7384 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z739 71),Z4890,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨Z1553,(R Z5599 u96 96),Z1553,Z1553⟩,⟨Z2434,(R Z6518 u108 108),Z2434,Z2434⟩,⟨Z3412,(R Z7647 u28 28),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z3713,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z945 84),(R Z5023 u78 78),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1905,Z5771,Z1905,Z1905⟩,⟨Z2719,Z6887,Z2719,Z2719⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨(R u7 Z1141 7),Z5280,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2070,Z5857,Z2070,Z2070⟩,⟨Z2888,Z7158,Z2888,Z2888⟩⟩,⟨⟨(R Z570 u28 28),(R Z4798 u127 127),(R Z570 u28 28),(R Z570 u28 28)⟩,⟨(R Z1363 u28 28),Z5403,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2258,Z6230,Z2258,Z2258⟩,⟨(R Z3119 u116 116),(R Z7448 u28 28),(R Z3119 u116 116),(R Z3119 u116 116)⟩⟩,⟨⟨Z774,(R Z4926 u78 78),Z774,Z774⟩,⟨(R u30 Z1620 30),(R Z5617 u96 96),(R u30 Z1620 30),(R u30 Z1620 30)⟩,⟨(R (R Z2480 u46 46) u64 64),Z6618,(R (R Z2480 u46 46) u64 64),(R (R Z2480 u46 46) u64 64)⟩,⟨Z3443,(R Z7727 u108 108),Z3443,Z3443⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3521,(R (R Z7761 u28 28) u116 116),(R u65 Z22 65)⟩,⟨(R u1 Z828 1),(R Z4948 u78 78),(R u1 Z828 1),(R u1 Z828 1)⟩,⟨(R Z1735 u36 36),(R Z5639 u96 96),(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u121 Z2541 121),(R Z6738 u28 28),(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z310 7),Z3758,(R u7 Z310 7),(R u7 Z310 7)⟩,⟨(R (R u84 Z1020 84) u116 116),(R Z5045 u78 78),(R (R u84 Z1020 84) u116 116),(R (R u84 Z1020 84) u116 116)⟩,⟨Z1954,Z5793,Z1954,Z1954⟩,⟨(R u126 Z2803 126),(R Z6955 u108 108),(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z481,(R Z4263 u96 96),Z481,Z481⟩,⟨Z1198,Z5321,Z1198,Z1198⟩,⟨(R u121 Z2125 121),Z5986,(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u57 Z2945 57),(R Z7246 u116 116),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨(R Z625 u29 29),Z4857,(R Z625 u29 29),(R Z625 u29 29)⟩,⟨Z1390,Z5462,Z1390,Z1390⟩,⟨(R Z2345 u125 125),Z6358,(R Z2345 u125 125),(R Z2345 u125 125)⟩,⟨Z3317,(R Z7491 u28 28),Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3606,(R (R Z7813 u108 108) u116 116),(R u1 Z45 1)⟩,⟨(R Z888 u20 20),(R (R Z4981 u78 78) u96 96),(R Z888 u20 20),(R Z888 u20 20)⟩,⟨Z1757,Z5712,Z1757,Z1757⟩,⟨Z2596,Z6784,Z2596,Z2596⟩⟩,⟨⟨(R u7 Z338 7),Z3800,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R Z1072 u69 69),Z5202,(R Z1072 u69 69),(R Z1072 u69 69)⟩,⟨(R u7 Z1997 7),(R Z5813 u127 127),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2832,(R Z7027 u108 108),Z2832,Z2832⟩⟩,⟨⟨Z518,(R Z4742 u78 78),Z518,Z518⟩,⟨(R u57 Z1250 57),Z5363,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2185 u108 108),(R Z6062 u28 28),(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨(R u126 (R u121 Z2996 121) 126),(R Z7287 u108 108),(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4875 u127 127),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨(R u93 Z1490 93),Z5494,(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2411,(R Z6442 u116 116),Z2411,Z2411⟩,⟨Z3359,(R Z7589 u28 28),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),Z3672,(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨Z909,(R Z5010 u78 78),Z909,Z909⟩,⟨Z1871,Z5753,Z1871,Z1871⟩,⟨Z2657,(R (R Z6846 u28 28) u116 116),Z2657,Z2657⟩⟩,⟨⟨(R u71 Z370 71),Z3833,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1118,(R Z5244 u96 96),Z1118,Z1118⟩,⟨(R Z2052 u36 36),Z5840,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨Z2858,(R Z7091 u108 108),Z2858,Z2858⟩⟩,⟨⟨Z546,(R Z4783 u127 127),Z546,Z546⟩,⟨Z1316,Z5387,Z1316,Z1316⟩,⟨(R u99 Z2233 99),Z6166,(R u99 Z2233 99),(R u99 Z2233 99)⟩,⟨(R u121 Z3048 121),(R Z7407 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z746 71),Z4894,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨Z1563,(R Z5605 u96 96),Z1563,Z1563⟩,⟨Z2449,(R Z6534 u28 28),Z2449,Z2449⟩,⟨Z3420,(R Z7674 u108 108),Z3420,Z3420⟩⟩⟩,⟨⟨⟨Z269,Z3722,Z269,Z269⟩,⟨(R u84 Z952 84),(R Z5027 u78 78),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1919 u69 69),Z5775,(R Z1919 u69 69),(R Z1919 u69 69)⟩,⟨(R (R Z2743 u54 54) u61 61),(R Z6891 u28 28),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z440,Z3881,Z440,Z440⟩,⟨(R u7 Z1148 7),Z5289,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u100 Z2075 100),(R Z5862 u127 127),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7166,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨Z575,Z4806,Z575,Z575⟩,⟨Z1369,Z5409,Z1369,Z1369⟩,⟨(R Z2267 u36 36),Z6262,(R Z2267 u36 36),(R Z2267 u36 36)⟩,⟨(R u126 Z3200 126),(R Z7452 u28 28),(R u126 Z3200 126),(R u126 Z3200 126)⟩⟩,⟨⟨Z779,(R Z4930 u78 78),Z779,Z779⟩,⟨(R u99 (R u65 Z1689 65) 99),(R Z5621 u96 96),(R u99 (R u65 Z1689 65) 99),(R u99 (R u65 Z1689 65) 99)⟩,⟨Z2489,(R Z6666 u116 116),Z2489,Z2489⟩,⟨Z3469,(R Z7733 u28 28),Z3469,Z3469⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3489,(R Z7742 u28 28),(R u1 Z5 1)⟩,⟨Z802,(R Z4935 u78 78),Z802,Z802⟩,⟨(R u99 (R u65 Z1700 65) 99),(R Z5627 u96 96),(R u99 (R u65 Z1700 65) 99),(R u99 (R u65 Z1700 65) 99)⟩,⟨(R Z2502 u108 108),(R Z6690 u108 108),(R Z2502 u108 108),(R Z2502 u108 108)⟩⟩,⟨⟨Z289,Z3732,Z289,Z289⟩,⟨(R u84 Z999 84),(R Z5032 u78 78),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1925,Z5780,Z1925,Z1925⟩,⟨Z2755,(R Z6897 u108 108),Z2755,Z2755⟩⟩,⟨⟨Z453,Z3886,Z453,Z453⟩,⟨(R u71 Z1165 71),Z5300,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u57 Z2091 57),Z5869,(R u57 Z2091 57),(R u57 Z2091 57)⟩,⟨Z2914,(R Z7192 u28 28),Z2914,Z2914⟩⟩,⟨⟨Z584,(R Z4829 u96 96),Z584,Z584⟩,⟨Z1375,(R Z5432 u96 96),Z1375,Z1375⟩,⟨(R (R Z2318 u46 46) u61 61),Z6306,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨(R u126 Z3207 126),Z7474,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u67 67) u69 69),Z3547,(R (R Z7766 u28 28) u116 116),(R (R (R u65 Z34 65) u67 67) u69 69)⟩,⟨(R u65 Z849 65),(R Z4955 u78 78),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u100 Z1741 100),(R Z5644 u96 96),(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u121 Z2550 121),Z6750,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z320 71),Z3775,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1046,(R (R Z5050 u78 78) u127 127),Z1046,Z1046⟩,⟨Z1972,Z5799,Z1972,Z1972⟩,⟨(R u126 Z2813 126),(R Z6990 u116 116),(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨(R Z489 u78 78),(R Z4455 u96 96),(R Z489 u78 78),(R Z489 u78 78)⟩,⟨(R Z1208 u20 20),(R Z5341 u96 96),(R Z1208 u20 20),(R Z1208 u20 20)⟩,⟨Z2138,Z6010,Z2138,Z2138⟩,⟨(R u121 Z2951 121),(R (R Z7255 u28 28) u116 116),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z653,Z4864,Z653,Z653⟩,⟨Z1423,Z5471,Z1423,Z1423⟩,⟨(R u126 Z2382 126),(R Z6386 u108 108),(R u126 Z2382 126),(R u126 Z2382 126)⟩,⟨Z3326,Z7538,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3618,(R Z7839 u108 108),(R u65 Z67 65)⟩,⟨Z895,(R (R Z4986 u78 78) u96 96),Z895,Z895⟩,⟨(R u100 (R u99 Z1794 99) 100),Z5723,(R u100 (R u99 Z1794 99) 100),(R u100 (R u99 Z1794 99) 100)⟩,⟨(R Z2612 u116 116),(R Z6802 u108 108),(R Z2612 u116 116),(R Z2612 u116 116)⟩⟩,⟨⟨(R u7 Z343 7),Z3808,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u30 Z1081 30),(R Z5207 u127 127),(R u30 Z1081 30),(R u30 Z1081 30)⟩,⟨(R u99 (R u71 Z2016 71) 99),Z5818,(R u99 (R u71 Z2016 71) 99),(R u99 (R u71 Z2016 71) 99)⟩,⟨Z2839,(R Z7036 u116 116),Z2839,Z2839⟩⟩,⟨⟨Z526,(R Z4747 u78 78),Z526,Z526⟩,⟨(R u121 Z1271 121),Z5375,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2196,Z6110,Z2196,Z2196⟩,⟨(R u57 Z3020 57),(R Z7322 u28 28),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u7 Z719 7),Z4883,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5501,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2423,(R Z6486 u116 116),Z2423,Z2423⟩,⟨Z3380,(R (R Z7595 u28 28) u116 116),Z3380,Z3380⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3691,(R u84 Z184 84),(R u84 Z184 84)⟩,⟨Z935,(R Z5016 u78 78),Z935,Z935⟩,⟨Z1893,Z5758,Z1893,Z1893⟩,⟨Z2668,(R Z6876 u116 116),Z2668,Z2668⟩⟩,⟨⟨(R u1 Z398 1),Z3858,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨(R Z1127 u94 94),Z5272,(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2058,(R Z5846 u127 127),Z2058,Z2058⟩,⟨Z2874,(R Z7124 u108 108),Z2874,Z2874⟩⟩,⟨⟨Z553,Z4791,Z553,Z553⟩,⟨(R Z1337 u94 94),Z5394,(R Z1337 u94 94),(R Z1337 u94 94)⟩,⟨Z2245,(R Z6194 u28 28),Z2245,Z2245⟩,⟨Z3071,(R Z7430 u108 108),Z3071,Z3071⟩⟩,⟨⟨Z759,Z4899,Z759,Z759⟩,⟨(R Z1579 u29 29),(R Z5610 u96 96),(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2454,(R (R Z6562 u28 28) u116 116),Z2454,Z2454⟩,⟨Z3428,(R (R Z7693 u28 28) u108 108),Z3428,Z3428⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3500,(R Z7747 u28 28),(R u1 Z12 1)⟩,⟨(R (R Z808 u78 78) u96 96),(R Z4941 u78 78),(R (R Z808 u78 78) u96 96),(R (R Z808 u78 78) u96 96)⟩,⟨Z1712,(R Z5632 u96 96),Z1712,Z1712⟩,⟨Z2507,Z6706,Z2507,Z2507⟩⟩,⟨⟨(R Z296 u69 69),Z3738,(R Z296 u69 69),(R Z296 u69 69)⟩,⟨(R u84 Z1007 84),(R Z5038 u78 78),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5785 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2764,(R Z6907 u28 28),Z2764,Z2764⟩⟩,⟨⟨Z461,(R (R Z4069 u78 78) u96 96),Z461,Z461⟩,⟨(R u71 Z1172 71),Z5307,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u57 Z2102 57),Z5958,(R u57 Z2102 57),(R u57 Z2102 57)⟩,⟨(R Z2926 u116 116),Z7201,(R Z2926 u116 116),(R Z2926 u116 116)⟩⟩,⟨⟨(R Z595 u108 108),(R Z4834 u96 96),(R Z595 u108 108),(R Z595 u108 108)⟩,⟨Z1381,(R Z5436 u96 96),Z1381,Z1381⟩,⟨Z2330,Z6326,Z2330,Z2330⟩,⟨(R (R Z3233 u61 61) u64 64),(R Z7481 u116 116),(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3563,(R Z7783 u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z856 65),(R Z4960 u78 78),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u100 Z1750 100),(R Z5648 u96 96),(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2570,(R Z6760 u108 108),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z331 71),Z3782,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1053,(R Z5054 u78 78),Z1053,Z1053⟩,⟨Z1976,Z5804,Z1976,Z1976⟩,⟨Z2825,(R Z6996 u28 28),Z2825,Z2825⟩⟩,⟨⟨Z493,Z4721,Z493,Z493⟩,⟨(R u84 Z1220 84),(R Z5345 u96 96),(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R (R Z2157 u46 46) u58 58),Z6026,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u121 Z2956 121),Z7266,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨(R u30 Z658 30),Z4868,(R u30 Z658 30),(R u30 Z658 30)⟩,⟨(R u84 Z1434 84),Z5478,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R Z2396 u78 78),(R Z6410 u28 28),(R Z2396 u78 78),(R Z2396 u78 78)⟩,⟨Z3339,(R (R Z7562 u108 108) u116 116),Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3635,(R Z7846 u116 116),(R u65 Z71 65)⟩,⟨(R u84 Z902 84),(R (R (R Z4990 u78 78) u96 96) u127 127),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u99 Z1808 99),Z5738,(R u99 Z1808 99),(R u99 Z1808 99)⟩,⟨(R Z2634 u35 35),Z6834,(R Z2634 u35 35),(R Z2634 u35 35)⟩⟩,⟨⟨(R u71 Z363 71),Z3824,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1088,(R Z5237 u96 96),Z1088,Z1088⟩,⟨(R u99 (R u71 Z2022 71) 99),Z5826,(R u99 (R u71 Z2022 71) 99),(R u99 (R u71 Z2022 71) 99)⟩,⟨Z2848,(R Z7049 u108 108),Z2848,Z2848⟩⟩,⟨⟨Z535,Z4768,Z535,Z535⟩,⟨(R u121 (R u93 Z1279 93) 121),Z5379,(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R Z2213 u35 35),(R Z6130 u28 28),(R Z2213 u35 35),(R Z2213 u35 35)⟩,⟨(R u57 Z3030 57),(R Z7357 u28 28),(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u7 Z725 7),Z4887,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R u62 (R u30 Z1518 30) 62),(R Z5507 u127 127),(R u62 (R u30 Z1518 30) 62),(R u62 (R u30 Z1518 30) 62)⟩,⟨Z2429,Z6502,Z2429,Z2429⟩,⟨Z3386,(R (R Z7628 u108 108) u116 116),Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z3707,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R Z942 u20 20),(R (R Z5020 u78 78) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1900,Z5768,Z1900,Z1900⟩,⟨(R (R Z2690 u20 20) u36 36),Z6884,(R (R Z2690 u20 20) u36 36),(R (R Z2690 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z422 65),Z3862,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u7 Z1135 7),(R Z5276 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u100 Z2067 100),Z5854,(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨Z2878,(R (R Z7135 u28 28) u116 116),Z2878,Z2878⟩⟩,⟨⟨Z561,Z4795,Z561,Z561⟩,⟨Z1341,Z5400,Z1341,Z1341⟩,⟨Z2252,(R Z6218 u108 108),Z2252,Z2252⟩,⟨(R (R (R Z3097 u28 28) u58 58) u64 64),Z7443,(R (R (R Z3097 u28 28) u58 58) u64 64),(R (R (R Z3097 u28 28) u58 58) u64 64)⟩⟩,⟨⟨Z769,(R Z4921 u78 78),Z769,Z769⟩,⟨(R u30 Z1608 30),(R Z5614 u96 96),(R u30 Z1608 30),(R u30 Z1608 30)⟩,⟨Z2472,Z6590,Z2472,Z2472⟩,⟨Z3437,(R Z7719 u108 108),Z3437,Z3437⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3506,(R (R Z7757 u28 28) u116 116),(R u1 Z17 1)⟩,⟨(R u1 Z814 1),(R Z4945 u78 78),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1731,(R Z5636 u96 96),Z1731,Z1731⟩,⟨(R u57 Z2524 57),(R Z6727 u108 108),(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z305 7),Z3754,(R u7 Z305 7),(R u7 Z305 7)⟩,⟨(R u84 Z1017 84),(R Z5042 u78 78),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1951,Z5789,Z1951,Z1951⟩,⟨(R Z2770 u125 125),(R Z6913 u108 108),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨Z470,(R Z4103 u78 78),Z470,Z470⟩,⟨Z1184,(R Z5314 u96 96),Z1184,Z1184⟩,⟨(R u121 Z2119 121),Z5974,(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R Z2930 u116 116),(R Z7217 u28 28),(R Z2930 u116 116),(R Z2930 u116 116)⟩⟩,⟨⟨Z599,Z4849,Z599,Z599⟩,⟨Z1387,(R Z5440 u96 96),Z1387,Z1387⟩,⟨Z2339,(R Z6342 u116 116),Z2339,Z2339⟩,⟨(R u126 Z3302 126),(R Z7485 u108 108),(R u126 Z3302 126),(R u126 Z3302 126)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3574,(R (R Z7792 u108 108) u116 116),(R u1 Z42 1)⟩,⟨(R Z885 u20 20),(R Z4964 u78 78),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u100 Z1754 100),(R (R Z5652 u96 96) u127 127),(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R Z2584 u58 58),Z6779,(R Z2584 u58 58),(R Z2584 u58 58)⟩⟩,⟨⟨(R u7 Z335 7),Z3789,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u93 Z1060 93),(R Z5195 u96 96),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u7 Z1987 7),Z5809,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2829,(R Z7005 u108 108),Z2829,Z2829⟩⟩,⟨⟨Z514,(R (R Z4738 u78 78) u96 96),Z514,Z514⟩,⟨(R Z1232 u96 96),(R Z5349 u96 96),(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2171,Z6046,Z2171,Z2171⟩,⟨(R u121 Z2963 121),(R Z7279 u108 108),(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u30 Z666 30),Z4872,(R u30 Z666 30),(R u30 Z666 30)⟩,⟨(R u93 Z1484 93),Z5488,(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2407,Z6430,Z2407,Z2407⟩,⟨Z3353,(R Z7574 u108 108),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z141,Z3663,(R Z7852 u116 116),Z141⟩,⟨(R u84 Z906 84),(R Z5007 u78 78),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u100 (R u99 Z1851 99) 100),Z5745,(R u100 (R u99 Z1851 99) 100),(R u100 (R u99 Z1851 99) 100)⟩,⟨Z2652,(R Z6843 u28 28),Z2652,Z2652⟩⟩,⟨⟨(R u71 Z367 71),Z3828,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1105,(R Z5241 u96 96),Z1105,Z1105⟩,⟨Z2038,(R Z5836 u127 127),Z2038,Z2038⟩,⟨Z2854,(R Z7078 u108 108),Z2854,Z2854⟩⟩,⟨⟨(R Z543 u67 67),Z4776,(R Z543 u67 67),(R Z543 u67 67)⟩,⟨Z1296,Z5383,Z1296,Z1296⟩,⟨Z2228,(R Z6154 u108 108),Z2228,Z2228⟩,⟨(R u57 Z3034 57),(R Z7388 u108 108),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z740 71),Z4891,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨Z1558,(R Z5602 u96 96),Z1558,Z1558⟩,⟨Z2438,Z6522,Z2438,Z2438⟩,⟨Z3413,(R (R Z7648 u28 28) u108 108),Z3413,Z3413⟩⟩⟩,⟨⟨⟨Z247,Z3715,Z247,Z247⟩,⟨(R u84 Z947 84),(R Z5024 u78 78),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1909,Z5772,Z1909,Z1909⟩,⟨Z2735,Z6888,Z2735,Z2735⟩⟩,⟨⟨(R u65 Z430 65),Z3868,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u7 Z1143 7),Z5281,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z5858,Z2072,Z2072⟩,⟨Z2897,(R Z7159 u108 108),Z2897,Z2897⟩⟩,⟨⟨(R Z572 u28 28),(R Z4800 u96 96),(R Z572 u28 28),(R Z572 u28 28)⟩,⟨(R Z1364 u28 28),Z5405,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨Z2261,Z6234,Z2261,Z2261⟩,⟨(R Z3120 u108 108),(R (R Z7449 u28 28) u108 108),(R Z3120 u108 108),(R Z3120 u108 108)⟩⟩,⟨⟨Z775,(R Z4927 u78 78),Z775,Z775⟩,⟨(R (R Z1631 u28 28) u64 64),(R Z5618 u96 96),(R (R Z1631 u28 28) u64 64),(R (R Z1631 u28 28) u64 64)⟩,⟨Z2482,(R Z6622 u116 116),Z2482,Z2482⟩,⟨Z3445,(R (R Z7728 u108 108) u116 116),Z3445,Z3445⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3522,(R Z7762 u28 28),(R u65 Z23 65)⟩,⟨(R u65 Z840 65),(R Z4949 u78 78),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R Z1736 u36 36),(R Z5640 u96 96),(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨(R u121 Z2542 121),Z6739,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u7 Z314 7),Z3759,(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R (R u84 Z1021 84) u116 116),(R (R Z5046 u78 78) u127 127),(R (R u84 Z1021 84) u116 116),(R (R u84 Z1021 84) u116 116)⟩,⟨Z1957,Z5794,Z1957,Z1957⟩,⟨(R u126 Z2806 126),(R Z6961 u28 28),(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z482,(R Z4441 u96 96),Z482,Z482⟩,⟨(R Z1203 u20 20),Z5322,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R u121 Z2126 121),(R Z5990 u28 28),(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨(R u57 Z2946 57),(R Z7248 u28 28),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R u93 Z637 93),Z4859,(R u93 Z637 93),(R u93 Z637 93)⟩,⟨Z1391,Z5464,Z1391,Z1391⟩,⟨(R Z2346 u125 125),(R Z6362 u28 28),(R Z2346 u125 125),(R Z2346 u125 125)⟩,⟨Z3319,(R Z7508 u108 108),Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3609,(R Z7814 u108 108),(R u65 Z62 65)⟩,⟨(R Z890 u20 20),(R (R Z4982 u78 78) u96 96),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨Z1758,Z5715,Z1758,Z1758⟩,⟨(R Z2607 u116 116),(R Z6789 u108 108),(R Z2607 u116 116),(R Z2607 u116 116)⟩⟩,⟨⟨(R u7 Z339 7),Z3801,(R u7 Z339 7),(R u7 Z339 7)⟩,⟨Z1076,Z5203,Z1076,Z1076⟩,⟨(R u71 Z2007 71),Z5814,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2834,Z7030,Z2834,Z2834⟩⟩,⟨⟨Z519,(R Z4743 u78 78),Z519,Z519⟩,⟨(R u57 Z1251 57),Z5364,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨(R Z2186 u108 108),Z6070,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨(R u126 (R u121 Z2997 121) 126),(R (R Z7288 u108 108) u116 116),(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z710 7),Z4876,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),Z5496,(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2412,Z6446,Z2412,Z2412⟩,⟨Z3372,(R Z7591 u28 28),Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R (R Z165 u20 20) u36 36),Z3674,(R (R Z165 u20 20) u36 36),(R (R Z165 u20 20) u36 36)⟩,⟨Z910,(R (R Z5011 u78 78) u127 127),Z910,Z910⟩,⟨Z1873,Z5754,Z1873,Z1873⟩,⟨(R u99 Z2658 99),(R Z6852 u108 108),(R u99 Z2658 99),(R u99 Z2658 99)⟩⟩,⟨⟨Z386,Z3835,Z386,Z386⟩,⟨Z1121,(R Z5245 u96 96),Z1121,Z1121⟩,⟨(R Z2053 u36 36),Z5841,(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨Z2863,(R Z7097 u28 28),Z2863,Z2863⟩⟩,⟨⟨Z547,Z4784,Z547,Z547⟩,⟨Z1317,Z5388,Z1317,Z1317⟩,⟨Z2234,Z6174,Z2234,Z2234⟩,⟨(R u121 Z3058 121),(R Z7409 u116 116),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z748 71),Z4895,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨Z1571,(R Z5606 u96 96),Z1571,Z1571⟩,⟨(R Z2450 u127 127),(R Z6538 u28 28),(R Z2450 u127 127),(R Z2450 u127 127)⟩,⟨Z3422,(R Z7678 u108 108),Z3422,Z3422⟩⟩⟩,⟨⟨⟨Z270,Z3725,Z270,Z270⟩,⟨Z961,(R (R Z5028 u78 78) u127 127),Z961,Z961⟩,⟨(R Z1920 u69 69),Z5776,(R Z1920 u69 69),(R Z1920 u69 69)⟩,⟨(R (R Z2744 u54 54) u61 61),Z6892,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z441,Z3882,Z441,Z441⟩,⟨(R u7 Z1149 7),Z5290,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2080,Z5864,Z2080,Z2080⟩,⟨(R (R Z2904 u54 54) u64 64),(R (R Z7168 u108 108) u116 116),(R (R Z2904 u54 54) u64 64),(R (R Z2904 u54 54) u64 64)⟩⟩,⟨⟨Z577,Z4809,Z577,Z577⟩,⟨Z1370,Z5410,Z1370,Z1370⟩,⟨(R Z2268 u36 36),(R Z6278 u108 108),(R Z2268 u36 36),(R Z2268 u36 36)⟩,⟨(R u126 Z3201 126),Z7456,(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z780,(R Z4931 u78 78),Z780,Z780⟩,⟨(R u65 Z1692 65),(R Z5622 u96 96),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2490,(R Z6674 u108 108),Z2490,Z2490⟩,⟨Z3470,(R Z7736 u28 28),Z3470,Z3470⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3491,(R Z7743 u28 28),(R u1 Z6 1)⟩,⟨(R (R Z805 u78 78) u96 96),(R (R Z4936 u78 78) u127 127),(R (R Z805 u78 78) u96 96),(R (R Z805 u78 78) u96 96)⟩,⟨(R u99 (R u65 Z1701 65) 99),(R Z5628 u96 96),(R u99 (R u65 Z1701 65) 99),(R u99 (R u65 Z1701 65) 99)⟩,⟨(R Z2503 u108 108),(R (R Z6694 u108 108) u116 116),(R Z2503 u108 108),(R Z2503 u108 108)⟩⟩,⟨⟨Z292,Z3733,Z292,Z292⟩,⟨(R u84 Z1001 84),(R Z5033 u78 78),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨Z1928,Z5781,Z1928,Z1928⟩,⟨Z2757,Z6898,Z2757,Z2757⟩⟩,⟨⟨Z456,(R Z3997 u96 96),Z456,Z456⟩,⟨(R u71 Z1167 71),Z5301,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u57 Z2093 57),(R Z5871 u127 127),(R u57 Z2093 57),(R u57 Z2093 57)⟩,⟨Z2920,Z7193,Z2920,Z2920⟩⟩,⟨⟨Z586,(R Z4831 u96 96),Z586,Z586⟩,⟨Z1376,(R Z5433 u96 96),Z1376,Z1376⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z6310 u28 28),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨(R u126 (R (R Z3210 u94 94) u125 125) 126),(R Z7475 u108 108),(R u126 (R (R Z3210 u94 94) u125 125) 126),(R u126 (R (R Z3210 u94 94) u125 125) 126)⟩⟩⟩,⟨⟨⟨Z35,Z3548,(R Z7767 u28 28),Z35⟩,⟨(R u65 Z851 65),(R Z4956 u78 78),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1743,(R Z5645 u96 96),Z1743,Z1743⟩,⟨(R u121 Z2551 121),Z6753,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z321 71),Z3776,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R Z1047 u29 29),(R Z5051 u78 78),(R Z1047 u29 29),(R Z1047 u29 29)⟩,⟨Z1973,Z5800,Z1973,Z1973⟩,⟨(R u126 Z2815 126),Z6991,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z490,(R Z4461 u96 96),Z490,Z490⟩,⟨(R u84 Z1209 84),(R Z5342 u96 96),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2140,(R Z6014 u108 108),Z2140,Z2140⟩,⟨(R u121 Z2952 121),(R Z7256 u28 28),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z654,Z4865,Z654,Z654⟩,⟨(R u84 Z1428 84),Z5475,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R u126 Z2386 126),(R Z6394 u116 116),(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3333,(R Z7553 u108 108),Z3333,Z3333⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3620,(R Z7843 u108 108),(R u65 Z68 65)⟩,⟨Z897,(R (R Z4987 u78 78) u96 96),Z897,Z897⟩,⟨(R u100 (R u99 Z1796 99) 100),Z5732,(R u100 (R u99 Z1796 99) 100),(R u100 (R u99 Z1796 99) 100)⟩,⟨Z2613,(R Z6804 u116 116),Z2613,Z2613⟩⟩,⟨⟨(R u7 Z344 7),Z3818,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1082,(R Z5209 u96 96),Z1082,Z1082⟩,⟨(R u71 Z2018 71),Z5820,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨Z2842,Z7038,Z2842,Z2842⟩⟩,⟨⟨Z529,(R Z4748 u78 78),Z529,Z529⟩,⟨(R u121 (R u93 Z1274 93) 121),Z5376,(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨Z2202,Z6114,Z2202,Z2202⟩,⟨(R u57 Z3021 57),(R Z7339 u108 108),(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u7 Z720 7),Z4884,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u62 (R u30 Z1513 30) 62),(R Z5502 u127 127),(R u62 (R u30 Z1513 30) 62),(R u62 (R u30 Z1513 30) 62)⟩,⟨Z2425,Z6490,Z2425,Z2425⟩,⟨Z3382,(R Z7596 u28 28),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3692,(R u100 Z185 100),(R u100 Z185 100)⟩,⟨(R Z938 u20 20),(R Z5017 u78 78),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1894,Z5759,Z1894,Z1894⟩,⟨Z2671,(R (R Z6879 u108 108) u116 116),Z2671,Z2671⟩⟩,⟨⟨(R u65 Z415 65),Z3859,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1128 u94 94),Z5273,(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2059,Z5850,Z2059,Z2059⟩,⟨(R Z2875 u127 127),(R Z7132 u28 28),(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z555,Z4792,Z555,Z555⟩,⟨Z1338,(R Z5396 u127 127),Z1338,Z1338⟩,⟨Z2246,Z6198,Z2246,Z2246⟩,⟨(R (R Z3092 u58 58) u64 64),Z7439,(R (R Z3092 u58 58) u64 64),(R (R Z3092 u58 58) u64 64)⟩⟩,⟨⟨Z764,(R Z4900 u127 127),Z764,Z764⟩,⟨(R u93 Z1590 93),(R Z5611 u96 96),(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2459,(R Z6566 u28 28),Z2459,Z2459⟩,⟨Z3430,(R Z7696 u28 28),Z3430,Z3430⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3501,(R Z7754 u28 28),(R u1 Z13 1)⟩,⟨(R Z809 u96 96),(R Z4942 u78 78),(R Z809 u96 96),(R Z809 u96 96)⟩,⟨Z1718,(R Z5633 u96 96),Z1718,Z1718⟩,⟨(R u57 Z2509 57),(R Z6710 u116 116),(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R (R Z297 u69 69) u78 78),Z3739,(R (R Z297 u69 69) u78 78),(R (R Z297 u69 69) u78 78)⟩,⟨(R u84 Z1008 84),(R Z5039 u78 78),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R (R Z1948 u46 46) u54 54),Z5786,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R Z2766 u125 125),Z6909,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z462,(R (R Z4071 u78 78) u96 96),Z462,Z462⟩,⟨(R u71 Z1174 71),Z5310,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2112 121),Z5962,(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R Z2927 u116 116),(R Z7205 u28 28),(R Z2927 u116 116),(R Z2927 u116 116)⟩⟩,⟨⟨(R Z596 u108 108),(R Z4835 u96 96),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1384,(R Z5437 u96 96),Z1384,Z1384⟩,⟨Z2332,Z6330,Z2332,Z2332⟩,⟨(R (R Z3234 u61 61) u64 64),Z7482,(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3564,(R Z7787 u108 108),(R u1 Z39 1)⟩,⟨Z859,(R Z4961 u78 78),Z859,Z859⟩,⟨(R u100 Z1751 100),(R (R Z5649 u96 96) u127 127),(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨Z2576,(R Z6762 u116 116),Z2576,Z2576⟩⟩,⟨⟨(R u71 Z332 71),Z3783,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R u93 Z1054 93),(R (R Z5055 u78 78) u127 127),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨Z1977,Z5805,Z1977,Z1977⟩,⟨Z2826,(R (R Z6997 u28 28) u108 108),Z2826,Z2826⟩⟩,⟨⟨Z496,(R Z4734 u78 78),Z496,Z496⟩,⟨(R u84 Z1221 84),(R Z5346 u96 96),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R (R Z2159 u46 46) u58 58),Z6030,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u121 Z2957 121),Z7267,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u30 Z660 30),Z4869,(R u30 Z660 30),(R u30 Z660 30)⟩,⟨(R u84 Z1435 84),Z5479,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2401,Z6414,Z2401,Z2401⟩,⟨Z3341,(R Z7563 u108 108),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3637,(R (R Z7849 u108 108) u116 116),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z903 84),(R Z5003 u78 78),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u99 (R Z1817 u67 67) 99),Z5740,(R u99 (R Z1817 u67 67) 99),(R u99 (R Z1817 u67 67) 99)⟩,⟨Z2635,(R Z6835 u108 108),Z2635,Z2635⟩⟩,⟨⟨(R u71 Z364 71),Z3825,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u30 Z1090 30),(R Z5238 u96 96),(R u30 Z1090 30),(R u30 Z1090 30)⟩,⟨(R u71 Z2023 71),(R Z5827 u127 127),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨Z2849,(R Z7051 u116 116),Z2849,Z2849⟩⟩,⟨⟨Z538,(R Z4771 u96 96),Z538,Z538⟩,⟨(R u121 (R u93 Z1280 93) 121),Z5380,(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R Z2214 u35 35),Z6134,(R Z2214 u35 35),(R Z2214 u35 35)⟩,⟨(R u57 Z3031 57),(R (R Z7358 u28 28) u108 108),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z733 71),(R Z4888 u127 127),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u62 (R u30 Z1519 30) 62),(R Z5508 u127 127),(R u62 (R u30 Z1519 30) 62),(R u62 (R u30 Z1519 30) 62)⟩,⟨Z2431,Z6510,Z2431,Z2431⟩,⟨Z3388,(R Z7629 u108 108),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z3708,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨Z943,(R Z5021 u78 78),Z943,Z943⟩,⟨Z1902,Z5769,Z1902,Z1902⟩,⟨(R (R Z2691 u20 20) u36 36),Z6885,(R (R Z2691 u20 20) u36 36),(R (R Z2691 u20 20) u36 36)⟩⟩,⟨⟨(R u65 Z424 65),Z3863,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u7 Z1137 7),Z5278,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2068 100),Z5855,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨Z2884,Z7140,Z2884,Z2884⟩⟩,⟨⟨Z564,Z4796,Z564,Z564⟩,⟨Z1355,Z5401,Z1355,Z1355⟩,⟨Z2254,Z6222,Z2254,Z2254⟩,⟨Z3104,(R Z7444 u28 28),Z3104,Z3104⟩⟩,⟨⟨Z770,(R Z4922 u78 78),Z770,Z770⟩,⟨(R u30 Z1609 30),(R Z5615 u96 96),(R u30 Z1609 30),(R u30 Z1609 30)⟩,⟨(R (R Z2475 u46 46) u64 64),(R Z6594 u116 116),(R (R Z2475 u46 46) u64 64),(R (R Z2475 u46 46) u64 64)⟩,⟨Z3439,(R Z7723 u108 108),Z3439,Z3439⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3517,(R (R Z7759 u28 28) u108 108),(R u1 Z18 1)⟩,⟨(R u1 Z817 1),(R Z4946 u78 78),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1732,(R (R Z5637 u96 96) u127 127),Z1732,Z1732⟩,⟨(R u121 Z2535 121),Z6731,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z306 7),Z3756,(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R u84 Z1018 84) u116 116),(R Z5043 u78 78),(R (R u84 Z1018 84) u116 116),(R (R u84 Z1018 84) u116 116)⟩,⟨Z1952,Z5790,Z1952,Z1952⟩,⟨(R Z2771 u125 125),(R Z6928 u108 108),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z476,(R Z4107 u78 78),Z476,Z476⟩,⟨Z1191,Z5317,Z1191,Z1191⟩,⟨(R u121 Z2121 121),Z5978,(R u121 Z2121 121),(R u121 Z2121 121)⟩,⟨(R u57 Z2939 57),(R Z7234 u108 108),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨(R Z620 u29 29),Z4852,(R Z620 u29 29),(R Z620 u29 29)⟩,⟨Z1388,(R Z5441 u96 96),Z1388,Z1388⟩,⟨(R Z2342 u125 125),Z6346,(R Z2342 u125 125),(R Z2342 u125 125)⟩,⟨(R u126 Z3304 126),(R Z7486 u116 116),(R u126 Z3304 126),(R u126 Z3304 126)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3575,(R Z7793 u108 108),(R u1 Z43 1)⟩,⟨(R Z886 u20 20),(R (R Z4965 u78 78) u127 127),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨Z1755,Z5708,Z1755,Z1755⟩,⟨(R (R Z2585 u54 54) u58 58),Z6780,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨(R u7 Z336 7),Z3795,(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u93 Z1064 93),Z5198,(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u7 Z1992 7),(R Z5810 u127 127),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨Z2830,(R Z7012 u108 108),Z2830,Z2830⟩⟩,⟨⟨Z515,(R Z4740 u78 78),Z515,Z515⟩,⟨Z1235,(R Z5350 u96 96),Z1235,Z1235⟩,⟨Z2180,Z6050,Z2180,Z2180⟩,⟨(R (R u121 Z2964 121) u125 125),(R Z7283 u108 108),(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u30 Z669 30),Z4873,(R u30 Z669 30),(R u30 Z669 30)⟩,⟨(R u93 Z1485 93),Z5489,(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2408,(R Z6434 u108 108),Z2408,Z2408⟩,⟨Z3355,(R Z7578 u28 28),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3665,(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z907,(R Z5008 u78 78),Z907,Z907⟩,⟨(R u100 Z1857 100),Z5750,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u99 Z2655 99),(R (R Z6844 u28 28) u108 108),(R u99 Z2655 99),(R u99 Z2655 99)⟩⟩,⟨⟨(R u71 Z368 71),Z3829,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1108,(R Z5242 u96 96),Z1108,Z1108⟩,⟨Z2044,(R Z5837 u127 127),Z2044,Z2044⟩,⟨Z2855,(R Z7080 u116 116),Z2855,Z2855⟩⟩,⟨⟨(R Z544 u67 67),Z4777,(R Z544 u67 67),(R Z544 u67 67)⟩,⟨(R u30 Z1305 30),Z5384,(R u30 Z1305 30),(R u30 Z1305 30)⟩,⟨(R u99 Z2230 99),Z6158,(R u99 Z2230 99),(R u99 Z2230 99)⟩,⟨(R u121 Z3046 121),(R (R Z7393 u108 108) u116 116),(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z742 71),Z4892,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨Z1560,(R Z5603 u96 96),Z1560,Z1560⟩,⟨Z2440,(R Z6526 u116 116),Z2440,Z2440⟩,⟨Z3415,(R Z7649 u28 28),Z3415,Z3415⟩⟩⟩,⟨⟨⟨Z267,Z3716,Z267,Z267⟩,⟨(R u84 Z948 84),(R Z5025 u78 78),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1911,(R Z5773 u127 127),Z1911,Z1911⟩,⟨(R (R Z2740 u54 54) u61 61),Z6889,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u65 Z431 65),Z3875,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u7 Z1145 7),Z5283,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2073 100),Z5860,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨(R (R Z2899 u54 54) u64 64),(R Z7163 u108 108),(R (R Z2899 u54 54) u64 64),(R (R Z2899 u54 54) u64 64)⟩⟩,⟨⟨Z573,Z4803,Z573,Z573⟩,⟨(R Z1365 u28 28),Z5406,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R Z2264 u36 36),Z6250,(R Z2264 u36 36),(R Z2264 u36 36)⟩,⟨(R (R Z3121 u108 108) u116 116),(R Z7450 u28 28),(R (R Z3121 u108 108) u116 116),(R (R Z3121 u108 108) u116 116)⟩⟩,⟨⟨Z776,(R Z4928 u78 78),Z776,Z776⟩,⟨Z1659,(R Z5619 u96 96),Z1659,Z1659⟩,⟨Z2484,Z6626,Z2484,Z2484⟩,⟨Z3446,(R Z7729 u108 108),Z3446,Z3446⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3524,(R (R Z7763 u28 28) u108 108),(R u65 Z31 65)⟩,⟨(R u65 Z843 65),(R Z4950 u78 78),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R Z1738 u36 36),(R Z5641 u96 96),(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨(R u121 Z2544 121),(R Z6744 u108 108),(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u7 Z315 7),Z3760,(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R u84 Z1022 84) u116 116),(R Z5047 u78 78),(R (R u84 Z1022 84) u116 116),(R (R u84 Z1022 84) u116 116)⟩,⟨Z1963,Z5796,Z1963,Z1963⟩,⟨(R u126 Z2807 126),(R Z6972 u28 28),(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z486,(R Z4443 u96 96),Z486,Z486⟩,⟨(R Z1204 u20 20),Z5324,(R Z1204 u20 20),(R Z1204 u20 20)⟩,⟨(R u121 Z2128 121),Z5994,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨(R u57 Z2947 57),(R Z7252 u28 28),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R u93 Z641 93),Z4861,(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1392,Z5466,Z1392,Z1392⟩,⟨(R Z2347 u125 125),Z6370,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3321,(R Z7518 u108 108),Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3610,(R Z7833 u108 108),(R u65 Z63 65)⟩,⟨(R u84 Z891 84),(R (R Z4983 u78 78) u96 96),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1763,Z5718,Z1763,Z1763⟩,⟨(R Z2608 u116 116),(R Z6791 u116 116),(R Z2608 u116 116),(R Z2608 u116 116)⟩⟩,⟨⟨(R u7 Z340 7),Z3803,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1077,Z5204,Z1077,Z1077⟩,⟨(R u99 (R u71 Z2010 71) 99),(R Z5815 u127 127),(R u99 (R u71 Z2010 71) 99),(R u99 (R u71 Z2010 71) 99)⟩,⟨Z2836,(R Z7031 u108 108),Z2836,Z2836⟩⟩,⟨⟨Z522,(R Z4744 u78 78),Z522,Z522⟩,⟨(R u121 Z1265 121),Z5368,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2187,(R Z6086 u108 108),Z2187,Z2187⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z7289 u108 108),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z713 7),Z4877,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),Z5497,(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2413,(R Z6454 u28 28),Z2413,Z2413⟩,⟨Z3373,(R Z7592 u28 28),Z3373,Z3373⟩⟩⟩,⟨⟨⟨(R (R Z166 u20 20) u36 36),Z3677,(R (R Z166 u20 20) u36 36),(R (R Z166 u20 20) u36 36)⟩,⟨Z915,(R Z5012 u78 78),Z915,Z915⟩,⟨Z1874,Z5755,Z1874,Z1874⟩,⟨(R u99 Z2659 99),(R Z6854 u116 116),(R u99 Z2659 99),(R u99 Z2659 99)⟩⟩,⟨⟨Z387,Z3837,Z387,Z387⟩,⟨(R Z1123 u94 94),(R (R Z5246 u96 96) u127 127),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R Z2055 u36 36),(R Z5842 u127 127),(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨Z2864,Z7102,Z2864,Z2864⟩⟩,⟨⟨Z548,(R Z4786 u96 96),Z548,Z548⟩,⟨Z1322,(R Z5389 u127 127),Z1322,Z1322⟩,⟨(R u99 Z2235 99),Z6178,(R u99 Z2235 99),(R u99 Z2235 99)⟩,⟨(R u121 Z3059 121),(R Z7413 u28 28),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u71 Z749 71),Z4896,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨Z1572,(R (R Z5607 u96 96) u127 127),Z1572,Z1572⟩,⟨(R Z2451 u127 127),(R Z6550 u28 28),(R Z2451 u127 127),(R Z2451 u127 127)⟩,⟨Z3424,(R (R Z7683 u108 108) u116 116),Z3424,Z3424⟩⟩⟩,⟨⟨⟨Z271,Z3726,Z271,Z271⟩,⟨(R Z969 u67 67),(R Z5029 u78 78),(R Z969 u67 67),(R Z969 u67 67)⟩,⟨(R Z1921 u69 69),Z5777,(R Z1921 u69 69),(R Z1921 u69 69)⟩,⟨Z2748,Z6893,Z2748,Z2748⟩⟩,⟨⟨Z447,Z3883,Z447,Z447⟩,⟨(R u71 Z1158 71),Z5295,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,Z5866,Z2083,Z2083⟩,⟨Z2908,(R Z7169 u108 108),Z2908,Z2908⟩⟩,⟨⟨Z578,Z4811,Z578,Z578⟩,⟨Z1372,(R Z5411 u127 127),Z1372,Z1372⟩,⟨Z2295,(R Z6286 u116 116),Z2295,Z2295⟩,⟨(R u126 Z3202 126),(R Z7457 u108 108),(R u126 Z3202 126),(R u126 Z3202 126)⟩⟩,⟨⟨Z782,(R Z4932 u78 78),Z782,Z782⟩,⟨(R u65 Z1694 65),(R Z5623 u96 96),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2495,Z6678,Z2495,Z2495⟩,⟨Z3471,(R (R Z7737 u28 28) u108 108),Z3471,Z3471⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43450 ok43450)
