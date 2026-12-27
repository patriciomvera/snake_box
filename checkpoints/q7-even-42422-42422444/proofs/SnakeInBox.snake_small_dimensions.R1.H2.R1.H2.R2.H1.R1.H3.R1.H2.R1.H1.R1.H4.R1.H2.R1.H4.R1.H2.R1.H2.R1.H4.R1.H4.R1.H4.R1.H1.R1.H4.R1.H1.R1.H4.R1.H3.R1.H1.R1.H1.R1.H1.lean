import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1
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
private def s29481 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 1080958476085461003) (lf 936839987864404006) (lf 155653)) (node (lf 1400875) (lf 918820094346887196) (lf 1400875) (lf 1400875)) (node (lf 121509793800333) (lf 1053954471447314508) (lf 121509793800333) (lf 121509793800333)) (node (lf 679987) (lf 16443326538) (lf 679987) (lf 679987))) (node (node (lf 1155085) (lf 112159515197516) (lf 1155085) (lf 1155085)) (node (lf 3557187619) (lf 8855446056262632734764) (lf 3557187619) (lf 3557187619)) (node (lf 1531272257522516036) (lf 8634103170363527299168) (lf 1531272257522516036) (lf 1531272257522516036)) (node (lf 1040481) (lf 130851011411976) (lf 1040481) (lf 1040481))) (node (node (lf 99516339626131) (lf 131950456062064) (lf 99516339626131) (lf 99516339626131)) (node (lf 16711622837) (lf 9150666023434607001652) (lf 16711622837) (lf 16711622837)) (node (lf 6510338129) (lf 1130504670935449612) (lf 6510338129) (lf 6510338129)) (node (lf 3227961) (lf 8191183108030599725068) (lf 3227961) (lf 3227961))) (node (node (lf 4228112407) (lf 1117002668952191048) (lf 4228112407) (lf 4228112407)) (node (lf 117111478853827) (lf 9150611983537613340730) (lf 117111478853827) (lf 117111478853827)) (node (lf 1117024664420122824) (lf 134701180649508) (lf 1117024664420122824) (lf 1117024664420122824)) (node (lf 3506539) (lf 107762206408726) (lf 3506539) (lf 3506539)))) (node (node (node (lf 7158066364012550996100) (lf 1116991671687872523) (lf 101160975794224) (lf 7158066364012550996100)) (node (lf 8633913991695749628042) (lf 8855473069064303984668) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 14966989007) (lf 1008922873220038740) (lf 14966989007) (lf 14966989007)) (node (lf 1728691) (lf 5534653800828964536328) (lf 1728691) (lf 1728691))) (node (node (lf 7527046286980775231620) (lf 1117010364661170262) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 1387139475112869924) (lf 8855256909476329340980) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135254830145746) (lf 9150666049822886068324) (lf 135254830145746) (lf 135254830145746)) (node (lf 3293449) (lf 5682272791614206427148) (lf 3293449) (lf 3293449))) (node (node (lf 7822230220957683957892) (lf 85772108546076) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 105015911276699) (lf 8265096208204882935862) (lf 105015911276699) (lf 105015911276699)) (node (lf 15504007363) (lf 1103473178103300116) (lf 15504007363) (lf 15504007363)) (node (lf 3227973) (lf 675621313871790100) (lf 3227973) (lf 3227973))) (node (node (lf 3422871587) (lf 1117009266021957716) (lf 3422871587) (lf 3422871587)) (node (lf 8412670172895966150788) (lf 7896161336625625464904) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16175177963) (lf 1130507971215212582) (lf 16175177963) (lf 16175177963)) (node (lf 3187075) (lf 7010528444612839030810) (lf 3187075) (lf 3187075)))) (node (node (node (lf 11074117765) (lf 100064887291958) (lf 12348751928) (lf 11074117765)) (node (lf 1062944631225090188) (lf 8264961094718503436332) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 101553901350691461298454544) (lf 8412724221582542372950) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 7986667575) (lf 8781325793804024987656) (lf 7986667575) (lf 7986667575))) (node (node (lf 927837190414745734) (lf 1053965465221333003) (lf 927837190414745734) (lf 927837190414745734)) (node (lf 34638307581975) (lf 918833288486420532) (lf 34638307581975) (lf 34638307581975)) (node (lf 12691900407449987498068) (lf 1130488177992351752) (lf 12691900407449987498068) (lf 12691900407449987498068)) (node (lf 3195163) (lf 693631314334793740) (lf 3195163) (lf 3195163))) (node (node (lf 12416393367) (lf 1008905282778824756) (lf 12416393367) (lf 12416393367)) (node (lf 1564735) (lf 8855464076158700388406) (lf 1564735) (lf 1564735)) (node (lf 15369543845) (lf 137998642118676) (lf 15369543845) (lf 15369543845)) (node (lf 3375445) (lf 909808493555744788) (lf 3375445) (lf 3375445))) (node (node (lf 99517413499043) (lf 1080987066072694880) (lf 99517413499043) (lf 99517413499043)) (node (lf 58829979623499) (lf 8412724213885960978504) (lf 58829979623499) (lf 58829979623499)) (node (lf 69826572574799) (lf 1130517867088445482) (lf 69826572574799) (lf 69826572574799)) (node (lf 10201686106) (lf 122056126218266) (lf 10201686106) (lf 10201686106)))) (node (node (node (lf 1188989885118226438) (lf 1080973871060746312) (lf 999906875724726340) (lf 1188989885118226438)) (node (lf 12819226795) (lf 900814491930394668) (lf 12819226795) (lf 12819226795)) (node (lf 8855378520966094717072) (lf 1117015860944044122) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 2056429) (lf 9127198728) (lf 2056429) (lf 2056429))) (node (node (lf 3422773267) (lf 1117018061242564708) (lf 3422773267) (lf 3422773267)) (node (lf 66524279136309) (lf 8486511179185817124916) (lf 66524279136309) (lf 66524279136309)) (node (lf 53332690034775) (lf 1130517864806744072) (lf 53332690034775) (lf 53332690034775)) (node (lf 3457325) (lf 6789167508031340363788) (lf 3457325) (lf 3457325))) (node (node (lf 15944730714125) (lf 100065759707190) (lf 15944730714125) (lf 15944730714125)) (node (lf 13624713411) (lf 7822338323837052616762) (lf 13624713411) (lf 13624713411)) (node (lf 16712081639) (lf 1130494776270176282) (lf 16712081639) (lf 16712081639)) (node (lf 3318163) (lf 6272586621870053474326) (lf 3318163) (lf 3318163))) (node (node (lf 11745419427) (lf 7379472334386467536924) (lf 11745419427) (lf 11745419427)) (node (lf 42336231399437) (lf 1117002667207360584) (lf 42336231399437) (lf 42336231399437)) (node (lf 1080995317645164718) (lf 1103496270263746616) (lf 1080995317645164718) (lf 1080995317645164718)) (node (lf 1008892087766876188) (lf 8191237164420267802660) (lf 1008892087766876188) (lf 1008892087766876188))))) (node (node (node (node (lf 1138821) (lf 94567329153068) (lf 909820588183650346) (lf 1138821)) (node (lf 90068884478223274941366282) (lf 8855401011470265925660) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8707800064226900869260) (lf 8265105231896812109908) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007267) (lf 2007128) (lf 2007267) (lf 2007267))) (node (node (lf 81000834017446539126980612) (lf 1026937269984591883) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 12550840499) (lf 9150611975841031946284) (lf 12550840499) (lf 12550840499)) (node (lf 117112149942421) (lf 8855473106447699329120) (lf 117112149942421) (lf 117112149942421)) (node (lf 3162371) (lf 936823495189987336) (lf 3162371) (lf 3162371))) (node (node (lf 117108525703317) (lf 136347898544139) (lf 117108525703317) (lf 117108525703317)) (node (lf 1515673) (lf 8633913996089433210934) (lf 1515673) (lf 1515673)) (node (lf 15101305041) (lf 16845471756) (lf 15101305041) (lf 15101305041)) (node (lf 3359035) (lf 882782498684698636) (lf 3359035) (lf 3359035))) (node (node (lf 15100780697) (lf 1026932875427872844) (lf 15100780697) (lf 15100780697)) (node (lf 117111747322053) (lf 9150620990736868098106) (lf 117111747322053) (lf 117111747322053)) (node (lf 1630363545429098538) (lf 16443015204) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3482023) (lf 936831191771381782) (lf 3482023) (lf 3482023)))) (node (node (node (lf 2483101701) (lf 98965375664180) (lf 107758045659184) (lf 2483101701)) (node (lf 24741897609229) (lf 9150638988642703196188) (lf 24741897609229) (lf 24741897609229)) (node (lf 16040845519) (lf 8855473099850629562452) (lf 16040845519) (lf 16040845519)) (node (lf 2007253) (lf 6272523563778688778248) (lf 2007253) (lf 2007253))) (node (node (lf 647179) (lf 126450683035659) (lf 647179) (lf 647179)) (node (lf 99517816152213) (lf 9150422829054728552500) (lf 99517816152213) (lf 99517816152213)) (node (lf 135254830145686) (lf 9150639029324633423974) (lf 135254830145686) (lf 135254830145686)) (node (lf 3244301) (lf 82472767504396) (lf 3244301) (lf 3244301))) (node (node (lf 100615582834835) (lf 954857689203769388) (lf 100615582834835) (lf 100615582834835)) (node (lf 9224227824150619963546) (lf 8265105215404137693238) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 8634112179769926238370) (lf 134700106907668) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3195211) (lf 8781343814799604269076) (lf 3195211) (lf 3195211))) (node (node (lf 15235063971) (lf 1035945572240769110) (lf 15235063971) (lf 15235063971)) (node (lf 44535120437257) (lf 9150539933640156676168) (lf 44535120437257) (lf 44535120437257)) (node (lf 16175177957) (lf 134701315194918) (lf 16175177957) (lf 16175177957)) (node (lf 126452897726475) (lf 828746997589999642) (lf 126452897726475) (lf 126452897726475)))) (node (node (node (lf 13221798021) (lf 1035930175722176523) (lf 8191264197013148352568) (lf 13221798021)) (node (lf 1433647) (lf 9150404810258172526636) (lf 1433647) (lf 1433647)) (node (lf 123709085573321) (lf 9150593984532266614870) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781975) (lf 6272631650169745866760) (lf 16577781975) (lf 16577781975))) (node (node (lf 5435957261) (lf 1080987065200279648) (lf 5435957261) (lf 5435957261)) (node (lf 105015642841255) (lf 954862085505450036) (lf 105015642841255) (lf 105015642841255)) (node (lf 1558297154224275530) (lf 1103475376321282056) (lf 1558297154224275530) (lf 1558297154224275530)) (node (lf 3490077) (lf 7231862344203410636812) (lf 3490077) (lf 3490077))) (node (node (lf 1269787) (lf 1080962876816883764) (lf 1269787) (lf 1269787)) (node (lf 11732696719070832476190) (lf 1035927978309894198) (lf 11732696719070832476190) (lf 11732696719070832476190)) (node (lf 65428391780391) (lf 1130494776001740822) (lf 65428391780391) (lf 65428391780391)) (node (lf 3490133) (lf 7453313349478921994260) (lf 3490133) (lf 3490133))) (node (node (lf 11611185285) (lf 1080989265095950436) (lf 11611185285) (lf 11611185285)) (node (lf 113813212455107) (lf 1008916276150272072) (lf 113813212455107) (lf 113813212455107)) (node (lf 69826438291503) (lf 138001057775664) (lf 69826438291503) (lf 69826438291503)) (node (lf 131951596986480) (lf 7010528450110397169700) (lf 131951596986480) (lf 131951596986480)))) (node (node (node (lf 13490069641) (lf 112156226453515) (lf 13959364688) (lf 13490069641)) (node (lf 16040583343) (lf 9150539918246993887276) (lf 16040583343) (lf 16040583343)) (node (lf 1728595) (lf 125352782102618) (lf 1728595) (lf 1728595)) (node (lf 2007261) (lf 7674674271766769500168) (lf 2007261) (lf 2007261))) (node (node (lf 12013707411) (lf 1117019159478976523) (lf 12013707411) (lf 12013707411)) (node (lf 171531867463732) (lf 1008905281033994292) (lf 171531867463732) (lf 171531867463732)) (node (lf 69825364451415) (lf 1103464381473275916) (lf 69825364451415) (lf 69825364451415)) (node (lf 3211569) (lf 7453250294686092181516) (lf 3211569) (lf 3211569))) (node (node (lf 156132597465100) (lf 1026922979823222842) (lf 156132597465100) (lf 156132597465100)) (node (lf 15235375299) (lf 9150539925943575281722) (lf 15235375299) (lf 15235375299)) (node (lf 2040039) (lf 1103483074110750746) (lf 2040039) (lf 2040039)) (node (lf 3424613) (lf 90170020102166) (lf 3424613) (lf 3424613))) (node (node (lf 15503646887) (lf 9150395794262824747036) (lf 15503646887) (lf 15503646887)) (node (lf 1495239061920104460) (lf 963882478899740748) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 7584210993) (lf 1103503966845255736) (lf 7584210993) (lf 7584210993)) (node (lf 1116978477548142603) (lf 765703199339659302) (lf 1116978477548142603) (lf 1116978477548142603))))) (node (node (node (node (lf 1335431) (lf 954862082686615563) (lf 8781478934883053535274) (lf 1335431)) (node (lf 129204361732267) (lf 8486511165991677591580) (lf 129204361732267) (lf 129204361732267)) (node (lf 1695823) (lf 963886876946251860) (lf 1695823) (lf 1695823)) (node (lf 2023651) (lf 16846274670) (lf 2023651) (lf 2023651))) (node (node (lf 112711552868493) (lf 1080980468130512980) (lf 112711552868493) (lf 112711552868493)) (node (lf 12282388643) (lf 1035922480751755308) (lf 12282388643) (lf 12282388643)) (node (lf 1098995421161226388) (lf 9150639026026098540640) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 3252619) (lf 1071931485487562760) (lf 3252619) (lf 3252619))) (node (node (lf 99516339626117) (lf 819740904289386524) (lf 99516339626117) (lf 99516339626117)) (node (lf 1531963) (lf 7822320307239519846454) (lf 1531963) (lf 1531963)) (node (lf 7181475939) (lf 134699570364428) (lf 7181475939) (lf 7181475939)) (node (lf 3506491) (lf 9395961868) (lf 3506491) (lf 3506491))) (node (node (lf 15100747921) (lf 112160387612748) (lf 15100747921) (lf 15100747921)) (node (lf 125908377247941) (lf 1053944575842664506) (lf 125908377247941) (lf 125908377247941)) (node (lf 131407546245291) (lf 1130517866685792292) (lf 131407546245291) (lf 131407546245291)) (node (lf 3473779) (lf 738675004505620506) (lf 3473779) (lf 3473779)))) (node (node (node (lf 4630618117) (lf 100064886997046) (lf 855785090176237624) (lf 4630618117)) (node (lf 1351104630041640972) (lf 1116978477951549468) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 53331750395977) (lf 1053958869493825620) (lf 53331750395977) (lf 53331750395977)) (node (lf 8121147495) (lf 8190984947447971807240) (lf 8121147495) (lf 8121147495))) (node (node (lf 1187975) (lf 131950724382810) (lf 1187975) (lf 1187975)) (node (lf 9002857885867424759956) (lf 8633977045384704884788) (lf 9002857885867424759956) (lf 9002857885867424759956)) (node (lf 66526426882133) (lf 1117019159881777254) (lf 66526426882133) (lf 66526426882133)) (node (lf 3260687) (lf 6051225687487578062860) (lf 3260687) (lf 3260687))) (node (node (lf 819738705199775878) (lf 1080958478770372652) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12685107373) (lf 1008906378532306998) (lf 12685107373) (lf 12685107373)) (node (lf 1603336999258325028) (lf 1103486372243030036) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3440973) (lf 7453223277486374420500) (lf 3440973) (lf 3440973))) (node (node (lf 12013887651) (lf 117657945751638) (lf 12013887651) (lf 12013887651)) (node (lf 1477224663142137864) (lf 8634040106774604464200) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 15906676909) (lf 138000118186026) (lf 15906676909) (lf 15906676909)) (node (lf 100065759813686) (lf 7674674281662374150170) (lf 100065759813686) (lf 100065759813686)))) (node (node (node (lf 319495) (lf 1116994970222805003) (lf 1071957873766629432) (lf 319495)) (node (lf 7449485359) (lf 8633913990591875072044) (lf 7449485359) (lf 7449485359)) (node (lf 132506252353741) (lf 9150621006130030886998) (lf 132506252353741) (lf 132506252353741)) (node (lf 2039929) (lf 7674593206973476683784) (lf 2039929) (lf 2039929))) (node (node (lf 9731940489) (lf 123154363039840) (lf 9731940489) (lf 9731940489)) (node (lf 135802505322647) (lf 9150548929844295155764) (lf 135802505322647) (lf 135802505322647)) (node (lf 15101305045) (lf 1103483072902791176) (lf 15101305045) (lf 15101305045)) (node (lf 3227943) (lf 738667310608580620) (lf 3227943) (lf 3227943))) (node (node (lf 85232590957989897477251082) (lf 918834389742878774) (lf 85232590957989897477251082) (lf 85232590957989897477251082)) (node (lf 12819292335) (lf 9150666024534118629430) (lf 12819292335) (lf 12819292335)) (node (lf 16040911075) (lf 1130504671606538262) (lf 16040911075) (lf 16040911075)) (node (lf 3490135) (lf 855765298966937620) (lf 3490135) (lf 3490135))) (node (node (lf 15369281669) (lf 1117019161626607718) (lf 15369281669) (lf 15369281669)) (node (lf 927853687049044106) (lf 8634112164368642523208) (lf 927853687049044106) (lf 927853687049044106)) (node (lf 132507192090799) (lf 138002265882672) (lf 132507192090799) (lf 132507192090799)) (node (lf 136349643530360) (lf 855774093315014692) (lf 136349643530360) (lf 136349643530360)))) (node (node (node (lf 106507) (lf 1035940071326973963) (lf 130856782774366) (lf 106507)) (node (lf 1369155862660497452) (lf 9150548925446248644652) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 6107586627) (lf 126452293746778) (lf 6107586627) (lf 6107586627)) (node (lf 1810621) (lf 107761266884616) (lf 1810621) (lf 1810621))) (node (node (lf 12013756563) (lf 1080992562758418538) (lf 12013756563) (lf 12013756563)) (node (lf 1515703) (lf 1026919679543509044) (lf 1515703) (lf 1515703)) (node (lf 123160269340878) (lf 1130493675819008012) (lf 123160269340878) (lf 123160269340878)) (node (lf 3375413) (lf 9395634188) (lf 3375413) (lf 3375413))) (node (node (lf 10537312397) (lf 102264782962746) (lf 10537312397) (lf 10537312397)) (node (lf 46734412161093) (lf 1035930175722438714) (lf 46734412161093) (lf 46734412161093)) (node (lf 1974501) (lf 1130514567479771162) (lf 1974501) (lf 1974501)) (node (lf 3359079) (lf 7010528442413815775254) (lf 3359079) (lf 3359079))) (node (node (lf 1368229) (lf 819740902544556060) (lf 1368229) (lf 1368229)) (node (lf 121510062301387) (lf 8634085144969901506636) (lf 121510062301387) (lf 121510062301387)) (node (lf 16175194321) (lf 16845881406) (lf 16175194321) (lf 16175194321)) (node (lf 918828887084204043) (lf 828753596807315494) (lf 918828887084204043) (lf 918828887084204043))))) (node (node (node (node (lf 1597579) (lf 1035926877187244043) (lf 11409227818) (lf 1597579)) (node (lf 6862972516324592599178) (lf 8855464061865049227292) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 6375989323) (lf 8412724220483030745172) (lf 6375989323) (lf 6375989323)) (node (lf 2056403) (lf 1130534362313244752) (lf 2056403) (lf 2056403))) (node (node (lf 6346382602072256233604) (lf 1035945568885194763) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 6863008549520194945170) (lf 9150666019036560490540) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 52232775720983) (lf 1117015861346893920) (lf 52232775720983) (lf 52232775720983)) (node (lf 3178761) (lf 7231790286609372577804) (lf 3178761) (lf 3178761))) (node (node (lf 6641530511650192507012) (lf 1026906487148806172) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 1414164371814629402) (lf 9150485880549023481910) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 15772459235) (lf 1130485979774369812) (lf 15772459235) (lf 15772459235)) (node (lf 3277119) (lf 936825694213242892) (lf 3277119) (lf 3277119))) (node (node (lf 1335331) (lf 1026937273474383956) (lf 1335331) (lf 1335331)) (node (lf 8412670172896167502018) (lf 8265060189303468556360) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 9224444023324234498218) (lf 134701314867238) (lf 9224444023324234498218) (lf 9224444023324234498218)) (node (lf 3375481) (lf 6272640667264605274138) (lf 3375481) (lf 3375481)))) (node (node (node (lf 10000343173) (lf 1053942375476805643) (lf 7453367412465659838520) (lf 10000343173)) (node (lf 103915460010125) (lf 8486313016404165951532) (lf 103915460010125) (lf 103915460010125)) (node (lf 62128917192777) (lf 1008923970718351446) (lf 62128917192777) (lf 62128917192777)) (node (lf 8523800663) (lf 6272568599774962565128) (lf 8523800663) (lf 8523800663))) (node (node (lf 1695883) (lf 1026943869403299936) (lf 1695883) (lf 1695883)) (node (lf 34638441930791) (lf 8265060178308352278580) (lf 34638441930791) (lf 34638441930791)) (node (lf 53332287332425) (lf 1117024657439916144) (lf 53332287332425) (lf 53332287332425)) (node (lf 3227927) (lf 6789095450437302304780) (lf 3227927) (lf 3227927))) (node (node (lf 963870385950048390) (lf 900818891721736244) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 1548445) (lf 8486511180285328752694) (lf 1548445) (lf 1548445)) (node (lf 15369789605) (lf 1130514567077117972) (lf 15369789605) (lf 15369789605)) (node (lf 3178833) (lf 6789167512429386874900) (lf 3178833) (lf 3178833))) (node (node (lf 55528894341157) (lf 10201579610) (lf 55528894341157) (lf 55528894341157)) (node (lf 13490495625) (lf 1008916274136957000) (lf 13490495625) (lf 13490495625)) (node (lf 62129856929895) (lf 16443064362) (lf 62129856929895) (lf 62129856929895)) (node (lf 116558434197588) (lf 855768597501820954) (lf 116558434197588) (lf 116558434197588)))) (node (node (node (lf 1122313) (lf 1026930672914726923) (lf 114362363281476) (lf 1122313)) (node (lf 4228243495) (lf 7896107278036934131756) (lf 4228243495) (lf 4228243495)) (node (lf 123709085524113) (lf 1117010363788755030) (lf 123709085524113) (lf 123709085524113)) (node (lf 1693419988264353848) (lf 93467615510536) (lf 1693419988264353848) (lf 1693419988264353848))) (node (node (lf 1712273) (lf 1053967664244621323) (lf 1712273) (lf 1712273)) (node (lf 9076626847213796245654) (lf 1080962874132348980) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 14832803997) (lf 16442785800) (lf 14832803997) (lf 14832803997)) (node (lf 3195179) (lf 7231871351402665394188) (lf 3195179) (lf 3195179))) (node (node (lf 102265051635850) (lf 1008906382290452534) (lf 102265051635850) (lf 102265051635850)) (node (lf 1548473) (lf 8265042167208377647162) (lf 1548473) (lf 1548473)) (node (lf 1108016365720846502) (lf 134700241453078) (lf 1108016365720846502) (lf 1108016365720846502)) (node (lf 3440987) (lf 882786896731209748) (lf 3440987) (lf 3440987))) (node (node (lf 1368103) (lf 128653062029418) (lf 1368103) (lf 1368103)) (node (lf 1053955576127045770) (lf 9150639012831959007304) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 1080995317913796814) (lf 138003608223792) (lf 1080995317913796814) (lf 1080995317913796814)) (node (lf 819740903416971292) (lf 7674674287159932289060) (lf 819740903416971292) (lf 819740903416971292)))) (node (node (node (lf 1155211) (lf 1080976070084001868) (lf 1155211) (lf 1155211)) (node (lf 1369155862660481040) (lf 1053936877918961708) (lf 1369155862660481040) (lf 1369155862660481040)) (node (lf 14430134467) (lf 1117024657037197402) (lf 14430134467) (lf 14430134467)) (node (lf 8523604031) (lf 111059801817096) (lf 8523604031) (lf 8523604031))) (node (node (lf 46731190509573) (lf 128651317035019) (lf 46731190509573) (lf 46731190509573)) (node (lf 16711622839) (lf 1035926878798266420) (lf 16711622839) (lf 16711622839)) (node (lf 14967029966) (lf 1130496974353940492) (lf 14967029966) (lf 14967029966)) (node (lf 3506485) (lf 7231952416195958210572) (lf 3506485) (lf 3506485))) (node (node (lf 8117414155484147122316) (lf 1008916277895102536) (lf 8117414155484147122316) (lf 8117414155484147122316)) (node (lf 55531042086981) (lf 8855446063959214129210) (lf 55531042086981) (lf 55531042086981)) (node (lf 16712081609) (lf 1130534358689366042) (lf 16712081609) (lf 16712081609)) (node (lf 3359083) (lf 828744800714293270) (lf 3359083) (lf 3359083))) (node (node (lf 1515685) (lf 8412616103305648078876) (lf 1515685) (lf 1515685)) (node (lf 121510062301381) (lf 9150611993433217990732) (lf 121510062301381) (lf 121510062301381)) (node (lf 974931) (lf 1130525565012131902) (lf 974931) (lf 974931)) (node (lf 1035922479140667403) (lf 107763280150566) (lf 1035922479140667403) (lf 1035922479140667403)))))) (node (node (node (node (node (lf 286725) (lf 1116987273641295883) (lf 999890383050309670) (lf 286725)) (node (lf 32438613270563) (lf 8855392004271011168284) (lf 32438613270563) (lf 32438613270563)) (node (lf 130305886822541) (lf 9150666036628746534988) (lf 130305886822541) (lf 130305886822541)) (node (lf 1666396739890462770) (lf 16845979722) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 42334217805837) (lf 116557561413716) (lf 42334217805837) (lf 42334217805837)) (node (lf 3557187603) (lf 9150593961442522431532) (lf 3557187603) (lf 3557187603)) (node (lf 1531272257522515988) (lf 8855464099248444571744) (lf 1531272257522515988) (lf 1531272257522515988)) (node (lf 991345) (lf 7674755336560062316552) (lf 991345) (lf 991345))) (node (node (lf 117108525670547) (lf 131949851967499) (lf 117108525670547) (lf 117108525670547)) (node (lf 12416622745) (lf 1080962875072053300) (lf 12416622745) (lf 12416622745)) (node (lf 6510288977) (lf 1103486371706159116) (lf 6510288977) (lf 6510288977)) (node (lf 3277113) (lf 8781478918390379118604) (lf 3277113) (lf 3277113))) (node (node (lf 6375596055) (lf 109961364357192) (lf 6375596055) (lf 6375596055)) (node (lf 117111747289283) (lf 1026922978078392378) (lf 117111747289283) (lf 117111747289283)) (node (lf 1925227) (lf 137999715532836) (lf 1925227) (lf 1925227)) (node (lf 3539307) (lf 882787996242837526) (lf 3539307) (lf 3539307)))) (node (node (node (lf 1089541) (lf 1116991672963498036) (lf 1071957873766367280) (lf 1089541)) (node (lf 1417261) (lf 9150620974244193681436) (lf 1417261) (lf 1417261)) (node (lf 16040730831) (lf 8855464092651374805076) (lf 16040730831) (lf 16040730831)) (node (lf 9224480056518695862450) (lf 5682227753418909384712) (lf 9224480056518695862450) (lf 9224480056518695862450))) (node (node (lf 139275) (lf 117657073336406) (lf 139275) (lf 139275)) (node (lf 1387139475112869908) (lf 9150404814656219037748) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 122060220809366) (lf 1080989263351119972) (lf 122060220809366) (lf 122060220809366)) (node (lf 3326217) (lf 6051207673089068548108) (lf 3326217) (lf 3326217))) (node (node (lf 7822230220957885309060) (lf 810742501127651372) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 105015911211163) (lf 8855392018564662329398) (lf 105015911211163) (lf 105015911211163)) (node (lf 15504007331) (lf 1130494775867523092) (lf 15504007331) (lf 15504007331)) (node (lf 3457353) (lf 693635709696950292) (lf 3457353) (lf 3457353))) (node (node (lf 11208532131) (lf 116558434123860) (lf 11208532131) (lf 11208532131)) (node (lf 8412670172896167501956) (lf 8265096218100487585864) (lf 8412670172896167501956) (lf 8412670172896167501956)) (node (lf 15906726117) (lf 16845684774) (lf 15906726117) (lf 15906726117)) (node (lf 3219847) (lf 7453250302382673575962) (lf 3219847) (lf 3219847)))) (node (node (node (lf 13221601413) (lf 954865384912748602) (lf 122058139484216) (lf 13221601413)) (node (lf 1062952877763674252) (lf 8412535047308448284716) (lf 1062952877763674252) (lf 1062952877763674252)) (node (lf 101553901350691461164236816) (lf 8486511197877514797142) (lf 101553901350691461164236816) (lf 101553901350691461164236816)) (node (lf 16712130791) (lf 6272586614173472079880) (lf 16712130791) (lf 16712130791))) (node (node (lf 1187857) (lf 1053965467436007520) (lf 1187857) (lf 1187857)) (node (lf 101717107957911) (lf 8265096207105371308084) (lf 101717107957911) (lf 101717107957911)) (node (lf 52232909905947) (lf 1103472077786349576) (lf 52232909905947) (lf 52232909905947)) (node (lf 3375389) (lf 8191048000041778364428) (lf 3375389) (lf 3375389))) (node (node (lf 10268876937) (lf 1026919681288339508) (lf 10268876937) (lf 10268876937)) (node (lf 34638576148527) (lf 9150611981338590085174) (lf 34638576148527) (lf 34638576148527)) (node (lf 9003074083391570215076) (lf 1130534358286712852) (lf 9003074083391570215076) (lf 9003074083391570215076)) (node (lf 3391829) (lf 81369766428692) (lf 3391829) (lf 3391829))) (node (node (lf 125905692565667) (lf 1117015863091724384) (lf 125905692565667) (lf 125905692565667)) (node (lf 50033081278531) (lf 8634085142770878251080) (lf 50033081278531) (lf 50033081278531)) (node (lf 69826438324327) (lf 1130525563669954602) (lf 69826438324327) (lf 69826438324327)) (node (lf 123155503964256) (lf 8191291202118238208026) (lf 123155503964256) (lf 123155503964256)))) (node (node (node (lf 10268778629) (lf 1117002668079775816) (lf 114362765934666) (lf 10268778629)) (node (lf 16040452267) (lf 7822338316140471222316) (lf 16040452267) (lf 16040452267)) (node (lf 8855446076609906966672) (lf 123153758814298) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 2056413) (lf 936823494652854280) (lf 2056413) (lf 2056413))) (node (node (lf 5570256915) (lf 125352782102539) (lf 5570256915) (lf 5570256915)) (node (lf 171527639580724) (lf 8634085131775761973300) (lf 171527639580724) (lf 171527639580724)) (node (lf 69825498701915) (lf 137997836812296) (lf 69825498701915) (lf 69825498701915)) (node (lf 3506477) (lf 7010528436916257636364) (lf 3506477) (lf 3506477))) (node (node (lf 1279038238836817932) (lf 954865385785163834) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161584323) (lf 9150503897146556252218) (lf 14161584323) (lf 14161584323)) (node (lf 16175128777) (lf 1130496975293464602) (lf 16175128777) (lf 16175128777)) (node (lf 3514795) (lf 8191048005539336503318) (lf 3514795) (lf 3514795))) (node (node (lf 12282290339) (lf 8486276978811053899804) (lf 12282290339) (lf 12282290339)) (node (lf 44535388872717) (lf 9150539935839179931724) (lf 44535388872717) (lf 44535388872717)) (node (lf 1076488969238724782) (lf 1130517868027969592) (lf 1076488969238724782) (lf 1076488969238724782)) (node (lf 1035913683047514123) (lf 8781532974780047196196) (lf 1035913683047514123) (lf 1035913683047514123))))) (node (node (node (node (lf 1204357) (lf 837768496066019380) (lf 93464394334250) (lf 1204357)) (node (lf 90068884532267570048622602) (lf 9150548916650155622428) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 8707854109071898132620) (lf 8634040113371674230868) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007251) (lf 16443490398) (lf 2007251) (lf 2007251))) (node (node (lf 81000834017453136398098442) (lf 1035944469373550603) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 12148170915) (lf 8634112148975479734316) (lf 12148170915) (lf 12148170915)) (node (lf 121510330671253) (lf 9150621011627589025888) (lf 121510330671253) (lf 121510330671253)) (node (lf 3187075) (lf 8191291192222633558024) (lf 3187075) (lf 3187075))) (node (node (lf 99516071190661) (lf 136348771008632) (lf 99516071190661) (lf 99516071190661)) (node (lf 2039993) (lf 8855274924974350483510) (lf 2039993) (lf 2039993)) (node (lf 123709958095056) (lf 1130514566540247052) (lf 123709958095056) (lf 123709958095056)) (node (lf 3391803) (lf 8781532961585907662860) (lf 3391803) (lf 3391803))) (node (node (lf 1286289) (lf 1053954473192144972) (lf 1286289) (lf 1286289)) (node (lf 112713432342661) (lf 1035930177333149754) (lf 112713432342661) (lf 112713432342661)) (node (lf 1630363545428901930) (lf 16845668388) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3359091) (lf 8191291199919214952470) (lf 3359091) (lf 3359091)))) (node (node (node (lf 4630585349) (lf 837769595577647158) (lf 720944) (lf 4630585349)) (node (lf 26941055082509) (lf 1053928083168247836) (lf 26941055082509) (lf 26941055082509)) (node (lf 1071978771065200842) (lf 9150621005030519259220) (lf 1071978771065200842) (lf 1071978771065200842)) (node (lf 2007221) (lf 630578717843881992) (lf 2007221) (lf 2007221))) (node (node (lf 647215) (lf 128649974726667) (lf 647215) (lf 647215)) (node (lf 103916265447573) (lf 837768495193604148) (lf 103916265447573) (lf 103916265447573)) (node (lf 1108007568553951382) (lf 1053968765098475622) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3162383) (lf 7674521151578461880332) (lf 3162383) (lf 3162383))) (node (node (lf 118207768879251) (lf 963864888458526764) (lf 118207768879251) (lf 118207768879251)) (node (lf 9224218816401005428890) (lf 8855401025763917086774) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1876069) (lf 137998641790996) (lf 1876069) (lf 1876069)) (node (lf 3244363) (lf 6272631656766815633428) (lf 3244363) (lf 3244363))) (node (node (lf 11476983971) (lf 1053959970750283862) (lf 11476983971) (lf 11476983971)) (node (lf 48933166948361) (lf 954873080621727816) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177933) (lf 1130525563401519142) (lf 16175177933) (lf 16175177933)) (node (lf 85772108652572) (lf 7231952423892539605018) (lf 85772108652572) (lf 85772108652572)))) (node (node (node (lf 7231862348606289805445) (lf 1053944576446644282) (lf 936849883469054008) (lf 7231862348606289805445)) (node (lf 3288719403) (lf 819749698637578284) (lf 3288719403) (lf 3288719403)) (node (lf 132506252353743) (lf 1008923972731666518) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577781943) (lf 738665108900970504) (lf 16577781943) (lf 16577781943))) (node (node (lf 3288473609) (lf 1117015861950873696) (lf 3288473609) (lf 3288473609)) (node (lf 105015642841239) (lf 963869282344288308) (lf 105015642841239) (lf 105015642841239)) (node (lf 1558297154224275482) (lf 1130496974085505032) (lf 1558297154224275482) (lf 1558297154224275482)) (node (lf 3522845) (lf 90169349013516) (lf 3522845) (lf 3522845))) (node (node (lf 50031738724379) (lf 1116991673835913268) (lf 50031738724379) (lf 50031738724379)) (node (lf 11732696719070564040734) (lf 8855491097756464660534) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 1612353545167495266) (lf 1130496975025029142) (lf 1612353545167495266) (lf 1612353545167495266)) (node (lf 3539285) (lf 7674674278363839266836) (lf 3539285) (lf 3539285))) (node (node (lf 15369347237) (lf 1117018062114979940) (lf 15369347237) (lf 15369347237)) (node (lf 129206509478091) (lf 8855464086054305038408) (lf 129206509478091) (lf 129206509478091)) (node (lf 110621361578709332567638062) (lf 138001460478000) (lf 110621361578709332567638062) (lf 110621361578709332567638062)) (node (lf 131951596797963) (lf 93469494558756) (lf 131951596797963) (lf 131951596797963)))) (node (node (node (lf 13490135177) (lf 112159514902604) (lf 122059750096976) (lf 13490135177)) (node (lf 1071961176664260774) (lf 954857687458938924) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 5839167571) (lf 1053968763756265562) (lf 5839167571) (lf 5839167571)) (node (lf 2007229) (lf 828737104132898824) (lf 2007229) (lf 2007229))) (node (node (lf 14161191059) (lf 1117019160754192486) (lf 14161191059) (lf 14161191059)) (node (lf 12416639157) (lf 8634103146174271488052) (lf 12416639157) (lf 12416639157)) (node (lf 69825364451407) (lf 1130485979237498892) (lf 69825364451407) (lf 69825364451407)) (node (lf 3244337) (lf 7674611223571009454092) (lf 3244337) (lf 3244337))) (node (node (lf 10537361557) (lf 1053944577587494970) (lf 10537361557) (lf 10537361557)) (node (lf 1017928978064244931) (lf 954865384040333370) (lf 1017928978064244931) (lf 1017928978064244931)) (node (lf 1892553) (lf 1130504671874973722) (lf 1892553) (lf 1892553)) (node (lf 3457381) (lf 91269531746326) (lf 3457381) (lf 3457381))) (node (node (lf 8486322024707295297670) (lf 810733703289798684) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1495237412451287052) (lf 1008918473160212556) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 62129856716849) (lf 1130525564609478712) (lf 62129856716849) (lf 62129856716849)) (node (lf 1116978478823964700) (lf 7010528451209908797478) (lf 1116978478823964700) (lf 1116978478823964700))))) (node (node (node (node (lf 1597575) (lf 98962086723595) (lf 7453340383171314171946) (lf 1597575)) (node (lf 102815948431523) (lf 8855446047466539712540) (lf 102815948431523) (lf 102815948431523)) (node (lf 5436465227) (lf 1008922871206723668) (lf 5436465227) (lf 5436465227)) (node (lf 2023635) (lf 1130517869235929162) (lf 2023635) (lf 2023635))) (node (node (lf 95118293049477) (lf 1117009263874179083) (lf 95118293049477) (lf 95118293049477)) (node (lf 12282388627) (lf 8855491092258906521644) (lf 12282388627) (lf 12282388627)) (node (lf 9003002017000365523092) (lf 1053965466563592288) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 3293443) (lf 8781650052977196253192) (lf 3293443) (lf 3293443))) (node (node (lf 117108525670533) (lf 837755302798901276) (lf 117108525670533) (lf 117108525670533)) (node (lf 34638576050203) (lf 7896107283534492270646) (lf 34638576050203) (lf 34638576050203)) (node (lf 6778806339) (lf 1130525561656688652) (lf 6778806339) (lf 6778806339)) (node (lf 3522875) (lf 122055186694156) (lf 3522875) (lf 3522875))) (node (node (lf 1843353) (lf 963886878691082324) (lf 1843353) (lf 1843353)) (node (lf 117111747289221) (lf 9150666026733141884986) (lf 117111747289221) (lf 117111747289221)) (node (lf 130307900137643) (lf 134701180977188) (lf 130307900137643) (lf 130307900137643)) (node (lf 3506547) (lf 6789140494130157486106) (lf 3506547) (lf 3506547)))) (node (node (node (lf 2483200005) (lf 1008906381149601846) (lf 8191210153817619808312) (lf 2483200005)) (node (lf 1351106279510409228) (lf 7379508371979579588652) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 62127843418185) (lf 9150666041026793046100) (lf 62127843418185) (lf 62127843418185)) (node (lf 8121147479) (lf 6789068426640514777096) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 136347495645195) (lf 1433745) (lf 1433745)) (node (lf 9002857884217955877012) (lf 9150485879449511854132) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 53332287348809) (lf 9150666053121420951658) (lf 53332287348809) (lf 53332287348809)) (node (lf 3293455) (lf 6125012663782550487052) (lf 3293455) (lf 3293455))) (node (node (lf 963853893275631750) (lf 1116987275789402156) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 12685107357) (lf 1053942375477100598) (lf 12685107357) (lf 12685107357)) (node (lf 1603336999258325028) (lf 1130507970007253012) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3457357) (lf 6789149498030877360148) (lf 3457357) (lf 3457357))) (node (node (lf 15235113123) (lf 123155503644762) (lf 15235113123) (lf 15235113123)) (node (lf 1477229061188648968) (lf 8855401035659521736776) (lf 1477229061188648968) (lf 1477229061188648968)) (node (lf 15906480301) (lf 1103483075184492586) (lf 15906480301) (lf 15906480301)) (node (lf 102264783069242) (lf 828746999737548826) (lf 102264783069242) (lf 102264783069242)))) (node (node (node (lf 1122439) (lf 1116994971498381370) (lf 107764890763326) (lf 1122439)) (node (lf 3154468903) (lf 9150422824656682041388) (lf 3154468903) (lf 3154468903)) (node (lf 123709085556881) (lf 1035945570495938646) (lf 123709085556881) (lf 123709085556881)) (node (lf 8121147481) (lf 747672310840082440) (lf 8121147481) (lf 8121147481))) (node (node (lf 1187981) (lf 123153758814219) (lf 1187981) (lf 1187981)) (node (lf 7010591510958326464662) (lf 963869284760207412) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 15101305037) (lf 1130504670667014152) (lf 15101305037) (lf 15101305037)) (node (lf 3260711) (lf 8191093036038052151308) (lf 3260711) (lf 3260711))) (node (node (lf 85232590957989897410068490) (lf 954863186761908278) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 105015844192430) (lf 1080963974583681078) (lf 105015844192430) (lf 105015844192430)) (node (lf 15504007335) (lf 16845553686) (lf 15504007335) (lf 15504007335)) (node (lf 3342681) (lf 107762072190996) (lf 3342681) (lf 3342681))) (node (node (lf 99517413499013) (lf 126454038773862) (lf 99517413499013) (lf 99517413499013)) (node (lf 8634004080183119200394) (lf 8855473093253559795784) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 132507192058031) (lf 134704133701680) (lf 132507192058031) (lf 132507192058031)) (node (lf 10201653374) (lf 11006246948) (lf 10201653374) (lf 10201653374)))) (node (node (node (lf 221195) (lf 1053954470104891403) (lf 8191291228506517274698) (lf 221195)) (node (lf 11216124826914795126800) (lf 963864886713696300) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14430150867) (lf 1080992560946430042) (lf 14430150867) (lf 14430150867)) (node (lf 1126034063100707004) (lf 7453367386077380771848) (lf 1126034063100707004) (lf 1126034063100707004))) (node (node (lf 14161240211) (lf 1117021358502264843) (lf 14161240211) (lf 14161240211)) (node (lf 12416639129) (lf 8634112153373526245428) (lf 12416639129) (lf 12416639129)) (node (lf 15034212566) (lf 1103473177566429196) (lf 15034212566) (lf 15034212566)) (node (lf 3391797) (lf 936825693676109836) (lf 3391797) (lf 3391797))) (node (node (lf 14832345237) (lf 918844285347528776) (lf 14832345237) (lf 14832345237)) (node (lf 55530505183301) (lf 1053944574500356154) (lf 55530505183301) (lf 55530505183301)) (node (lf 16711983305) (lf 1103496268250480666) (lf 16711983305) (lf 16711983305)) (node (lf 3408231) (lf 7453250300183650320406) (lf 3408231) (lf 3408231))) (node (node (lf 1515687) (lf 9150422815860589019164) (lf 1515687) (lf 1515687)) (node (lf 114912724082829) (lf 8855446073854818779212) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177937) (lf 1130514569895690302) (lf 16175177937) (lf 16175177937)) (node (lf 954857684640038923) (lf 855775194571587622) (lf 954857684640038923) (lf 954857684640038923))))) (node (node (node (node (lf 1335443) (lf 1053941275965161483) (lf 909820589123387434) (lf 1335443)) (node (lf 8633859947400709554314) (lf 9150611967044938924060) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 7449731147) (lf 8634085149367948017748) (lf 7449731147) (lf 7449731147)) (node (lf 2056371) (lf 138003608223832) (lf 2056371) (lf 2056371))) (node (node (lf 7526974222789667537028) (lf 1053959967663112203) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 1482805) (lf 1080958477025542188) (lf 1482805) (lf 1482805)) (node (lf 52232641470487) (lf 9150621013826612281444) (lf 52232641470487) (lf 52232641470487)) (node (lf 3211529) (lf 81373255860236) (lf 3211529) (lf 3211529))) (node (node (lf 7822122132367603810436) (lf 1035913686403563548) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 1414164371814563866) (lf 900819989488533558) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 15369789635) (lf 1103466581033435156) (lf 15369789635) (lf 15369789635)) (node (lf 3350935) (lf 999876089399148556) (lf 3350935) (lf 3350935))) (node (node (lf 2617548835) (lf 1035944472729141332) (lf 2617548835) (lf 2617548835)) (node (lf 7822338331541218279556) (lf 8855355999663247949896) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 9224444023324234301610) (lf 137999849750566) (lf 9224444023324234301610) (lf 9224444023324234301610)) (node (lf 3408249) (lf 8191102050933888303130) (lf 3408249) (lf 3408249)))) (node (node (node (lf 11074084997) (lf 1080963975456096310) (lf 7674728341350577111096) (lf 11074084997)) (node (lf 130303739076749) (lf 8633886968994110799916) (lf 130303739076749) (lf 130303739076749)) (node (lf 101553310987325458780586000) (lf 1053959967663145046) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 8523800631) (lf 82472499068936) (lf 8523800631) (lf 8523800631))) (node (node (lf 1433735) (lf 1026943867054456843) (lf 1433735) (lf 1433735)) (node (lf 34638441930775) (lf 8633995059783214399540) (lf 34638441930775) (lf 34638441930775)) (node (lf 66526963769429) (lf 1130480481410842632) (lf 66526963769429) (lf 66526963769429)) (node (lf 3277079) (lf 7010456379322219577356) (lf 3277079) (lf 3277079))) (node (node (lf 10268893333) (lf 954862087250280500) (lf 10268893333) (lf 10268893333)) (node (lf 12685058221) (lf 8855446061760190873654) (lf 12685058221) (lf 12685058221)) (node (lf 125909316706469) (lf 1103496267847827476) (lf 125909316706469) (lf 125909316706469)) (node (lf 3211601) (lf 7453250299084138692628) (lf 3211601) (lf 3211601))) (node (node (lf 11611185315) (lf 1026943870544150624) (lf 11611185315) (lf 11611185315)) (node (lf 14027399305) (lf 1080973869248626760) (lf 14027399305) (lf 14027399305)) (node (lf 69826572574827) (lf 16845717546) (lf 69826572574827) (lf 69826572574827)) (node (lf 116558433779723) (lf 882790195266093082) (lf 116558433779723) (lf 116558433779723)))) (node (node (node (lf 1188959098322862084) (lf 1035937874518523976) (lf 13154058308) (lf 1188959098322862084)) (node (lf 7449468967) (lf 8265042159511796252716) (lf 7449468967) (lf 7449468967)) (node (lf 132506252353681) (lf 1026943867054456922) (lf 132506252353681) (lf 132506252353681)) (node (lf 136905708437688) (lf 7674611221371986198536) (lf 136905708437688) (lf 136905708437688))) (node (node (lf 1204243) (lf 1080989262411497483) (lf 1204243) (lf 1204243)) (node (lf 9076653869361651826838) (lf 1116991671688183860) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14832738461) (lf 16845438984) (lf 14832738461) (lf 14832738461)) (node (lf 3244331) (lf 7674593209172499939340) (lf 3244331) (lf 3244331))) (node (node (lf 837755303000948874) (lf 1026920780799967286) (lf 837755303000948874) (lf 837755303000948874)) (node (lf 12752224440) (lf 8855337977568157040698) (lf 12752224440) (lf 12752224440)) (node (lf 16175128805) (lf 1130525562327777302) (lf 16175128805) (lf 16175128805)) (node (lf 3473755) (lf 9932832788) (lf 3473755) (lf 3473755))) (node (node (lf 10846928735012479320070) (lf 1117024659184746608) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 1679437) (lf 1053952272424058952) (lf 1679437) (lf 1679437)) (node (lf 1080995317913796782) (lf 16443179064) (lf 1080995317913796782) (lf 1080995317913796782)) (node (lf 837755301926486044) (lf 828752497295687716) (lf 837755301926486044) (lf 837755301926486044)))) (node (node (node (lf 1269899) (lf 1117004865827602443) (lf 1269899) (lf 1269899)) (node (lf 1466419) (lf 94566456442924) (lf 1466419) (lf 1466419)) (node (lf 14430134419) (lf 131949851967578) (lf 14430134419) (lf 14430134419)) (node (lf 69826438225983) (lf 114358336749576) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 46732801187861) (lf 128652189614186) (lf 46732801187861) (lf 46732801187861)) (node (lf 136901614297241) (lf 8855491096656953032756) (lf 136901614297241) (lf 136901614297241)) (node (lf 1843297) (lf 134699570036748) (lf 1843297) (lf 1843297)) (node (lf 3522869) (lf 7453313345080875483148) (lf 3522869) (lf 3522869))) (node (node (lf 2080595991) (lf 1026930676404617288) (lf 2080595991) (lf 2080595991)) (node (lf 97926090784102505085681668) (lf 9150593969139103825978) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 2040049) (lf 1130494776941264932) (lf 2040049) (lf 2040049)) (node (lf 3391851) (lf 855766398478565398) (lf 3391851) (lf 3391851))) (node (node (lf 1351817) (lf 9150485866255372320796) (lf 1351817) (lf 1351817)) (node (lf 130306155323589) (lf 1026932873683042380) (lf 130306155323589) (lf 130306155323589)) (node (lf 974899) (lf 1130534361105285182) (lf 974899) (lf 974899)) (node (lf 1035922481624170540) (lf 882796792335859750) (lf 1035922481624170540) (lf 1035922481624170540)))))) (node (node (node (node (node (lf 286739) (lf 1116987274916986924) (lf 855777391849898026) (lf 286739)) (node (lf 58827831877675) (lf 9150539909450900865052) (lf 58827831877675) (lf 58827831877675)) (node (lf 8707854109071898132676) (lf 1080976069211586636) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2023669) (lf 16443375696) (lf 2023669) (lf 2023669))) (node (node (lf 80999653353768227677749252) (lf 1008922871206674443) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3959873587) (lf 1008900882987483180) (lf 3959873587) (lf 3959873587)) (node (lf 1531270608053633044) (lf 9150612004428334268512) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 991329) (lf 909801897425715208) (lf 991329) (lf 991329))) (node (node (lf 117110136283283) (lf 131950724497520) (lf 117110136283283) (lf 117110136283283)) (node (lf 16711622837) (lf 1116991672091082804) (lf 16711622837) (lf 16711622837)) (node (lf 15101321437) (lf 1130507969470382092) (lf 15101321437) (lf 15101321437)) (node (lf 3309881) (lf 855760900920426508) (lf 3309881) (lf 3309881))) (node (node (lf 6375858207) (lf 954875281389813836) (lf 6375858207) (lf 6375858207)) (node (lf 125907840311491) (lf 8634112156672061128762) (lf 125907840311491) (lf 125907840311491)) (node (lf 61030076604459) (lf 1103483074781839396) (lf 61030076604459) (lf 61030076604459)) (node (lf 3162479) (lf 114359276273686) (lf 3162479) (lf 3162479)))) (node (node (node (lf 872488965) (lf 98965107228724) (lf 13153894448) (lf 872488965)) (node (lf 26941055131685) (lf 1035913684658733084) (lf 26941055131685) (lf 26941055131685)) (node (lf 14966972619) (lf 9150611997831264501844) (lf 14966972619) (lf 14966972619)) (node (lf 2040053) (lf 6051162634893771505672) (lf 2040053) (lf 2040053))) (node (node (lf 253969) (lf 123151745499147) (lf 253969) (lf 253969)) (node (lf 1387137825643986964) (lf 819754096684089396) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 1108007568553951382) (lf 1117018060370149476) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3178765) (lf 6272568601973985820684) (lf 3178765) (lf 3178765))) (node (node (lf 10256632915856606773254) (lf 819749700382408748) (lf 10256632915856606773254) (lf 10256632915856606773254)) (node (lf 9224227824150620029098) (lf 9150539923744552026166) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 15772442819) (lf 1103475377126588436) (lf 15772442819) (lf 15772442819)) (node (lf 3490121) (lf 6789095454835348815892) (lf 3490121) (lf 3490121))) (node (node (lf 11476967587) (lf 117657945456726) (lf 11476967587) (lf 11476967587)) (node (lf 1646665) (lf 8634031099575349706824) (lf 1646665) (lf 1646665)) (node (lf 15906726093) (lf 1130514568285077542) (lf 15906726093) (lf 15906726093)) (node (lf 3416479) (lf 765696604954247194) (lf 3416479) (lf 3416479)))) (node (node (node (lf 11074183301) (lf 102263910252602) (lf 130854232637496) (lf 11074183301)) (node (lf 8707709974640019669132) (lf 8633895976193365557292) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 123709085573325) (lf 8634085150467459645526) (lf 123709085573325) (lf 123709085573325)) (node (lf 16712130775) (lf 84671522357256) (lf 16712130775) (lf 16712130775))) (node (node (lf 1140957193) (lf 1080987064931844192) (lf 1140957193) (lf 1140957193)) (node (lf 105015777091751) (lf 8855392017465150701620) (lf 105015777091751) (lf 105015777091751)) (node (lf 52232909840411) (lf 1130493675550572552) (lf 52232909840411) (lf 52232909840411)) (node (lf 3440925) (lf 6789140486433576091660) (lf 3440925) (lf 3440925))) (node (node (lf 12416393365) (lf 1035926880543096884) (lf 12416393365) (lf 12416393365)) (node (lf 69823216705591) (lf 1026920779055136822) (lf 69823216705591) (lf 69823216705591)) (node (lf 1892455) (lf 1130488178931875862) (lf 1892455) (lf 1892455)) (node (lf 3424597) (lf 7231952420594004721684) (lf 3424597) (lf 3424597))) (node (node (lf 125906229436579) (lf 123155503890528) (lf 125906229436579) (lf 125906229436579)) (node (lf 99739700883462732043010058) (lf 8855446071655795523656) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 61030076833871) (lf 1130534359763107882) (lf 61030076833871) (lf 61030076833871)) (node (lf 123155503997024) (lf 6272640672762163413028) (lf 123155503997024) (lf 123155503997024)))) (node (node (node (lf 13490004101) (lf 109960223506504) (lf 13556711498) (lf 13490004101)) (node (lf 12819226791) (lf 918828890439909420) (lf 12819226791) (lf 12819226791)) (node (lf 8855446076609906933904) (lf 1080989262411497562) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 2056381) (lf 74772696662024) (lf 2056381) (lf 2056381))) (node (node (lf 10134659219) (lf 1053968763756265483) (lf 10134659219) (lf 10134659219)) (node (lf 1405189058262908980) (lf 8855446060660679245876) (lf 1405189058262908980) (lf 1405189058262908980)) (node (lf 69825498701911) (lf 1130525561388253192) (lf 69825498701911) (lf 69825498701911)) (node (lf 3522861) (lf 7231889365801174908940) (lf 3522861) (lf 3522861))) (node (node (lf 156132597514260) (lf 963872585039921210) (lf 156132597514260) (lf 156132597514260)) (node (lf 15235326147) (lf 8634031091878768312378) (lf 15235326147) (lf 15235326147)) (node (lf 1974503) (lf 134700509560858) (lf 1974503) (lf 1974503)) (node (lf 3375461) (lf 6272631657866327261206) (lf 3375461) (lf 3375461))) (node (node (lf 12282355879) (lf 774704906270769180) (lf 12282355879) (lf 12282355879)) (node (lf 1495239061920104516) (lf 954875279644983372) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1974385) (lf 134702523154488) (lf 1974385) (lf 1974385)) (node (lf 1053928084040663068) (lf 11006574628) (lf 1053928084040663068) (lf 1053928084040663068))))) (node (node (node (node (lf 1335429) (lf 918833285130780683) (lf 7010591503803715354666) (lf 1335429)) (node (lf 90068884532267569981440010) (lf 963856090620674076) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8707854107422429315212) (lf 8855401042256591503444) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 2007219) (lf 16846143582) (lf 2007219) (lf 2007219))) (node (node (lf 95117487743109) (lf 1053958868151468043) (lf 95117487743109) (lf 95117487743109)) (node (lf 12148170899) (lf 8855473077860397006892) (lf 12148170899) (lf 12148170899)) (node (lf 1098999269653364932) (lf 1035951068054077536) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 3195139) (lf 8781587002582412951560) (lf 3195139) (lf 3195139))) (node (node (lf 117108257235077) (lf 774704908015599644) (lf 117108257235077) (lf 117108257235077)) (node (lf 16711622809) (lf 9150422830154240180278) (lf 16711622809) (lf 16711622809)) (node (lf 1859683) (lf 1103496267310956556) (lf 1859683) (lf 1859683)) (node (lf 3440955) (lf 111060070252556) (lf 3440955) (lf 3440955))) (node (node (lf 1843357) (lf 1080976070956417100) (lf 1843357) (lf 1843357)) (node (lf 125908377215173) (lf 8855491099955487916090) (lf 125908377215173) (lf 125908377215173)) (node (lf 1630361895557480490) (lf 1130514568150859812) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3391859) (lf 999881586957287446) (lf 3391859) (lf 3391859)))) (node (node (node (lf 1409392645) (lf 954863185889493046) (lf 114355115524144) (lf 1409392645)) (node (lf 1351106279510458404) (lf 9150666010240467468316) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 1712209) (lf 1035944470984310868) (lf 1712209) (lf 1712209)) (node (lf 2023543) (lf 76974940848136) (lf 2023543) (lf 2023543))) (node (node (lf 81605370723245044590002182) (lf 128652189450330) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 101716973625493) (lf 7822320306140008218676) (lf 101716973625493) (lf 101716973625493)) (node (lf 53332287348821) (lf 9150666050922397696102) (lf 53332287348821) (lf 53332287348821)) (node (lf 3211535) (lf 675616915825278988) (lf 3211535) (lf 3211535))) (node (node (lf 118209782161559) (lf 1026915283241828396) (lf 118209782161559) (lf 118209782161559)) (node (lf 1548475) (lf 9150548930943806783542) (lf 1548475) (lf 1548475)) (node (lf 195719848542276) (lf 1103483073708097556) (lf 195719848542276) (lf 195719848542276)) (node (lf 3293515) (lf 738671705970737172) (lf 3293515) (lf 3293515))) (node (node (lf 12013854883) (lf 1080981568514555990) (lf 12013854883) (lf 12013854883)) (node (lf 48933703852041) (lf 963880277460566088) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 1130534359494672422) (lf 16175177901) (lf 16175177901)) (node (lf 94568201674796) (lf 101165404979226) (lf 94568201674796) (lf 94568201674796)))) (node (node (node (lf 73735) (lf 1053944576715079738) (lf 8191291218610912624696) (lf 73735)) (node (lf 3288719399) (lf 7379535393577343860780) (lf 3288719399) (lf 3288719399)) (node (lf 123709085556937) (lf 1026938371241181270) (lf 123709085556937) (lf 123709085556937)) (node (lf 16577650871) (lf 90169080578056) (lf 16577650871) (lf 16577650871))) (node (node (lf 5435957257) (lf 1117015860944044043) (lf 5435957257) (lf 5435957257)) (node (lf 105015642742935) (lf 8265105214304626065460) (lf 105015642742935) (lf 105015642742935)) (node (lf 1558297154224209946) (lf 134699301601288) (lf 1558297154224209946) (lf 1558297154224209946)) (node (lf 3162407) (lf 7453223273088327909388) (lf 3162407) (lf 3162407))) (node (node (lf 50031738740763) (lf 98966248079412) (lf 50031738740763) (lf 50031738740763)) (node (lf 12819325111) (lf 9150639002936354357302) (lf 12819325111) (lf 12819325111)) (node (lf 13208400242012121219110) (lf 134700241125398) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3359063) (lf 828743701202665492) (lf 3359063) (lf 3359063))) (node (node (lf 12148056197) (lf 125354527146084) (lf 12148056197) (lf 12148056197)) (node (lf 129206375243971) (lf 9150611991234194735176) (lf 129206375243971) (lf 129206375243971)) (node (lf 132507192090855) (lf 2007088) (lf 132507192090855) (lf 132507192090855)) (node (lf 131951597019248) (lf 7674611236765148987428) (lf 131951597019248) (lf 131951597019248)))) (node (node (node (lf 7379382255801213173892) (lf 1008918476045942860) (lf 14898937944) (lf 7379382255801213173892)) (node (lf 62125695672337) (lf 8265105209906579554348) (lf 62125695672337) (lf 62125695672337)) (node (lf 6107603027) (lf 1080990361923141722) (lf 6107603027) (lf 6107603027)) (node (lf 1941725) (lf 8191183105831576469512) (lf 1941725) (lf 1941725))) (node (node (lf 10403111059) (lf 126452293746699) (lf 10403111059) (lf 10403111059)) (node (lf 101717107974297) (lf 8855464075059188760628) (lf 101717107974297) (lf 101717107974297)) (node (lf 69825364451359) (lf 1130488178260787212) (lf 69825364451359) (lf 69825364451359)) (node (lf 3309873) (lf 765688908372852748) (lf 3309873) (lf 3309873))) (node (node (lf 10537361549) (lf 1080966175351767098) (lf 10537361549) (lf 10537361549)) (node (lf 1613893) (lf 8855401027962940342330) (lf 1613893) (lf 1613893)) (node (lf 16712081637) (lf 1130507970409906202) (lf 16712081637) (lf 16712081637)) (node (lf 3506533) (lf 747680007421476886) (lf 3506533) (lf 3506533))) (node (node (lf 12416508069) (lf 8855256896282189807644) (lf 12416508069) (lf 12416508069)) (node (lf 1495239061920055308) (lf 8412724216084984234060) (lf 1495239061920055308) (lf 1495239061920055308)) (node (lf 7583965233) (lf 1103512762938409016) (lf 7583965233) (lf 7583965233)) (node (lf 85771236130844) (lf 7453250308979743342630) (lf 85771236130844) (lf 85771236130844))))) (node (node (node (node (lf 1204363) (lf 1008905281906409524) (lf 107763548586026) (lf 1204363)) (node (lf 129204227498147) (lf 9150593952646429409308) (lf 129204227498147) (lf 129204227498147)) (node (lf 6376005711) (lf 1080980466318393428) (lf 6376005711) (lf 6376005711)) (node (lf 2023603) (lf 1130525565817438282) (lf 2023603) (lf 2023603))) (node (node (lf 112711552835717) (lf 1008923973335646294) (lf 112711552835717) (lf 112711552835717)) (node (lf 12550824099) (lf 9150638997438796218412) (lf 12550824099) (lf 12550824099)) (node (lf 1098999269653250196) (lf 9150666047623862812768) (lf 1098999269653250196) (lf 1098999269653250196)) (node (lf 3318163) (lf 5682263784414951669772) (lf 3318163) (lf 3318163))) (node (node (lf 117110136348821) (lf 900805697582202908) (lf 117110136348821) (lf 117110136348821)) (node (lf 32439015923739) (lf 900819987072614454) (lf 32439015923739) (lf 32439015923739)) (node (lf 7181492323) (lf 1130534357749841932) (lf 7181492323) (lf 7181492323)) (node (lf 3211583) (lf 8191264172823892541452) (lf 3211583) (lf 3211583))) (node (node (lf 1843345) (lf 116558433828948) (lf 1843345) (lf 1843345)) (node (lf 125907840311429) (lf 1080966173606936634) (lf 125907840311429) (lf 125907840311429)) (node (lf 131407411765419) (lf 1130534359360454692) (lf 131407411765419) (lf 131407411765419)) (node (lf 3539315) (lf 7453223280784909303834) (lf 3539315) (lf 3539315)))) (node (node (node (lf 4630814725) (lf 1008906381418037302) (lf 8781505964177399201848) (lf 4630814725)) (node (lf 95119232770189) (lf 8264952087519248678956) (lf 95119232770189) (lf 95119232770189)) (node (lf 44535388905489) (lf 1080980467258097748) (lf 44535388905489) (lf 44535388905489)) (node (lf 8121147447) (lf 81372987424776) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 136348770959450) (lf 1695889) (lf 1695889)) (node (lf 9002857885867424645268) (lf 900818889976905780) (lf 9002857885867424645268) (lf 9002857885867424645268)) (node (lf 66526963769431) (lf 1080992561886003306) (lf 66526963769431) (lf 66526963769431)) (node (lf 3162391) (lf 6272586616372495335436) (lf 3162391) (lf 3162391))) (node (node (lf 7896026202252887867526) (lf 94568201568300) (lf 7896026202252887867526) (lf 7896026202252887867526)) (node (lf 1548469) (lf 100064014581814) (lf 1548469) (lf 1548469)) (node (lf 195719848296484) (lf 16442884116) (lf 195719848296484) (lf 195719848296484)) (node (lf 3490125) (lf 91269397528596) (lf 3490125) (lf 3490125))) (node (node (lf 8338730055520019054755) (lf 128653061865562) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 12101460473106039078920) (lf 9150548940839411433544) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 8855504637150434525356) (lf 1130504672948715562) (lf 8855504637150434525356) (lf 8855504637150434525356)) (node (lf 109961364430920) (lf 8191183115727181119514) (lf 109961364430920) (lf 109961364430920)))) (node (node (node (lf 1237127) (lf 102263910547514) (lf 12751405118) (lf 1237127)) (node (lf 4228243499) (lf 837764097147093036) (lf 4228243499) (lf 4228243499)) (node (lf 132505178579089) (lf 9150639020528540401750) (lf 132505178579089) (lf 132505178579089)) (node (lf 8121147449) (lf 765686706665242632) (lf 8121147449) (lf 8121147449))) (node (node (lf 14026940557) (lf 123154631475296) (lf 14026940557) (lf 14026940557)) (node (lf 9076653869361651925158) (lf 1008905279020679220) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 15101304989) (lf 1103489669972656136) (lf 15101304989) (lf 15101304989)) (node (lf 3309863) (lf 8781388846397831544844) (lf 3309863) (lf 3309863))) (node (node (lf 102814874558611) (lf 963870386016665654) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564861) (lf 1116992771602710582) (lf 1564861) (lf 1564861)) (node (lf 16577847527) (lf 1130514567211335702) (lf 16577847527) (lf 16577847527)) (node (lf 3359067) (lf 7453367392674450538516) (lf 3359067) (lf 3359067))) (node (node (lf 125905692565637) (lf 1080992563630833770) (lf 125905692565637) (lf 125905692565637)) (node (lf 1053955576194228362) (lf 9150620998433449492552) (lf 1053955576194228362) (lf 1053955576194228362)) (node (lf 131407411994831) (lf 138002668585008) (lf 131407411994831) (lf 131407411994831)) (node (lf 10201579531) (lf 936838887815643172) (lf 10201579531) (lf 10201579531)))) (node (node (node (lf 352267) (lf 1053954472319729740) (lf 352267) (lf 352267)) (node (lf 11216124826914795126800) (lf 1008900880974168108) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 14295916739) (lf 1117021358502264922) (lf 14295916739) (lf 14295916739)) (node (lf 8523735135) (lf 882780299661443080) (lf 8523735135) (lf 8523735135))) (node (node (lf 7748434236364146507923) (lf 1117021359777448042) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16711622839) (lf 8855473082258443518004) (lf 16711622839) (lf 16711622839)) (node (lf 15034212558) (lf 1130494775330652172) (lf 15034212558) (lf 15034212558)) (node (lf 3424565) (lf 76971719917580) (lf 3424565) (lf 3424565))) (node (node (lf 12684861581) (lf 954873082366558280) (lf 12684861581) (lf 12684861581)) (node (lf 55531042054213) (lf 1080966172667232314) (lf 55531042054213) (lf 55531042054213)) (node (lf 2040037) (lf 1130517866014703642) (lf 2040037) (lf 2040037)) (node (lf 3424615) (lf 10066722838) (lf 3424615) (lf 3424615))) (node (node (lf 1368201) (lf 7527172387765978988572) (lf 1368201) (lf 1368201)) (node (lf 112713566560397) (lf 9150593979034708475980) (lf 112713566560397) (lf 112713566560397)) (node (lf 132507124990160) (lf 1103496270666399806) (lf 132507124990160) (lf 132507124990160)) (node (lf 1008900880973791243) (lf 8191210143922015158310) (lf 1008900880973791243) (lf 1008900880973791243))))) (node (node (node (node (lf 1597587) (lf 1080962874132037643) (lf 8191264189316566958122) (lf 1597587)) (node (lf 8633913991695816810634) (lf 1026906485403975708) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 7449862223) (lf 8855446078252865290324) (lf 7449862223) (lf 7449862223)) (node (lf 1859795) (lf 134706147213400) (lf 1859795) (lf 1859795))) (node (node (lf 7527046280383705464964) (lf 1053959969877868630) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 29140480991253) (lf 1116987274044571692) (lf 29140480991253) (lf 29140480991253)) (node (lf 12618104422856315822162) (lf 9150639028225121796196) (lf 12618104422856315822162) (lf 12618104422856315822162)) (node (lf 3227913) (lf 7453151215494289850380) (lf 3227913) (lf 3227913))) (node (node (lf 7822230220957885309074) (lf 1080949682677350428) (lf 7822230220957885309074) (lf 7822230220957885309074)) (node (lf 1414162721943142426) (lf 8265060179407863906358) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 15369789603) (lf 1130488178797658132) (lf 15369789603) (lf 15369789603)) (node (lf 3547567) (lf 6124994653782087483412) (lf 3547567) (lf 3547567))) (node (node (lf 2885984291) (lf 1053958871238656084) (lf 2885984291) (lf 2885984291)) (node (lf 8412634141899923931268) (lf 9150503904843137646664) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 9224435015574619766954) (lf 1130504672680280102) (lf 9224435015574619766954) (lf 9224435015574619766954)) (node (lf 3449251) (lf 765696602269892634) (lf 3449251) (lf 3449251)))) (node (node (node (lf 13221568645) (lf 1116992771199516683) (lf 882806687940509752) (lf 13221568645)) (node (lf 846771849111306380) (lf 9150395803058917769260) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 101553901283135817486237712) (lf 1080981565830021206) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 7986798679) (lf 7674521149379438624776) (lf 7986798679) (lf 7986798679))) (node (node (lf 1695879) (lf 1035951068658057312) (lf 1695879) (lf 1695879)) (node (lf 31339772698647) (lf 8855355988668131672116) (lf 31339772698647) (lf 31339772698647)) (node (lf 66526426865737) (lf 1103463281693196296) (lf 66526426865737) (lf 66526426865737)) (node (lf 3293463) (lf 7453178237092054122508) (lf 3293463) (lf 3293463))) (node (node (lf 84122774184073) (lf 963869286505037876) (lf 84122774184073) (lf 84122774184073)) (node (lf 12685058205) (lf 9150593966940080570422) (lf 12685058205) (lf 12685058205)) (node (lf 15906676933) (lf 1130517865612050452) (lf 15906676933) (lf 15906676933)) (node (lf 3244369) (lf 765693306419363860) (lf 3244369) (lf 3244369))) (node (node (lf 12148056227) (lf 1035951069798908000) (lf 12148056227) (lf 12148056227)) (node (lf 114362699776136) (lf 1117002666804461640) (lf 114362699776136) (lf 114362699776136)) (node (lf 69826572574823) (lf 1130514568553513002) (lf 69826572574823) (lf 69826572574823)) (node (lf 116558434230356) (lf 111061009776666) (lf 116558434230356) (lf 116558434230356)))) (node (node (node (lf 9740205138888510980100) (lf 1035937872303685643) (lf 122058944790596) (lf 9740205138888510980100)) (node (lf 7449600047) (lf 8486403088396713525292) (lf 7449600047) (lf 7449600047)) (node (lf 8855446076609906966728) (lf 1053965465221333082) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 2056427) (lf 765686709349597192) (lf 2056427) (lf 2056427))) (node (node (lf 1812111379) (lf 1080989264223535204) (lf 1812111379) (lf 1812111379)) (node (lf 9076653868811560468630) (lf 98964502954036) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1008927826794610844) (lf 1130514566271811592) (lf 1008927826794610844) (lf 1008927826794610844)) (node (lf 3375405) (lf 747674509863337996) (lf 3375405) (lf 3375405))) (node (node (lf 102264984453258) (lf 1053942378564239414) (lf 102264984453258) (lf 102264984453258)) (node (lf 1597507) (lf 9150485882748046737466) (lf 1597507) (lf 1597507)) (node (lf 16711999717) (lf 1130534358420930582) (lf 16711999717) (lf 16711999717)) (node (lf 3490139) (lf 7674755343157132083220) (lf 3490139) (lf 3490139))) (node (node (lf 10847144907794593103878) (lf 131951596912752) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 44535388921925) (lf 9150666034429723279432) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 16845832248) (lf 8855513644349823500462) (lf 8855513644349823500462)) (node (lf 918820095219302428) (lf 107763145932836) (lf 918820095219302428) (lf 918820095219302428)))) (node (node (node (lf 1400971) (lf 1117004867103031372) (lf 1400971) (lf 1400971)) (node (lf 3691421747) (lf 8412724198492798189612) (lf 3691421747) (lf 3691421747)) (node (lf 1744981) (lf 136347898544218) (lf 1744981) (lf 1744981)) (node (lf 1040505) (lf 9127526408) (lf 1040505) (lf 1040505))) (node (node (lf 99516071190675) (lf 1117024657037197323) (lf 99516071190675) (lf 99516071190675)) (node (lf 1515701) (lf 9150639001836842729524) (lf 1515701) (lf 1515701)) (node (lf 53332690018385) (lf 137998104920076) (lf 53332690018385) (lf 53332690018385)) (node (lf 3178809) (lf 7674674273965792755724) (lf 3178809) (lf 3178809))) (node (node (lf 4228112411) (lf 1053952274168889416) (lf 4228112411) (lf 4228112411)) (node (lf 97926681079912863791333380) (lf 1008908579568877626) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1974473) (lf 1103475378200330276) (lf 1974473) (lf 1974473)) (node (lf 3441003) (lf 8191210135125922136086) (lf 3441003) (lf 3441003))) (node (node (lf 1515657) (lf 900805695837372444) (lf 1515657) (lf 1515657)) (node (lf 114912724033677) (lf 1035940072937799756) (lf 114912724033677) (lf 114912724033677)) (node (lf 811091) (lf 16443277380) (lf 811091) (lf 811091)) (node (lf 1053936877918584843) (lf 114360350015526) (lf 1053936877918584843) (lf 1053936877918584843)))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 94566456066059) (lf 11408900138) (lf 77978150488493595035746308)) (node (lf 90067113590792198824411146) (lf 954848891365916700) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 8117504253868195217548) (lf 1117004866230616140) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2056437) (lf 16846028880) (lf 2056437) (lf 2056437))) (node (node (lf 81000833945388945089052676) (lf 1008922874092453972) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 12282405043) (lf 8855464070661142249516) (lf 12282405043) (lf 12282405043)) (node (lf 1531272257522401300) (lf 1026943868799320160) (lf 1531272257522401300) (lf 1531272257522401300)) (node (lf 925793) (lf 8191264170624869285896) (lf 925793) (lf 925793))) (node (node (lf 99516339658901) (lf 136348502573176) (lf 99516339658901) (lf 99516339658901)) (node (lf 136901614280857) (lf 8264979114614571089974) (lf 136901614280857) (lf 136901614280857)) (node (lf 15101321425) (lf 16442818572) (lf 15101321425) (lf 15101321425)) (node (lf 3326265) (lf 107761535320076) (lf 3326265) (lf 3326265))) (node (node (lf 1286297) (lf 1008918476918358092) (lf 1286297) (lf 1286297)) (node (lf 125908377182403) (lf 8855473085556978401338) (lf 125908377182403) (lf 125908377182403)) (node (lf 1630363545429098570) (lf 1103489671851704356) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3285391) (lf 10067050518) (lf 3285391) (lf 3285391)))) (node (node (node (lf 1409359877) (lf 98964502642699) (lf 936856480001851440) (lf 1409359877)) (node (lf 26941055131661) (lf 8855491083462813499420) (lf 26941055131661) (lf 26941055131661)) (node (lf 16040714443) (lf 1026937271729553492) (lf 16040714443) (lf 16040714443)) (node (lf 2007269) (lf 6124949611188743929864) (lf 2007269) (lf 2007269))) (node (node (lf 385035) (lf 123154631229530) (lf 385035) (lf 385035)) (node (lf 1387139475112755220) (lf 8855274923874838855732) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 135254360342678) (lf 8855491124144743727206) (lf 135254360342678) (lf 135254360342678)) (node (lf 3195149) (lf 675616913140924428) (lf 3195149) (lf 3195149))) (node (node (lf 10256777031044682629126) (lf 900814493675225132) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 9224227824150620029082) (lf 954863185017077814) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 15772442787) (lf 1130496974890811412) (lf 15772442787) (lf 15772442787)) (node (lf 3162443) (lf 693635712381304852) (lf 3162443) (lf 3162443))) (node (node (lf 12013838499) (lf 1008923974476496982) (lf 12013838499) (lf 12013838499)) (node (lf 48933703852101) (lf 8855392028460266979400) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726061) (lf 1103496269055787046) (lf 15906726061) (lf 15906726061)) (node (lf 3383707) (lf 8781415875692177211418) (lf 3383707) (lf 3383707)))) (node (node (node (lf 13221666949) (lf 1008908580441292858) (lf 7674755362948341383224) (lf 13221666949)) (node (lf 1062952877763625100) (lf 8855256905078282829868) (lf 1062952877763625100) (lf 1062952877763625100)) (node (lf 132505178595533) (lf 8855446079352376918102) (lf 132505178595533) (lf 132505178595533)) (node (lf 16712130743) (lf 693629115311538184) (lf 16712130743) (lf 16712130743))) (node (node (lf 3288473613) (lf 1080987063388209163) (lf 3288473613) (lf 3288473613)) (node (lf 105015777091735) (lf 9150539922645040398388) (lf 105015777091735) (lf 105015777091735)) (node (lf 50033349713947) (lf 1130494775062216712) (lf 50033349713947) (lf 50033349713947)) (node (lf 3473693) (lf 7010501415318493364236) (lf 3473693) (lf 3473693))) (node (node (lf 828746454143238280) (lf 1053941279052611636) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 69823216705567) (lf 8634112154473037873206) (lf 69823216705567) (lf 69823216705567)) (node (lf 61029808365607) (lf 1130493676490096662) (lf 61029808365607) (lf 61029808365607)) (node (lf 3473749) (lf 101165002326036) (lf 3473749) (lf 3473749))) (node (node (lf 12148121765) (lf 1035953268822163556) (lf 12148121765) (lf 12148121765)) (node (lf 99740291179273090748661770) (lf 9150593976835685220424) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 69826438324303) (lf 134702522892336) (lf 69826438324303) (lf 69826438324303)) (node (lf 126454038577163) (lf 91270471270436) (lf 126454038577163) (lf 126454038577163)))) (node (node (node (lf 10268844169) (lf 109959619084299) (lf 130855440597066) (lf 10268844169)) (node (lf 16040452263) (lf 8265096202707324796972) (lf 16040452263) (lf 16040452263)) (node (lf 8855446076609772716176) (lf 1117018059967332442) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 2007277) (lf 101164197019656) (lf 2007277) (lf 2007277))) (node (node (lf 10403094675) (lf 1080990361923141643) (lf 10403094675) (lf 10403094675)) (node (lf 171531867463734) (lf 9150593965840568942644) (lf 171531867463734) (lf 171531867463734)) (node (lf 52232909938767) (lf 1103512759717183496) (lf 52232909938767) (lf 52232909938767)) (node (lf 3178801) (lf 93467883945996) (lf 3178801) (lf 3178801))) (node (node (lf 1279038238836817932) (lf 102264782667834) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 14161633475) (lf 8855392020763685584954) (lf 14161633475) (lf 14161633475)) (node (lf 16711999689) (lf 137999044444186) (lf 16711999689) (lf 16711999689)) (node (lf 3391845) (lf 738672805482364950) (lf 3391845) (lf 3391845))) (node (node (lf 15503581351) (lf 8855247889082935050268) (lf 15503581351) (lf 15503581351)) (node (lf 12248998395249496195084) (lf 8265105227498765598796) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 7584211025) (lf 138001058037816) (lf 7584211025) (lf 7584211025)) (node (lf 1116978477548142599) (lf 122056797306916) (lf 1116978477548142599) (lf 1116978477548142599))))) (node (node (node (node (lf 1597573) (lf 918833289358835764) (lf 828755795830571050) (lf 1597573)) (node (lf 102816082665643) (lf 8412724189696705167388) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898083468) (lf 9150548947436481200212) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 2056439) (lf 16443621486) (lf 2056439) (lf 2056439))) (node (node (lf 95118293082253) (lf 1080980466318344203) (lf 95118293082253) (lf 95118293082253)) (node (lf 12550856883) (lf 9150620983040286703660) (lf 12550856883) (lf 12550856883)) (node (lf 1098999269653364884) (lf 8855491120846208843872) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 3219847) (lf 999873890375893000) (lf 3219847) (lf 3219847))) (node (node (lf 117110136316053) (lf 810733705034629148) (lf 117110136316053) (lf 117110136316053)) (node (lf 16711622809) (lf 837769594705231926) (lf 16711622809) (lf 16711622809)) (node (lf 6913040483) (lf 1130517865075179532) (lf 6913040483) (lf 6913040483)) (node (lf 3473723) (lf 114358605185036) (lf 3473723) (lf 3473723))) (node (node (lf 1253521) (lf 1117004867975446604) (lf 1253521) (lf 1253521)) (node (lf 117111478853765) (lf 9150639005135377612858) (lf 117111478853765) (lf 117111478853765)) (node (lf 13355938164155175485482) (lf 1103496268921569316) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3424627) (lf 6272631660065350516762) (lf 3424627) (lf 3424627)))) (node (node (node (lf 2483134469) (lf 963870385144250422) (lf 999913472794427440) (lf 2483134469)) (node (lf 1351106279510458380) (lf 1080949680932519964) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 62127843434569) (lf 9150639019429028773972) (lf 62127843434569) (lf 62127843434569)) (node (lf 8523817079) (lf 630578720528236552) (lf 8523817079) (lf 8523817079))) (node (node (lf 1187979) (lf 131948912263179) (lf 1187979) (lf 1187979)) (node (lf 9002857885867424759972) (lf 8265042163909842763828) (lf 9002857885867424759972) (lf 9002857885867424759972)) (node (lf 48934106603593) (lf 1080990362862747750) (lf 48934106603593) (lf 48934106603593)) (node (lf 3244303) (lf 8191029985643268849676) (lf 3244303) (lf 3244303))) (node (node (lf 118209782145171) (lf 1053936881006100524) (lf 118209782145171) (lf 118209782145171)) (node (lf 12685107381) (lf 963870384271835190) (lf 12685107381) (lf 12685107381)) (node (lf 195719848542244) (lf 1130504671472320532) (lf 195719848542244) (lf 195719848542244)) (node (lf 3375437) (lf 6789140490831622602772) (lf 3375437) (lf 3375437))) (node (node (lf 15235080355) (lf 1117010365533585494) (lf 15235080355) (lf 15235080355)) (node (lf 1477229061658452036) (lf 8265105225299742343240) (lf 1477229061658452036) (lf 1477229061658452036)) (node (lf 15906676941) (lf 134701583302698) (lf 15906676941) (lf 15906676941)) (node (lf 98966248185908) (lf 7453313352777456877594) (lf 98966248185908) (lf 98966248185908)))) (node (node (node (lf 188423) (lf 1080966174479351866) (lf 999900278654959672) (lf 188423)) (node (lf 4228259887) (lf 8486340038001930223660) (lf 4228259887) (lf 4228259887)) (node (lf 132505178579145) (lf 8855473100950141190230) (lf 132505178579145) (lf 132505178579145)) (node (lf 1117028512710705334) (lf 91268592222216) (lf 1117028512710705334) (lf 1117028512710705334))) (node (node (lf 5436219409) (lf 1117015862219309152) (lf 5436219409) (lf 5436219409)) (node (lf 135802505322663) (lf 8855401024664405458996) (lf 135802505322663) (lf 135802505322663)) (node (lf 1558295504352788506) (lf 137997836484616) (lf 1558295504352788506) (lf 1558295504352788506)) (node (lf 3211559) (lf 7674584201973245181964) (lf 3211559) (lf 3211559))) (node (node (lf 85232590831888008332066826) (lf 900819991233364022) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 12819325103) (lf 1053942376819408950) (lf 12819325103) (lf 12819325103)) (node (lf 1612353544697692198) (lf 137998776008726) (lf 1612353544697692198) (lf 1612353544697692198)) (node (lf 3408215) (lf 8781478922788425629716) (lf 3408215) (lf 3408215))) (node (node (lf 15369412773) (lf 1080990364607578214) (lf 15369412773) (lf 15369412773)) (node (lf 129206509461699) (lf 1026930674659786824) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192090831) (lf 2056240) (lf 132507192090831) (lf 132507192090831)) (node (lf 136349643497592) (lf 765702102512386084) (lf 136349643497592) (lf 136349643497592)))) (node (node (node (lf 1138699) (lf 1026932871938015243) (lf 15972810840) (lf 1138699)) (node (lf 1369121227842879504) (lf 8486466138791496826924) (lf 1369121227842879504) (lf 1369121227842879504)) (node (lf 6107619411) (lf 1117019159478976602) (lf 6107619411) (lf 6107619411)) (node (lf 1941693) (lf 104462731952136) (lf 1941693) (lf 1941693))) (node (node (lf 14161207443) (lf 1080992560946429963) (lf 14161207443) (lf 14161207443)) (node (lf 136901614297269) (lf 9150611980239078457396) (lf 136901614297269) (lf 136901614297269)) (node (lf 123710025162959) (lf 1103472078054785036) (lf 123710025162959) (lf 123710025162959)) (node (lf 3326257) (lf 855760899175481356) (lf 3326257) (lf 3326257))) (node (node (lf 14832345243) (lf 1116994972370796602) (lf 14832345243) (lf 14832345243)) (node (lf 55530236715075) (lf 963872583295090746) (lf 55530236715075) (lf 55530236715075)) (node (lf 16175112393) (lf 16845586458) (lf 16175112393) (lf 16175112393)) (node (lf 3539301) (lf 765694403246637078) (lf 3539301) (lf 3539301))) (node (node (lf 11208532105) (lf 9150404801462079504412) (lf 11208532105) (lf 11208532105)) (node (lf 114912724082885) (lf 8486511192379956658252) (lf 114912724082885) (lf 114912724082885)) (node (lf 16175194349) (lf 16443228222) (lf 16175194349) (lf 16175194349)) (node (lf 837764098019508268) (lf 101166210285606) (lf 837764098019508268) (lf 837764098019508268))))) (node (node (node (node (lf 1335435) (lf 1026919677798285323) (lf 8781532978078582079530) (lf 1335435)) (node (lf 129205167038635) (lf 1008892086894460956) (lf 129205167038635) (lf 129205167038635)) (node (lf 7449747535) (lf 116556688998484) (lf 7449747535) (lf 7449747535)) (node (lf 2056419) (lf 1130525566220091472) (lf 2056419) (lf 2056419))) (node (node (lf 112711552966797) (lf 1008923973604081750) (lf 112711552966797) (lf 112711552966797)) (node (lf 12550824083) (lf 1053936879261270060) (lf 12550824083) (lf 12550824083)) (node (lf 1761367) (lf 1080987064327864416) (lf 1761367) (lf 1761367)) (node (lf 3383707) (lf 6272559594774731063308) (lf 3383707) (lf 3383707))) (node (node (lf 117110136283269) (lf 954848893110747164) (lf 117110136283269) (lf 117110136283269)) (node (lf 1414164371814629418) (lf 8265042165009354391606) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 6913024067) (lf 1103464382010146836) (lf 6913024067) (lf 6913024067)) (node (lf 3244351) (lf 8781559983183671934988) (lf 3244351) (lf 3244351))) (node (node (lf 123155772539024) (lf 1008922874964869204) (lf 123155772539024) (lf 123155772539024)) (node (lf 125908377182341) (lf 1116994970625966138) (lf 125908377182341) (lf 125908377182341)) (node (lf 9224444023324234498250) (lf 1130496976098770982) (lf 9224444023324234498250) (lf 9224444023324234498250)) (node (lf 3252619) (lf 738675007189975066) (lf 3252619) (lf 3252619)))) (node (node (node (lf 9463472261) (lf 1053942377423388726) (lf 107764488110136) (lf 9463472261)) (node (lf 130303739125901) (lf 8412526040109193527340) (lf 130303739125901) (lf 130303739125901)) (node (lf 62128917192781) (lf 1117009264277127252) (lf 62128917192781) (lf 62128917192781)) (node (lf 8523800679) (lf 666607517547266056) (lf 8523800679) (lf 8523800679))) (node (node (lf 1433739) (lf 9329164378) (lf 1433739) (lf 1433739)) (node (lf 1499191) (lf 7822338320538517733428) (lf 1499191) (lf 1499191)) (node (lf 66526426882121) (lf 1117021358905032810) (lf 66526426882121) (lf 66526426882121)) (node (lf 3211543) (lf 693631311650439180) (lf 3211543) (lf 3211543))) (node (node (lf 963870386017198214) (lf 837768496938434612) (lf 963870386017198214) (lf 963870386017198214)) (node (lf 1548461) (lf 8412724203990356328502) (lf 1548461) (lf 1548461)) (node (lf 15369789637) (lf 16845537300) (lf 15369789637) (lf 15369789637)) (node (lf 3539277) (lf 747678907909849108) (lf 3539277) (lf 3539277))) (node (node (lf 1351717) (lf 136349643374682) (lf 1351717) (lf 1351717)) (node (lf 14027399365) (lf 963880279876485192) (lf 14027399365) (lf 14027399365)) (node (lf 1957999) (lf 1130507971483648042) (lf 1957999) (lf 1957999)) (node (lf 112160387719244) (lf 104463939911706) (lf 112160387719244) (lf 112160387719244)))) (node (node (node (lf 1368199) (lf 1008916276754251848) (lf 8191264200311683235902) (lf 1368199)) (node (lf 7449468971) (lf 7822320301741961707564) (lf 7449468971) (lf 7449468971)) (node (lf 132506252353737) (lf 1080981566769725526) (lf 132506252353737) (lf 132506252353737)) (node (lf 8120901689) (lf 7231889363602151653384) (lf 8120901689) (lf 8120901689))) (node (node (lf 1187977) (lf 1035953265466703883) (lf 1187977) (lf 1187977)) (node (lf 9076653869361651925142) (lf 1035926877187555380) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14832804045) (lf 1130511267736879112) (lf 14832804045) (lf 14832804045)) (node (lf 3162411) (lf 6272640659568023879692) (lf 3162411) (lf 3162411))) (node (node (lf 85772310036618) (lf 100065759412278) (lf 85772310036618) (lf 85772310036618)) (node (lf 1564857) (lf 900822186095870010) (lf 1564857) (lf 1564857)) (node (lf 16040911015) (lf 1130517865746268182) (lf 16040911015) (lf 16040911015)) (node (lf 3391835) (lf 7674728321559367811092) (lf 3391835) (lf 3391835))) (node (node (lf 8412526040113556504708) (lf 1117021360649863274) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1053954476615417994) (lf 1035937873914544200) (lf 1053954476615417994) (lf 1053954476615417994)) (node (lf 131407411994799) (lf 16442392624) (lf 131407411994799) (lf 131407411994799)) (node (lf 10201686142) (lf 90165859450916) (lf 10201686142) (lf 10201686142)))) (node (node (node (lf 614411) (lf 1080976068271767563) (lf 614411) (lf 614411)) (node (lf 1369155862660497424) (lf 1035922479141044268) (lf 1369155862660497424) (lf 1369155862660497424)) (node (lf 14295916691) (lf 128651317035098) (lf 14295916691) (lf 14295916691)) (node (lf 8523735103) (lf 8781532959386884407304) (lf 8523735103) (lf 8523735103))) (node (node (lf 1220629) (lf 128651921178730) (lf 1220629) (lf 1220629)) (node (lf 12416639129) (lf 9150620987438333214772) (lf 12416639129) (lf 12416639129)) (node (lf 123160269340878) (lf 1103475376589717516) (lf 123160269340878) (lf 123160269340878)) (node (lf 3473717) (lf 999876089398820876) (lf 3473717) (lf 3473717))) (node (node (lf 14832345229) (lf 963880281621315656) (lf 14832345229) (lf 14832345229)) (node (lf 55530236715013) (lf 102263037837370) (lf 55530236715013) (lf 55530236715013)) (node (lf 1876169) (lf 1130525562596212762) (lf 1876169) (lf 1876169)) (node (lf 3457383) (lf 101165136543766) (lf 3457383) (lf 3457383))) (node (node (lf 12416491657) (lf 7822320292945868685340) (lf 12416491657) (lf 12416491657)) (node (lf 121509793849485) (lf 1008918475173527628) (lf 121509793849485) (lf 121509793849485)) (node (lf 974947) (lf 1130517868430622782) (lf 974947) (lf 974947)) (node (lf 1008900883859898412) (lf 8781505954281794551846) (lf 1008900883859898412) (lf 1008900883859898412))))) (node (node (node (node (lf 1597603) (lf 1080962875944468532) (lf 12348489776) (lf 1597603)) (node (lf 8633913990596238000266) (lf 8634112140179386712092) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 14027448523) (lf 9150593983432754987092) (lf 14027448523) (lf 14027448523)) (node (lf 1859763) (lf 1130534363252768862) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980976582794) (lf 1117010363385823243) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 31339638464533) (lf 8264961099116549947444) (lf 31339638464533) (lf 31339638464533)) (node (lf 12618104422856248672278) (lf 1053967665586847844) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 3260681) (lf 7674512144379207122956) (lf 3260681) (lf 3260681))) (node (node (lf 7822230218758660702340) (lf 1116978479696379932) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911276715) (lf 918834387998048310) (lf 105015911276715) (lf 105015911276715)) (node (lf 15772475619) (lf 1103472078591655956) (lf 15772475619) (lf 15772475619)) (node (lf 3195205) (lf 82473304375316) (lf 3195205) (lf 3195205))) (node (node (lf 2886000675) (lf 1080980469002928212) (lf 2886000675) (lf 2886000675)) (node (lf 8412670170696942895236) (lf 918844283602698312) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 9224444022773874507946) (lf 1103486373450989606) (lf 9224444022773874507946) (lf 9224444022773874507946)) (node (lf 3473785) (lf 6789167515727921758234) (lf 3473785) (lf 3473785)))) (node (node (node (lf 10000375941) (lf 1116992772475125814) (lf 114361557975096) (lf 10000375941)) (node (lf 1062952877763674276) (lf 810742499382820908) (lf 1062952877763674276) (lf 1062952877763674276)) (node (lf 101553901350691461298487312) (lf 1117010363385856086) (lf 101553901350691461298487312) (lf 101553901350691461298487312)) (node (lf 7986798647) (lf 675614716802023432) (lf 7986798647) (lf 7986798647))) (node (node (lf 1695919) (lf 1035951066443415563) (lf 1695919) (lf 1695919)) (node (lf 34638307680295) (lf 9150503893848021368884) (lf 34638307680295) (lf 34638307680295)) (node (lf 66526963769417) (lf 1130484879457419272) (lf 66526963769417) (lf 66526963769417)) (node (lf 3162395) (lf 7674539165976971395084) (lf 3162395) (lf 3162395))) (node (node (lf 10268893321) (lf 98966247784500) (lf 10268893321) (lf 10268893321)) (node (lf 12684992669) (lf 1008906380545622070) (lf 12684992669) (lf 12684992669)) (node (lf 15906676901) (lf 134700107235348) (lf 15906676901) (lf 15906676901)) (node (lf 3342673) (lf 828743699055116308) (lf 3342673) (lf 3342673))) (node (node (lf 15369281699) (lf 1053965468308422752) (lf 15369281699) (lf 15369281699)) (node (lf 1663051) (lf 109959619231816) (lf 1663051) (lf 1663051)) (node (lf 62129856897071) (lf 1103496269324222506) (lf 62129856897071) (lf 62129856897071)) (node (lf 117657945825366) (lf 10335485978) (lf 117657945825366) (lf 117657945825366)))) (node (node (node (lf 9740205138888510980100) (lf 1080973870792310856) (lf 130855037943876) (lf 9740205138888510980100)) (node (lf 11745452199) (lf 9150485875051465343020) (lf 11745452199) (lf 11745452199)) (node (lf 8265082710607389065360) (lf 1080987063388209242) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2056379) (lf 882780298319101960) (lf 2056379) (lf 2056379))) (node (node (lf 1812127763) (lf 1117018059967332363) (lf 1812127763) (lf 1812127763)) (node (lf 1515577) (lf 8412724202890844700724) (lf 1515577) (lf 1515577)) (node (lf 1826911) (lf 1103496267042521096) (lf 1826911) (lf 1826911)) (node (lf 3440941) (lf 8191102043237306908684) (lf 3440941) (lf 3440941))) (node (node (lf 1286173) (lf 1116992773347541046) (lf 1286173) (lf 1286173)) (node (lf 5033730115) (lf 900822188511789114) (lf 5033730115) (lf 5033730115)) (node (lf 1892581) (lf 1130493676758532122) (lf 1892581) (lf 1892581)) (node (lf 3539291) (lf 999880487445659668) (lf 3539291) (lf 3539291))) (node (node (lf 10847144912193109417990) (lf 136349643423864) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 44535388921869) (lf 1080973870188331080) (lf 44535388921869) (lf 44535388921869)) (node (lf 1080995317913600174) (lf 1130514569493037112) (lf 1080995317913600174) (lf 1080995317913600174)) (node (lf 85771235835932) (lf 7674728330355460833316) (lf 85771235835932) (lf 85771235835932)))) (node (node (node (lf 1663115) (lf 112158642372619) (lf 1663115) (lf 1663115)) (node (lf 3959857203) (lf 8634085127377715462188) (lf 3959857203) (lf 3959857203)) (node (lf 48933972369477) (lf 8486529217773582450784) (lf 48933972369477) (lf 48933972369477)) (node (lf 1040497) (lf 122054918258696) (lf 1040497) (lf 1040497))) (node (node (lf 117108257235091) (lf 1117024658312331376) (lf 117108257235091) (lf 117108257235091)) (node (lf 12416622745) (lf 1053941277307781172) (lf 12416622745) (lf 12416622745)) (node (lf 6510338137) (lf 1103483073171226636) (lf 6510338137) (lf 6510338137)) (node (lf 3211577) (lf 828739303156154380) (lf 3211577) (lf 3211577))) (node (node (lf 6375596059) (lf 1080973871933161544) (lf 6375596059) (lf 6375596059)) (node (lf 112713432342723) (lf 8855464078357723643962) (lf 112713432342723) (lf 112713432342723)) (node (lf 2040009) (lf 1130496975964553252) (lf 2040009) (lf 2040009)) (node (lf 3457387) (lf 8781505945485701529622) (lf 3457387) (lf 3457387))) (node (node (lf 101166211170440) (lf 9150503880653881835548) (lf 101166211170440) (lf 101166211170440)) (node (lf 121510062301325) (lf 9150639015030982262860) (lf 121510062301325) (lf 121510062301325)) (node (lf 811059) (lf 16845930564) (lf 811059) (lf 811059)) (node (lf 1053936880133685292) (lf 11140792358) (lf 1053936880133685292) (lf 1053936880133685292)))))))
set_option maxRecDepth 524288 in
private def p29481 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x44620f7ce110cc6198432f865d04ca0b1489181ef22a20d4c16681e91b2233f46a7915b030644dc6ec8187031a423c27a8dd5084a3744205858507be262a6c8c0a504ae01d402b9163044e457c13786e70dd21a2c34786d70d4e364484780d9198a030489b816b083e057c0428003005a08242c28d389b2319842fa8a930bd6355c0bd81f11aea364489b815f22992a4e32e8a8d22c22a4a8b1c6610cba33ac0bd818319da344c89b908f030e17d468785eb139e27742e189d4a2a338440f782c52246099402b865f06a60b340f491511a12089c51c8411082e10748af80c101b2065427a8e16a2bf197440487ff0b861fea8a8c25700ea33f46a7915f211e375420b9150a2c3170c54d515f9a9e095c03a8dd9083a45468a8915d809e0094062914e947301d411380c7147107be1629123223a38446d88cf922be031c038825104ca197c8ae8353056e0b346a58a3922aa08ac66581ef1afd457e1629123223a33e46d882651c22198c330865f06a60b346a59159030644dc6e18187031a423c27a85f51b8210942f5840b1b7a0f7c4c6515d882e10746e0908f1b85455e06d80df220a358a8aac04f019602b435586af0d161a4434c86b922a7016c00081248d67033c20b86b284eb09d4056514d818e00bc6e4c08504de354635387a30dd134f603f841f018134ae35c86ed8f2e1aba162c1f105891ace05685eb04eb1acc13a86958d2a1bb2662ccc51aee060c6a24cc582f605fc6ad4a3984a2445c0278d52928f01cc03a8d628d6f033c0658ce0858b099403c914b00ae384433286610cbe186c30c8607047e45341a982b7058a0b3415780d30182450488980f5128e1adc51c8d2b053e36d46a88dc91ad6095c6624d2b8c36186407a8d2b1a3234741288cc582f6331251cc65d147e28ec0f485c314713316039841100f2186430b804f01be445c06780cb1a7a44b46f18cc519a534f603c86190c2e32fc69e8cc5806e107c04e90af07fa0daa35bcd5f22ae1ada4a3c6650cc208fc889807922ba45544a385f5088e02748a98d471abe037c6625153844a358c6a58db522a6349a8aed15722b208948adcd6702f6353a8accd6302f6352a8abcd4702f6357a4a3c6650cc208fc889861b0c0e0abc8aa89471abe1ade03986b6a2ab359c6c18d4f1b9234ac8a9c0df2259444e03c8171222544b6027829f05c6049435a86fc928f01e41128d631a9636d402780df128e02640118037225a332a4a3c65d02e2061c693829f128e25242dd894c8d6f10443328661047e01e430d86191b06351c6af8d7f009e037c662809d01320f6c0b880f5215e0d741e481251b1a1adc2c2868f0e520f1a662c04f004600dc8968cc48d6b1e8435a515183ea333a8a7c05b015a445688a8698a29b099432f81e306a5452e32f865d035608828a4c4a10265451e1268051222d44a689486cca28b05ec092514384ca0b628a0c16d226d44fe373826ea27b009c02d513b80b6009c6a151398f421b32891c6650cc2197c32e8243048e01f413081a50441387e70f8413224526d60c389b4a26f197c89ac07b02b1444630d860f00aa015c16c9110a2671a2c34c805aa2630394098512f8d761e1c369512d819644ae092805b0d6a44a63d08698a24f1e9c3c5511d8cbe197403e911ca24b0fcc1ea5123a11e3862856c07f2159448635e819f03b61a5436a477b8f4a1dea88fc6d5015a1a5435951198cbe446288ec2610439446e0cf81daa23303b40ae511784de02b437391158f421aaa889c03f0131444632f80bb06a5443e32f910d81660d4a885ca9d0cfe2a62884c6630c32181c1c6848ca20f073c86251058cbe440e03d815ca203052c6bc50ff8c520e2426b848ca1fb18a432d50fb825a0b6287cc14b02c91bce3d286f2a1eb18ac87a50f78c7a127287ac287056143ce323862505ea196a878c1a9004143be19981070c4a0a2418382b0a1db18a423984d90212123a875c46d09051e3e31290ea8eab1e3c30146c58d8a1d163ce87448d871d543d386c2a1d70c2c32d46978d2e1d5426450e989960c64873c75d0ec61c42872c74121c71e9c3aa50e18c061d643ce878e8e9b12743a087a70e99437e36286f58f3a1bd286ec46f0995436e00d801d0a51436619c8672a1af098410c50d584be086a233c4d70b5e0e44202445d88ba02d423350d3895e43462358480834f069c0d290baa19f0c9c85d90cd80fa0694130821aa19713440cb50c989a6065a863c2a901d20462862c62b05fa0cd415750c3827643060728118a17f09cc85ec6cd0f421b9a195c65f06620caa85dc65f065542e605a84f4a16f0cdc33950b5816a065a859c05301ae050c03650b1865e0a2415750af817202f401041a9834e06a431150ad884a0f62855c64509e542a621480c0a14f134c20550a5882610fa851c0d7027e065a850d08f2121427e09d909d81ca046a84dc4d3081d426628390978842119284ac65d0cbe2e42254c4a90c26128a849c5090ce5424666e84c519c9423603f83612119423e283842109e942361f7841f07a1422e26d833f0ce5422626d8672a10f06ac10c47678f4a1d9a842c6190c1616cc841c4d30ce54206310861305ee07a416c507f8782133a22cc44908b20302079c0f302ad41f623a8477004141ee0d5825f03d541e6270846f099141de2598431075d41d6219843917e9) (ReplayFast.packedGroup 6 0x2a2c2c28a39148a2a4e1128cf0951b00e485943bb83f601dc128856b0afa0eec52e85851afe33e46e0822b0d652a2e8ab8d7f225a349a1bfc61b0c32185c8a08037222645bc04e80f5030e0084036837f06d5297632e8b4f169616f45a346079c22106c03b82031b9e09440f7861b0c1e35242e28d970b0a0d5c16c910f046a02fc3038a5d151607ec6634a8b809e032c056911722ba1aac1118cf50d16444c34c913d1a4529760bd81831ac236ac51dc98b226d181e6ce8d970cca198432e861b0c0e08fc6bd81ff055e089451d829f125e050c69145c584c208d632f861b0c1e0d5c16c83528407373c0f78e110cc6198432f865d0c361864307860700aa080c03e8261043a088411a83532246003400d81bb01a20b1c86280c114ba04fc1dd83b90afa04cc24684a1023e10942028e031b1637747038dff1a6e17ac1ee829f1579080e0f782031b4517066a880888a931e8c3534203858a17041018d6f1b76251c708819f1b9e094470185490b8a082436b868b0dce09c413785eb018e381c8928d088b8b38446e7865f0b8a16e42e18a8d224a448c6848a7b14aa031c5454a8d9b9e198432f85f51c0e31ec5ca80cf151705348a345499c22373c12886610cbe08941138d8b1a1207ec89285f51c0e1adc20b85eb098e170c1028b94898f067c028865d18e62a2c345826d8dce09da105c2b72235080e1628d6f1c2236ec6e781ef04da0b144a385e90b0a19748b385490bd2161420d82510406082c34586e704e1082e35586d70412082c0ce814d1af602b40fd80cb198d080e2f485850836094432f865d044a35ec0fd8cc7019609dc373868b0f0a2a2c2e582030cfa2e342bd8b8e84db38446dd858508360efc16289470b82373c1288051033e0c5413684c715161a2c37385e904ed2a2e35586d7015a053410645478cfa2e3a263c65d18ee16f42a3426d84460b1432e80c3019e032c063826d1a12381c263854998ee151e639857b0cfa31d2263d0a122de0eec8a643158a8e15240cf858504a21994330865d04121b5c34586e704e216f454b8c77212a08fc0e584c7062a06dc64f8a778a5e29be30191270ec929768918055006e45b2510c07500a2067c8a8820913c71b3c376c7a30db1171e37686d08b830b147088dcf03de198430b860f0ab245d452e85c70b82278c2fa857b224a2884527c5851c05288632e8a6e8b8301d48b382510cba17ac5c2826d040a32ac6358e070b822884056814d09da423c6bb4a21a2ce1abc34886d122a2368a4f1c65f0cba446465345c794ba45d403a81ef22ce183c30b8559058a38446e782510cc2171c6b0819f22a21b34367868b0d1e1b9c36c82090b0a35c489285f51aea033c2f591688b8f19848ba89e314ba01d454681ef22ce183c30b85591c22373c52785f5151629dc8b58079058a094432f865d1442329c6368b87195e023c8a680970b8e1adc1ea80bf22c529de03a865f1c2645dc6d280cf0bd6451c636814d170d293e332866122ea08044f1823f14ba01d454681ef22ce183c30b8559058a38446e7825101aa44948bb8a77151636940cf91510d9e1a3c36c8209040e2a4c510914d149d2a4e2dd8c7103f6053466e80cb228d2a2e32e85850bd2329a53bc6650cc2080411f82510cba17942bd81fb149e1614537ccab0cfa32a2527cda519ba454406590be93c729748ba8075151a07bc30786170ab20b146e78e110cc2197c32e8a77149e2a2c5488a6f0b0a171c2fa80d5224a36946b8814d0296451c4f180cb229a428252eca8d1b9e38445498a5d082e10747038d0fa11e3832549c0550c32183c06180cf0196031c6878cbb211e04fc036800b229129768919175151a07bc30786170ab20b146e78e1114ba4592537c65d15162a442dd8a9294bb0d5c8b382c504a218643078607211e344c1138a771522297432d84a1151e29bc27484b71c35344e03a8cf519da344c8b99150a2eb07bc8ba8dbb046b197c32e807d04c2087411a9122a2eb2a3402a865f0cba36ec03e8261043a0884891800d22db03448b65171818e08ac139516f80f200dc04c4b858cbe19745c585bb1709288632f8c6d170e052c510514d80aa45348b6c13f00d945363328663006e00e40bc4a8da2de448c88e8dbb058a45bc891911d128e07bc30786170ab238446e7865d22ea45348b6917100fe107c1ea844f1a12089c5458a910b762a328a6c0cb018e453465d5175a2ca033c0638d0ea2df07bc30786170ab20b146e78e1122de08d44a3917522f21adc8b25179a2e2449620f9124a2e3094432e917722e2032c6608cdd2142161463551778836380a8b8d1670cbe19746d18d6f1c0645442c286d1170a31ac348814d22e145d60f782351b7545ce368817f0d2245c635780ac846b01e432f865d04c208741a98235058e07fa8b7c1ef0c1e185c2ac8e111b9e19841dd85f522d645ba8b1c2c50cbe0d4c15b82770dce1a2c35586cd015a077c8b1516f80d6273a8b6c3bb22cb459c30786170ab219842fa9164a2d717ac70351698cbe19746538b87040a09ca8b3c0511b45459603a82510cbe197470384170bd6329c6368b87040a09cc373868b0d561b34056915122c705346b05161a11e381a8afc1dd22b706641105151833e07728a6c0cf0776381a892c0790cba449288cc205170d364600d82209317063427a42c580f6)) (q (ReplayFast.packedGroup 6 0x251c41b823f1ac207dc0cf8cc10412032c1dd43158cca131c6b6892f06b60c2418a8d670a8e197412f82631ac235e402888f713b2093c32e8345068e19ec41c8d770d66423c6ba492f862a131c30d860f03ca0bc416a48f79af2359c330865d0cbe425433d8d77211e35d42fa85eb17190c56263854711ee0c546b048f789da19948a5883710970bc41ad48379ada199433086cd047e07b41ad46cd8cba197c4b58a50862b151c27684c70cca0d6c1788309062913b633286610cba01f403c82430ffd0c560288d67098e35b412785470cba212c18a8837169e20e4599892f0d9a1e84373826f0186033c0608d7509da423c6bc867b1aed0c5642584c71ada151c33286610cba197c1a282c1152e23dc18a484b898e35b42a386650cc2197432f8a5110962c2416083159a8a04c400d8221062924be028865d0cbe446c0ed915b1ac5131e2a3892f1ace26d46b0824d00a21b5c8918079014a33ac32e865f06ae4444069835301820adc21384231ae235d403b80cf098e09bc6b186eb04421e5c0cc86d103b526d636b912300f233ac8a589b4925f33ac33286610cba197c03d910502b2006c1109141030e090c497496b952e0d145224547969a25ac689865d0cbe4254185854699db1984653c4510be925ae111911d194e358c6b38225044e357c67680410cba197c42680d312d60262653c65d0cbe21340ac896b830e25aa5a6c2230c36183c5a6911d1a9235bc1628cf506fe0b646538db1045207c46c14d578d0632d26a8c1f105b135261ab8b4c9a8f09fc1504b4d969a372c5a68d6d0446348c6db82271a8d348e03d865d0cbe348a6a3d1411a09342e33e8afc99eb197c6758352969b088c332865d0cbe0d0467a8b4d056e0d1447d88f71a16358c10f801b035635841ad82c1061204c46a24d0b8cba23ec111865f058a342c691c21f00364412685cd4b05820aec6cb81f31b692d361a0866506b60bc432e8b4d169d33d667a8d0b03f20d04689c66506b5342e6af82251acd33d61a08cf5068a19941ad807b0cba197c1858cb702b20634680c685192533d61a0866506b60b1467a865d05e22d36185867d169933d630d860f0cba2d3c678c2f105ad33ae13480a4994f450467e437f858a186c307865f014a09a41ab835305b245040f8837e98eb0a141a2831898e3034c8894c6b8cba09a42118c3b8be2177a5c3cd630b0a35c25a3d091198113b62088427084610a42769117019e385c70984c51ae913b60a684ed1aed1b5e32f80a504d20d4c88e89b5014a09a415b8a790dae033c5498abd8846381a549c65d14412a2e21180c094f3092c1268d968daf09bc37587970da2459c36b8da294bb10a427a49b5814a09a432e865f06a607a416685db0be207d435b8d531b76092c02782690cba178c2148075136a060c7064a3b81a245ba51cc0e7220928862f185650bbd257602a895c936b19742ed85e30bca104413a495d858e04c21bfc37f152633e2384c07d04c2197c32e821d0446451a043c65d07aa181c1ed8025010d1b5e88d8dba8d1f02b4345c5c7223517163cb86d086ff08ac1138d7e84071e5c34e40a5814a07bc6d140a58d1e080c7088dcf03de186c307835705b208d405f8261014a354c6ee82bd1b760144128911b0d9a1a2c37386d7019e031c30340a583de080c1ab823504c202dc307861b05b2443c88880510d1e02947088dcf04a2199433086171aaa377c2e282bd033e076c366868b0dce1b5c06580c719ba342c0fd823f036a0dfa36bc2510cbe09bc13b82050b762c3a348c7a70e111a3e347820303de186c307835705b21a441308dba8d23197c1a945c58b8a36f2347c0a5040638446e7825103de197430d860f00ea0d5c16c910f046a02dc3488d551b4a377c027819f057a446c367868f0db208241118225044e363468580410132061c4ae469183de080c1ab8235017e02dc7088dcf0cba0f6400e91051b46183c30b85590cc21a442fa842d211e33143038e0d083a28e2348cd530c1e186c16c8a5d057a3772303c65d00fe0f5468483f31c0d02961ab80a4898f067c10483bb8dae1a2c89f431583f208fa052c6071c22106c1018dcf03de186c30782d9221e08d405b80bf04c20eec6a58585014a28e467591411a8a0c5411182251a8e010404c818d09ea356c26284c6862b161403b8251062a2882263c65d13690296708820303de08d413083bb1a96161405f8dcf0cba029489b9141031a448c67584f5044e356c54b84ed14f102960528e11040607bc11a82610776352c2c28607083601dc6e782510cc23514662908f0bea131c6ab43bb83de080c11a8261017e183c30d82d90c0e373c70886610cba0eec0bd81830d220af451d9159198a161484785f51aea17ac5a54a3b8cba44dc0c6818709ea370c2c2895c8d2335ac51d8dea877707bc101823504c2183c708841b1b9e197430c83bb1b6a161451c8d01228235ac348908f1bd613146f384a5093230ea348ce1103de080c11a82611b6a1614303841b00ee373c12886610bea378c06784c78bd6131a1ddc1ef040608d4130860f0c360b6430380511c22106c1df80771b9e094432e82bd22aa0eec66585851472446c5998cbb0da245043488cc10d5e428435b80ac877708d413080b70c1e186c16c910f2222106c1df86650cc2197430b81fb047e06d41bf83bb151a) (ReplayFast.packedGroup 6 0x105c4a38e1080bf01fc32e8011084a0f641b08dff09ea13ec1ea83db1b9e4584015804d0752017c34e87970e7a17b4221425d9c06004412e841322c1097612e83491a26380a1a4c0110692384451c86a71c0528e632e89468d4f00441a484f509f6097412a807302fa013405686ad0f461b6435587a10e720c4c32e8da3033e08341e08e110b8217642f290a522c117060268d48869310a4708425d82fa0044039865d0cbe097403f842507aa0f641ed801f06c20d246dd8d5f043e088c7088dcf1bfe105c01586070b8228e21a4c07f068201346dd86a71abe2ccc0568b4d1c210976008834904ba105c20d908f1c2509761a48dbb002205f4039825d009a2d340564b6f843e088c1374b4d80fa1aac3d086e70d32197432f8dcf1472088c10f81a5148a362a51cc25d04e617ac8b043498022384432e84290692251e1338946869313ac38c8348943f0b0435e47199c0636ec2098d451c0d13ae12782591b350d26214817d00e6013432e80ad0d5e1e5c3688dbb04d7022c1318a388117013432e865f1b4636ec03e826322bd0046706801109d635ec045826b03de37c2135c17f00e60c4c5b78255125e013405686b10f0e1c641a48e10811713ac008808b0d4a08041a0826a811713ac04586a5814a37c2045c4eb1af600441898e110cf6197c32e8b910c1e185c2ac8b8b0b722e5433085f5083e3672043cc3b07b100462758087002220dc0f78db68023021c6dd801104c237c2008cdbb09d638446bd80110116094412d8d9a8117197403f865f0442007c1eb83db07b2107c10e82230c1e185c2ac892f02fe01cc02680ad0d561e8435287391a3234241fa8097169a138c045843f1c0d022e32e85bb0b7a2e140a58a1e810f030c6bd807f0cba022c05f83d9003e092432f8dbb043e021c5b7c0cb019a33f48928dd4810f13ac307865d1af6185c2ac807f07b20d841ea892f02fe197c30c8e110cf62d34216808717222e2c2dc8b9508a22df427084a116dd021e039804d015a1aac3d086a500fe052c0434b4d8cc6198432e865f081e17d404b8b4d02962e445c585b917292d3632e8b4c811735ec008808b018720dc6dd401180fe197432f80c3019603140668d3304420044060841f1ba9022e27583411666183c32e8d7b0c2e156403f892f02fe01cc330865f1c2219ec6dd821d0442007c1ec83d7083e022c0a58b91171616e42fa8b949a330094044408b87b6088c02680ad0d561e84352860f0c2e1564330865d0116342404b85f5169b28bc51585b914492a4e2f58276869319ec1a446db84061b6a38bc277217a446a275c4eb1c191a3e68c85da89d72a4c1348df1169a2a4c1318267049202fc262817f0d1e01cc38b91251b7633f42f8804d09d6368a67ec0cb018a33f238bc26304ce092405f804d1b7a37446d280cb0be213ae0cf865d0bb215140ee8b090da213ac3cb871706912d365498267049202fc05b84c502fe01cc32e8d6d1b420f541ec83db06c22d342a285d90bca381c0bf8073009a033420a80ad1bfe1aac1d487a10e7210f25a6ce0702fe01cc02680cd082a2d346d14da1809a19747098dd11b4a033420a819f015a2c2435585450f4217643738d189b3b197403f83d90026197403f8d8d07a92a4e5498d7b898a380a6b6c4c51ad91a3e3478e0c9a33179413b468f9af634643474c3b80260302347c68f0846197461d468f9af61a3c68cc2691be11a3e3478a93884e2a4a347cd7b098a1a3c0a680730cbe34646f98e1304d20d4c20a82b7046a20dc6e88dbd1aff092c8aa468f9c1a35ec6f88c6b00aa35ec6f88269098a053403986630cc219746bf868f00fe109c1ea83d901820d84069840e8d1f384c20a868e9aff35ec262814d1afe36ec20a8d5f1c251a3e026865f1be6384c13480cd06a60adc1668da504a61a3a6c6c455018135fe02a86630cc219746bf807f084e0f546af83d91b6e0d84134840f1b07034c0604d7f80e6197432f8dbd1be6384c03e82610d4e08740668da50446451c6e84d7b898a0c4c6b6cdbb1c06357e32f807d0cba098c110801f084e0f626a4c54516113516211865d04c630ea699cdc319f2370426291251b79344e189865d0cbe344a68ccd5b098a35525c3c02d170e35e24b5c25512d5344e2c2867717213416112826e99eb1aac0564cf1936a093c6db4b4d833e2c22599cb3304b609746d04b339b5a09646fd4b09a23e07723d2c1df217a09da3c6c7a50f1a180a522c04d1489294610186ea80c301340304a458052016a51cc5450bc523de02688f6936b09541258dca92d709746e249478aae178a35ec04d0d7a1d8436a81db000a000c89546bd809a1a8435e9152925f107470845c78b8e077a47bd1330d551c863cb8720907319f44fe483780fa1a9a3abc67d19451aa610186a88e871a145e4470b80ea081a353c65d0cbe1a9a366c7a50e151ace33e8afe8d4f06ac12f82208d271d8434945479a0232da276c0ad222a0172263c14506b50eee3d28756868f351451c8d18862b1e943a141f784fe0a8a0acc27f063100b62a384c703ee13b418a8dcb0cba197c0ae81592282006c073815f1a0a34cc03880c7005a021435387a30dd209bc124824b044236da18ac2c50cca198418a86cd06b645040fc8246862b186c3078cf083ef151c2638d6d125e1b346b3824f0cca19841ad83151ac6))) (q (q (ReplayFast.packedGroup 6 0x1b52070c12901e9036e13185e2818719941ad800583fa0012056c05103b902ae09f856b00d9022e21080c0800b336c000c08b000a02b441b80ab2282448c06180ad000a07bc055807b04ca015c89b865f06a6062c0608429059a00046a781831bb102ae00280ad0cbe09941a982cd106e000466280ab033102b60a8815300090006000808b800a03840524001811600140718837015a00048a091231b9e030e1bf86d6800300046b1824b1acd02b600280e30cbe099402b804d02a201ec89b815d01b6062c0608411024a02b403a807701850496002865f04ca0d4c15b804d0d561abc3d087970d321ae409280050cbe09941a982cd0002013489e834681c7022c00280e3049206041628234830300046b0824d1acd038e00280e302a733ac16282350009038e00280011ace35c46b080e30836104c34e8d7481c700046b88077000a013432f80ad0e121abc0cc8d630f2e09a4368820b06a500160028df0815710a451c4005800200140718837085e054c055865d00fe0004026860f0cc2197c30c8e111b9e35bc6dd80cb058a057403a801d07b20f5c208841f084a0f6c0568e070bea383425586ab0bd619e433d87a118ae1ce4270843e82a7109c51c40e3800a000407180ab8156109430382c51add038e27580011b9e35bc6d180cb058a1ab2070c001084e1a9c00e91051add0016000802d000a038441b8199058a038c00280e1106e066432f807b02ba039c221896b009a054c69c8dbd004e01d447b80ad08220d244978e13211e38520a9c00501c220dc0cc865f00f60574073844312d6013403b8153040e02b20a9c001005a20dc02686ab0f421a640a98585227a349a0a9c6ab0f421a64026913a81c3054416280e10302354a070c0051666054422182c50d1e0014599815102a60384103c4190836387a070cd2300ee197c03d815d01b6110c162804d015a1abc3cb86b901c201dc34540e1809a353c0708d9a82a7197c03d815d01b60b1410381528d17088c3454005800a28e40028151058a110c2758da30c0e1ab650f8d528d1f369450f8d548c0f00043078619171602aa221d14119f90016000804d0cba197c05c80bf0822108c2148005015605440ae801b01ce08842178e031a6e01dc013914e885f26d46788db082a701346ae8dc51b5a0604160912102a5081e32f807b02ba036c1628001005a013403b841b0b0a365c6a582c1024a1aec3c386b1015a03148a08cf8833300045c34153809a35740708dac82a300046b740e3830235746aa85851a95038616081248187000432e865f1ae236f46c8815c815706040c28d5b058a35da000c0010117032c6e74005819a032c6ea4001800a00040524011809a1c5a000c001000a19742088269144100166f8865f00220014189866506b60c244b34005800200144978d0f000224bc05591611c2d00160008dbb1abe1c62000c00101c60292000cdcf01560044039804d085e000441b8cf1015a1ab43d186c10db203840458df1088633c421780730cba197c1898b73108a054c0a880c3000a03740af82070446089c1128607149e350c68a8d95008a1a3a061c65f16ee19745b986610bea31b470c408b81860006055842f00e601340458b33015a1aac35687a10f461a6436081991be202ac217807300220c4c0a9800100b7013402d41999be2368c055842f00e601340458b33015a373c0088dbb0332384435587a10dce19745a68e0d0cf631dc2dc8276833301f405686ab0f421b9c32e865f161206645b7468f81aa0262217c17d0e7a251a135c1f906b502ae13584110156105c70883490f4a10bc20b84131c221044008865d0cbe37c4701807f07b2357c6dd8361062637fc1d48abc885f105c708865d0822177c1318dbb0bb2004432f8df106262dd4217856b16ad09ae07180a51b9e09ac6f88837085a198407185f50022197c7088dbb0bd60c4c5ba426b9b9e10b433080e30bea0044135468b809a445a33cc5eb0cf631ea135c6170c1e38442ac8c3a81c701cc0a4865f01c209a41a982b71b9e038c41b8a39059a10a46628d531afe36ea071cdcf01c62e143d240e38cbe09a41a982b700e601342148da31c1a09340bf8709015a1a2c6dd40e18022197c0458837147210a433c408b811605f46f8408b9be2373c2db801100e6013432e865f049e02b435687a30d82022c1898b7316ee054c00280e301c209ac5b885150c6e17062a5878d0ee509ae2e08da2811701cc0268dcf049e02b435787970da2022c6dd865d04d5022e039804d0cba02fc21489471b4637c412c80ad0d561abc3d087970dce1b4404585450d1d022e6d1804d22a2022a61dc5eb187531b62dd8b749877197463d8c730b8631b255ec57d16ad110e2218dbb157a37c4706865f062619ec5bb4abd957a38425c5c4a709f119e66f88dbb0cf238324a3c17d02fe37e22e3c5c701591ca6129911a8cf30c4c33c8b7687ab1e8c394425d80fe0f5202fc4151c190046008825d00bd1a766358e1080bf1a744a38a3903de017a4a3c947014a017e02f8df0824f02b46958126928f251c6e78b85849a368a4a3c05f0d3a37c43d2c04d0cba197c13483530bbe178c15b85e50a8a373c3d28da28e7b423c6fb46a78cba1a9603f83d88d3b017c00884290d49110e2108e0680bf004402f825d819a032c8478dd480bf017c12e43498cba) (ReplayFast.packedGroup 6 0x359c0238d1511d215d41ce4db7822a20626d6cd1511d223b42b68dac9b6321c41b6807700e2222c1f5807300ee1cbc8718db0874735b41f543998732003c1d14db581aa02726d5c6fb0541359e42e8d67111601dc0398dab1b6334244544d0f9a1e1d1a6d6c67f11cd36ae6b3888b1a9f36ac68ccd1511d2346445f8d4f09a613543ac887111521f8c3a2837108da434c242889901f6191440c87c7060e196a6b3c8ed00e601dc03888a91b5a135c2688871117e10c46b3875b0e460fa26d6c48f1abe36ae3ad8d0f91da19fc68788e69b4b0a2485d4da385fe0ad26d0c64d0955367632682d69b3711cc2484d978e6616326cac473091d364619a86729b170cd41584d838e321b726bfc3910a8535ee326812d05ad35d610b832a9ae316ec2c54d6d8e321cba6b3c4e30999357e039807708d2357a6b1c51d0a3600826a1c07300ea0cc419d8d429ac30cc43394d5f899e22a26aec1150565356e084848e9aab03ec0b34d538dca08c26a7c07300ee13444548d091115352e10b85989a93085c1924d458e461d6a6a1c849103234e613f831c9a6f069410d4d2b80ee01c46954d3380ee01d46934d2b886e0fa2691c73f1a11343e687862511d2345633e88ec9a1f1ccc695872300ee01c468a87f91a46343a695c07700ea16a42d088d711ca349e288858c9a2b01d403882c504621ccc39180771a2a348e21683e910e2114445f8d198d0223b268ac07700ea17d42db858b11ca197433988ed0cfa23a42b6833511ae344e0dc88189a1f16b403b8075066e17d433985b70cba162c4724d0988da133a67ec26106460d4a67cc07708361d2267ac0791b0533c6021809a99d7097435283612135339606680c501963bca045c0d90115338e28f859699c340ac1d5902499bb134c0ab800b0135336e01b809a8db7032c129819f0db5335e073816b02b5334e064803107c60222545c5a31515333e34c805c999700a402e43478a4e0d1a663c5290c45331626c867299830cf41574cbf89a6101265dc473091931b63aa8759099130ee14382ae97171a1c47f4b878b4a16725c2c50f0a652dde0628b75804a016a5b9c33f0b5a09125b8c11b024603a41574b6f8bc2177c5abc51f0b392d3623990fe968f173c0604b3384760e7a584c2bd0d7d2116214884485a30b441658622957b09a48544a8b8a321672527c2bd0d7e44bc0ef4a398b421672120c2410d81288613f8316943f135c24749b588d61e824b5c5f30ce5259e00f839c928f1894339492f8036075a47bc101037a0082422c2690bc11e9e2ce85190a4e075a36dc227004a1b6a3d2c4d70ce51e8e0d481d68f431a3437846d3817e0d4a120c6d30dc20b8a11ec2410cde08f23cec0eb21fd05d60ba80988f2f09a4060473d8e7a1b523cac6b50d7d1e4e10180608db7082436d805a8f23169c121478b8d421a54137478981b2065a3c3c6db00b91e160ba81770ce508ee1b283630c4508e611d82388eff05fc3a44779849609ba3b5c24d018e00bc115876a8eef036422f42db85b604ca3bac0c722721b9c1268771845609ba16dc64d05a90b4e169861505b51dae0388dc88b8f01442e34011849a0042055c05501551da626d90c88ec7136486547618cbe433a3aec0711a3100060008b4680bb013402e41db80a2076a044c0710111082603a8208829f01cc0a7408580e202121e3c077078d077e02881de878b01dc1e2420d80ea08323aac79d0ea91d4e3ce87748ea31e743b447018f2e1c023a4c7a119e91a263d086888e4f1e843c2471d8f421c9a389c71d0e251bee38e86fa8dcb1c7437246cb8e3a1b2a39fc7630eb91cf63b187508e731d8c3a447358ec61cd2392c7630e491b263b186c88e671e243bf47298f121dda391c7890e651c7e3c487228e371e243b5468d8f4e1a3238cc7a70ef11c5e3d387708e131c6c3a947058e361cfa381c7610e091b863c38702800f1e8c00346d98f461c7a301c7950c051b563c986028da31e44301468d8f16180a003c68d000d1a2634480068d83014439446bf81be013c8a246bd8c8a43f235dc07d21a91ae603e90d68d63011486346af81b242621e8c07f07a1028603c80a0813b01e404e42b38c560aca1e9c07f07a50f5e03f83d68b3319742cc41eb80ae07aa110c07d0441086603e8218843701f410d421d80fa0872356c07d210d087e03e821e864f197c193448f8c52123a2cec65d0b3904c602a8130826f015409b413980aa04e2036c05300d9026e03c809a813301e404c409f80f2027a09ac055026904ce02a81328a87189c2a144958c521252248c62909211236314848c892718a4249459b8cba166a2cfc65d0b3d165e32e8596856318ac15842b58c560ad2157c62b055d196e312865a8653197c19443258cbe0c92079c07b01e5055e03d815682b701ec0ad46ab8c5642c2353c05720f51a760008ce48d270004671468f80023382345c00119b919ee0008cd68cf3000466946658002333a303c001199513ae0008cc68887000465f443f800232ea217c001198108e611c867287b309a4545437f80aa0504098434980aa04ec89843478a4a0082162c7890dc1082e33985af05fa075a103c5b303df0cdc11f41dd80aa04fc09841998676060e2d9823e8303032c35e415d8ce20d6a0a9c24d019605ec15e86bc82a3113c20241258f421afa071c0070d26)) (q (ReplayFast.packedGroup 6 0x207c6a386f70de21c6c346853308d20db41bc848d1121215629787ef8e361bda3f0c1ed0616372c3f78dc30f830cdc3dec07900fa2322189c27d054507b60f683128f63192425343598cfa2152189c3090f6509b62688d9483db0c2c6e58dd101f20d640c68dbd05fa0d5c0c6831300f201f40f6826d03e61ec41158ea505823b5a3d8cf6f05823fa2136c07900fa40141158ee283db0bf41ab818d062601f40f681f30f79082e67c826c83db1a1403f807d0446002400b81d71516189c0f68339031a0d5c3e0820b0f611f0626d87b1918621b2189c22300fe01e4004807d002e08143e0831310d61ec46ee47c1840a088c03f800900fa005c6ef880b0f631f840eb435985fa0c24111830b1b96374407c80af00fe01e400a800900fa005c03d811906ae0d640cb81dd1be208143d887c11bd6377c3d5880b0c5213440f681d70416378c545808310e937c61ab87b100f201f403d8df10f83052c3e04df19d6a3d847ce8fa1058208ac7cc81ed1f1d37ae03c807b1d2a089c7914de39d423acc1608eba90d708a41128eee8fbb1f740a5886a8fc32a2c3f04ddf80f201ec11482251d6d377676382271fa1376603f807908a2102a6eac5110a5d374605b83530185373e03c807d00f6052c041880b1d6e089475a4815902a1f92461c07f00fa20d44538dcf11851ef67e48f6505823f123d7c3c109911eae3d587af01f61ef26e7c2050782404c7b982c11fd9372e18487d09b8b120c15188438df61d2a405c07900fa01ec7588f8f044e3e423edc07900fa08f207cc0b70fb6202c07c884306a600540988139028236ec3f58dc500f63eda6e2c14b11692e2e4678681121515462a8862290871f6c00a8139026203e442148c98b5a090a443c7330e1d220e5c588ce90870c3441f834512150c361868dba905b1c6c29647f7916e0d1441840f981f202dc1a987f6902b052c45647f78ce200541bf835a8fc31a1446147df8d0a1a0c46440f990161f6c05b834901f21f7c1a98015027220c46ca81311b9601e43f0819311063d440b08f048fc301ec7dc8193110503e600a8131032603e20eec67d0fd903e600a81390692365440587db00f201ec0ee837f1b8a052c3f0882d108636dc7938ec11c8e03ec07c80c505c6016c38186a08fc3005409c8d9506fe37140a586850fc20cd415882b50c3e205432b807b00fa3e7c03c8eb9066a0ad40e387f7044e3ea240ac07f00f201f403d8ec11f4a071c3fb82050106230c5c3886c8fc301ec3f08887102a052c07d82e11e4936463158d909b970d1445b4dc988ca102a6e2c6850fc136f634288349107220c25d88a6908720b425d8834905719f4420480b802a061c09847db802a04c440581870fb5202e05b83531056005409c8dbd1b76214c42182e110160cd41ad4dc38d06213a421c015027204c46de8dbb10a601e403d81930692211c6db84bb108611cc6e0c15d091d36f600a837e9b77191432d4db79e9a3ecc0b08efe9b63010c04e4dad825a1a2623984a6836306c40d98622824f01440cd868881bf037c093474980ee10643a44d6d9e960ea47a24d67834a08626afc03b00d9353e341867d17bd350e33e89a29a3301542544d158a2214ca689c3df07ba3a62687c4c5078929de1d683a91f0523b6022811e810b1aa404245cb8b0a172a474c07d04c20302473c5a50b312396065805a824f013c09348d78092008245fc5210c96188a44cc3370b660244121419d84960674112820891170a1c19e82b090e30c8c35c42ef8c8e0bbc32d485d869a0a3c19248499fe20aec7b648198a1e14ba3fcc46b095a120a3f1c7170ec91f1e2878a768f53041c15843e7821e0bfc158430789a219ca155c4d10919048e073815a823b048c005811c80df3454474806f0af2239c33f88ec82cf16843394163861a196a037c8ed00de1a0445f406f80de058c3fc406f90ba0aac0b3806f1a2a23a4312830711ae16c433987a90c321234445430790ba0aac0b38d1511d2189403b80710fc619cc2d985ad0b4e21c447388e506e60f9a0b1c85d055601bc6b380f71a2a23a46d688d70f8e222c1ba83071a1e058a3e3c07100ea12343108d5f0eb60b146d88d1304610c1e68a88e906ea35b440c83070f8d1f8e037885d0c32353c246837511150aae2688d191115059e0b38dad11ad059e338806f1ace03dc42e8d1511d2059c1ba888b091a184c6af865b0eb21d7c16f82ab0dea1c4c40c82a71a8606e43fc41679ace03dc68a88e902ce196c16f82ab103235b43fc8d4306621c3442486f503ed059e338806f1ace03dc68a88e90c2619142468899111611ac687848480df359c68a88e90c4a0db40b3806f0ff216cc3f1888b09160e4446b90b71a9f197447285111a6614b4454c7510ef91f8e42e87a9915201cc03b8d4f1a1101be42e8d6701ee0db40b3806f11163464687848508da22a20b1d0d30cb6191444c406f808e0db407b87a900de0e441c188d71ada206408a81050fc6008414581631b6301c403a8231036e43120b1c07300e21b8c36481629adb01c403a81b904621b7c37a87510e5f0a942ff853287cf10cc6998d6d07cd059e6b388711b62122c1b68d1511d2189403b807107d61cbc39b86910e321b2c3728dbb070e235c69988e50cba059c3fc85a71a8619ca0b3c0f700e601c403a816704621f8c0dc8db69b77) (ReplayFast.packedGroup 6 0x16ac406852d0f021cfc336807300ee0db41bc881110261232413c67f104d204e23484cf102505d606981749c2b0af46d54e138c420b622eec42704c616542ee4e11808a0482706c3791a29381e07d8939097a252a701c4d1091d2f5e31e86330c7232c25e8cbd117ae16e45ed4bd18b7a16ec5e84bfd97ae0dcc5fe4cdb833609640ed40d181a2336a6ffc523004137ee4b0894d05c2277a6fcc353065a42ea35dc1ab0d7537de0b580f29be7109427a4df18b4a14941e6859691cb009c47245db834607aa2ecc5d9017e176a6f5c217047d378e02180989bbf00f41dc806c9bbb135c2494dd982da026a6e8c46d0901372e36781da9b8b193416e4dc38c3a124a6d6c4d708e6124a044c22b011136ae0cd81da99f316f42a54b579cce0eac81b4999875a40fa492c7ef0a6924463268dac9197232c33e88d0920f19643468798920b187430884a691ab1a0448348b78de60a9a458c4d71b2921962d990b690bf16cc04b840e81bf05ec06f485b837214d23dac7b51ccd1efe287852c8f6b0ea481b40bb817641b418588b6817722c43da830f116e196c2bf80bd0176190c2bd85e111aa41c41d6885f10b616f443247b58afe1ed432287be85f7191c17d865a8f431e8415048f18f8a20623dcca5104e51ed63e187bf0f6a23c425c87b88f7f1f0c3da84b30f7d23c602a868891630c2c45848d580a639fa458c8b70afe15ec45848b7817a36ec27b48b1817a02c4232906a8e7b18f439e90f68e57047c08c84d9091900de01b80d100d91c8600780130032007c83e8490878b104c1ee83c506f61c8439548ad816a02cc2f143f587ea229e1b083d091470ccc844489d81a605b404c489786d2188a448c13b026521d62858d1908b121b6399875a90bb0cb442e484f9286246407d8998908f249404189108d8b020c36248418cbe0cb4339483f88e61934311483586ea20c6288852c8bf317e42fd8dc485db0bb4445482f86e614b2415c50f0a5a0f94414c7350ed9207e32684a0902b0a3408282b2901f138c26447ff8b7214542c347fb867e16cc04b82428d8b05a436284848fef010c05047e580fe01f45ab47e18d0e233a3eec5110f9b14bc3e2cdab0edd1ece03c807d0f5b071c11e449786da12420f6c1ed092e0d661ac8852892f07b424b88470af61a1c427449783261eca0f6c1ed0f8a125c3d687cd0fba196c40a87ff0b0603e405c80b70c861fec2f183531012170c1a28f7f206a0af47fb47dd83da1f340c680f9016e01f43ee881f0fca08141a987ed068a1f823eec1ed0f9a36ec07c80b9016e01ec3fb814b0cb620541a984f90fba203c102889d09d223ea407c07d00f63e7c7cc82b91f411fde0f687f7101e0814456881f8cb6205605c80b700fe01f430886431075203e3e680f9016e01f41a987e19fd63dc415e900c8f5b125c0c687c50f5a07b407c88050fd61f8445a88050f6e23fc0c687eb016e01f400b807b0296203c47a82051f3e3d8415e8f9903d6155c7d385e91f39203e3db807f00f201f454585a5214e1674226851f0b011f8607c80b700f201ec43e8083116a052c7508eb905760d4c75d44978f5a125c5c547df866a0aba24bc1ed1b76125c44b86811145125e3f087df0f8a125c0f687cd01f202e405b835309ee061c40783450fad1f7e24b87c503da03e405c80b7002e01ec27887df0c8607ac1a987e10fba203c1a287f702961fb2407d0331efa0af47fa47e18fc2229c27288b68fc3138427488d48fbf07b432d47dd9f6a3d8c15e8f9a8fb33c0475782bd1dbd1f3605b80170ad207aa3e2c7c5106a1a0442047c58f5a20fc0f680b900f606343ec8831029636ec417884109f213a47e047ad8f5a20aa3dbc4d310d91eb607c8dd103da224434287ad0f8a077433e86290f8a1edc3e684d111a91f363e287dd0ce51ede341807900f61edc458814b0f9a081447885a510f2020c75c86571d811f3603e807b1f3e195c7d247b78b4216ac3ef82050f9a37643db47df816e01e400b807b102a21d40418cf88fbb19f433783350fbe235433e8683016e01e400b807b0fba1f8443688810106370c67c47e180fe01e4004807d00f622c440f88f102960b843d38eb904523e4a3eec67d0d0601f403d87dd1162207c0a582e11f3d1f7643687dd05c220a23eec07900fa01ec7cf8ee101061f723efc68300fa01ec1028dd90f9a1f7c1708f9f02961f7443688b08fbf207c436880e8f9b229c0a587de8f5b224434287c50fc2077433e88d503da03e433e86830f9a22dc440890502961eb23e6c68310da064c3e647b783261eda3d6c0b700f2005c03d87ac99f333e46e5486b80fe01f45458079003200242d2886a9bb31a0c05b807f00f201f400b80831dd23b8475283c1057a22c467c8ed69b973ae475082bd1d65370e0a588b68f5b020c3d68ea1057a33e47594dbd8cfa23523efc0b700fa005c03d82051f3e3d843ef82bd1f3233e62b281ea8fc319c43f048dd8e721202464c5a90ce51f160c681870f89230e26d840a907716742cf85a10bc11f860f680b706a60d6a3d6c07f00f20064004807b1d723ebc1f083df1f563ec422b839a83db0c2c6e581ed0fc220ec18487ac912319f4404486d8b563762435c40d081611341cf483b8f820cdc16f807900fa090c11e866d0b66169c2d881b70d0620ec46e88f110f218d4142851105fa)))) (q (q (q (ReplayFast.packedGroup 6 0x348e69187809d5f088400f86a49d43134c85b4e978c3a18442504e9585ae03b40ab4e33836e150a70fc79b0de60c5415186010905386e83c90e50ff1386606c84649c2f109c2ef47538d4a004c474458f9b06322428a86370b1e1df43a9854a9bef072c1234deb97be22a46514db195e22b244548ab49b2f19142504d6d9ada38ca5e9c5bb0b862f4a6c1c5bb0b863222614c5bb0b8630a26abc0fb1241354e2dd85c315e92e8625a84bf1741203e236880e9a5711ec31148a98a2222a441a4d0b88da3424872848099f311ec0978da099bb114467546c38d863552605c6050ce52a4e6cb875a81b70cc4107865f00fe262c352801306ce0da41b08a93048e2b1433483f10bea302c18f86230aaa036a605c33104d52b166c6840e9527262c03f80910181262e2238903884e17d2454c8a90b1922be457858e91f32b2433f8ac48b1f14542e1858e91ef1d543be858c91df0dd486948e3889a142a46dc2df0cb5236625c84ad176107561ca81d50a85231e51680fb18652306460867f0cfa32ca460cd57196d22ee13e88af8eaa1df2455c4510a15229633e86831605226e42f867f0d062c12447cd0b15fd223607d81649113321c33e8c84910b321c33f8c8290ff189485b4877992619fc6474873897212ec4fd486f8966302a435cac90cfa2b1a12fc1ab04be088242fcb030cfa2c0242cc00b02b520fe0738120905712e425d84ad1769206e25c84ad12ed20360e48246900f307c33e8c20900319f450b47fd8cfa2ba23fac67d12991fce317863515491fc625c84bb15651f2e0e688f68f7718dc67c43c586be0f123d4c37310551d760678a92830309340c0401181960042044c5a71bd500be01780888e6f18a441f46ef89aa3372055c0d701551b7619e87a88d5b136c42f45e989a621aa1f3c33507cd179e062875c8b2701cc6b742ed820e0bb21f4c25f0d5902a62d685a10b5602a405a8806815316842d5825c80df01bc2d085930b46236c406807100ee01d42d38801037208c436e90e30b0601cc05484df0f750e8e02081d6815301dc03887f100ea200411886e30e6a0fa421686dd21c601cc3fe85e9115e1404266406f80de02a403880771e1908de1b08492815301bc03a8071101a1fc41ed87cb0b261fcc773825d017e086c053c01f07ad028e1ce848c80df20342c987cb1036034c2f380a30fe20f6c336807300ee36c404e803f00de16d43fa875b115e133c68484690926223a037c7f10cde19b42d483db013e01cc03b807500de05b47d1406f87b60274006821b043e09841ed809f013a010401f80a71b6201bc249862102da0c9a053c07300ee05b47ca406f80ee01c403a856500de145439b83a30b19028e3f880a30152029c03b807100ea088c2d885ad046e236c80e90091a661e0413987350dde0fac1f4870506e6110427e901a903720342c987cb01a61fc41ed87f3100f201c04e47378afa1cdc42c837111111cde0dc87368fe7179c3f8807700e216c42d688db1a661e0439a83e9085a1ff4463807700e216b42d888db1a661e0439a83e90a021fca2f3c7f10cda01dc038807511de179c2d488d9037208c436e86e321c61cd41f583e906da0de4216888d0ffa17a424684731035209e03980751a71201e00783d68ffb19b428547cb8b262034039807700e201d426f87cb11de179c2d488d9037208c436e90e3099a22aa3e5c80d0b261ff43e584df0fe601dc03a80711dd2034c03a807700e23ba40398fa30fe20f6c0b6809e8f971ff4406859309be1fcc3e580b30436003403b80711e1a1fc41ed807300ee02840b68fbc8f9720342c984df0fe61ff43e58827100d219e21482630181201e03880770b5201d42b285ef00de3c5c28a85c30b1a1e0c3728806904f1fc41ed809f013a003410d80bf13151ff640687f107b6109412e47f580ee01d4399858d0a2a157c03747cb8fea231c0c987ca8feb1a0448147f380e601dc2d885ad11b634cc3c0873f0f77133445745e791de16b43fe4593901a164c2f3867f11f11cde1bc87f28b27168c2d3880d0b261cdc372867f100d164e40685e70fe234ac2f4818d101a1fc42d1807100ee0fac2f38d2b0bd2164c0c985a707b604740ca809f0fea213c1bc87ba8b2701dc03887f107d60db42f38d2b0bd2169c336807300ea12541558c711bee3af42c98eb4903701dc44d90791155201e0388075100e238c409c1b904611fd603b807100ea3a5c2c98e9c8bd31fc4336807700e201d446085a70b461fd445d81b904621b7437190e30e6a0fac1b68379110a1234039807708d2133c45245e78fe2179c03b80750bd234cc6b888070b62238a2f4c7f100ee01c43c0873507d21a0c33f8433121215fc43345e780ee01c403a85e70b161e0c3c086e50e6a204c11745e780e201d42f385e9045d179e03b80710dc61cd42f383e88fe31fc42d485af10ee19fc43f47f18fe221bc2d588db0cfe238a3f8c07100ea206c41387f10b561694477880110d334cc0dc8d530f051fc6413807100ea21dc3f885a1037221cc1188d831a65209e2d685b310ed207614782d49037206c33f88070b6621fa40dc07300ee01c403a81b904621b7c36e875121c61c642978d330bfa133c43485a51155203640688271039205e3a8852e902717b41f4481180ee01d42f4858a901b16a440b85a1103634cc3be87510a22) (ReplayFast.packedGroup 6 0x1d64763858694f71a046f58d7903723e641ba8bc70a22158c6458f730a5d13fe0af8ad715c21914611836901f60efc66e8a7b189a14440dc8f9906ea15e45e484ff177d31361df8c8718d2386c7708c4c94f70efc53d8a851c363b845394cdd81f60efc63e8deb1af232640dc851109ff14bc23687650eda438c39c84c909fe120a611c36902be2b8456b86450ae21a1433e8a8515ae0efc643851103723d846438a8503723e641ba8bc9089e17d2570c15f14062b5a412c3751f3119164c58c2287e3034c04c436982be197c4128ad714060cb41b485f507e211444a38aa686d3197c0af83bf0b6e109c352836706d215c457085110b0e1df43c0873f18462a9c31282f519ba1a0454f8ad50c7611b4264875509d209ec56686450c45337656e8ae920f22b4c186894c98471a940078cdd032a0262570c32d0cbe2b846118d7695c32a9c57784d31ef91f6604187d8904b01fc33e868515d22b5c269898b10492b5e481825c901f3b0456b880f15c13e6e1008d269f3303ec6328d1497072e0c3b642f5851e21741a6864705ea1aec16a4f518a2206e47a84f958a2a170c2a54f9184fa0a827c7c7ef054d3dfe32582d89efb189c4204ad990022b627b9c7650e323b027b8c57d15693db635d881c9ec7144442a4f618b6e3d462c388170ef9209633e8685104a2ba4196884108a2065430680c1069e17d413183249e4f2ba42e18ae09e4b0fac41485329e4710b478bc5b70be93c3602080a08f9b0b843e64f058f8a3832780c27d05c20a8244bc367112d37ae54e868115052fa62b08c7e8ff3301c5fd8bf71bd61be439c87f91b2e2fa2760c5150b86161a75dc08307d51ff634287fc9d7315ec6174eaf94d61a045334ea18cfa30c2400c68510012fc65f88681180137ae5328b1f037209f41524db197ea1a046034d79994a1a046424a35947e1a0451a4ab995821a0455c4d7795e21a0456f4d6f865a3586147834d064d354e325881c9a4706e47064c778082026a639c7ef054931963b6876f0df61ce45ddcbbb054930560e5823e977718042424b8d81aa026a5c1c739090d201e4038b7f8d021a1461b4b6786f214b25adc68119212b66518868114292a9e582868115cd240e20f8902944f10c43d443d3883e0f4a50bc43107c9280e135823887ef1b2436a42398662197c11f824313160fdc11c86a50c1a00740ab832a8d871b0c68449e78cbe3582471c337048d22a603f907d091a123c1b0810300411ffe27484c88ea71a9420f840e846f01fc0108119046d1d161708b408b1f0bc4169458b8efa1d44418456781ce0462135c26b09b60cfc04b85671d76440c0bc81871d81159e19f84db0cbe083c339862507de1576457818d1dc509ae2b38eaf226a09ac2ae8c1d1866134c2c5867f140e305c5b5814b066e35bc4a3458b986630d45018b67182a052c19b89471aee19d46bc455d84d6159c10083bf0aba226c2c5867f0d062e5c63e8eb91461162e780867d145a2e4c75c8c788abb159c135855d09a6238c312913504020efc750858b0cfe163c2ba8db10ea61d144fe88a914391d1607d87451706052c6b7474588da349c3be87810e8a1cfc2428d0906ea052c5af475398d222a45df458f972228ac016c02d18ed162e2b38eaf04d615743128ea10c2e097c3078559066e42146cb84d311c644d410083bf0b1e1ffc2ba875313ce11b45bf858b1a4e1e0c3c086cb0e7e132450b84e91411285e23680fb090a0dd487c8b5a93cf31944548bba8fff2e345138c73005b052c01647539bd632d22c7caa713ce2b645818afb1aa644022aec201077e2b9443b87530aba3c142c7867f16fa318c50b8c8d0296348c3ff458f8b1e325a782c6810d0e3c065178c7b1d722e52779d0e706391d4e3a988851a4e1e0c3898f010cfe2df46318ef3142d3c065bc8a1318be3bce0a58d388ea71a043438a2f18f62e54651814b1a46349a135c5671d5e0cdc2fa898b07e61154123875304d5159e32f83310ace036c60e84d3128e30ce779867f0cfa30ca779cc350d0630da60ecef30cfe1a0460e4ef3986a1a1c61045678662197c10080db077e159c2699085128e3a8444d88c10c0a189c779867f0cfa28b463c8ca101f611b42c5848506ea238c5ee4ef389a63bcc3418c7d1462329423680fb1a4e1df43a2848506ea238c5f04ef3945e32e463d8ca301f611b4693877d0e8a120c25884a118ad159e57285671ddf22bc771cedf0cfe19f464a4edf915e325c3418c98915f1a0434386851971159e43b83bf1dbe3b8c33f8c5f142611b407d858b090643cc7708b3b188e09f425788af178a159c6444ee3877e21dc76f8c63142e11b407d8ee30efa1d142418ee1189612bc2bf8bc89dc7325c69387ff110a15746464ee18c8a0c3487984a1095211ec0984edf8d021a1c5178c7b01f6386c62b830d13b921de43b8ed78d021a1c65a4ae59dae2b9433f8ae89daf1a043438b029157134c455458b8e8e1d0439990e30b163b1e33a84c89d8323b41234ebb8036007411080bf0d492b1607b82a28027004c5624d8d88f200821f7cd8d07de262c00986a49b1b01fc21386a500260d846c686ac958b02f435243ef812e136c03f85f513160fbc5624c2389a6251a5bfcc2314323ae45bf48af8a2a18dc4574eb9829634248738d389d6f1214759c7390ed93abe21382631d5d)) (q (ReplayFast.packedGroup 6 0x3712565c013100d2b1641584bd025a25e2561cbf706e22f2255dc4bb097a25e2557cc21097e2eaa251c34909452ab6630846d183d1fc63f88ab315ce12e456347f1955e1fc425f8aac955f2abc25e8ac2952b270c4c084b9134129fe03c807f015e02e46e4482b952a20ac5d08a7e952b2b1455d8a94958b302460f84b717452aee25884bd175d2ac64c18a9d8cfa260254acbc7095e312253fcc0f09662ea253ec62f0c6a18c45a44a7b8512045418082b0946b14542dc858886530ca456e84e115a50ca627284e315950a5e193832900fa0a5a514c4b5097e25da513c15510d5281e4bc84b7134d0a5e14a82970041232603d807902f11d4e3a9840c90ef18cc31a8b288ae7189c464401389b20ccc313865f002615cc43b88c91dbd21de009857309b20ccc313865f0cfe1a0433e86730b5232522b9c4f309b232ec1cb838709e611cc26c90ab091e040c2b990af09e915ce313865f052a147431140138026136419986270cbe1f1433985a910ee289c29e8edf09b232ec502857308ba27143438c7b180a315c5ef83c109c2281a513c6270666197c26c86730b5219fc340853d140a270250bcc0717c20f0450b4a07886241ca502c4d9140922ee2348601158a124a454c34d051e0b7440e82f30265004e00984d90f8a0f5c00f800f11511f1631385af114515861a6885d0c9a0bc47b644ff90ba0d347b6444f86c20f5a1b4c5fb0f8902a601f8098813b02a427f809d06d222ec1df8571140e2bf42b0844e86d322ec12e8427083e140445d83d706ce003c00f809d077e15c40eb8a07144e151c2b085790d020da2513cc5d192229fc6408c931b2e06e462284e91fcd281e04e86510a8d28160848494940316b44f3409d8af602724adc39109190276054809d09ff134427f850a813b027450148dd8a2a326a04ec8bb04ba109c20f850101391fe62ff82a4813b22ec1eb800f003e004c05487f9013919d6630868118f9027645d83d7001e15c400f81d704ba02d404e8427083e19d46bc8db115b237ac04181b91da63b5453d8ece8a47192c2918622901f13a42718c488ceb22ec1eb8367001e007400f8675002602a44078a029177191405443258d760c92435d0bb064e20d6130821a8ceb004c054864507ae007c00e800f06ce19d4407c4d1031a064c11b46758c8a0f5c00f800f002619d43fcc4d911511f36170895a8ceb19142b8825d083e109c28083d7003e02fc10d801d065a055c6b790bb04f619f43428ab1150a2cfc28881b90f99191631485ab09ae210211cc6f50ea20a9411c853289870db424643ef9f1e345211cc36d01ee124a06dcc991d82322a054c0a901b63ae406d80a91d41036e2bd85710152130c2d580db0c8a201a06dc5ab07de036c11c43ef8b560fba261c0a904ba0f5c05f80b5083e109c00f801d001e14040eb821b013a21ac2618c37184a2f8c53481b9100e063450280831da619d476a44c3883e109c42e886b016a140404e81d70cfa201c60b8c2717ca29ac593818d0a2206e413e82e10c6a055c50382a101061bc47588ed309861a32280c5ad0be909ae1ba883511ba1db2054c26b0cda16ac12e841f0a1609ac2d685ab07ae007c00785a903ae0d841df85010ac202a4514844f0ff22fc4340837914fe06e47ee47f98d023202227c579144d02a613585ab07ae097421385010ac216b405f801f0436003c2d481d706c202a41df844f0ff21a0440782f50af229f40dc88bb06f23f8c33a8fe091772fbc5cc85c306ea3f8a407c68118b631fc17a846d0a2a18dc76088bb166d1fe640787650d0235dc51a8ab91e4e0de4706901704523c2a227c5ab07ae158432885ad003e003c2d481d706c20d9c1df844f153a0bd42bc8a9503721fe41bc8fdc8ff31fe407d8a01030e264254ecc4d01f628740c389cc889f15e422745018a8e09ac2d685ab04ba02fc1eb801f043616a42808a030cfa1a0442e8d791b6237ac6308b3d0a220de40dc846d04fa18ec55d450184ba02fc1eb801f0436003c0eb8361083e280c558885d15c632646038a9d06f206e47f085011fbd2b8e2888685150a318c5fb8b3f037211b41bc827d0c6a2aee5378d1495633294553c685190d09ae2bd826a945315e41b44a2795d62b8c55d8af3144e2ac21b4cc9f192630046558a2717b509ae1b4826b154e308c33e818d1451308e0c68a2a954f151c135c57b04d5228e32f88a2952b2a145308a91144e2992407d0e30e32203a227cae915e22b0457c8a27156909ae2b8836904d6113c56b8645831a1912227c65f15b20ccc5018ad709b619cc54a841f211a113c352801f001e075c5538deb1af206e46c3837516b72f84570c681178d2a9e33e8685190e2f2454281b906ea361a54aca03077e3c5c54a8deb1ea235e254ac67d0d0a321c7a88a8494f7140433a8c9894071ff4553426b920609ac12e44ff883e13fa447c73107c91fee0f48d5287df1fec10783ee84d7280c13587fa86d315c41b445478a8e19f45ad43698af60da4570815f111e03ec611867d0d022a5464e8c910c8a09741eb8a7b17fd308e1b48ae1111e03ec0af8c9f152e32dc3428c930c8a09741eb8c0114f702d400e800f06c20de4041809f02423a6227fc45104b90da62b8815f15ae2b843228c2306d213fc1df857b14f529f63408a75148229f4236827d0c76144436887550e66) (ReplayFast.packedGroup 6 0x1f363cd86588f4309f45f7475b8ffe0aba192c37906491b76004811f1191194e2dc854a8c832a640dc8b008c032f8433f8bdc87cb0f9463e44c385f236ea229c18d00250f9633f8c78864b0dd45ce42f588a6111406040db89b2123a009c0db00261e8417a888884731f344a140db85ea151c06d83e509b21e84192828f04f61884300867d150a2cfc0dc82e10985036e1f284d90a221e84192828904f6188417a8a8315ce06e411c877d1dc619145fa8c610782036a1f2c6010eb61e84192828f0c1a09ec17a867d100e3b7c5428b3f07ca06e41708f0517ed1806192828905ea280a2b0c1b918e63452192c32505ea151a192c3250f421d6c33e856121da2712261c4c3054115863ad867d0a221e8419286010ac22a12300c2f510ba35bc10081491dc6312c565864508de2fdc1e08a9320fd158636e81b90eb614443d082f510ee19f46258acb167e11bc300436986d214ba290c6490c460cce2908dfe82a316ac1c48150864b0bd42a3875b0dba1e8417a83330a22158433e88071596194c542899308da06e44e28601064a2cfa2b0c5110eb61b743d08a2705ea0ccc33e88071dc62b2c4478a8507ca11b40dc86051152158459f86350c8122a63ad8c4b0c66180459f885d0d7622a24c9cc21128312c462546dd8eb619f43d08ae90dba2712483c38309250c961a6864d0649212e1a6884a903b34541e0876521c613323ffc1bd039a00823d0c6850eb5036e2b280da8eb70bd43ad818713851d6e17a8681030e277a36ac64d05ee43ea34bc68113bd162e2c58c008c8309f417089068c0309f417087a0864b0bcc1924579837229c21f2c5ab11450bd617a86bd00260f942bc857b11090bd61f2801305ea30f44dd868113990bd61f282f500260ccc32f857919022cdc6208c87110a30642358c2317da180456f8c5b078213a4264875918fe14545f4460187ca004c87789ba8af30f9400983330cbe1a043438c9f184e328c6118bfb18d22b8c2bc8bce87cb1a5c35e8697187a0f944df8697066630f417a8a7b09b20f9432f8511158a308c4d989410c8211a4300846f14da312c5f381b9078208e43be8ec10ad2310a320c641163a2cfc59483c109d213243ad87330ad23b0459c46418a2209f432086d50e7e269c4c389c507821ffa261c6f70e36130c68a48178cfe2cea320c63b0c82312a34bc697061a0f942bd8ac48d2f0f9434b8187137d1a5e17a83e5102e264c55c881d14ea2c745208a9f16522c841e08379037213a423786971a2929d617a83e5102e264c40e8ab9030e18ec288894104fa265c236868d0eaa1d943ac8a7514da348c5f34a7588da13a426483c1130d20762888a751872304c5988ad5103a19042358c169573312c6498c6315d23084237851118962a1459f8bf70c8206e413e8a6f1c19223e5bf8c92902f0f94199865f09b630240c38ac487cb205c35e881714f630f434082f50666197c6858c23129a26e42bf89d90d020f9458f8b2f16360f0462643e58a221a0413e888f132209f42888681078210c41b98beb07ca326c398488f8d022e7c6528bb6902f1a04199865f186a264c1868d0b184615e455c89b9102e1a0456189d8902f1a047578c3117ca2eac0dc8511078210c41b98817111d2ae63408ac915722b72685c6870d02277261ac2f50666197c4c98c351846061c34089d912c21a044dc8511129a09f44c889b1194b0f045f54c358d0e1a045728ed718ae30d454d8b53037209f4288864108d6329266eceb31c193136218837320f235141f24beb8c8211bc62646978d2e1d9253dc33314f5207656a8d2317d50c96147832510392dfe6318bf716fe3082513c3330036289a652c68d0eca3752043c07f010d12066c18481192d30f626c8c3c993729cc0dc881698ff09f4320875498bb1c943b6499386660a24180899302d60ac2626d0e120f124be022892e987b058c3098d5a9847136c6044c1f89b232ea60bc27d14dd303e27184e51879269627184e5134930262d58946980314442c44bf18372216c11886e50edd1af618586bc97df06e43ee486d90da161a5edc4851d6620c25d0c3c107c92dfe1e083791ba2342c3a381490e663e6c85d4af386f23744575ceb30a69004e2ba80130512441a565cc630cfa19d2562c9c10cfe27124c9c2890602264a561c99115c6260a55cc68115722bfc5718ab48f8b1f144ba48af915e25e236ec2ff0db92ab623c8622942f0efc1b6840493271d8415748af895e269a3e2c4b313251d0625684b917660c344bf455b808605e2240c5b9191905563428c628027004c0aa84810ade22ba240cc990cfe15bc64a41558cfa004c2b78ede8027280c3e28acb00261a1433a815508da1a04342854717c212e41b88a17158a12020aac6851b61004e56587c502aa004c3a08aad18c232445fa8bc706e2326433f8c950ab6061c54a455b878212043a387330ab6036a3a0c67d18c611b433e8547167e2f245618edf04fa18d425e8dd10e821a3428a855b19192b8e23683c109720dc4218848107ca2b16391874682ab1f14562801315c6151c33a8db11ade05541e0814905e62a54685837113012b8e5bf8c1e958b0a3c3e280131ade0d3442e81490d762b2c33e85470d0a318c5618bf7158a0f04685415590ba1aec6b78155069a2074169864d030e04ca1cdc00d003e0e6a562c82b158a))) (q (q (ReplayFast.packedGroup 6 0x1e461f824303d9381e2ac858092771f040f640cd819a032c6e94829849a09da0d0ca5104ed066e0cd81a105410fb61f688290a69243e2ff82a090e721cc4878e070cfa24ec439890f1c0e12f44c1857d1ee5381e31286291c0e13ec54a857d0d0e276a703c625031a270a6a1c9490cfe253249dc62912761894403493b831a243a48bc67d1755243e43986290c56189448789171c0e24ea48bc873121e18a407d8d431fd1243e314862b0c4a245c48f890f0cfa355a806ca6f0a59381e8068e06a02719a47f680c0a01b18ac312894b0afa1a0c4a4487390e640260c990058c4a3bba056c19b049a02b27fbc091048d21ce0c9857d0c5218944d281871fee18ac31286290fe203ec43988d49fef189431488069a470bdc6914ff58d0e2f1a34bc69713853fb627788749fd7252c0dc89ca9fd3189431489a09a5712ec4e04ab985ee34aa40dc81b157227127f1c27f1fc3081418e4ccf89ae333a7efc2fd06b5023e0478246998b18a419f8cc486cf0d9c3524fdb86820c5a4b3c00d12cd3f5e01f80a09fa3035c0cb4fcf875240a24adc4d712b52f965f28020809f01340278e3a948b1e2c5224fc98c9a3f1609684a69f8319b43388242962b136458a4fbd84da13447dcc04709191d36868846b0e993ede1a28285062d1ebe23787ae9f3f10a47cf4fb589b2124a65fc451197d3ebe2e68ce29f5719fc4ef49b38c2626ca7d4c0c500b93e9626b84949f43036428548e191c220140dc88229f3f09a42ef4f9d80363d827cdc01b02313e3e00c839c9f0b19f44e64f7d8cfa3dce34189dc83bb07743f54f6d83620862453c425114d3dae113826e8ef3089c3bc4f618a823a627a8d137085d3c9e4ef8f178cfe276a785c08312653bd60058ef49e0b0a1418c4ef5803a0e72771c01f003a0a6411d4ee1849609da076c0ed02653b7e01c90c08f87168c3e14ed7866e0d6a76ac03703fd07be2d681ee9da30cdc763c30906b53b0607281349d730cb41a7835a9d6703ec18943698bee0da23dcc0cb0f720172757c41308793a6602481d69c372cc401080fd056137fe08784909a3304544454ccf8cba16944a34b1786a20d6a58ad07d09192c4e1008a209623240c2e7859691970cd40e788ca91ab19fc509857b15b1234617590f491970bac61d48c5819e105488b48bd8a221c6c3998dff0a5d22e60248c088997439c265489581161282276c04d09d9215e5888b151626386c58b421d857a1b020d9c21d043206cc2cb41418282065a419c3550ce51f0e28c859889370b04818430f8196017217cc4d921b1049e09388d500ad049e3428056817b09fc34640bb850e4312058c029024e333a02bc8cb00ae01540588f6b0176137c68c88950162015c24c8ffe816302ec26f805700aa02c405e88330c8e0be42bd82d9118a15a42ba862104f622f445c8da10a1e225431e849b0da21ca43dd88d0817b02c405d84df057a346444a84990f860c3c82040b1817a02c402a80530af615fc42b84651f0a38ec1d68f869c1b1d9c3bd88191bff30040db8201047d37de04d82469a930cc46a44d4b9b86150a66dc5a71a95038e0cd80e319b535fe19b8df68ebb09443ae4181857a0602083c33d020d356e26c8d5a82a3135c0a841d58b66075260bc5af1afd02261988088805f031c0174891865e305a204c0e51121101e204866d080d372602d80030159037e03980de9b8b1d9c29a4d978676071c1574d8381f607da6bbc1391aa70a341584d45a1f2437c0fb4d2b80d6348e09681469a1716641f4855899d740847ed8eff0ed63fc2652c07900fe103264fc12f094d326e09782d897cb2c845f24c9382520b6263cc6130c2a03d2634c615094d318630f861105ad314e0f181b4937f26fc33e8a70915318bc4544b01901e2c046304c4d88f20daa5ebc12b01e92ab63268aac94f72f5c53d4c438ba217d236bc205045910fe33286d7087d31061c38475092530fe03d807d217530f68079021044e3bfa604c07f181130e661c900b1dea08a47eb4c39987208941158eec98733b441138fce986f108427b4c35840a0c5a36bd11d0dae089c3034c19834a087a60bc2890561304e27a881e98130d840104bfb888e17d25f6c26104412fae09982d891532f5c4544a2984d2178a16dc2db05a5281e5148a0697d30b64077862297cf2aa41028afc97cb19346954b7f8b3a174410c4b398202008259bca5b0976295a598c28b051a0082590c29116412ca645685f494bf297c54184b914d12c861498020963b108422f4b0792ea12ec4bc4b0189ca30fa571cb8f0b862e22557c1150569269e326847b0526188a081c4d920fa0084081848e934b269c4d28aae95bf193487d48c3812e230a562c12d05a5041e08382b49587207c32689b38c420b524d3cbe1186e12e464c49a5897a12ec5e4481b934a26cc27489a68f8b206c3e24ab9937213844d84a9f81d203ac3114a9385260b52547c27f04fa2c1a53dc63118a529d626a8672869f0d3c0604a719346260c25789b094db315c25b8bde933b29b44ce49bf937e26821e4d0a719d60f2485646dd802a1b72536c9ab095e25f2520c97f144f19fc4c149bf930212bc4d749bb924a0a824c9c131094d250e26a8389089a43fc24a847509aa142c0b890ad080d22a631b8c50911f2a3c0dc8af6911314442c34087884e021a43bc6511181) (ReplayFast.packedGroup 6 0x5740c787969d9f3f3476782271fa92b3657484e915993d0e27184e1176d3cf6292852711451e9631487a494b712f425d8a5a859b0b3413249ed8cfe27b2518ce9b1e7a089c7a1494995a612c4564491d923a03ec4a44a2d946219fc5164f2d9e5a3a6a89dc04107e144ce19d81c7056932b65038980932f32b44cb4de38c4211d423b87ff1ab92e0e1bc8b8316cd10162058de3080944c604b85b30ea542360e5908c94df44bc2878a6ea25f143c4174c53842a149c629512788ee449a60bc95b0c3a305a39ec4b308de138439e40e185260382896cb210042149c39b4f8f80123e3a86fc42707a13c161d58e3481eb04bc07a488d8296360c86f888c932b175c67144cb829611b42658f04924702dc5908922927f06ec0e48020924719348a18922926f265407d893e9227244c49b512b88e60aaa894c9a1123e03ec4a54913922603ec4b15127812a0462892c25f04791f0e35381eb04ce1f0a421c48710864452890c8430549447e30a860d0c361884838511d8d0a1a0c623511b8d0e300a882c68118b141ce5808c7c914703fc086802087b303641ec441ba20a228a12cc25920e5095e20d82568ef3031c3bc4b118b422c42432c4d310c936360298d8c920f135c483443fa24610fa083c303020d3b7e09e8ede997f16ac65f4fa9804a3ea2317c6510c5d43c62d688e2a1c705c487150d182d643927d7c5a11f5d3ef62398fbc9887134424a4be985262fa25bfc5a116fd29ee2d08c428c5f18bc53d45238522148a4c5c5ab13152eb65d68bbf09ca2ee214bc32d052d41660698cf09bb3034c6ec503f808a43c27b2c2630b2a34da709c6131c2539ee7b2903f07560e9c73d503fa0b20eb47384f659eca416a3dac7b5207d41de268850aa023143c258901098bb317483b50298b5a3312451c0130b66228a808d01121a12bf619f902895f704341c784908d671acc57e8afaa233404447750a5870212322efc4290bbd408e0f4858e95ff190c0b14afd8cfe2bfa4f3c5b313cd1ace359857b15f90c1e3148306a02320b43a34fa18a1e152a7b2d0a520d130562d8833718293c0e7d084610a1532e607d8486875f10e41d747ef8a5e1fbc88a4cb3a0223c0c1139022995b32e465685c3196532e62dd85bd1951265e6588cb90b7232da457c59d0b2e098c2f047c58f8a22bc4cb4ea589ae12326cecf651b3a3a9288bc4a701ca264a88ac27f0549444e0ff826584ca07aa888c33506020abc30a865aa20b16944514d7b869a0a3c6bd507b8b4641ea880c1b90ece1bcc3fcc7f90a5d43f60dc90fb8ece1bcc487c90f0a5d436e3288eee9edf430429490db001a0462301c50f0c7a180a4ddc27f13753d960408d9d1eca08ac7b750f7801a006c08d4945855a23b248dc91b133603ec4a250ef81a6027a873c2ff0fbd363606b88e89a1f107c1e84bdb8832343a51ac04d049a453a443c205146916261bc8bda81d703ac6c643178b12221c18b4305860a365a5c6c03f171943960738156a1c7034c870c03f013543663428bf687eb1674122842707e9435e5808c9890cb18143078864a1ab007c10c821f04c637c2867c5ab21052d1e2d6880c82cf19740b345d18ba22d1a865c3931bb9368e19a8da291a30cd405d804511a1432619a90c785d60d6a860c01d001e0462212c07f084a030285fc66f06b542f6226909aa167138462b4c7b98be303c63d50b1a16a13da16bc6130c420b5a854c5711ddd42961d48e7ca143147c28c858084eb01c4125822704e9058613f81b91fc60814409816105494266239895aa1230e247d2508d8b62150a589c6911625357619e8d5c8293052469c508b8b4e085c2ce48c38b66230a844c61f0c220b521e9c3f31b6a003c1e95087866a234283fc5d90bc2109c2ce48d78052235a83dc5190a8541e62d38246a0e70b040ed507183620882682c24b1a093d9e2688492960f42f43604abb844609c246bd12900b9203e33e880e8aab08ec46b4367884a0d9a2a8c5550aa12a5654a8b07157612fc4cb4f5d855e43d4022811a9eaf280c07d8ad89d4f37ac751c67d1d3f1a145424d9d9b3a08a41128ea69b3b3a8c1138f669aaf355c4d1492396423672486c929121a03ec49144c988de1322689cd131ead3a7674e8f5d07c23a7a74ec3e307ba3a72757c37908d62f6a1d0c04907411cee1ee8eaf0b0a1cec1ea83c6a06b011c0904eaf87ba3aba2e5ce0910e634d212bc2570b9540ce28487769aaf355c4a640f181e2056a818c115067a13644644ee98012005c81881d6947301fc03e8a389d6b16bc819484d840a01fc03c807d00f6020c7748eb50782052c426503389ae0e446524d7f8b6235fa6dec6851b792dce03c807d16e540c619f87bc90db01e403e879089930f0443684c89e5b08a41138f2c9cab169c3f24e4b8b66422a3d9c32f0f6607b2724cb6f0b3538ae1478c3e865701f403d828f065538a647f867f121538967148e491c4a08947154e49844e08a4725483b817202dc03f807d10753696310861509410cbe03e807b065e3692714ce291c9208ac72a4299803e007414c4107838e041a814c5ad128d407607f812b028d205619a88149b87135c1c88dc3182d147603e807f1515070e28e81c3182d2cee342868316751aa633e8ab48bcf1aa42f3501b81ae357a80bc1d903fd3fa60f485809ee71834335866700fa)) (q (ReplayFast.packedGroup 6 0x1d6a610c1cd0216368a433c8671359103e1c4840e928341f44a0811900420e0402b4941891e429445144bb984212ec4a04b39801a06ec6fb4455866e16b422a81ee8ec343943b040f181e2048c1584951967207340de8950a3431884146899299832cfc25d8b2696730cf466082b502222cc24a8c33d16722cc41584847908e2542159c28b0565467e142915e91ef0a1447b519d88aa08fa8cdc0d30485466613690c12259465e2d987a4a32b0e1c14590c49df718a477d519388e6135c8a988a31b29464608e8e9a890709fc2414aed8cfa1a1459f47458e8a2bb28c7c18f069d463623d8c9ea31711dc8c351898ca230ca7d3c20502963e9a695cd2b133d461e0e881bf004146161a882d288c702cc05f84629bc70e146f1518381b2118a8c0c4290a1545fe21f80c2934f189c32e8519134d308661084b51821327e3268c9e88ab31dc121444788aa111c060498992322624041892c82070e04081517d865a212a7afc81b1ebd12ae23984aaa2f7102416941b38366166a163c2c705b145e683e8622a2ef18a43118663091d45d601c8492a2e700fc12342c7850e0b1c09980e50561431608b90c48727135c1c9848f091a0e0c451439389ae11d483e88a3072612528a2c44b01813ee67dc848ea25b3ef41ce912a896326c425889a29d2b0a3c1a68e951add44861758d18a1d3197489650c5820a0082649c29319251d5e34187568ff70d3417887fa9f5f1a0c8a24be997d22faa241c46b01f644842414de396422ab2290c4790a4131d6144832d218a0bf40e687611122039c08d4ae185120bf46cb47439bc6123a0b2c6010e862f8458c917315c227ec5ae8be1179a3ebc5de8285068a052c63a87110d9205945da84e908de43a20b2c26d01ee05927d7c9fb17522ef4142863b029611b463a870d0e221d5439f850f0a223ebc68451738e862f840c68ae09f5f2f547d78bd8a2df44340cb47438cfa1d0a251c473094609b23a1c7430326260a7efc3351fbd2ebe33e874289c72eb427184e9175d45b60f38352a2af1a045e2455b9daa238a1f0c55b012e0f8281dc2fd226518066a78600a07319f45e745d58baa175c0604ef3840a3bca47bc20511ed3bf613e88f085f318a417c4ef3878211bc0a58ef3099d3bee23985209df318841554d27a0fa123a3e7c66d048d074e1028d2683830cec24987cf08ee11d40e981c100410f8626c848f08ee440a1efc27f17dd0f761f08efb07be0f7477c4efba0720f8c77d43e19dfa411c1f0903aa207440c0bc455b89b2123c24a847708ea440c2ad839ca1ef0cfc8ab4ff5a2d22452159d0f705650f9e1f38ff4997306540604be58a6617fc65c405780ae2f923bfc0570efd450e02b9142955b015c556514180ae45027e6c0571f993cf602b8f3ca25b015c896503f80ae40fa6f1c0571bc524fe02b893e9147015c451429780ae0a5a491c05712450f6602b83d8884b015c21240eb80ae03aa199c0570665148602b85208ba3015c2e84d3d80ae34f22aac0570aa922e602b88b88f2f015c3cb501380ae404a6b1c0571ac52c5602b8b14912b015c44a4eb980ae3ae270dc0571c35302602b8c08869f015c1a7410380ae040a598c05716610bd602b82f49643015c59047ff80ae1ffa11bc057046d23a602b88e899eb015c67a408b80ae022a3e5c0570f952af602b8abc8183015c060445980ae1162010c057004141f602b907ca2d71dec3b9516981f624e28b2c37912e5458e14483031b2d27d61bc89f4a2c318ac19e8166a2bf081418b4ff59fea2f721f3c68307cd45762d9887e98470ce4611515b8df6180a3fcc1b901f643ac3a3874b0e361bec3fc4faf877e3eba0bac4d308a216ac45583c901a605d4202800f2159342e28f8d0aa2b3010c0ba51578b66025c1224eb18296020c75847f781421fdc020907a864b2ea41928bcca2ab188c1a3c057068d1d6e02b875aa2a70e0c752479da1c605c408c879d02392ce602b81111671453e07281328ca7145432949018b5e24026aec5a51203134c6c847d38b561e923e7d14f05651f2608a8d5d0c42123a093c5ab1b21015e3e480570d0e1a04480857b024e1f260c987c90af61f4c0c987ce8fa719f43e947c983261f2288cc3750a1e44628a8d1390d320c3a8a7c62109251f263e4867f0fa5452619f80970b66091a416c7470a1e20b2806c115067a3ed46ffc62105612b56235863d0a1e0dd480647bb8a1e14b43f187ba8ab7011c2ad41618eca1dbc34886e50df605821f3c685178901563368f6c80a70cd408782ff21ea014c3d983e680a7014c02a814687cf043c6d183e70c42123c26b866d05fe0a34701861502c60cd487a8ad51bfe4524777514d83e2381a7b6c5970b3a098c7b6514b84c2447a8a4c35b031e07ec0a3813909422c7455e85f4a0f319f45be4dff95f6386c1c08dfe95ab0a2c1f34acd847a0cdc83c825e954f19f4553432986522b3456a514781063a6a65cccb901f6448275ec07100ee3af28a2c6851905450e32684a7120a18643108aac97cb41f42494aad955a2f928a0c8a30921301633e8683180937fe83e8dfea0cf16cc85e4417882e104c8334441882e17ac220513f880233c2213d08b084e336a846c519211944f622d85f48413067c12982089fab0cc410b879090cf12c44cf477f80fa219a190c0730efd03c619080f09f9b) (ReplayFast.packedGroup 6 0xcec12480c906d60efc20b8e7119a600c41bd83e3173619fc5cf437b86ba0f6c42b837b06fa11fc28888f70a062d6220bce631cb6031c7b540c987320d841ed868b082e032421d843d09fa2f447494163866a042c16f8163032a064c2ba856905361eb463a82ef2222196c0e681fb183218542ec835b0562335c1a086d302360d4c00e8249073e39ec35784610d4a0f6c5d28ce101960b7c3d68c750aea15a414d82e90e021bac13b8887125212bc3294ba5974a0ba437f83d51cf239fc722835f17b52e9672b8e770b0a39ca513d11306b526a621f835a843b011c02482b482c7042c16f833502c60bbc3d689a882c7087419a8c2108560bbc0b187b30c2618446d18e7b1c32107c1b549c780563c2219dce211c4e2c24711421d8aea042c16f83350732087419d82ef135331d48b7835a843b15d41cc810b05be0cd414d8c21031e066417480990dfe1bf438086e107aa44e4375869f043a058c888860f03f60d6c866825b0ef31de41d68b771e1d1de67168e610ef23962345ce8d1d06161472d421d843a10ae0fd9110843b15d4610839f06c20cd40c78399033202642b482df0d160fe40b191110c2a42ac0f885d9056210ac0ae899d213e23a45bb8ead1dba0874776468b8aea30841cf836106ba0cd40c7839907b626a41fd9097128e1a7489b842f17b61a2a4d4c18f0aea0e640cc8c21013215a42ec899d16ee3c424cece891cca1d74748499b8cfe301a4cccd5f00da045c15a4969951a0ad24b2c9c3096626ba496c45d0eb602bc05c84648eb7135c19a8e1b1d4a123c1c181051aba1d6a495c9991ccd1ffe029830105de444432d860f0c2a1ffc02983351a6d21be4378bc491b31a1c62547418d0e2cfa321c8d9133916ee623868118ad131e86282b08217042c26389bf0602196c3218a710bb216ec5e990448b7741142dd8c290b8612bc62744c78e82180417e892b0e8224b42634963a10e297c3258a9e925b157c135c26b134124ae4ed87419256289c3a0492b92561d02135c92d08d609ac4a9c67f139924b633f89b08b7314542dc85c0925715a42ba830118821eb463a892b0ca7194c4d8888712aa0d144b2492b988224a618087ad18ea268c4a98963068a0a144944887935224ac4aa89650a2a16e48cf465388d609ac329892d138e25a48b5888692530c042b487ad133624a428a85b922bd1d064bf89ad0e82267a31cc6391f291d06235857504d62722085c19302163bba240c4311805042e17f8aff0bb2042c240904482172bfc2ec86870215096e1fd83f9128d042e19a82ff2222058c30a82b10286042c57f825b17be2e9c5e9874120a1096e17f825b031e071c0f880990341096e25c84b3181906868288e6b20423fc477f825b019606845bb499d988e325c2748c7a91b3303c8598c7a90df1a045ef46db8da613da182c6b30db60c1241ac2af0562011484e46db8afe2302263c9971eb90c164ce83051182014c1868193095b131c5d88ba5095a2f0a263c4c711b212bc62244c790de306a182c8c1066a0bfc0b186150562042c888818f060a07c40fd81bd013240842638ff11cd63bfc36d8835201d2bae21c8c4518363204477c37515d623ba4ced1a113ae0cd418090f3222236ec32d899d0c1e18543ff8d3785620cf41ad8197016634dc8688df8a34346844604ef99df21f7a65acc8f0d0232d288fd0b51c314326323828701760c0419a90c903e20b1a81dd11f05691eb619a903b15c2071c3d68b70a3430c0482047ff866a0c0432d86150562184c88890f309a20aac0828d910a821ecc19e81bd0ffe0e0c2da51638cfe2762620c301066a02ec84382870c8e297c0728d509707143c5c144679ac62c8439b41c39b863ad41c884d70b5e31043a9804100ae070c04c80b501aa1a942334a1780d611341de477b8ece1dec4188a171111194e4e48653138d0f2622883c9115538ce2868e32a29706dc118501186ea4042899c4d70c52279a122c07d00f20912892c4731d492dce03e80790485023e5b9808f0181352e338866f1a9542b61128a44852b0cc414a449788d2125a14ac2950426405e87290ba9fc311fc41845fb854217ec32c48c3a15a0272356c6ad1812230a48ec91d133d3d762ec90509dab18548d04eb98b5a3ae275ec6a703fd3ae611f82470d4e3b526bcc059202d225605f88949abb18847f04441819e110259bcaa71af1299e32e8d5c8f9313643e4490780e63af218fc31f22951cee23a890687eb0fd42cc441388261cea071c05101c509d60638274946b032c51a4a5f850e3d7244ac0b91129296e1978eb8948b032c52244bf897e297a329c63d0ca512fe59b8a5b097e299a88fc04716e1445e3249116826b3b0409a828d1b150cf617e9133022e2b8488f833c968f02545a349ab896e26aa181c5ad060d0666181913322c6071c0cc825f028607fa3d6c03f007244940ff433da0760bf40e3833d022e1eb489280d301350cee2d981c7067644cc8a48b71012a091a88fc1c70332097c3d6cd97038e07fc01b806d0f5a02cc88f48678d06219a4c2c37506e626128d2c5652149468e25e89a2a19719f42584b6186ea0dcc5b050a59efa2abe0c990da867b0cf45574743a06204543a147ffa18a1ffc15a4fe1851643148658b309b470c0c5988da29c370bf419a862108ee11d43ad4df7850a3f826d1ce1b0036))))) (q (q (q (q (ReplayFast.packedGroup 6 0xc601882fd066a25a40fd803081fb0d3c35c87970b3d00c617e80310cba0cd431580fd0216168425681cf039a06f40e3841705d615ec0ccce7b1561042e07e82fd00620cd40f3810b01760acc81d819920f616021f1c1cf0b01042e17e81cf006203f40e681bd038e0bac0858a4085d70e641cf83610b4a37c400e85250b3a098c281410b9cf6073c0f3858107c600c419a82fd14ce0654230841f082202fc1ad86af039a071c05081e701fa042c14d86512192176c369889121ca241c17544e98cfe3032175c2eb16ae0ba437e86e10d6a1a7c27484fd0676211c15e8e3a89fb0eac5bb8f0689d3393c1d58b771db10bae8208fff20560ba4370869f1cfa13a45bb8f0883cf03f417e80310cba0cd428f82eb09fa1f7c35582b503fe18545b881e70aae00fc2cd8d0b06a642fa2cdc5a711c513f607e85690062157c17e81cd037a071c2cd84fd0c01166e28f8399073e0d842d28b87003a2654281c2190236224227ece7b038e06f40e680fd0062147c32e82eb0f660cd42af8569137e151417e810b07c6299c0ca80a1073211841ad85d50822108420f859f10e2241c0f88fff208240ac126850309d238bc71f82bd108d13a60158fbf20da05fc51a43e381fa447a1aec95512c213a44ab40fd85fa0cd407e80bb21ce0a2c2158c2101fa02ec3d990e716620a2c17e86ab00620cd40ff8199031e0b643e1858085b3079c1ae80c10da642fa0ccc569144d03f60188199066a063c0c98fdf0c56059c2d081c7037a308417e81f109fa03f4154840905b21ecc6d185d1068e17d46f88b110eed0b662d0834d05b21ae430881a114722c447e6435d8baa079c67183cf018106660e78c2105fa00c419a81f1032606642c0835d031e13f415484091efe1ecc6d185d51be20e641dfce7b07cd0d7619a81930332073c2c08c21006211742d287e5031e368c2ea8df083330cd417e819303e2071c0e78c210062160c14d8651033215a4879818f06b61ecc04c8da3003a0d7429281390f1e13f407b83bf07320f8c1ed85a5115e42ac8688411030217cc1be868b0b363a1c73683c705d21c0c396468b8d321a7c38e86e1078e0ba482441539d163f0c7c5904d02a640ba2f9c92b05d21bfc1ea83c720c60eb473c41819ffe39f47df8f87208241b4815817f0301166e67280608997394476d8ce516e90efe3098525068239ec1b583bf079e0df442b834f10de19fc5af89fd1756132c5df45858c26007409c85251cf60dac1df90ab06fa215c8208f8d057a400a281cfbb149e3e0a256c0bb0b42197419a862b0d560d6c20b8a7b06a5090683f8598834316642cd807f068d00c619a81a100620bf44b44031866a09040d082b3017600c417e842b8aca289a0d0c24120360bf41208031038e15ec4df8693036e0cd4315829b02160d6c866849b0ae215940e681f118ea03c425685ab0bde43bc215908703420592215c39901ee39ec215897c895b0cd4018835b048231d42b889bf0d2617d46c88269095a421c1a944ad823600741cf8e7b115a1da454e837a893717cc20b442b92f625dc4ba8eaf12e5105e849878885ff3f3c816424185fe0cd412081fb0b09090617f8031066a159427e824101761f7c1458a26848300c42bd819304820fe65d78b5a8483434401884090552308419a818f038e026476390cd03e215ec0c9882b0ae20bfc14d83f9034209a47ff8df9056e41041209018834317942fa81a10b560e64215849b082e0af453b8f88885710ac72943f98d260bfc19a862b12d612b41fc839889fb43d428144ad8bca0a6c2f881a100b73ffc02d849b9c7e0af427e405b99c2093402d8025138d10ae7fd83a92001105e12082e30dc21a7c5bb8ee507523baa182ce4f075a3ff2064c0c9060a126c7bc4305857a0ae47bd40c990923fca02dc0cb04ee294402d4031819200c421588c081930324018911111810326064803122c62752064c1cf04d606dc01880c9193a315461788ef17b1032614d8031039e09ac18282e90dc21a7c38086eb05fa064c25681c7039a06dc0cc8aff031e176404c899d01922ddc65a8aeb1e310bae17584168a0735dc0a340318062140c7be46538d0619f454d45b98166065a2c2c1430569140e557803089fb0b8c12086fd1c721e5472144e38196093413786eb040617146e4426b8ca246942c0410b866a04d41438834806300c408582df04d61f7c13d84e309fa157c4ed89af1342274431e846b0b7113f608582df066a09ac15a84e316e200e461d80310d5616040ff916d06b509ae018810b05be073c0f881c70b02138c63a89bf058e09ac0b242c7866a0a1c32582c705a909ae13589da858f0a1c32582c689c700c423fc1931ddd10f654c843b8d0e2a0a20bc3350c56258a1f1c8b906c207141cf437d89c62eb47a18bc886f72eac5e78b9f15e62efa12dc6871791092672e8e910b0a3a120b1ce191cf500c6215816302160b7c0188a4103330cd40c98c2108ba386432d80b9083e184c30786111b46096c1b5403182c6042c0188a4101930a6c610818f05d21b8434f806119ca026c0cc80988063058c88881f1148244440e3833502160b7c1ad90cd0cb618541588c7102c6073417787b30ad215d42ec829b0326368c17486ff0dfa1c1c38085490db21ad438286eb133a1d8407b82df08120d6c31686110c26176466b83530db6) (ReplayFast.packedGroup 6 0x87619a818f06b600c41978289231e22443558349043a12a44828429162214043b0421d963a12a208bc2fd216a00c408b80bb210e23441438199213e11cc60941998c9a354208bc33505fa0d6c2dc811706a504c61a48d530261045e17e86ab039e0bf43558335112218ac57081bd0332059c08b419985fa22440cc848b0731066685a8777033107360e6821d07560eb4813421d9cc60e9c72f41cd85fe39920e2c9c906ea267a0c0c5e30be904d674e8d131ea9016e00e839e806304d417e805b00620cd415a8187203504d6546805b839a15d401881cd060206340c383350cb6185415881150f8a0bbc09a91110c5607c41ad816b00b6106c36d818080b70734180865b0c1e444402d83350c2a0ac401881730c560d6c41982ef0f661f2c0e381f1031a061c08a87c501ee071422e85850b69073602d855d006107160e687430731058e5ee8b9d086e2f1a02dc05b006207140b141cd89b2136c1cc41c5866a0c0432d856d0c1e185461182b1022a0e620b1c05b00620cd40e28571039a04543e48163091d0736018857100b6061c4df83990d26049a0e2c05b0062136426d8571073105be81c8bcc80b70cd417e805b006240340c3818d0f8a1a4c315896b006240340c687c5083d016e2b881c50062136426a81870f8a179414d82fd1fbe15ec0f881c7037a05cc0bb816f1116224409a81650d72016c82041c580620cd417e8173056900c617e803082c7186423a80490fa60e720a9c0c32246443c63b411785120cd4872886a80ab052c40e404f92fe25cc21b8978806300c40298335009e035c4cc404f8062014c19a862b009e197402a85a102ce0c1c3b184ad216a13c405781cd037a105c2bd81f1003a079c0998157030104166b7834d01fb03b41694055809e19740188053066a18ac0b1821d01fa428402a881501761f7c35582b50f66188430a828b232a105c6048581020a3db40ff90bf038a45ba082c5a719c6037e2ab81fe80ab00c4027816301fa428419a821d0cba014c31581c7039e06f416387b3082e386c1b080df11220ac4247861500a9037e19a8163043a071c018804f01fa014c0e782c70f661d6c05081bd082e0d8470d8581026a07c40db90a10cba18ac14d82a90aa2338c2cf90bf10e204140ca88e90822180427d847d1efa037a082d0b102a60f9a07ed111066a058c10e85750062013c6678ef51f1e0d1c4b38c090ca21974029847d053606dc0e381f1020a02841ad81350cb61854158848b128e045c27d819501fa104436990d12176164452080df81be0926124892b2081092612482e90dfa1c0435a86eb067626744238305057a3dd471e875d1c81092617486fd0dc21ad434f8b7704ea09247554275875a3c42124c4cb16123afa06fc36d085a1abc1248e672082407c7f790431f5a3ddc12680cb0932037a124c24905d21bf435a833b131214d43b687250761092617487070dc21c2434f8b770492130478984991d51092678d8edd1d5a0af41ae4117a162434408b815388ba068c27e83051036054a0d1c2eb138210cc4c34163809e00c40b181a301761f7c355907b0f6618840b2875b0556117473d41c5832a0b620d1c1630062014c0e782c70f66386c3ad82ab08ba0efa0b1d11100620cd40278ccf00a6071c0e681bd03e2041415980a120fa04d4155865b216a42ac0b1811786fa249c4a789730fb22452082c0532191013e0188335067a0f8c268804f01761f7c15a82b30c360a2c08b8d91082e04141c19195085616d2082c03107c63be4027c03107c60cf419a862b0346013c15981cd037a3f7c0ca8e1b082e026421f81050af6159470182a90c9e08ea0bdcfdf037a1594132410587c600c419e804f0566386c155404f8346179401883e3067a014c19a862b05360adc84388d1050e041463881c509120bbc13a854112ce0e747c785db11723f7c0ca836510ba056c2048351087e188c0608307059e104422585ef1562092402789ab13ad013e0278fff05c6391c72e8e2f1cca05ec71f424985ca092432b892a84933ffc12482e399ca0f24171904085cb17cc49582e50e021b84375869f0ef117ce7ff824919ca0f24172904087931bf438091390dd61b04414900a84eb16ac1e441c587c600c414380530c560aac30986190c3a07c45f4417b82f609d20d1c33d00620cd40d180490be60acc0e2833d0be60acc01883e30346012426881950eb6026c2da917f1b2117ce0d1854100620bbc02982c6834700c41f1833d0556068c70d82b3865e07b20d1c2ab0c26196c23a861d0c320cd426882b30552041408b80530c562fa40d190af09f23c0c48082c68bb7086c10f80b3017e296a281c8610d06218a163c58103e20b1a1f1c3e301761f7c1458503066a10aa281c33500620f8c3ef828b056a045c19e80bb0d5607b420b861b0a06465424583830b6a3642281c3e3222200c43ef86211d4a1174246866d0c3e150c35580bb098f39ec0b243e383e20cd401881bd039a014c0cb80af082e007409983e303ce140a20fc4f31cf60df483643e38af6131c20f83e2898f00c4029856903ce131c0f882c70f66073c3ad8ef5026a140e0ab84fd89e60602263c0310ad224b41df41e783ce32b20e2c1c5070e105a19ec03100a60cf220fc7ff0061105e59884c685d710c421c898c856737fc24941e7940e2592085c4d1216d)) (q (ReplayFast.packedGroup 6 0x1d0e59b86510cfa1a145018aed150a1d0c646475d952229848978a648d7304043ae8af88947128c8cc86b88ebb0404560912f1ee11d6e33e8d56897b12f42b9474383723bf21e8d08b084e0f42396ced7216a034c474471d889617d2384c5010b6e22f2383c6290cba169c08547038326355a380c3790a691bfe4f5808315810a6614c88968db71a0c48e46d988e6450235dc9110be51ae633e86af936212dc4c142cd88de02f20a3c2cd028d1a2e33e84ba8acf0e5c1c3846681e713446b780f31c063ee42b345e385e6178a311c4d90016044c881428f8cfa194431140fd851e0cb41a6885d0d7603f2324c67d02c9188e341889b186615cc517460189ee30dc2fcc4290be917be2398d951f7217ba0c0c5b9216a1ddc0c045f384da3ef423985ef993e04622f3c34d17d9178e2c781fe8bb70bc40ff458f827e163a2dac685175e12dc62545a98eee063c0784591866e416412345878ca242a22c2c3b70a1515ce07d856d8bf2387c32c45598bea15560ca85d08aa316c4123454d820222922a5c571214914ee5a982e1160514860c98f7c8a3f2ba41708b3e8a0719446fd44fd8846460227dc6850d06447425b8bc489e32a3424744cb9b6e33aa263c5e716ed130609c8146895b08fc87080b30441128e33e849ba346260a10cc4bd1ba1073e00e801b039e16646878a7b0431122632e915487eb08541fa443784760f9a219c017003214a2215c8590141082636089e30411107e4db83c1131d106e3418bf2882f147c2ac441197f2319c1e08c9c87cf06a466343e388ba412a1e4c14b136d0efe2d680b304c2467412183ff0be90ec6642868719410e9e88d8bf48707136c8984325815e01b2157c2af06490dee2f88e7a86cb078c0f2824886bb020c1f6433d87821ea2174c2e919390cee30e8525073a124a19ac8f50fd6214c402887d109a22d217ec50f08da0bf20d1c50f05f903ae01080eb01ca1292027c1a3009d0c9e7968f2a81fb03f41934173868e05cc010432f87721232180c50f0a990a362d2828c85ff12a44df42fd86f23adc5b342b5803e0ad2177c9f713ea27e2176c97522ca25ea175d05320aa0eac73742e99702081454442e595c62e5a171c50f0a961f8c29742d98a4a05ce86a8172858f02cc05a85e0856b14940e742b183f639ea157c2af05623092159c8191a2a32a2158c37106ea2fe2157c37306ea2f8a0b1d07502c50aa622685a52135068651c85d103410a3632e87a4839f16845bf85968203073c0c98100851715fc13ac57d1ddd09ae6de8b8a8493086412041cf802615f4009857f1efa3c9a0e3c88911ba161a0dec1f122f506660fd83bc82f719742ec80a482e70f345c341658d0a2712098cdb10cfa4362093c6811915044634089d28203004c2be8100820f2c0486b907309c23162080c01300ab15fc777401385fa004a018c23d048e169c8384013802607ec009833512d1004e02a818d0026015417e908700620cd40834031820215c4080857b00aa004c17682fd1a322a544688287006219343158b33020202ec0db9087066a05cc093896b1cf605ea080c0131196004c018805505fa346414388d10c5604046dd864d166602bc05c84651cf6140a080c01311a20a1c018805505fa421c08081bc802701540c682fd00aa004c30d83350562041e0b889a880271ecc0098055020e004c02a82fd006225446cb801d08f218544c940138062015400981871daa441a009c2fd02220154009857b0261004e448801302e64582098c33505fa01540888187026200c40b282b5066a0154315811502e6049c4b583991cf5044602a833505fa0664158811102020acc01881bd9b7618ac2c0852112a1066602a8187051a18543108993006105ee1bd868117722e8c5e08af31731045e1b9837514c5015619a82fd00aa186c15781c7066a0bf402a861b03320ac202ac11705fa00c419a805501760a1c0c981bd039e15cc0bd84d11069073e31590cf0c9a0a1c16c912b047644b20dec0550062193417e8117037a0cd40c98689231a297a0dec3350062064c05d864d050e36ec315812f106a11cc89587370352155429d826b1c5105ee2b985050951015619a82fd022e064c0ca81bd05160d6c31590cf00620aa40db8c77039e071c0bd849b00aa0d3c27784a318ea1684078c5d10be9015619a811705fa064c098803106b636ec14d80f106a6059413485f50b4239ec1b683990946092426f867d139a26444b889b9124201544ec41bd84ea071c08b82fd00620cd40c98131037a0ad6158862118d106f608b82b304ea011419a82fd032604c40188dbb039e06f407587b10b010aa63ef86150c420cd415482b484eb0bf419a82c70569066663889a8822f0bf408b83350c360ac415781c718e210fc7ef411785fa00c46dd803104ea0a1c46890870176045c17e83351dde1f4c84f819885170cd419787bd03d909d608b8eef05fa00c419a8fdf04ea2244171828a84eb16ac13a8a5d17f613d2171c6d309e90b6641a8d50822f0bf408b8dbb0061045e08b8eee858f00c43ef86210c2a0aa61a484a6822f15ec08b428b84ea36941584275869212a210ec6490666156208bc2fd0062045c10e80bb050e04b40cc421d866a0bf408b805306b608741a986d304d21ddc2fa85a907320bf408b821d066a0d6c369877706a609a42fa85a9098d) (ReplayFast.packedGroup 6 0x310c1b38c71080d00b633e84ad0ca20c1c1b4802d0b660cdc0f686451ddd07b625684d70c521a14400867316fa44dc1ef8c62805b0da4183802d095a0fac0f686450d061a1459d87a1150107b601683eb06d207b475143eb8cfa15b41b4c4ad060e135c314802d0cfa0da42d9810b13ce0fac2e9827d0d8218d42e746c18d061c222e7c7dd036e18a42d9810b09ae14442e78ced03de1bdc36885b7040222ec1b6858a8ba718a42d9810b226e135c4f38b0f13e20f7c59a43eba26e27ac5558add07bf052c21781fd1ad50da61f58307005a19f4256868306d219145a987a115350da61b4827d17de1c9a1b4ca4b07be2c3a183c307005a19442e988070cfa1b041b488008ba71ff4183c5d307d600b433e84ad0ca22c9c13e8bef060e29aa2e9c3eb095a00b433e86ef13e2174c3418a2f0b9e064c37b8d5706251bbe33e83690869174e4f287a113e10fae33e83ea8ae716dc3bd436984fa18d42888eb30ae61bdc378871b1fc21a32183c1931aae0c4c61985cf0ded07b65f78685151d00b633e84ad0ca207b42d9830709ae0da4515802d0c8a2302016c629172200b485b4369860e07b4256833705190c1e0f6867d0ba60c1c680867d032627621a7c65d0b66134c2f490b70c1a18241a74307860e19447778521060f19f425683690ca20c1c2be89a48d8327c46608573164d174e0f686b3114a12b43288a0306d31f0422885550a0107b60f690db03da1c0c2e98877095a135c314867d0b4a210425686530b4a43f40dc83690d061e6c5ca865913760db48958fa514da31c485e45d3914a07b637786c10e0612b422886ef0c8a07b42d584d70cfa22ac0ca8405084a15642fa8b4f152e174c13e81b911e232aa1b4c1b906d11bbe38186b30ffa12b432286ee8e6b16ac22885588e071c0c86d87030a411c260c989dc8e071c0c36087fc8e071c0c33e87090e4f064c49a47098cfa43f40dc879b086a18d413e865911e2064c4e9856309351c0e25687b708a2134c33e86b30fe629ec56e87031292128c2854703959219643cd83150e0643aa360c67d1d3e06e436046ef88a207b42d585588dab0cdc84282aa8b9f0cdc2d984510e11109e184806b066e08fc2b58ebc869f085c6a4842711320d3a256c101095908661ba821885130a246ba83d1003a055a281c7c10a023b5c2e781950f2d106e342841a82c305846ea44ad8cfa12b436a82e10a06064c57646d58ffa064c28144ad8cfa008c1f684ad0ca23bbc0db86c18d0a2bb413e86b991e217c62b28c8c895b12b4290459192ce3a62256c023036e12b42b28b491f221bdc38d857d17fa14d2256c8f104fa10d60c9896087db19f42b683eb8326253217fc1e30da9095e256824684670de424241ab82963d42011c0230a9608cc5534147a1e203440f78ed70e5a07fc87185650356051a119c67d0466008c86c4233846619f417f80230ca21a1477785ad21e20594184857d0b222f2487183731ea640dc14f8fdc8467008c33e90d90cfa008c17f86511dde19442f2868515b22a140dc80830afa2f241b9885b17e20fb43b2876d0ede10d438b87350dca1bec1f582331e023b8437586e70aca17143938c8d0d82095c31883008adb1a1457443078ca21a1456c88070a3e15ca17fc6510202280c011c19300450bbe0dc80831d91045e0688cf10779008e7be8023022e0b7c17f80bb0a96159417790ef0afa3e1416f83070cfa24d449089910372020c7654307860e24e425b893c860f18bc33e8ab515821d8457c83730eca1db428787170e4a153c6bc83b281d703ac8cc42ef822e008c05d854b060e1594177857d1f0a15b433e85f085db261417645f18936172e49a892113461fe44dc456d8cae19f46ab8ac915822e0c57c41178326045a075c4d10c9a44ac7de8d950702046400d801501ca03ac49184a389de32e208bc1171ef90f161788ed7032a0d341e28fe903fd0f16068806d0b3608f40068bec822f064c2a58f850a96008c05d811705de1594183857d0c5e19f4357875d0f990bbe2be9198822f152c7c28023060e0bc405d82ef0afa045a183c2f105ff16b43e081ef066e3b5c0ca8b39069a23a45f685d10896140208bc54b0732047433e8d5709363cbc7a2856d0372045c52b42ef804602ec3fa426381f606e4632885a8047064c0118f7c810f064c04340238326040401180878cfa140a011c5650a96128c0f7833721e215f40c98eb9032615f432885cb0be2008c0ca877f013641dc00582fe8047172c2f882630b6e29f40c9857d006e0cdc3e085ad044604042f286590d72438c0ca90590d261dfc2e8808701360c1c28580230dde0dec815824f0f723a1473a8e371d12391c74784c505de45a41e246b98f361b3437987670f3e08042d681010cfa273435c88bd144242541838d570f2a085c5a78a2b1d6630c23cac313161d172e0c9857d006e0cdc2d686510a0244f42258b8d0136002c2e588e9066e16b406183070a0e0bfe1bf82fe8b971a4c2e590928f1f123c7dc848d1dea04623c4c47522a51de632e8f6c87c30cfc1f0441382021e8a1afc35f08251da601f879c8e87057c48944a38202152c328874303261da4080854b0afa128a3aec7670eb91da63bc854b0afa04043b48aa68ef3152c2be810103263e143b4ca7d0cb21e6c3b3867d0ebb1d8487e875c8ec32b0457c912f1569))) (q (q (ReplayFast.packedGroup 6 0x23e0cb83370b5a3b5c047818f1672179a0cbd0f3122243bc27981070cea37ac56c8db10a8e0f040418f1507ae113c39040e180220adc17386e10d3e061c16f865d066645f42d0857d032e0cdc3e985a9226a2c4430e852501c224fc0a341978b420d1c0cb80670ba217d422381f503f60d442f141978b42135c32e8629032e20cc50f81f11365065e0cb81fe868f040487989110c02041c6f58a0315b236c40dc8083068e28ec0fd8ed2868f0d1c7868ef71d3623947184347a1de3b4a199d0f31ddd058e0b18c9509022f72158c1b1047d049e0938cb084e706ec629421d960a1acc57b8be704e50046008821d0cfa1f5a10ec1931b7a004608086570666087400882b10cfa172c3fa42b1831a0ac2199c67d22fa004410e82b1126a25340dc897104fe19547be818d0be626c44dc846f0f8e15944e9431983d23dfa158c67d02ca0876080819304390a3602281d6843b195c33e821d030e004432886851596280c40388010ff22a1210ec657043909ce2e1858a843b19f43288a0322fa004474f818705be00444888651037219543428eef159620046258b7d029611bc13f9135043a135c13983931f2e078c29d427386820c6438986030be1087627980231e1a2fdc0418ec30afa15941be8a6f1919065e0f1839283230a440f18ade8317355c33f891c81eb11ec07a41818126188a075c337162e0302047c18f08a9017e1c583bc80230b7c15b81010a42017c19b808f01d617942d687bd030206540c6917d1dae1aec08e83510182112c28186f10ab606ec0fd8bed233a19f46ab8443219e34a465e8d21002234920c0c5ad066e04048c6819103121aec0c08023047e329c3bf88aa830316b419b8101039207c40fd8adf1a460ac409040eb811e017c29081010ca214ac16f858103d2064c0c68ed706a203ac2d984d30ab607240fd8181023a19f46ab84431a6a20ca0c0c62904da042c861823481d70b7c76b8351031a06540c981010ca214ac07583c50732047463b818100fe02e43d58461026a1a0c43c4181839207a406084ef19f20ccc49f821d189a175470b408f80be148416f90db07c2023c0c081ef21e2452439641818b5a3b5c1a887c1088e17d41f08565066e19340808651037607240fd8181152a19f48c68693127e23b43568479216a355c51484a71a7e0d1c16841818fa60a344d488ad012e065a047c2df0a42017c86d83e11dae0d442d6917d066e060401181ef21e2156c04788370f0a164c37841818a42436c2b2805f05be0f84139918d1dae0d443e085ad0c9a24fc23c81810316030444a881f14ba17d20c0c7c1127e072429583990b5a0cdc85a818119ea1ddc1a387910bea1654626427385be148402f90db07c216b4139802303de156c41b902884e7436c02f84730c520b7c29083e11dae0d443e085650b5a45f42f2864d04460adc0dd81c903e207ec206812f059612240c08bed2052199427580a50c0e31ac35b8a79160e09ca206c629046a20cc3b190b909550f8676b83510f8216b48be8337025a063c1f084470bea29742e8881f0de2384a1f0c18f030e16b40118b3903920bd60f886c080bf017c0c682f50a420f842068f7c8b271824588440d8aca194438443e18a42017c29582df081a45f476b83e1205205c4891440d9efa0bd60c3805e8563186c3068a7480bf1484328852b05be0cdc36a82b10b661d74325856503d2156c0fd805f137e1034349817f06a2436c17a819509a6142c39386730bbe18248a6417f83d2192c8118a930265017e2d981e90ab607ec32585cf0ff615942a282b70c521d84383810b1dae44dc0528c6b0b263d44347866509d62fb47cf80cf00be29e42e3817f0d391d8626b85b303d2156c2b28a7f0f12192c2e781e9039241f45908a1f229e3dfa3aec5b3066e040432882df0b0245f43e08ed706a2111c1ef811d137e19f46ab8d3f1a82433c3008f5e87bf16cc2fa87c1066e088c8cb828d226a448c2c988ad0de200dc55e91671ea21a3c34e866509d605fc1ef42b18daa0ac42b28f7c8e4f395420bc5d5082d0ac601181bb0daa1484328852b05be16048be87c11dae0d4439382b1032a115406082210896140a158c52b0732194401190b50eee0ac4558472785be3b5c2d6802303761c9c383819517da1152393ca070c021c0e40d906c8dab148436a87030326159486d47038b66064c19b86510a5616048be8ed10f82063c1a884470bea174437887030e1319f43428807175e32348088c4a8e071bbc8cb46f183e2097c0f746ef8c3208d42048a1e8dab064c32882df004606ec0e481f11dde1b0619b917d0b5a3b443e0818f233a0d440608bed1622184464983468c93002400c839f1949103603e8009003201e403f8fc1073e103231ac5b3032a134c2268ed70a160d44277842519ea429a2e9c0c1202613bc40f8e970c422ab22e7c01b0522078c5f5410382062c522b6c23f04be07fa290c57d0a42436a29dc9b3037a123a290c57d0a41147e080838921fe42448338a17224d0d7e7a28f3f1e723d2c7a48f4f0a3e17ac1af451f819e032c73444ad83f23b5a1fac60f18150fae1b68c4287bf09344624087805a061c0c68648805b0404016867d010e1a1428f4087810e00b21b4c6830a750d9e2d284d7224a36548c98f3d03760fd2183c3890da900b6080802c83db11341c490770556) (ReplayFast.packedGroup 6 0xfa40f8802305d216a417882f5043905fe178817f0b52065417883a300da002c09981f505a50e8e2d490f305e23b5c0ca90bf02ba0e8c2e5c2d303fe04cc2e3c01b0016075a1d1c1e5018213f438e858083bf0bc40088ff1069a0d4415b9021049a077c2e286eb074600dc80d8cea87473fc4810824d1cd607fc065826f0446359c1d18c3c8b5343cc17881e7002241021afcd6d06bd164e48e8d570b7a246a208c06d1bbe45d21f2c9970bb2442c51684ab11823e9c1f242e994362e04633841105d2052c7d143a9875241aa2adc75b2251139619b8364875339fc1d4905c890343043904365a33646720eac4e5039615dc2d88d7f012a07542ad848103fe06446b1836483ab305432681e303ca075474a822083ab189c32e8519211a07546f144818c9a12022a1c1931f0913962d88337182a35fc76b8195167233c484685e6885716c40e58627182a156c41b90b68797254c4e440118022064c27240118796164c00885711f090f2e7be859283db1134269907703da0f2c27c439b8bae342a1cacfed018103d614980f4870b14641cd907a86cb16bc0318021070a07ec2a142d98ae206346dd864d0abe1aec0c99129023a0d9474a8a2d072a3a6c3fb842b132e17641f282d91e510e5688580831336300a1b2c18d0abe1aec0c9811d1b7644a431384d30b5e21040da89970bb244d479483e5145a0b660a584aa836b134c31385af1082063428c89a707960d9416c8395230e0a440da81ff1b1a0b6a2c9c5930ae2164c2bd801109ca064c4e542498232453c00d82488b1f163c499459389ca064c2c985750b52277a07ec6271082168c07e45a98aea3c5a2c9c01121e6254c650458f931e0474894809f228e247a124c365230a09222bcc519048114ee223840a89cb43cc2724521a252047451844e5a15243cc0088b36872b0b640109187072a41ea243c789182e462c4ad44838452401a203c67f14110e6e1cd824887bf287457880fb184d0df644286810d0e328a17ac93309ca14ec4b740eb94b227845198a570906293202ac4471316101a008c01100aa03ac17a87d0864f01e4004807d002e238440281d7064d0cce19b886c81d70154080801105be0ccc243857b22fa063407591290c5213441be83370aca3b5c2be85ad0e0e42dc0ca81a50de20294635855b07be31da1bec01100aa121c2bd810112960b7c02a8333090e03ac0c6857b02020044894837d053e1484499853b93ae13de0b0891e86fb1344314865d0b4220cc0e740eb85be0ccc243818d22fa01541be83371dae15f42d6819501d6112c2fa8503157a1bc40d2855b115631da1bec48700aa004427b853a843b0634268857d06a204042bd8a3d22fa2acc2b2837d157e0dcc10e453b820213fe2bd894a89ef0b7c199848722fa15ec02a801109fe294c0dc84f70a4345f42bd8b8f031a27cc2be8b5d0a4220945b445218af645f45cb83e10aca22a417282e3171113fe199848700aa00442bd818d0aca13fc88a86f70df21c6c364852121f2206463745219032288a27fc1b9126513de8be81cf09d70d440ca8444839f45f42d081950ba211142fa81e508a2141c16990891586073c09944e589fe193407e44ab972e19fc5c94487a1e601540088f268667015400883330af61a5a240c293193511ee639881888ab19fc46c4111822226f2227d0c10e7506961218247034a179a168c2d1094d11162d080c10ba2240c0d94103888a040a139c29104e51116089838f1f6910361c0836a880b059c77743e182020f821e5c5a5016a0f2c222840487c306342f943c583720b8a1c5c9b11306268c88c89d2868f18743108be886330dd455b42fb86ea029a17ac64711b50b9e66e8232837b0dcc62e912e8347287c1ce849083430a4c072831880ab064c17d81a300220adc17386fd0d6a015403c800900fa005c080852b11d606f447f87c111c2075c402857d1016218c35f81a1025a36720dec05500221f820d1c055002215a42b288828343228446788230172002400b852b03420cac47081d709ee242c2728fe68343143c429827f0e7a22d202ac19300a9023e080852b055e023c5598bb517aa2e744fd80fb08d6068a047c1a10f7e1db43b787390df6434c5688a0b01f6023a0b0c1b902c10686628888f11dd023e2428bbb08d615e202ac08f0afa0154047c011011e040416f83330af6061c8be8565028e068419b85ad1dae0d045018ad901f62d6c1ba82f519162dec0de87bf036e1d94589823e85eb0dd434084b9196220b424341a194062b646f580fb037206f43408be106ea06820decc8b16f6143c3f741a18d0212e44218b96828f15ec40340e197da2b12053c4b90c6e13943a6408f8326004416f818721e6023c0868333014e0cdc2d6818f0286244408384f30d3a465c59c82f5028d029e2b28911014e135c070837d06a207940de85e281c316ac086891122fa03fc79e81731622078c07080670b1e23a40d040e1a2fa05cc0f185ab0cba135c31481ff106606f2053c10d020243cc07080a10a56244408384f31bd6280c56c8db10a8e19d40dc808307823b4c78a80a703ad038679e8b110afa16842d4408f8022061c16f80e1066645f404784d71b2a0d1c19b8ed7232e0d4437886ee868f135c2b2837d06a207941a3437d8b56111c5948196868f26cc50f41978b56111c060898b0809)) (q (ReplayFast.packedGroup 6 0x40432e804b002a04cc63090231075017e178864d00be0b5c253405f85e242fc178835b05e2064c17482d3032a19c417a81e51366017c847881e80bf04bc0c982f122fa06340ca8ed707c20ba4169867105ea079416d82911b76142c0e7809f02e6019402f409f8202047400888a7013e06641de802322523a6c799821d1e7d073e8be82f11dae19341cd82f10326040476b82e9039e36ec2c0854b05b10bd62128d3d0a150ba6080801705e23b5c28e800903ae00546dd818d00220f843d581190bd23cbc01188e085a7064c32682f11dae45f416986210c1a187c85f877885a70bc476b81cf0c9a36ec0ca917d05aa07a40f283e9151605741ca8580859f3ad424342c985161a1c145867f1306064c5e4428b92fe2f7c0c9915684930d1418b421f976e087c5db857b0cfe2eca10fc67d1769079e004832483c71abc895849a83bf1a044ac41d182ca277a0dfc6ff147d034e0698c76834309346d5418b80f201fc205412388a2134c2d585730be903f60dc8b8481d7189c07540f388e6135c3c4909911623a947dc8c8501ee0db40808ae70246062c50a80fd036e2494079418b88e6356c4e140fd8f12233c26b84731f72048c010810115ce3a941b688b101ee4264642815f0232062c3b2876f0d221bec07e8a83066e16cc0d08b3d16420bfa0d0cc99047e08041098fb716f503ce07981a081fb06e407e81a1854a09f459e418b88e604045738ea506da4264642818b10b62a0a0c5c4730246233c752836d213232140c588311921062e19b84d708e63ee408088b106ce0462091c8b101fe270a082c2f1034103f60dc80f3919e004487483ef192103be5e5867f179d016e005805a81db41f424840eb8b5e420a067c99f095e26b2054cb57208101a621185e0809701542bb80550a960bc402a80a9002215d402589bf031a04748948f4c80970bc402a8627009603bc054806909a2065420840a98aea0bc400881e7032d01a61788055009601a42ba84d1085604142af8571031a176c0df81d10a7214fc2a080570246092410f83e4809707d402a8577009601542ba80a9137e04742a582f1031a15d40088196815301542a5805500d2063402a804b05e201a4268842b01fa0fa42ba81e90ae207c409180a9072e14f429b824907c902a683d83e480d315d4178801103ce121c2b8816307c5012e02a857700aa15d41788011009626fc7a680690ae2157402a85710db501a62ba89bf05e20044894818d03bd012e02a854b00aa01a40c682f100aa01a4268842b03c602a416482cf09a2189c0f88dc321de012c29b839722f1012e025805681530bc402a806909a210ac07e83e903d207942ba8011217e0d6c2b881f10af2352c2ec899722b232cc49940698aea0bc400881e70a96065a02ac0eb015203cc034805501d602a4076818b06a21164178857f0022063414582f100220adc8948f331e7e3d2c12680cf051e088c13786eb0b8a36ac0fd8f2e851f0bc40088f3f1e6628ec74d821d849a004415b81fb1e5e1dd46d54069831603b405480eb00aa01941788ed700d2063404c82d30afe42fc099801b03ae0ee485e80230b1d062e02a80eb01520bc4008818d0afa062c10e80a905e201542bf80eb01da0a3c0c6857d031600441a884591e963cfc2f689da851f0bc476b85ca81db02a4075805501da03ce0c6811c81db07a4178857f002203b41a6818d01e60a2e3ad821da1963d32079d12913a226844b789cb129626bc235827f22b607da076c0f301da15f443340f3831a07942bf912905e200442bf815d1e7e116465c857d1e9613f44ed85eb1e9d03b62be818d00220a3a054c2f101d601542bf80110c5213440c6821d015203bc155836d065e15f407b81ff036e3c9c45282a70dee1c6c29a875681530bc407580550afa063410e857f01520d343b480ed03e207b40118f2681530654178818d043a3b5c05481e3051a07a42be81e509a215fc07990bf08b2453c09183e9081e3184120802307c908762688e031886184c23b838f0b9e25020efc4f31036413a0cbc4f3020e413a0bfcfeb126503be309834681db07c456640eb85160152047c2f11dad015602a81e902fe0d342d490f305e200440c68195011e00dc80d8a8d00da377c005813302b6384c7b389bf0995023e0bf85a9031a0bc402a864b0b9e07a42a290f3002207fc047822301d63dfc70986b11c0626fc735902109c63fc2075c34d05e200440768409026603bc70189bf1f663d340ef8743029624da047c2f1031a0d34008913b03ae3d8400580450266056c7098f67137e36dc0ef405582fe0d442d490f305e200440c681950182023c2c080eb006e406c546806d007a002c02a81330046384c7b389bf055e40f2075c5a902fe0d440ca80c121e60bc4047858108960d540c681ff01d616b428185010392069421488ab013503ae17881ff036e0d440ca80c10b02112c0c6834d0022359c89d81970cda134426985f5137e0e641bd80ea832f359c0db80c1089600440cb85910f6a08744df80eb987a03aa10ec4950f1e453c709408f82fe0d442d4819501820d3487982f10b02112c04785030de1023e2d4801105e243cc04784d1137e4102047c1f102fe0d341a885a9032a43cc0c68581088a0fa4060844b0a16065c21290ef004644d4174821d137e14840478a68843b05fc1a6913521e6) (ReplayFast.packedGroup 6 0x196c30a80f71b1606840538dbb01f615ec33f8a09030e26b2053c67f046603ec053857b0afe15d40c3828b14260bec50c40a788fa15fc1cb857b0aea27040e280a68467196c30a80f71b1606820efc2a70af643cc0ef823305b203ec4f642d9871615ec15390f305b1077e0c68187054e43cc0ef438b8cb6184c07b90f31c0615ec1538681102d08ce879865b0c2a03dc6c582a70af608ca153c57b0cb6185407b8d8b21e62a943098b53054e27c407d8b271c061d02153d0f3030e25820d0c681068d054609e819307c504f6345813d010e2a9c0a884b50d0619f40d0856f192d06860a884b703410546342867d189504f633e85b50cfa1a0c342813d192e1e240a885ab12061a9209ec6510a8e45f41f1868502020d1c008813d01ee042401181b7054e1bdc38d8dd50d060cbc1c5856f141e351462d438b9426351462f413d87c60f941f78685065e04f41c5867d0afa16d21c5c1010d0a0d1c13f86830ca213ec6238a13191e317c54090911de60e2a09ec6850cfa1a0c64b83ef066e0f8c179867d0b5a05e42da818f212204f21f7c18707c50f960c3834d05e63a543098dc087c71a0c33e89dd0afa1aba0f6c51f03d905ae0fb832e8237039c66b816b02350f860248412877f09cc09343bd810e2cf21d3ca43010e29221c9cdd50d650456818811480b7006c00a839300b50e8e03583bc8743375408081b906450e6e1cd896f0cfa25c21cdc9710cfe15ec4b6400184ba00021cbc98306ce15ec55842ed909e0e941764181867e06021a7c707069d0e562d58ca68717106c1d3410b8c52042a17ac63105e9064617b8190870b0bcc6bd437b84d20efa0d0c5711a9d05be0149151034103be0b7857b01dd0dc6239826d1f7a063486184a486cf19fc1454363897a051a1afd119028d0d1e57287fd0af62b9a081c4730205073e19881ce868b19f45a2433b866e212a0f6cb4d03d90cce07d8146865f2df483c8b7b0af619fc5bc4327854e0a94008827d12bd0c9689080868647350c3fa84fe862f134c4f34305a2fa021a17fc41f13ad0bf635985c316090bd631b863d18b10ba62848505026617d2173c98f1e16247a16dc01309a244246c842d98cfe2c8a11cc011010e08e216bc38b13990b4e8949190851f19fc56742738022021a0a4c4db067e025c0a490f68493005c03e800900fe075c2d3859c8483007c00781d6833b032c0ce80290f0d08ce33f8aa0828f051c60e421d840a0a14124420f866e154209ac631026907a62148a2883cf0c8c5f6413d98ee008a08fc1010231046e08e811b008a1aaa01cc0e5007204f4080811e83cb09fc0dc8dd5040a1f743b282df0d223f6c1ad4179834a0d6a0a4c179040205220eacff512e9070632e855f0ae2176405280c2822b136408a81c0839f083c12141b58da606ce51480a4824f27440c98126833333d48784173909e021c89441358c7e18dc5aa41338202142c26a88ab0266008c09a85550ce219b403e800900fe2dcc3d34135836a06cc0cc81731156142c26a81330046034c2be866d15ae04d40c98972836b142c26a9077032604720d9c8ab0a16135409980230afa41dc0d941998a1615f426a88ab0266008c83b8199036715041cc41999156142c26a8133004607ec1bd4173a0ee142c2be81330d52245c26a80fb107104ce2bd8133036e15f428584d520ee22ac0cc852b055e06cc0b9887d13fe2f8c7cc855517fd05ce0d99077115615f40cc852b055e04cc0db850b09aa05cc0da81cf046617f46328532839f2ea40e7876f0df60a9c152801104fa2c920e7cd15225e30bc2e68c2a836b1d1c3a5871b0df61cba0d9c199026606dc2be907711562b6c55f8ac7156606cc236823305ce1d1c359871b0b9a44bc57b4199826615f428584d520ee22ac0cc8aef13d22b6c55f8ac7156611b41b881b30d8a072c51e41b3a0ee142c26a8172833341dc09981b70afa142c26a88ab0ae20abc50d8c67184a11b407d84850e961bec15382a5002209f45a141338ae204ca0b9c193225104ce45590770a1613542be866d0af6159409982af073219c48128e7b1fba034454681fd048e3c1c7a9903704560a7c51e413395662f345ce89fb17522ef45ea80fb05f9045e0068f9a81bf00443a28ca0813f0c147ff406596a2021c5a0405f820219740c980650096017c1a882f122fa06341f0809f01be14642d185770abe075412081b51ace0e1206fc09f0202064c178818d0cba019402583e1023a36ec02f8351002204cc13983370b4e065406f855b1a5a160484986350ba6045c40640df8c9a037a099c1010cba064c032804b0c9a065406f917d05e2017c1a8819300ca040432e804b031a0f8404f8195026603046dd811d0ab616040b983e9051e07fa0b9c4ef10ea19b474b824082670304277864d1b76037c2c0845910ea0664269881f06c60e8206fc1e9082d027e032805f06a20bc404f8503032a451204fc06522fa13ac02f40658326040400b8009002a00640c6851d02320ccc0eb80650af615f43db8a39073a008c30e8f670f560c9a032d17d00be063428e80090202064c00b835105e200440eb80650cda1694011809f01be15fc71440df80fe01f42cf8009002a046428e80b9015e00640f3839d08c20cec3d5835e813f02e417885e10ad6079c06f4065817201fc03e8b6f0365017e02f819305e2)))) (q (q (q (ReplayFast.packedGroup 6 0x21b432e90c1207e45cc08c40a9823a122c08085ef0239029e0278eee813f34b469786728133125401e8d2680d3055c0d3404f8616013a02dc099040e026a027c57b0202013c191819315ca013e02781931b7615ec02d85bb0af6027c034804f03263072034c0a700b615ec2bf828b0aea01a413e804f15aa064c1be4069813e15ec034805b1b7643cc5958b230afe15d41458b41095e0dd482d409f8af601a402d865b0c2636ec04f857f0515027e15584f30c863a941d280fb08ba0ea2027c57b00d2016c32d86131b7615fc145804f05563a9407d845d0c8613cc1d4404f80b615ec2bf828b1b76033c02d857b0afe0a2c2ba80690536013c04f818d023a02a204fc05b0af615fc2ba80691b76027a054c1c51eb1027e145864309e6071483040698af601a402d8575194627240c98681190501a61b6805b014e013c32d862d1b7643cc287809f0af62d4c0348a47220206e442d87ef0ee61dbc37d82a50502216c3b786e503722cac28783c50c72153c2e481db0d9e171437686eb041a2fc411680c704ed01a66dd805b013e43cc2bd8b2b16a6029c287852b06da013c32d862d0c2201a40db85310eca1dbc38b86fb0c723e8488a8b4b0b6e336c585409f8af609f4053850f06da013c04f8c730a61027e02d852b036e06e40348a9b1262064c3408a8080d3196c307806922ba16cc20088e280d30cdc2bf865b0c2615a4879839912ce289c54680d701b6123c89f87ce80b719fc2bf80e700b627146dd80e700b60e5c21c89b1096641a461b870280b7039c12d806900b6027c0738dbb0152013c32d86130d0e312c257814709e2122c7a3813f03ea044202dc687015201a40738dbb0cb6013c053827d04b6183c2b490f301de15d402d8c87098211ec0dc848b036e2a1419b915d12ce289a04fc13701ce02a4034829b030e196c30785691b7643cc312857500b6130409c90350916027c35381f1030621fc63880c8830707c487985690d4e15d432d860f0cde289c4b3915d0806032661c86871509027e2f280c91066068404f81832081027e04f82c883430fec22e4183857a3e1a02dc05b1de904de054804f151a04fc0fa8f4d1e6e0af479040e781ce06346dd856900d202a414d804f21e6064c7ad80471d82046400d8f8720820aec15e905504ca3ffa073c18d00d20a6c32d86131b76039c2a08049032629c42688e030f1e04644328f9c81cf064c32d86110c260a6c2ba818d1b7615a48798a7109a2380c7dc878f10ca063414d811901ce006c8608a8d03fe1a9c0f5826504ce0a5c4738921073624d44e6816113b102a62ba8dbb21e62cbc034836d014e2d14287852d0eda1c942bf8b1b01522cfc25983ae815343cc21a4069814e196c3098dbb21e601a433f8b2f0aea2d14054857f163502a60548b3f0556446459340a9837a2c7c88c8ea5164d01a6343857f053602a433f806882233cd415e8f1e80d301a42f282c9014e013c32d86131b7603ec077818d032604745388f5a81df312c1af8575190d01a62f282c9014e013c32d86130ad236ec879806901de16fc2de82c9022204e40728f531e0a3d6a088c2c9026e0444353818303aa40640f881a11fc9060e35382c91cf638ec72c8e3505760bac13281f1001a006c7268e610e5608940c9835508ba060c54241d58d4e0eac80a81f11fba06868568ce0826f0af47c38e3b07563e02088cfff1c9e0eac7fc40698592013c32d86130ad236ec87982c71cf601a4211826904ce1194175818d0556064c15d82b9023a04dc78e40efa0de417c1d58e8081530444054865b0c26029c2ba804f0c5a36ec077821f0a1e19fc13e8bc905562eac4da83128223013c5468f4681f72a3424840a78af604442b480a701f504462bd81110ad2064c4e741118ad219fc0c989d281f7323433f8c88814f1a040d0404f809e196c30a80f71b1615a40538af90af60752053c111014e013c2b4818701f6064c0ef40fb8ad2013c0538111030e1a0451280fb1859077e1998a108223029c027865b0c2a03dc6c585691236063408840a78af6029a0eac67f15e9029e07b865b0c26013c2b48e03014e32340d0c687195d029e07b865b0c26013c2b48e030cfe1a04644404f8af636ec02780a70cb603dc30981a11c0611542dd41a189d23042027c0a70cb6185407b8d8b0af615fc02781a106ce2ad20d0c65b0c2a362c3098dbb11f2380c1a384f3065212cc836404f8af6029c07b865b0c2606840278a1f1839013e0d0857b014e307407b857b21e636ec32d861303be15fc2ba81a1009e061c24884f31dea130485181f503f60754820904309323dda0eac29f1f8e0af47b4404f88ba13cc027881b20d506862ba857f0af6196c30a80f71b16184c0c68e030342064c48e81d5109e0bb43dd8d56834303dc32d86131c0606342ba857b0c2a362c316856910ca064c2c9884f078a2432053c0a7034203ec1198dbb141a061c4d8423388fa068407d80a70cb6185407b8d8b0ad236ec2bf85750466061c16b423388fa27f488c83de8343029c32d861501ee362c6dd8ad30afe15d455a911915e1029e0d080a70cb6185407b8d8b03260c8a0d0c1a108d6029c0c6847d03be196c30a80f71b1618b42b4827d01f615ec2ba81931232164c28785c08343029c0c681a101f636ec2bd84068343196c30a80f71b1636ec2bd828e814f) (ReplayFast.packedGroup 6 0x197c085408981f203ba037c0ef01ea1fa4044880300e601c403a829b00de04441968851104e1c3c38882c50e461b244098d5511be224c06d914b20f5044604488030222197407a87e901d201cc03b80710ce6134445986c31125044603880750c5618a431388211126237c08186e31025022607a80e90e0e224c0818711020a21441a7887b0fd201cc03b8071116634243af86cb1aaa208414480890a1a14640db88df06f23c92082c33700e601d4413831b063a20841a08285218e20f2081c07300ee1cfc68488b281ff35c448440f980e201d443440f5831a03a2077c101104103a602780e881db040403740e992121a0446640db86da01dc03880751026237c75d839110f5023e3e0808e808f187423b8475008e0f440c0802081ab034c3288ad904e6035433e86510d0a17c477740d581aa0c943fe8651037223c4342827d04fe0ef48be832e81ab040433e808722fa004432887fd037243f43428eef0f3641e4064827f134a23c42b18c8c81a71a1433e815f005a00443288101068e06e4777917d065e09fc35c40c9802219642fd85f710a902ee0438aa6816f18a454a8de4815f0d4406040a78da61e5a04dc16b068d023e03e807f016e02e472440438b5a0d9201fc56b066e18a42bf80af007e1c1c202403f815e36540808043011e0e3c053811901d200c42bf809b010e0e341b6803f169a0cdc3148f6f153e02ec80b8a010402265c064871918022302064c087024e1d943df40bb822e03dc09380bb036e095c2d687bf132e23043b2871905fe071a05dc2b30ede1bec1fa85ad0956445444d40af8afe134413a40a7807e40a42bf855c813715f4047838d00860f2a047c57d2256029a021c043061a44ac13a4047803e169c293804680873b4402190ed169a00c42d3905909ca3f541088352809301f40764047842a03b2021ced121da2d34018804700921b4c02140498702011c02487db070243b414a88a2809311cc57d8031066e36543368245047e33f418f826106a6084c5eb8020808f0e042398afb21da00c419b83b90092023c13684f5061202e4369901d008d023e024838108e62bec876803101361b4c047409b81fe0a54857808f832613d2024c4730952128430a812b070211cc57d90ed00620cdc02480f9127d012661f804780d20082021d10d19e223a411e403f969a00c4330803f21da054c213403f8062197c32e80c30da6183c239861b0c2e45dc88b81b2806311cc32680c9022200fc0188911008e010c024808f0c2e45dc061856b020206ec09b81031dd205ea047c0470192044401f80311222010c32684730c5215ac21b40439976366c60f8663008a1cdc021847302721ec2023c911006200fc2618047011a023c8148580811f0044178901b0cf1023602389110022004c35d808d05e23f4433c408d922200c401f81110192193423986290e6e10dc7b7803101920cdc23984931b5a19b40464047806207240238337232e11cc0888629008e22fc3268031035200fc261912d073a023c2498105207e42bc057845f01b5023e48884d9011e041408f408f88e604443148047117e00fc1ce8d9a811b0bc40698178808f004401881fb03f219e2018c9110061010e0808f6e806300c401f81110192193419b84730c52010c0238737011a3654077866d02250236064804700620444021803f0e6e10cc05d8f6f020606bc60f83b90bb5011e02180c90c9a11cc06184a103d20292021c56b00630cdc01880110cc2091c01b80050cf100c604d8047007e0444326833708e618a445f808d0cda16cc249839d00860cec04783510061023619b823f066e091404d81110e6e154c23986290a46011c06480d51df60cdc088804704da03243268247012602342f382dd02820b5206ac64d025e03d40f382dc81370cdc0888047007e130c06485810b5a08fc123803701360044067c2f10cf1026e32684730c521cdc0d88529001e08ec39d8fb5013603545944047819e00fc02385b308e604443308629117e44b426185ad1ddd033e01f8047098616b42c04047819e0cdc122803f0222193400884730c5204bc0ab804701f6060c11d839d004206c487b81a1820204da0c1c67912ba030a0abcc1f066e45cc09cc12f023d00fe08883370b62070439b851b0396091409c812f08ce055c01f820e82af07040e585b1066e091409c812f0ace366a09cc1110382241439b4137a31a0462089c52907ce0ac2088c61b066e0bc430f864d08e618a4168835a81b71f0403f807900220bc41ee88790d0621f2064c65d0b4e0404064829301b604444888cc50231044606d80450b4e00fc47140db81b6072406d859b0086366a076c59921be1672073c5a70cba331206dc5a70cba331406482910526169c06d80e71222187c604859d04da03b207dc037048d03b62cd82f10e59039e0648291066e169c06d824501d9036e064861f0202039c06d40ef8702366a073c51d0491036e064829101da0324148829304da187c06d85a7181229742cb40db8192036c16182cb1dad036e2398da081af0a841a340c98c9a11cc7e2865d0e6e149419b80c9231a035a064d18d0191035e436893e819303242d3864d066e11cc31482450912166c04680430ec6124a064c64d0202197439b85270a4a035c19b84730c5221b445184890226032206bc12f019f193434440c98b4e)) (q (ReplayFast.packedGroup 6 0x382466c81170c4e18a41d58dfd1b9a0e641fe83db1a0e08ac263402f805e40140a186690c4e18942c083a5089a16140158cd91bde382c7048185009a00d402e86991b9a362412780750e92383c70085dd0bb236e42c1819c806b032c01a90e310e634a203ac185083a03fa01ac0cb018a33ea017c1430c4e1824306866b0c4a18a4333862b084200bc03e807f0fb630fc2ce84f5020a04440118334805f37340a18d890286051c01586270c4a16041d28cd90196017434d85490116141c23183db005e01d4683402b8056335401a8cc280eb040c28380971da201d2081c5070c4e040c3128627076218943158641087619fc0dc8b04828707e40a141478c4e18941db85808287376c804812a82830b8451b402b805600a46c3413d875a382209cc187025504de312819304e904be0a18070825718ac3138625023f08e404041198c521894695867f03a100e601c8070822f013c1fc8193072d044e0638770822313540c486dc8217005c004851d03ad04162698649089a062a06bc68501ad040e34286831f5e0354540409d9be60272069c67d16d5032664380d51509014e32880531dde064c33e868300a62772060c26d1f7a0682029c05301a603243e082f11dae0d440ca80c1089613bc09985008193004433e917d0206014c06981050ae2064c178818d0216008c7868eff0202008c0db867d037e03244e6410585e2017c0858105031a03ac08887ed11f6202442688808223042c2b88193031a008c0898457022219b485f850b06a2128a089c1010b22078a088c64d0bea04cc0f882d5032a2af2085c18d0f6e11442d588ab032a0e542ac8abd02ea0d6a082c193050e09ec2b8801100be0c8c4e689d917de24d2069c6850cfa19440698a8501aa15c459b40d380a645f4081867d0d0a00c40a3801102ca04040c38347100222340754053a2fa040c34280110cfa19440828c4b0c6619644e2813d097616d432e85a100a60be42b783471002321c13f80d3150a0cdc8cb85631596008c646846f036e1f1a082c67d020a064c08581510e0e12c2085c0110cb2159431741058022041433e810b0cb218cc539811102022b4a088c1b90191042e02f8150820b15c42a141038d0a0cbc0c9839a800f001c6e540e38c12189c703406f80de038a07fc06f09d902c603780b0800f01bc003407180e2379205bc03702ee19e43c28afd016d03e659e8b2d09662c6207ac1eb0d4e06b46fc40ef86e60c62076c193010103ae075804f18f903ae4dc819302a903a6113822b1f95036e06d8229045636ba06dcd7d044e3602038c8731a5901060388041083a41ba068c945055a24ba038c41520d1010620c822320ca40ac0208f110456089c7f28f6520310106111807107a601042ca8fe5044a406202ac10100620152044c1010645020634b8089020203b4040818d05fe034449982e701b644a408e858f05a602cc05a80a104ba00347a08f310436089479d40db81b604040448081031a134407580d105ce0bfc4c780ed13ae272c0bf85111e4a3b347eb83ea81a302044db818d123e03b407480d10b5a3c9a075c3d7003e00740078475046d034626886290216210489b839b029610bc06888e281d303a406d89ca81d326dc4d0846d031a04048948081131e02242c489d6810303b404489d702020c8c0408339229224cc06d89cb08a603a2040c0ed0112275c0808323123e03bc07a839b0cbe0cb407589cb0a2203e42d991971342238c19d808112be09f44ef89b70c7611b41fb816881f302244eb80f50736197c19680eb139603bc0808323126605fc19386f70e360e8207ac0f51266247c4ef80f9139615c478b40f98112275c0808161064503d607784d3020216cc07a811d0622247c4db814b01f242dc89a8d1a81f344dc68e40f58b660cdc48f80ed060e03d2077c91f01da02244eb8101064603dc89481c32122272c077839b02c224cc19b85b301eb465c4db80fb035503be08091290c8a3c9a076c0ed036e040419180f50eca1dbc34886fb01de0e6c6a382df1dae06341a0891f07920562077c0ef01da0cdc080865f031a44a41818f2681eb036c4e581b7011237544eb40ef8112275c06d89cb036e04041918f63064d03b6076839b1266036c4e5808913ae0404191818d09ed03b67d589db0202036c04489d7139614440db80ed01ee06348948645131e0b9c1f582ff1e4903b608083231f56276c06d917d12be09f41208089118624cc4e589d70ac20db465f898f06e615f44c040e983ca0e6a06dc5711e4d02264ef8f170d2e1f4439a89b700be277c2b885a10cba0404191895f0c7609f42b281270afa263c4e58101072e29bc234846d13420be4268878e80ef03dc0a440758b72022a037c06f0cfa01d40c987d480eb01bc33e868511a501ce02f86b280e30fcc6da406f809e03d43f4806f11e6022446f857111fa03e44018077112603bc039807100ea355436382c50e662044117407781ea1fa407c880300de23cc074808911be189c076807300ee01c403a84d105b6210441088511fc61c3c16287230e66036c1188e330b1903e604488df01da03a40398077066e22cc07c873f0206133c266889308de137c26882db113e0fd41b840f98112237c2b888fd00de23cc03b80750f0203fa044c0ed00de23cc0748d330f061e0438980891006041408188511126) (ReplayFast.packedGroup 6 0x15f4037829b0db501be080808700a61e7c019865111360cdc2d98b7305e204041ad83510112111c0c785f50b6e174445e86b2806719f403a808700a61e6c00881010066035487e807280670404037808705e245f403a80530f3e1ca43cd86cd0de61e640088a3f14aa07dc6a38565152218c4287803303b2153a03ac67d00ea035474f407580de021c029879b0ece37540db812300e901be0648652806700cc00882b71fde082469c8a2101ba01bc28980bd08e2009a064c0870022014c3cd90fd0a9902ae31982cc8127243c1c9403982022bc2002c193007204b400290810f61001601c81910072024c0c38005070a072403180230bb6025456640058072463401c8005004211e47e4400581260cdc01c8101000a061c3288009002a1ef40908ab90b01024e342867d0191001648880388003061c0688661067208fc41b82470126197400080fb03fa0d6c2be8261046a029405585d88003001400040d183f60344000c6790022009c32e865f031a0ce41ad843f0da6024c04b8dd909ea0002068c3570959032e0658080819b16ac03240cb83262cda062c5b309a601f203bcd4703ee06dc03b400380060a6205dc00307c102c60019142815b000c867409f8006059a045c0031dc502160018e4a80ff000c500407d800642da038c003108101ae00181b080cf000c0d44065800619ca02ec57f00ba09d2030cb0504fe2e5a02ec1ed071209d44a1909102e20aa2020c54b008101363288a0306c62002022c571020219f41b44041810e3e1401cc193017500d600184d70b660cdc3228ed70aca059c0da87a4805f16b404b81cf09b60cac29d402b86ea045a014c003062d009e0138029009e03b2014c04f0ce9009e33e80ea8007000c013806b025607f46ed40278056000c01480270c0a1894314860b032604fc0174029800604ac5468070804f000c01381fd1bca04fc0954027804e00a401a4027804e38746eb82511ab2000c2f281fb1b2607f40fa8de51b5204ac70a80630b8a1bac8b88d1115760312014c00303fa01ac0144035804e000c302862503ea038a013c027005707f40014027804e04ac0c9802b004e04ac00880030c0a19ac31286290c16019c704882b06b63dcc55e813f094900ae01381370255009e0018625025e02040018de50c0a18a4305867d096200e42534003804e00d4704811719b20eb4001802b08a2381201ace090c0a1894314860b1056129c43986290c4a2a5409d8d34805f129c415402b822e189c31483991c120eac6fe402982563792013c57d000500962be811680070134184804d19b2011401a8029005618a431580031b4e009c69d811d004a057c0b88d8f0ed63432013c035005600a40018da7049a013466c80cd008a189c31286290c56009c02e86990d4207e409286951b1e00bc0b782b70c7e05cc1ab815f04de044c6fa8d0d057e05b46b980dd02fa02c407f814f10e6145c1e1804108e231b2012c0cd0c4e18a4315811d01a2057c0b88223004a3432001c0350bda000a026c003005633640668045022e00d4014856b201204ac6f08fef0bd609346f6812b0cd219ac333835b108a37a420a804d0d321b9c7d4805d04de33fc013822318e2027a026c12b009a18a41908d69023601c2001c02b19b2033402280350052189c312807d05e20c241ab8065010a088c0018d9f049e09dc37582031f52017401380608007189c315824d04ee1bac10185c519963ea402e8003004e01fc68f8d310b8e0b041bf8d16810b033413c86eb040617146658fa900ba000c013806100fe07e468f407f8c5218ac08e834902e233a412c8d0280c318a43158cf300c23482012c025010a3ea203ec02b19b2011408b8035005207fc0db856b019a01f47f7824d04ee1e4c375407d8c4a18ac42f86270c52004409580df00ca021c0c383bf04fa231c23d404599b200ac09e8e04806b189403e8035008a371c0a280811bae063408c4045827200d603e802b1ba633340148d99019a00d434c86b50c5218ac03f82df03fe0114708883f01ca35945848d4c80ff18a4315811d028a371a03ecd2910e6375a030c171023900d603083ad1bad00be014802b19be369c6e98d8f019a235c0564029806a00ac03e80291ba6033431386250b0207cc0f883a51bc2363c66580110d421a9c34a8d051b7d00a60f981f1005601f406680350c4e18942c083a500fe1a9c017808b1b8e36146d98029033a37b42c185d8811719ac333823f0c4a04ac0c9843d0c4a189c1d3862b010e0502017c1f1006a01f401580cd00fe1a9c045802e818b061c1f8408b8cd6199c01a86a7047e289c1ad800d03c2227407a407f8c4e18942c083a50022371c6c2807f044608946d9917d07d101fe66586a10d2a371c13c85ed1b8d01f60158cdf199a00d4304866b0cce07cc0f88cd1198600443538cc9047e089403e8ce704ce41fa03ec6270c4a17ac54c8273150d00d666c8035044637342ab81f11b12383c1288a44805300a4312862b0bd6217c12886270f720c3c0dc86a319421c143428440806b00ac6e6855703e607c46c48e0f1c0a189c312862b0bd6376c06f82730c8100be06d8cfb19de089467b402b805600d422490048057050c01a802f19b20edc015807d01b223a203ecd891b7237341d280cb049608943c5805c80eb0634011402f805e15ac01ac1431b12))) (q (q (ReplayFast.packedGroup 6 0x2c42010c82b00bd002e2be800b00420044046803500b213cc01bc2f1208500d62be802100220cdc2d684d10606027c0c980c3034a00dc0674021804200d201ec48b1dea0d5c26040358082002c2be83370b5a00140c7856500de00d428080a5085a01948cb903306f6010c59c803d042e1b4a01ec0270afa004c08b85710002001c110803f0d020cf401e4035800a0c240c78041001615f400981170ae2000419b87c10b6e1e5c2e880070da600d401f80430d02080401e83730b1501060058ed7061216e476b8309095a42d40cc403f8c8a001c2b880010a2216b4025834715ae00fc02c8040807f009c1e085110b5a00fc08b837301021cc43be8ba11e462222040c751105d01060258027078200e402684f3010211bc264875918fe19dc020834d20ad020602687af0095000600080ca80c3000403040778002441203ac00101f101ce00082fc80df0004093406d800203ca02fc001032d0176000816280b7000415740598002041a02bc00105c9015600088e080a7000443e405180021f9a026c0011891012e0008bf480930004554404780022a8a022c001100901060008b3c807b0004603403b8002316201cc001193100ce0008b62805f0004529402d80022c32014c001160900960008a3c804700044f740078002001c6488021800203b2003c0010d0232da002c081000300a400280010b0e2a9a002c04100be00841788101000a063400390770326008c0a88de709f202e4025402381820082003c0210002001c16784510ead001e020818d00a61e6c3798101004606dc0c98006804300942c3867d004200a68be80408043010401480250ae2008400280530f361bcc3418b951b0628bc0c489dc805300942b89188804b00940008193154d00960008f84804304041f640158c3a207a003c0050736351c19140058202194400282e1113615c400282e1000219f401c4005802200041a28011008900061398101010e014c3cd8767000a000401181b70a5e17fc37980070066005438380d6802b021c029879b0ece00140008023036e0052000c08700a61e6c3b3800700420014019833f09b20094000853506da04541c988b701ee232401440018066001c043852b036e0002014c007010e014c3cd87670a6a0db450280870042186400380330a560152012c4750c3a169c02480468043001c00280330a5600840118001010d00860db80210066001c07381b7000e00b4029879b0ece14d41b682ab005a014c3cd87670a5e17fc379810101ad0086080808700a61e6c3b380158de6024a000c0010fb6061c02a400b800240a2003c0870016001c029879b0ece001432880150e0206dc2ae8022802b001c0028c0480174624003c0250066014c3cd86f3000a0e940808007036e0c146e280ef1a8e2d82003c3370b5a008c12382f1030e063405b40058066021c037829b0052045c03a80050cbe0cc4003800b015a0274017804c8017001432f8072800f00cc899800580ea01bc04380530f360eec36686f30f320adc1ed8033004e001c03b8005015611bc28885130cfa28ac0a590dd1a72056426784e7030a09541a583c707aa1c52002c06f010e014c3cd86f3000e1b340198077004e0014018800b0cfa2832005c08700de014c3cd86cd029605641a0867d010e00cc01889b11da200ca002c08700a61e6c18a8029022e009c10c852b0cfa268c0028c10800f01bc04380530f36002c07b88b7036e01d401980070b660bc402e400b810e014c3cd80750ece002c1b688310029002e010800b00ea377400a8511010e00cc01880530f3600ec341868516da048c197403b8c3211a4037829b010e014c3cd86f30f3200cc319868d053a1a14062809a8043021c029879b00ea1d9c6ea80158cfa2e42003c02900de021c029879b0de600cc2d9800701ee22dc0fb81b70016005419f810901f5005603a80870066014c3cd86f300de001c07b81f7001600c40a888b7036e0164014811705361e7c38f801506da0eca00acedf09ae005417b848d03ea384a00ac44f0075002e04380530f360c540148117004e0864069400780ea00a401985b30a56001c00d800b003a00541cf8021006e01b43a980b304423f02010c015010e00a403a8007003a00cc295800b073e0e0c010403b8b6603ec01b86710ea5008617b812903ea324c89a8c78802b001c00a801b09ae0262003c05900ea00a408b808700a61e7c38f80330a56001c1b6803d0042007c1cf803102a20eca010c08700a61e6c3b38831062a00a408b8027043201d40198ea100a61e7c38f85b30062135c39d815100420ed4216818a800f021c029879b062a00a408b8027043201d403786f30ece00cc2d98007036e00ec0dd8dd51a8e015c5b240078066021404b815b010e0adc029879b0de601bc014811700ea00dc17b805b04be3fbc0cd808902a2001c151828300a1001e17b8fef022e0adc81e8fb301ba001a044c25f05ee06440704051a07a001e028836f06ee001c126902080b700cc0488097012a016a042c0330b66238a03ac08700a61e6c0378075036e43ea02bc4d7194a015a03ac65d006616cc19b808f00ea43c40668ff707fe03c203ac65d00e700cc06290da80bb0cdc19d856c805315f4328847f006600a40008084805301bc04380530f361bcc019857d21b601740fb86830cfa00a45ca405d80ba) (ReplayFast.packedGroup 6 0x2c0018009059e0404000864500b601bc17a85e5000e14540068011004a3a9c0dc802300ae0b8a006c035000a0c2400980090b56016c30080592085000e02d82750006168c2d085808007016c0098009004e00ec2798003002200da001c1011406004c001800d0c8a009c007846f00de0024279803b059e000428782f5005a001418490430da21e34394874f0a9e127424f82bd00e9003e0098009009900360098003059e1602001c03303263bbc002857103260c24009800b0006002400680b9017e02d458884450c3a149c79e832d22fa01c48a081a306b6018c01e400d8002004c32e82f9001e00342fa400f8026002c00a400d8026197417c800d0026002c0c781010ba2003c0134015820210b4032400f86b2011408581dd1b9e014a001c0030a4a004c23a840d00061494009847506d6016c0098789006611d46ad830900060074004800f002245f401384f302b6014400582b4801f004c1c38789006611d46ad80030a4a003c00f865d02020024327808b2116028474c8027020200040098009007613cc02a80171da5000e009810106c2000c02084808007004c23a8361055600541d18361002611d418482ab002a00241e6802709e600ec1e780190cba040482180110c9e000c00d805d20d5006e18485a100e23f342fa4015802a10b41e6865d0202004c77785a105f215c4000857d00c900561e683cf002a016c8c140179d4e2b640418130801b00340384013806a00140c3857d0ae2005c0098193008600040158101006a00543f884bf134a098c46a40178326201a009c005032600d4002857d0ae20004015818702023d5c0808a0300aa2b646328be4801b0c241358fcc80131af40048015005d002601981930d7a012c0188013002e00340008009003600a402f91248053002400b800d0026012c00d893b00620c2487682410d7a0004014804700ca19b40ae842d0bea063c053401ba1da00c40148645065a16446cd801b05190036006802e806b016c777400d8d7a012c00980310002064c02a804b0612003402590ed0d7a005451d8193002600c4000802900c2280c0988ea715b200fc0418bf1040200d2006c049085a012c0c986bd002a43b40098029001207fc2b286a700c243bc0068ea680c31af4018800100124494322805f91620db407b805e802700a400940498052004c024802900c2012c033819308b9019e0248061009643b435e8031000200a4005819300cb3a9c098805515b200fc1ae406189ae01841fd8cba80c3135c038804b09ae1af40188001001244946ca836d01ee017c35e847e80bf00540c98ea71406015442d802d18e5012635e80310002012426b810100be047c8928d9506da03dc0c9806d14063bbc02a86810b5601c429a806118e5017e019819302021af4018800106123f6402aca031dde06e400a8ea680930124025c6bd0009012635e8031000200a487680492256366c65d810f021a19b4338804b01422b647538a03026200fc177404ba1da091c0c790e0809300a4009836d0d7a43b4018800103262b640248ea7140604c40dc835c80931af40058eee808f00c4014805e806315c4017401b803601a2014c57d005d00960038047004a00a40248073043900be02d80178d7a3bba006cc391c4a012c7674009801215d448880048013040426180090036003423980650cc600c426b84d901421934033806b004e1344338885d02b6005a004c06500620024331864d08e600bc12080bb0db20012017c02f00ca13648be9134805f019426b803109b243bc017401780023a9c56c8077002d00be03284d909a22b6403284d100aa000401780778372280a02ac0311d4d00be03284d70062009c338801780aa3584008802f002e3b1202ac01102963e4c00bc2f30009002603284d7004e1364338803100f6005c00480791c56075c261804506b2014c02a8eb103b90196261806521da0012032cd9519762444054405f88e63ee4051405188ba0174028904680b7064c019c04f000900be01780830065014682684c51f61013603b804c8077203c01c84e10075012e1d68116808712e408b4041830e001201ac03500823b9c1128ef0808303a4241403f86e6045a011c00102c201440118001037218fc13f8515004e00fc37a87510eaa445407e80f7092d00fe0dc820504fe1b7c386877d10261b5c6fb8c351802074c063814d0686082a016c27f04fa00b201acfcb1d96089c7e940218862045a00ac7c1002a00840628451072a00d48918091157a04ca01ac015004203140c6800b0afa004c76b81930ab604740fe844280430054005857d0ae216b402d839900423b5c174807d03fa19ea010c015032a16b401085f50b6e15c42be800b00b600540c68001066e1f048ce82010b1615540034021802a063419b85ad0896116c474919c802b0014005857d022e15c400083370f8216b47688187031e15940378015004217d42db82690ba2001c09a83531c1a0c4403f8773060200d42c58375100d00d619b85ad0bca088c100819f04a607bc121870b03f644fc37681cd0dd209c2010ced1066e061c00587c10b5a0f64052806506f6111c26e4015831e3b443e085ad015e005421085f8802b0cdc2be800b061200443e08021025a064400a8b470161005619b857d00160c2400887c100423b440c780af22fa061c0218089002a)) (q (ReplayFast.packedGroup 1 0x16c009800100120bd40038055000a170c00082e300dd001601a805b007215f4002803500b604c40008013001604040108064800b00d400281870026) (ReplayFast.packedGroup 0 0x13c02d8eef0aca00042b8803480030104080806f0006))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok29481 : (runProg 6 (evenMask 217) (s29481,get4 s29481 0) p29481).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H4_R1_H1_R1_H4_R1_H3_R1_H1_R1_H1_R1.H1 := by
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
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z183 := (m.upC 3 1 [1, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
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
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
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
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z325 := (m.upC 6 1 [4, 22] (by decide))
  have Z326 := (m.upC 6 1 [4, 38] (by decide))
  have Z328 := (m.upC 6 1 [2, 22] (by decide))
  have Z329 := (m.upC 6 1 [2, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z405 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z415 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z523 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z596 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z691 := (m.upC 13 1 [15, 9, 45] (by decide))
  have Z692 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z723 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z803 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z942 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z944 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1028 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1169 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1172 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1204 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1207 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1384 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1385 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1386 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1416 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1419 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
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
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1577 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1584 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1704 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1739 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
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
  have Z1818 := (m.sepC 35 (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1882 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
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
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1952 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1961 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1962 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1963 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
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
  have Z1986 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1987 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1997 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z2007 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2012 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z2013 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2018 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2019 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2056 := (m.lowC 39 0 [37, 35, 47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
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
  have Z2100 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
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
  have Z2215 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2265 := (m.lowC 43 0 [42, 41, 47, 59, 11] (by decide))
  have Z2308 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2313 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2388 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2390 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2391 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2393 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2394 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2396 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2412 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2415 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2417 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2518 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2521 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2631 := (m.upC 50 0 [54, 58, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2703 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2709 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2710 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2711 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2712 := (m.upC 51 1 [59, 35, 19] (by decide))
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
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2886 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2887 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3077 := (m.upC 59 0 [58, 63, 43] (by decide))
  have Z3078 := (m.upC 59 0 [58, 63, 27] (by decide))
  have Z3090 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [60, 53] (by decide))
  have Z3198 := (m.upC 61 1 [60, 45] (by decide))
  have Z3199 := (m.upC 61 1 [60, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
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
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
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
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3992 := (m.poolC true [11, 26] [4] 0 1 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4011 := (m.poolC true [11, 41] [4] 0 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4031 := (m.poolC true [11, 50] [4] 0 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4047 := (m.poolC true [11, 62] [4] 0 0 (by decide))
  have Z4048 := (m.poolC true [11, 62] [4] 0 1 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4120 := (m.poolC true [13, 62] [4] 0 1 (by decide))
  have Z4200 := (m.poolC true [21, 28] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4235 := (m.poolC true [21, 50] [4] 0 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4252 := (m.poolC true [21, 62] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4312 := (m.poolC true [25, 62] [4] 0 1 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4403 := (m.poolC true [28, 50] [4] 0 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4420 := (m.poolC true [28, 62] [4] 0 1 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4511 := (m.poolC true [35, 62] [4] 0 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4551 := (m.poolC true [37, 62] [4] 0 0 (by decide))
  have Z4552 := (m.poolC true [37, 62] [4] 0 1 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4571 := (m.poolC true [41, 50] [4] 0 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4596 := (m.poolC true [42, 47] [4] 0 1 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4607 := (m.poolC true [42, 52] [4] 0 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4655 := (m.poolC true [47, 50] [4] 0 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4672 := (m.poolC true [47, 62] [4] 0 1 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4704 := (m.poolC true [50, 59] [4] 0 1 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4712 := (m.poolC true [52, 55] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4718 := (m.poolC true [52, 62] [2] 1 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4720 := (m.poolC true [52, 62] [4] 0 1 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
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
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [11, 28, 42] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [11, 28, 49] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [11, 41, 44] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [11, 41, 49] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [11, 42, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [11, 49, 62] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [11, 50, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [11, 52, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [13, 42, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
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
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [21, 28, 50] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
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
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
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
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [26, 35, 41] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [28, 44, 50] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [28, 50, 52] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5583 := (m.poolC true [28, 52, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [35, 41, 52] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5692 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [37, 42, 62] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [37, 52, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [41, 44, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [41, 47, 52] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [41, 52, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [44, 52, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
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
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [49, 52, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [60] 0 1 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5960 := (m.poolC false [3, 9] [60] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 12] [60] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5976 := (m.poolC false [3, 17] [60] 0 1 (by decide))
  have Z5980 := (m.poolC false [3, 18] [60] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 20] [60] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5988 := (m.poolC false [3, 23] [60] 0 1 (by decide))
  have Z5990 := (m.poolC false [3, 27] [57] 1 0 (by decide))
  have Z5992 := (m.poolC false [3, 27] [60] 0 1 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 33] [60] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6004 := (m.poolC false [3, 34] [60] 0 1 (by decide))
  have Z6008 := (m.poolC false [3, 36] [60] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 39] [60] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 43] [60] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 46] [60] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 10] [60] 0 1 (by decide))
  have Z6040 := (m.poolC false [5, 12] [60] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 17] [60] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 18] [60] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 20] [60] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6060 := (m.poolC false [5, 23] [60] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [60] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 30] [60] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6076 := (m.poolC false [5, 34] [60] 0 1 (by decide))
  have Z6080 := (m.poolC false [5, 36] [60] 0 1 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6084 := (m.poolC false [5, 39] [60] 0 1 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 46] [60] 0 1 (by decide))
  have Z6100 := (m.poolC false [5, 54] [60] 0 1 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6104 := (m.poolC false [9, 10] [60] 0 1 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6108 := (m.poolC false [9, 12] [60] 0 1 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6120 := (m.poolC false [9, 18] [60] 0 1 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6124 := (m.poolC false [9, 20] [60] 0 1 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6128 := (m.poolC false [9, 23] [60] 0 1 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6132 := (m.poolC false [9, 27] [60] 0 1 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6136 := (m.poolC false [9, 30] [60] 0 1 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6144 := (m.poolC false [9, 34] [60] 0 1 (by decide))
  have Z6148 := (m.poolC false [9, 36] [60] 0 1 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6152 := (m.poolC false [9, 39] [60] 0 1 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6156 := (m.poolC false [9, 43] [60] 0 1 (by decide))
  have Z6168 := (m.poolC false [9, 54] [60] 0 1 (by decide))
  have Z6172 := (m.poolC false [10, 12] [60] 0 1 (by decide))
  have Z6180 := (m.poolC false [10, 17] [60] 0 1 (by decide))
  have Z6184 := (m.poolC false [10, 18] [60] 0 1 (by decide))
  have Z6188 := (m.poolC false [10, 20] [60] 0 1 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6192 := (m.poolC false [10, 23] [60] 0 1 (by decide))
  have Z6196 := (m.poolC false [10, 27] [60] 0 1 (by decide))
  have Z6208 := (m.poolC false [10, 34] [60] 0 1 (by decide))
  have Z6212 := (m.poolC false [10, 36] [60] 0 1 (by decide))
  have Z6216 := (m.poolC false [10, 39] [60] 0 1 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6224 := (m.poolC false [10, 46] [60] 0 1 (by decide))
  have Z6232 := (m.poolC false [10, 54] [60] 0 1 (by decide))
  have Z6240 := (m.poolC false [12, 17] [60] 0 1 (by decide))
  have Z6244 := (m.poolC false [12, 18] [60] 0 1 (by decide))
  have Z6248 := (m.poolC false [12, 20] [60] 0 1 (by decide))
  have Z6250 := (m.poolC false [12, 23] [57] 1 0 (by decide))
  have Z6252 := (m.poolC false [12, 23] [60] 0 1 (by decide))
  have Z6254 := (m.poolC false [12, 27] [57] 1 0 (by decide))
  have Z6256 := (m.poolC false [12, 27] [60] 0 1 (by decide))
  have Z6260 := (m.poolC false [12, 30] [60] 0 1 (by decide))
  have Z6268 := (m.poolC false [12, 34] [60] 0 1 (by decide))
  have Z6272 := (m.poolC false [12, 36] [60] 0 1 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6276 := (m.poolC false [12, 39] [60] 0 1 (by decide))
  have Z6284 := (m.poolC false [12, 46] [60] 0 1 (by decide))
  have Z6292 := (m.poolC false [12, 54] [60] 0 1 (by decide))
  have Z6352 := (m.poolC false [17, 18] [60] 0 1 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6356 := (m.poolC false [17, 20] [60] 0 1 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6360 := (m.poolC false [17, 23] [60] 0 1 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6376 := (m.poolC false [17, 34] [60] 0 1 (by decide))
  have Z6380 := (m.poolC false [17, 36] [60] 0 1 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6384 := (m.poolC false [17, 39] [60] 0 1 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6400 := (m.poolC false [17, 54] [60] 0 1 (by decide))
  have Z6404 := (m.poolC false [18, 20] [60] 0 1 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6408 := (m.poolC false [18, 23] [60] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 27] [60] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6416 := (m.poolC false [18, 30] [60] 0 1 (by decide))
  have Z6424 := (m.poolC false [18, 34] [60] 0 1 (by decide))
  have Z6428 := (m.poolC false [18, 36] [60] 0 1 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6440 := (m.poolC false [18, 46] [60] 0 1 (by decide))
  have Z6448 := (m.poolC false [18, 54] [60] 0 1 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6452 := (m.poolC false [20, 23] [60] 0 1 (by decide))
  have Z6454 := (m.poolC false [20, 27] [57] 1 0 (by decide))
  have Z6456 := (m.poolC false [20, 27] [60] 0 1 (by decide))
  have Z6460 := (m.poolC false [20, 30] [60] 0 1 (by decide))
  have Z6466 := (m.poolC false [20, 34] [57] 1 0 (by decide))
  have Z6468 := (m.poolC false [20, 34] [60] 0 1 (by decide))
  have Z6472 := (m.poolC false [20, 36] [60] 0 1 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6476 := (m.poolC false [20, 39] [60] 0 1 (by decide))
  have Z6484 := (m.poolC false [20, 46] [60] 0 1 (by decide))
  have Z6492 := (m.poolC false [20, 54] [60] 0 1 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6496 := (m.poolC false [23, 27] [60] 0 1 (by decide))
  have Z6500 := (m.poolC false [23, 30] [60] 0 1 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6508 := (m.poolC false [23, 34] [60] 0 1 (by decide))
  have Z6512 := (m.poolC false [23, 36] [60] 0 1 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6516 := (m.poolC false [23, 39] [60] 0 1 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6524 := (m.poolC false [23, 46] [60] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6544 := (m.poolC false [27, 34] [60] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 36] [60] 0 1 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6552 := (m.poolC false [27, 39] [60] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 43] [60] 0 1 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 46] [60] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6576 := (m.poolC false [30, 34] [60] 0 1 (by decide))
  have Z6580 := (m.poolC false [30, 36] [60] 0 1 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6584 := (m.poolC false [30, 39] [60] 0 1 (by decide))
  have Z6592 := (m.poolC false [30, 46] [60] 0 1 (by decide))
  have Z6600 := (m.poolC false [30, 54] [60] 0 1 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6604 := (m.poolC false [33, 34] [60] 0 1 (by decide))
  have Z6630 := (m.poolC false [34, 36] [57] 1 0 (by decide))
  have Z6632 := (m.poolC false [34, 36] [60] 0 1 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6636 := (m.poolC false [34, 39] [60] 0 1 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6642 := (m.poolC false [34, 46] [57] 1 0 (by decide))
  have Z6644 := (m.poolC false [34, 46] [60] 0 1 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6652 := (m.poolC false [34, 54] [60] 0 1 (by decide))
  have Z6656 := (m.poolC false [36, 39] [60] 0 1 (by decide))
  have Z6664 := (m.poolC false [36, 46] [60] 0 1 (by decide))
  have Z6680 := (m.poolC false [39, 46] [60] 0 1 (by decide))
  have Z6688 := (m.poolC false [39, 54] [60] 0 1 (by decide))
  have Z6692 := (m.poolC false [43, 46] [60] 0 1 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6708 := (m.poolC false [46, 54] [60] 0 1 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 46] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 36, 43] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 36, 46] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 46, 54] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 10, 46] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 12, 46] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 18, 43] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 18, 46] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 23, 46] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 46] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 34, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 34, 46] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 43, 46] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7067 := (m.poolC false [9, 12, 54] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [9, 23, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7148 := (m.poolC false [9, 33, 43] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [10, 12, 20] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [10, 20, 30] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [12, 17, 27] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [12, 17, 43] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [12, 18, 46] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [12, 20, 30] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [12, 23, 27] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7359 := (m.poolC false [12, 27, 46] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [12, 30, 34] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [12, 30, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [17, 20, 34] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [30, 36, 46] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  intro h12 h35 h64 h79 h80 h84 h88 h96 h99 h108 h109 h116 h127
  have u12 := negOk (f:=f) (i:=12) (fun eq => h12 ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mp eq))
  have u35 := negOk (f:=f) (i:=35) (fun eq => h35 ((cell (p:=z) (x:=34) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u99 := negOk (f:=f) (i:=99) (fun eq => h99 ((cell (p:=z) (x:=34) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u20 := (R u84 Z970 84)
  have u32 := (R u96 Z1606 96)
  have u52 := (R u116 Z2666 116)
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
  have good : Claims4 f s29481 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4243,(R Z7623 u108 108),(R u1 Z5 1)⟩,⟨Z1023,(R Z5011 u127 127),Z1023,Z1023⟩,⟨Z1968,(R Z5749 u127 127),Z1968,Z1968⟩,⟨(R u57 Z2947 57),(R (R Z6630 u35 35) u99 99),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z247,(R Z4552 u127 127),Z247,Z247⟩,⟨(R u57 Z1244 57),Z5295,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R (R Z2157 u46 46) u58 58),Z5839,(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3267 62) 64),(R (R Z6868 u35 35) u99 99),(R u64 (R u62 Z3267 62) 64),(R u64 (R u62 Z3267 62) 64)⟩⟩,⟨⟨Z472,(R Z4726 u127 127),Z472,Z472⟩,⟨(R u96 Z1433 96),Z5415,(R u96 Z1433 96),(R u96 Z1433 96)⟩,⟨(R u64 Z2462 64),Z6064,(R u64 Z2462 64),(R u64 Z2462 64)⟩,⟨Z3583,Z6998,Z3583,Z3583⟩⟩,⟨⟨(R u7 Z722 7),(R Z4847 u12 12),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1740,Z5575,Z1740,Z1740⟩,⟨(R u116 Z2713 116),(R Z6358 u88 88),(R u116 Z2713 116),(R u116 Z2713 116)⟩,⟨Z3808,(R (R Z7265 u35 35) u99 99),Z3808,Z3808⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4307,(R (R Z7693 u88 88) u108 108),(R u65 Z34 65)⟩,⟨Z1075,Z5048,Z1075,Z1075⟩,⟨(R u71 Z2012 71),(R Z5773 u127 127),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z2963 121),Z6714,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z298,Z4616,Z298,Z298⟩,⟨(R (R Z1310 u30 30) u58 58),Z5324,(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨(R (R Z2236 u99 99) u108 108),Z5860,(R (R Z2236 u99 99) u108 108),(R (R Z2236 u99 99) u108 108)⟩,⟨Z3357,Z6901,Z3357,Z3357⟩⟩,⟨⟨Z491,(R (R Z4750 u12 12) u127 127),Z491,Z491⟩,⟨Z1485,Z5466,Z1485,Z1485⟩,⟨(R u121 Z2547 121),Z6118,(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3635,(R Z7049 u108 108),Z3635,Z3635⟩⟩,⟨⟨(R u1 Z825 1),(R Z4866 u12 12),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨Z1763,Z5663,Z1763,Z1763⟩,⟨(R u126 Z2800 126),Z6416,(R u126 Z2800 126),(R u126 Z2800 126)⟩,⟨Z3866,Z7334,Z3866,Z3866⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4368 u127 127),(R (R (R Z7750 u35 35) u99 99) u108 108),(R u65 Z67 65)⟩,⟨(R Z1125 u88 88),Z5215,(R Z1125 u88 88),(R Z1125 u88 88)⟩,⟨Z2055,Z5796,Z2055,Z2055⟩,⟨(R u57 Z3034 57),Z6763,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R (R u71 Z333 71) u79 79),Z4659,(R (R u71 Z333 71) u79 79),(R (R u71 Z333 71) u79 79)⟩,⟨Z1358,(R Z5372 u127 127),Z1358,Z1358⟩,⟨(R Z2265 u12 12),Z5968,(R Z2265 u12 12),(R Z2265 u12 12)⟩,⟨Z3443,(R Z6928 u108 108),Z3443,Z3443⟩⟩,⟨⟨(R u80 Z578 80),(R Z4792 u12 12),(R u80 Z578 80),(R u80 Z578 80)⟩,⟨Z1553,Z5496,Z1553,Z1553⟩,⟨(R u116 Z2602 116),(R Z6156 u108 108),(R u116 Z2602 116),(R u116 Z2602 116)⟩,⟨Z3707,(R Z7122 u88 88),Z3707,Z3707⟩⟩,⟨⟨Z895,(R Z4886 u12 12),Z895,Z895⟩,⟨Z1879,Z5687,Z1879,Z1879⟩,⟨Z2833,Z6476,Z2833,Z2833⟩,⟨(R (R Z4020 u12 12) u109 109),(R (R Z7380 u35 35) u99 99),(R (R Z4020 u12 12) u109 109),(R (R Z4020 u12 12) u109 109)⟩⟩⟩,⟨⟨⟨(R (R Z166 u12 12) u20 20),Z4504,(R Z7812 u108 108),(R (R Z166 u12 12) u20 20)⟩,⟨(R u71 Z1169 71),(R Z5257 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨Z2079,(R Z5821 u109 109),Z2079,Z2079⟩,⟨(R u126 Z3197 126),(R (R (R Z6832 u35 35) u88 88) u99 99),(R u126 Z3197 126),(R u126 Z3197 126)⟩⟩,⟨⟨(R u1 Z404 1),Z4688,(R u1 Z404 1),(R u1 Z404 1)⟩,⟨Z1398,Z5398,Z1398,Z1398⟩,⟨Z2402,Z6012,Z2402,Z2402⟩,⟨Z3531,Z6972,Z3531,Z3531⟩⟩,⟨⟨Z657,(R (R Z4812 u12 12) u127 127),Z657,Z657⟩,⟨(R u65 Z1692 65),Z5532,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R u116 Z2697 116),Z6244,(R u116 Z2697 116),(R u116 Z2697 116)⟩,⟨Z3756,Z7176,Z3756,Z3756⟩⟩,⟨⟨(R u84 Z944 84),Z4925,(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1931,(R Z5707 u127 127),Z1931,Z1931⟩,⟨(R Z2876 u127 127),Z6550,(R Z2876 u127 127),(R Z2876 u127 127)⟩,⟨Z4096,Z7543,Z4096,Z4096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4252 u127 127),(R Z7637 u88 88),(R u65 Z20 65)⟩,⟨Z1046,Z5026,Z1046,Z1046⟩,⟨Z1973,Z5754,Z1973,Z1973⟩,⟨(R u121 Z2951 121),(R (R (R Z6638 u35 35) u99 99) u108 108),(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩,⟨⟨Z270,Z4567,Z270,Z270⟩,⟨(R u121 Z1268 121),Z5301,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2171,Z5844,Z2171,Z2171⟩,⟨Z3317,(R Z6874 u108 108),Z3317,Z3317⟩⟩,⟨⟨Z479,(R Z4731 u127 127),Z479,Z479⟩,⟨(R u96 (R u84 Z1437 84) 96),Z5427,(R u96 (R u84 Z1437 84) 96),(R u96 (R u84 Z1437 84) 96)⟩,⟨(R u80 Z2495 80),(R (R Z6076 u35 35) u99 99),(R u80 Z2495 80),(R u80 Z2495 80)⟩,⟨Z3589,(R Z7012 u108 108),Z3589,Z3589⟩⟩,⟨⟨(R u80 Z797 80),(R Z4853 u12 12),(R u80 Z797 80),(R u80 Z797 80)⟩,⟨Z1749,Z5579,Z1749,Z1749⟩,⟨(R (R Z2741 u54 54) u61 61),(R (R Z6374 u35 35) u99 99),(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3830,(R Z7283 u108 108),Z3830,Z3830⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z4312 u127 127),(R (R Z7708 u88 88) u108 108),(R u1 Z38 1)⟩,⟨Z1082,Z5052,Z1082,Z1082⟩,⟨(R u71 Z2023 71),Z5780,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z6719,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u7 Z310 7),(R Z4631 u109 109),(R u7 Z310 7),(R u7 Z310 7)⟩,⟨Z1322,Z5338,Z1322,Z1322⟩,⟨(R (R Z2240 u99 99) u108 108),Z5864,(R (R Z2240 u99 99) u108 108),(R (R Z2240 u99 99) u108 108)⟩,⟨Z3375,(R (R Z6910 u35 35) u99 99),Z3375,Z3375⟩⟩,⟨⟨Z522,(R Z4774 u12 12),Z522,Z522⟩,⟨Z1497,Z5474,Z1497,Z1497⟩,⟨Z2556,(R Z6126 u88 88),Z2556,Z2556⟩,⟨Z3663,Z7067,Z3663,Z3663⟩⟩,⟨⟨(R u65 Z847 65),(R Z4871 u12 12),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1831,Z5670,Z1831,Z1831⟩,⟨(R u126 Z2809 126),(R Z6434 u108 108),(R u126 Z2809 126),(R u126 Z2809 126)⟩,⟨Z3955,(R Z7343 u88 88),Z3955,Z3955⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4403,Z7756,(R u65 Z71 65)⟩,⟨Z1129,Z5220,Z1129,Z1129⟩,⟨Z2061,Z5800,Z2061,Z2061⟩,⟨(R u121 Z3058 121),Z6794,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u7 Z338 7),Z4664,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨Z1378,(R Z5381 u127 127),Z1378,Z1378⟩,⟨(R (R Z2316 u46 46) u61 61),Z5982,(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,⟨Z3456,Z6951,Z3456,Z3456⟩⟩,⟨⟨Z599,(R Z4796 u12 12),Z599,Z599⟩,⟨(R Z1577 u32 32),(R Z5502 u127 127),(R Z1577 u32 32),(R Z1577 u32 32)⟩,⟨Z2631,Z6184,Z2631,Z2631⟩,⟨Z3713,Z7131,Z3713,Z3713⟩⟩,⟨⟨(R u84 Z902 84),(R Z4891 u12 12),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1898,(R Z5692 u127 127),Z1898,Z1898⟩,⟨Z2843,(R Z6496 u88 88),Z2843,Z2843⟩,⟨(R Z4038 u12 12),Z7503,(R Z4038 u12 12),(R Z4038 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z186 84),(R Z4523 u109 109),(R (R (R Z7823 u35 35) u99 99) u108 108),(R u84 Z186 84)⟩,⟨(R u71 Z1175 71),Z5275,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z2083,(R (R Z5827 u109 109) u127 127),Z2083,Z2083⟩,⟨(R u126 Z3205 126),Z6843,(R u126 Z3205 126),(R u126 Z3205 126)⟩⟩,⟨⟨(R u65 Z421 65),Z4703,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R (R (R Z1420 u12 12) u20 20) u32 32),(R Z5402 u127 127),(R (R (R Z1420 u12 12) u20 20) u32 32),(R (R (R Z1420 u12 12) u20 20) u32 32)⟩,⟨Z2413,Z6034,Z2413,Z2413⟩,⟨Z3546,Z6976,Z3546,Z3546⟩⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),(R Z4820 u12 12),(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1704 65),Z5549,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 (R u84 Z2701 84) 116),Z6254,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩,⟨Z3778,(R (R Z7208 u35 35) u99 99),Z3778,Z3778⟩⟩,⟨⟨(R u84 Z952 84),Z4950,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R (R Z1948 u46 46) u54 54),(R Z5724 u127 127),(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u64 Z2887 64),Z6558,(R u64 Z2887 64),(R u64 Z2887 64)⟩,⟨Z4115,(R Z7567 u88 88),Z4115,Z4115⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4275,Z7651,(R u65 Z26 65)⟩,⟨Z1053,Z5037,Z1053,Z1053⟩,⟨Z1977,(R Z5760 u127 127),Z1977,Z1977⟩,⟨(R u121 Z2955 121),(R (R Z6652 u35 35) u99 99),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z289,Z4580,Z289,Z289⟩,⟨(R u121 Z1276 121),(R Z5306 u127 127),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R Z2186 u108 108),Z5848,(R Z2186 u108 108),(R Z2186 u108 108)⟩,⟨Z3322,(R Z6880 u108 108),Z3322,Z3322⟩⟩,⟨⟨Z483,(R Z4736 u12 12),Z483,Z483⟩,⟨Z1447,Z5444,Z1447,Z1447⟩,⟨(R u57 Z2512 57),(R Z6086 u108 108),(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3595,(R (R (R Z7018 u35 35) u99 99) u108 108),Z3595,Z3595⟩⟩,⟨⟨(R u80 Z802 80),(R (R Z4858 u12 12) u127 127),(R u80 Z802 80),(R u80 Z802 80)⟩,⟨Z1755,(R Z5583 u127 127),Z1755,Z1755⟩,⟨Z2749,Z6384,Z2749,Z2749⟩,⟨Z3839,(R Z7309 u88 88),Z3839,Z3839⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z4340 u109 109),(R Z7737 u108 108),(R u1 Z42 1)⟩,⟨(R (R Z1101 u30 30) u54 54),(R Z5056 u127 127),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z2041,(R Z5785 u127 127),Z2041,Z2041⟩,⟨(R u57 Z3020 57),Z6728,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨(R u71 Z319 71),(R Z4640 u109 109),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1337,Z5359,Z1337,Z1337⟩,⟨Z2245,(R Z5868 u127 127),Z2245,Z2245⟩,⟨Z3386,Z6918,Z3386,Z3386⟩⟩,⟨⟨(R Z540 u79 79),(R Z4781 u12 12),(R Z540 u79 79),(R Z540 u79 79)⟩,⟨(R u126 Z1535 126),(R Z5481 u109 109),(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6134,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3674,Z7089,Z3674,Z3674⟩⟩,⟨⟨(R u65 Z854 65),(R (R Z4875 u12 12) u127 127),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R Z1841 u35 35) u52 52),Z5676,(R (R Z1841 u35 35) u52 52),(R (R Z1841 u35 35) u52 52)⟩,⟨(R u126 Z2816 126),(R Z6452 u88 88),(R u126 Z2816 126),(R u126 Z2816 126)⟩,⟨(R Z3992 u12 12),Z7357,(R Z3992 u12 12),(R Z3992 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4415,(R Z7765 u108 108),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1139 7),Z5231,(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨Z2070,Z5809,Z2070,Z2070⟩,⟨Z3071,Z6813,Z3071,Z3071⟩⟩,⟨⟨(R u71 Z361 71),(R Z4670 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨Z1386,Z5388,Z1386,Z1386⟩,⟨(R u126 Z2386 126),Z5990,(R u126 Z2386 126),(R u126 Z2386 126)⟩,⟨Z3501,(R Z6955 u108 108),Z3501,Z3501⟩⟩,⟨⟨Z623,(R Z4802 u12 12),Z623,Z623⟩,⟨(R u96 Z1584 96),Z5506,(R u96 Z1584 96),(R u96 Z1584 96)⟩,⟨(R u116 Z2640 116),Z6196,(R u116 Z2640 116),(R u116 Z2640 116)⟩,⟨Z3722,(R Z7141 u108 108),Z3722,Z3722⟩⟩,⟨⟨(R u84 Z906 84),(R Z4896 u12 12),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R Z1919 u109 109),Z5698,(R Z1919 u109 109),(R Z1919 u109 109)⟩,⟨Z2855,(R Z6512 u88 88),Z2855,Z2855⟩,⟨(R Z4044 u12 12),(R Z7513 u88 88),(R Z4044 u12 12),(R Z4044 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4535,(R (R Z7831 u35 35) u99 99),(R u7 (R u1 Z195 1) 7)⟩,⟨(R (R Z1204 u20 20) u32 32),Z5283,(R (R Z1204 u20 20) u32 32),(R (R Z1204 u20 20) u32 32)⟩,⟨(R u57 Z2100 57),(R (R Z5831 u109 109) u127 127),(R u57 Z2100 57),(R u57 Z2100 57)⟩,⟨(R u126 Z3209 126),(R (R Z6856 u35 35) u99 99),(R u126 Z3209 126),(R u126 Z3209 126)⟩⟩,⟨⟨(R u65 Z430 65),Z4712,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u96 (R u84 Z1425 84) 96),(R Z5407 u127 127),(R u96 (R u84 Z1425 84) 96),(R u96 (R u84 Z1425 84) 96)⟩,⟨(R (R Z2449 u79 79) u109 109),Z6048,(R (R Z2449 u79 79) u109 109),(R (R Z2449 u79 79) u109 109)⟩,⟨Z3563,(R (R (R Z6985 u35 35) u88 88) u99 99),Z3563,Z3563⟩⟩,⟨⟨(R u80 Z689 80),(R (R Z4825 u12 12) u127 127),(R u80 Z689 80),(R u80 Z689 80)⟩,⟨Z1723,(R Z5561 u109 109),Z1723,Z1723⟩,⟨(R u116 (R u84 Z2705 84) 116),Z6272,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩,⟨Z3784,Z7229,Z3784,Z3784⟩⟩,⟨⟨(R u116 (R u84 Z1000 84) 116),(R Z4965 u127 127),(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨Z1952,Z5734,Z1952,Z1952⟩,⟨(R u116 Z2910 116),(R (R Z6576 u35 35) u99 99),(R u116 Z2910 116),(R u116 Z2910 116)⟩,⟨Z4211,(R Z7593 u108 108),Z4211,Z4211⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4295,(R (R (R Z7669 u35 35) u99 99) u108 108),(R u65 Z30 65)⟩,⟨Z1070,Z5044,Z1070,Z1070⟩,⟨(R u7 Z1992 7),Z5768,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2959 121),Z6688,(R u121 Z2959 121),(R u121 Z2959 121)⟩⟩,⟨⟨Z294,Z4603,Z294,Z294⟩,⟨Z1282,Z5310,Z1282,Z1282⟩,⟨Z2196,(R Z5852 u127 127),Z2196,Z2196⟩,⟨Z3351,Z6893,Z3351,Z3351⟩⟩,⟨⟨Z487,(R Z4745 u12 12),Z487,Z487⟩,⟨(R (R Z1470 u30 30) u61 61),Z5452,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u121 Z2538 121),Z6104,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3610,(R Z7027 u108 108),Z3610,Z3610⟩⟩,⟨⟨Z811,(R Z4862 u12 12),Z811,Z811⟩,⟨Z1759,Z5656,Z1759,Z1759⟩,⟨Z2767,(R Z6406 u88 88),Z2767,Z2767⟩,⟨Z3858,Z7320,Z3858,Z3858⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4355,Z7742,(R u65 Z63 65)⟩,⟨Z1119,Z5203,Z1119,Z1119⟩,⟨Z2047,(R Z5789 u109 109),Z2047,Z2047⟩,⟨(R u57 Z3030 57),Z6752,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z326 71),Z4650,(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1346,Z5366,Z1346,Z1346⟩,⟨Z2253,(R Z5872 u127 127),Z2253,Z2253⟩,⟨Z3425,Z6922,Z3425,Z3425⟩⟩,⟨⟨(R Z545 u79 79),(R Z4787 u12 12),(R Z545 u79 79),(R Z545 u79 79)⟩,⟨(R u126 (R u96 Z1542 96) 126),Z5489,(R u126 (R u96 Z1542 96) 126),(R u126 (R u96 Z1542 96) 126)⟩,⟨(R u116 Z2590 116),Z6148,(R u116 Z2590 116),(R u116 Z2590 116)⟩,⟨Z3689,Z7108,Z3689,Z3689⟩⟩,⟨⟨Z882,(R (R (R Z4882 u12 12) u109 109) u127 127),Z882,Z882⟩,⟨(R u116 Z1860 116),(R Z5680 u109 109),(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨Z2826,(R (R Z6466 u35 35) u99 99),Z2826,Z2826⟩,⟨(R Z4010 u12 12),(R Z7366 u108 108),(R Z4010 u12 12),(R Z4010 u12 12)⟩⟩⟩,⟨⟨⟨Z141,Z4491,(R (R Z7798 u35 35) u99 99),Z141⟩,⟨(R u7 Z1146 7),Z5249,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨Z2074,(R Z5816 u127 127),Z2074,Z2074⟩,⟨(R (R Z3095 u52 52) u58 58),(R (R Z6822 u35 35) u99 99),(R (R Z3095 u52 52) u58 58),(R (R Z3095 u52 52) u58 58)⟩⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z4679,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1391,(R Z5394 u109 109),Z1391,Z1391⟩,⟨(R u126 Z2393 126),(R (R Z6002 u35 35) u99 99),(R u126 Z2393 126),(R u126 Z2393 126)⟩,⟨Z3519,Z6963,Z3519,Z3519⟩⟩,⟨⟨(R (R Z649 u79 79) u109 109),(R Z4806 u12 12),(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,⟨(R u96 (R u80 Z1644 80) 96),Z5525,(R u96 (R u80 Z1644 80) 96),(R u96 (R u80 Z1644 80) 96)⟩,⟨(R Z2665 u99 99),(R Z6218 u108 108),(R Z2665 u99 99),(R Z2665 u99 99)⟩,⟨Z3737,(R Z7148 u108 108),Z3737,Z3737⟩⟩,⟨⟨Z917,(R (R Z4900 u12 12) u127 127),Z917,Z917⟩,⟨(R Z1923 u109 109),Z5703,(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R Z2872 u127 127),(R Z6524 u88 88),(R Z2872 u127 127),(R Z2872 u127 127)⟩,⟨Z4064,Z7526,Z4064,Z4064⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z4544,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R (R Z1208 u20 20) u32 32),(R Z5288 u109 109),(R (R Z1208 u20 20) u32 32),(R (R Z1208 u20 20) u32 32)⟩,⟨(R u121 Z2123 121),(R Z5835 u109 109),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u64 Z3221 64),(R (R Z6863 u35 35) u99 99),(R u64 Z3221 64),(R u64 Z3221 64)⟩⟩,⟨⟨Z458,(R Z4719 u127 127),Z458,Z458⟩,⟨(R u84 Z1429 84),(R Z5411 u127 127),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R (R (R Z2453 u79 79) u109 109) u127 127),Z6056,(R (R (R Z2453 u79 79) u109 109) u127 127),(R (R (R Z2453 u79 79) u109 109) u127 127)⟩,⟨Z3569,Z6993,Z3569,Z3569⟩⟩,⟨⟨Z703,(R Z4842 u12 12),Z703,Z703⟩,⟨Z1729,Z5569,Z1729,Z1729⟩,⟨(R u116 Z2709 116),Z6292,(R u116 Z2709 116),(R u116 Z2709 116)⟩,⟨Z3801,(R Z7253 u108 108),Z3801,Z3801⟩⟩,⟨⟨(R u116 (R u84 Z1011 84) 116),Z4996,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨Z1961,Z5741,Z1961,Z1961⟩,⟨(R u57 Z2940 57),Z6592,(R u57 Z2940 57),(R u57 Z2940 57)⟩,⟨Z4235,(R (R Z7605 u35 35) u99 99),Z4235,Z4235⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z4247,(R Z7627 u108 108),(R u1 Z6 1)⟩,⟨Z1028,Z5018,Z1028,Z1028⟩,⟨Z1969,Z5750,Z1969,Z1969⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R Z6632 u35 35) u99 99),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z267,(R Z4560 u109 109),Z267,Z267⟩,⟨(R u57 Z1245 57),Z5296,(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨(R (R Z2159 u46 46) u58 58),Z5840,(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3275 62) 64),Z6869,(R u64 (R u62 Z3275 62) 64),(R u64 (R u62 Z3275 62) 64)⟩⟩,⟨⟨Z473,(R Z4727 u127 127),Z473,Z473⟩,⟨(R u84 Z1434 84),(R Z5416 u127 127),(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨(R u64 Z2471 64),Z6066,(R u64 Z2471 64),(R u64 Z2471 64)⟩,⟨Z3585,Z7000,Z3585,Z3585⟩⟩,⟨⟨(R u7 Z723 7),(R (R Z4848 u12 12) u127 127),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1743,(R Z5576 u127 127),Z1743,Z1743⟩,⟨Z2719,(R Z6360 u88 88),Z2719,Z2719⟩,⟨Z3809,(R Z7268 u108 108),Z3809,Z3809⟩⟩⟩,⟨⟨⟨Z35,Z4308,(R Z7696 u88 88),Z35⟩,⟨Z1076,Z5049,Z1076,Z1076⟩,⟨(R u71 Z2013 71),Z5776,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2964 121),Z6715,(R u121 Z2964 121),(R u121 Z2964 121)⟩⟩,⟨⟨(R u7 Z302 7),(R Z4620 u127 127),(R u7 Z302 7),(R u7 Z302 7)⟩,⟨(R (R Z1311 u30 30) u58 58),Z5325,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨(R (R Z2237 u99 99) u108 108),(R Z5861 u127 127),(R (R Z2237 u99 99) u108 108),(R (R Z2237 u99 99) u108 108)⟩,⟨Z3359,Z6903,Z3359,Z3359⟩⟩,⟨⟨Z492,(R Z4768 u12 12),Z492,Z492⟩,⟨Z1487,Z5470,Z1487,Z1487⟩,⟨(R u121 Z2548 121),Z6120,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3656,(R Z7057 u88 88),Z3656,Z3656⟩⟩,⟨⟨(R u65 Z840 65),(R (R Z4867 u12 12) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1764,Z5665,Z1764,Z1764⟩,⟨(R u126 Z2803 126),(R (R Z6424 u35 35) u99 99),(R u126 Z2803 126),(R u126 Z2803 126)⟩,⟨Z3868,Z7337,Z3868,Z3868⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4384,(R (R Z7751 u35 35) u99 99),(R u65 Z68 65)⟩,⟨(R Z1126 u88 88),Z5216,(R Z1126 u88 88),(R Z1126 u88 88)⟩,⟨Z2056,Z5797,Z2056,Z2056⟩,⟨(R u121 Z3046 121),Z6767,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨Z334,Z4660,Z334,Z334⟩,⟨Z1370,Z5375,Z1370,Z1370⟩,⟨Z2308,Z5974,Z2308,Z2308⟩,⟨Z3451,Z6929,Z3451,Z3451⟩⟩,⟨⟨(R u80 Z583 80),(R Z4793 u12 12),(R u80 Z583 80),(R u80 Z583 80)⟩,⟨Z1564,Z5497,Z1564,Z1564⟩,⟨Z2611,Z6168,Z2611,Z2611⟩,⟨Z3708,(R (R Z7124 u88 88) u108 108),Z3708,Z3708⟩⟩,⟨⟨Z897,(R Z4887 u12 12),Z897,Z897⟩,⟨Z1882,Z5689,Z1882,Z1882⟩,⟨Z2836,Z6484,Z2836,Z2836⟩,⟨(R Z4022 u12 12),Z7389,(R Z4022 u12 12),(R Z4022 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),Z4508,(R (R Z7818 u35 35) u99 99),(R u84 Z181 84)⟩,⟨(R u71 Z1171 71),Z5258,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨Z2080,(R (R Z5822 u109 109) u127 127),Z2080,Z2080⟩,⟨(R u126 Z3198 126),(R Z6834 u88 88),(R u126 Z3198 126),(R u126 Z3198 126)⟩⟩,⟨⟨(R u1 Z405 1),(R Z4691 u127 127),(R u1 Z405 1),(R u1 Z405 1)⟩,⟨(R (R (R Z1415 u12 12) u20 20) u32 32),Z5399,(R (R (R Z1415 u12 12) u20 20) u32 32),(R (R (R Z1415 u12 12) u20 20) u32 32)⟩,⟨Z2404,(R Z6016 u108 108),Z2404,Z2404⟩,⟨Z3533,Z6973,Z3533,Z3533⟩⟩,⟨⟨(R (R Z673 u16 16) u30 30),(R Z4816 u12 12),(R (R Z673 u16 16) u30 30),(R (R Z673 u16 16) u30 30)⟩,⟨(R u65 Z1694 65),Z5540,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R u116 Z2698 116),Z6248,(R u116 Z2698 116),(R u116 Z2698 116)⟩,⟨Z3763,Z7185,Z3763,Z3763⟩⟩,⟨⟨(R u84 Z945 84),Z4932,(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1937,Z5715,Z1937,Z1937⟩,⟨(R Z2877 u127 127),Z6552,(R Z2877 u127 127),(R Z2877 u127 127)⟩,⟨Z4103,Z7545,Z4103,Z4103⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4260,(R (R Z7639 u88 88) u108 108),(R u65 Z21 65)⟩,⟨Z1047,Z5027,Z1047,Z1047⟩,⟨Z1974,Z5757,Z1974,Z1974⟩,⟨(R u121 Z2952 121),(R (R Z6642 u35 35) u99 99),(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩,⟨⟨Z271,Z4571,Z271,Z271⟩,⟨(R u121 Z1270 121),Z5303,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2180,Z5845,Z2180,Z2180⟩,⟨Z3318,Z6875,Z3318,Z3318⟩⟩,⟨⟨Z480,(R Z4732 u127 127),Z480,Z480⟩,⟨(R u96 (R u84 Z1438 84) 96),Z5428,(R u96 (R u84 Z1438 84) 96),(R u96 (R u84 Z1438 84) 96)⟩,⟨(R (R Z2501 u108 108) u128 128),Z6080,(R (R Z2501 u108 108) u128 128),(R (R Z2501 u108 108) u128 128)⟩,⟨Z3591,Z7015,Z3591,Z3591⟩⟩,⟨⟨(R u96 (R u80 Z798 80) 96),(R Z4855 u12 12),(R u96 (R u80 Z798 80) 96),(R u96 (R u80 Z798 80) 96)⟩,⟨Z1751,(R Z5580 u127 127),Z1751,Z1751⟩,⟨(R (R Z2743 u54 54) u61 61),(R (R Z6376 u35 35) u99 99),(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3833,Z7284,Z3833,Z3833⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4316,(R (R (R (R Z7714 u35 35) u88 88) u99 99) u108 108),(R u1 Z39 1)⟩,⟨Z1088,(R Z5053 u127 127),Z1088,Z1088⟩,⟨(R Z2024 u99 99),Z5781,(R Z2024 u99 99),(R Z2024 u99 99)⟩,⟨(R u126 (R u121 Z2998 121) 126),(R Z6720 u88 88),(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),(R Z4635 u109 109),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨Z1326,(R Z5339 u127 127),Z1326,Z1326⟩,⟨(R Z2241 u99 99),(R Z5865 u127 127),(R Z2241 u99 99),(R Z2241 u99 99)⟩,⟨Z3382,Z6912,Z3382,Z3382⟩⟩,⟨⟨Z523,(R Z4775 u12 12),Z523,Z523⟩,⟨Z1498,Z5478,Z1498,Z1498⟩,⟨Z2560,(R Z6128 u88 88),Z2560,Z2560⟩,⟨Z3665,Z7083,Z3665,Z3665⟩⟩,⟨⟨(R u65 Z849 65),(R Z4872 u12 12),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1833,(R Z5671 u127 127),Z1833,Z1833⟩,⟨(R u126 Z2812 126),Z6440,(R u126 Z2812 126),(R u126 Z2812 126)⟩,⟨(R Z3976 u12 12),Z7354,(R Z3976 u12 12),(R Z3976 u12 12)⟩⟩⟩,⟨⟨⟨Z87,Z4406,(R Z7759 u108 108),Z87⟩,⟨(R u7 Z1132 7),(R Z5221 u127 127),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2064,(R Z5801 u127 127),Z2064,Z2064⟩,⟨(R u121 Z3059 121),(R Z6795 u88 88),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R u7 Z340 7),Z4666,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1379,(R Z5382 u109 109),Z1379,Z1379⟩,⟨(R (R Z2318 u46 46) u61 61),Z5984,(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,⟨Z3458,(R (R Z6952 u35 35) u99 99),Z3458,Z3458⟩⟩,⟨⟨Z609,(R Z4797 u12 12),Z609,Z609⟩,⟨(R Z1578 u32 32),Z5503,(R Z1578 u32 32),(R Z1578 u32 32)⟩,⟨(R (R Z2634 u35 35) u52 52),Z6188,(R (R Z2634 u35 35) u52 52),(R (R Z2634 u35 35) u52 52)⟩,⟨Z3715,Z7132,Z3715,Z3715⟩⟩,⟨⟨(R u84 Z903 84),(R Z4892 u12 12),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1900,Z5695,Z1900,Z1900⟩,⟨Z2849,(R Z6500 u88 88),Z2849,Z2849⟩,⟨(R Z4039 u12 12),(R (R Z7505 u35 35) u99 99),(R Z4039 u12 12),(R Z4039 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z187 84),(R Z4524 u109 109),(R (R Z7824 u35 35) u99 99),(R u84 Z187 84)⟩,⟨(R Z1177 u88 88),(R Z5276 u127 127),(R Z1177 u88 88),(R Z1177 u88 88)⟩,⟨(R u57 Z2086 57),(R Z5828 u109 109),(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u126 Z3206 126),(R Z6844 u108 108),(R u126 Z3206 126),(R u126 Z3206 126)⟩⟩,⟨⟨(R u65 Z422 65),Z4704,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨(R u96 Z1421 96),Z5404,(R u96 Z1421 96),(R u96 Z1421 96)⟩,⟨Z2415,Z6036,Z2415,Z2415⟩,⟨Z3547,Z6977,Z3547,Z3547⟩⟩,⟨⟨(R u80 Z679 80),(R Z4822 u12 12),(R u80 Z679 80),(R u80 Z679 80)⟩,⟨(R Z1706 u99 99),(R Z5550 u127 127),(R Z1706 u99 99),(R Z1706 u99 99)⟩,⟨(R u116 (R u84 Z2702 84) 116),Z6256,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩,⟨Z3780,(R (R Z7220 u35 35) u99 99),Z3780,Z3780⟩⟩,⟨⟨Z969,(R Z4951 u127 127),Z969,Z969⟩,⟨(R (R Z1949 u46 46) u54 54),(R Z5725 u109 109),(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨Z2888,Z6560,Z2888,Z2888⟩,⟨Z4116,Z7569,Z4116,Z4116⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z4283 u109 109),Z7654,(R u65 Z27 65)⟩,⟨Z1054,Z5039,Z1054,Z1054⟩,⟨(R u7 Z1981 7),(R Z5761 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u121 Z2956 121),Z6656,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z290,Z4583,Z290,Z290⟩,⟨(R u121 Z1277 121),Z5307,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2187,(R Z5849 u127 127),Z2187,Z2187⟩,⟨Z3325,Z6882,Z3325,Z3325⟩⟩,⟨⟨Z484,(R Z4737 u12 12),Z484,Z484⟩,⟨Z1461,Z5445,Z1461,Z1461⟩,⟨(R u57 Z2515 57),Z6092,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3596,(R (R Z7019 u35 35) u99 99),Z3596,Z3596⟩⟩,⟨⟨(R u96 (R u80 Z803 80) 96),(R Z4859 u12 12),(R u96 (R u80 Z803 80) 96),(R u96 (R u80 Z803 80) 96)⟩,⟨Z1756,Z5584,Z1756,Z1756⟩,⟨Z2755,(R Z6386 u108 108),Z2755,Z2755⟩,⟨Z3840,Z7310,Z3840,Z3840⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4342,Z7738,(R u1 Z43 1)⟩,⟨(R (R Z1102 u30 30) u54 54),Z5196,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z2042,Z5786,Z2042,Z2042⟩,⟨(R u57 Z3021 57),Z6738,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),(R Z4643 u109 109),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1339,Z5361,Z1339,Z1339⟩,⟨Z2247,Z5869,Z2247,Z2247⟩,⟨Z3388,Z6919,Z3388,Z3388⟩⟩,⟨⟨(R Z541 u79 79),(R Z4782 u12 12),(R Z541 u79 79),(R Z541 u79 79)⟩,⟨(R u126 Z1536 126),(R Z5484 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R (R Z2585 u54 54) u58 58),Z6136,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3675,Z7097,Z3675,Z3675⟩⟩,⟨⟨(R u65 Z856 65),(R (R Z4876 u12 12) u109 109),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1842 u35 35) u52 52),Z5677,(R (R Z1842 u35 35) u52 52),(R (R Z1842 u35 35) u52 52)⟩,⟨(R u126 Z2818 126),Z6454,(R u126 Z2818 126),(R u126 Z2818 126)⟩,⟨(R Z3996 u12 12),(R Z7358 u108 108),(R Z3996 u12 12),(R Z3996 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4416,(R (R Z7769 u35 35) u99 99),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1141 7),Z5233,(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z2071,(R Z5810 u127 127),Z2071,Z2071⟩,⟨(R u64 Z3077 64),(R Z6814 u108 108),(R u64 Z3077 64),(R u64 Z3077 64)⟩⟩,⟨⟨(R u80 (R u71 Z362 71) 80),(R Z4671 u127 127),(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨Z1388,(R Z5389 u127 127),Z1388,Z1388⟩,⟨(R u126 Z2388 126),Z5992,(R u126 Z2388 126),(R u126 Z2388 126)⟩,⟨Z3503,Z6956,Z3503,Z3503⟩⟩,⟨⟨Z625,(R Z4803 u12 12),Z625,Z625⟩,⟨(R (R Z1605 u79 79) u127 127),(R Z5507 u127 127),(R (R Z1605 u79 79) u127 127),(R (R Z1605 u79 79) u127 127)⟩,⟨(R u116 Z2643 116),(R (R Z6208 u35 35) u99 99),(R u116 Z2643 116),(R u116 Z2643 116)⟩,⟨Z3732,(R (R Z7145 u35 35) u99 99),Z3732,Z3732⟩⟩,⟨⟨Z907,(R (R Z4897 u12 12) u127 127),Z907,Z907⟩,⟨Z1920,Z5699,Z1920,Z1920⟩,⟨Z2858,(R Z6514 u88 88),Z2858,Z2858⟩,⟨(R (R Z4046 u12 12) u127 127),(R (R (R Z7515 u35 35) u88 88) u99 99),(R (R Z4046 u12 12) u127 127),(R (R Z4046 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z4539,Z7834,(R u7 (R u1 Z205 1) 7)⟩,⟨(R Z1205 u20 20),(R Z5284 u127 127),(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R u121 Z2112 121),(R Z5832 u109 109),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R (R u126 Z3210 126) u128 128),Z6857,(R (R u126 Z3210 126) u128 128),(R (R u126 Z3210 126) u128 128)⟩⟩,⟨⟨(R u65 Z431 65),Z4715,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u96 Z1426 96),Z5408,(R u96 Z1426 96),(R u96 Z1426 96)⟩,⟨(R (R (R Z2450 u79 79) u109 109) u127 127),Z6050,(R (R (R Z2450 u79 79) u109 109) u127 127),(R (R (R Z2450 u79 79) u109 109) u127 127)⟩,⟨Z3564,(R Z6987 u88 88),Z3564,Z3564⟩⟩,⟨⟨(R u80 Z691 80),(R Z4838 u12 12),(R u80 Z691 80),(R u80 Z691 80)⟩,⟨Z1724,(R Z5562 u109 109),Z1724,Z1724⟩,⟨(R u116 Z2706 116),Z6274,(R u116 Z2706 116),(R u116 Z2706 116)⟩,⟨Z3786,Z7232,Z3786,Z3786⟩⟩,⟨⟨(R u116 (R u84 Z1005 84) 116),Z4977,(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨Z1954,Z5735,Z1954,Z1954⟩,⟨(R u116 Z2916 116),Z6580,(R u116 Z2916 116),(R u116 Z2916 116)⟩,⟨Z4215,(R Z7601 u108 108),Z4215,Z4215⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4299,(R Z7674 u108 108),(R u65 Z31 65)⟩,⟨Z1072,Z5045,Z1072,Z1072⟩,⟨(R u7 Z1993 7),Z5770,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2960 121),(R Z6692 u108 108),(R u121 Z2960 121),(R u121 Z2960 121)⟩⟩,⟨⟨Z295,Z4607,Z295,Z295⟩,⟨Z1288,(R Z5311 u127 127),Z1288,Z1288⟩,⟨Z2202,Z5855,Z2202,Z2202⟩,⟨Z3352,(R (R Z6894 u35 35) u99 99),Z3352,Z3352⟩⟩,⟨⟨Z488,(R Z4746 u12 12),Z488,Z488⟩,⟨(R (R Z1471 u30 30) u61 61),(R Z5453 u127 127),(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u121 Z2541 121),Z6106,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3613,(R Z7031 u108 108),Z3613,Z3613⟩⟩,⟨⟨(R u1 Z814 1),(R Z4863 u12 12),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨Z1760,Z5660,Z1760,Z1760⟩,⟨Z2769,(R Z6408 u88 88),Z2769,Z2769⟩,⟨Z3859,Z7329,Z3859,Z3859⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4360,Z7743,(R u65 Z64 65)⟩,⟨Z1121,Z5204,Z1121,Z1121⟩,⟨Z2052,(R Z5792 u109 109),Z2052,Z2052⟩,⟨(R u57 Z3031 57),(R (R Z6757 u35 35) u99 99),(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z328 71),Z4651,(R u71 Z328 71),(R u71 Z328 71)⟩,⟨Z1347,Z5369,Z1347,Z1347⟩,⟨Z2254,Z5956,Z2254,Z2254⟩,⟨Z3427,Z6923,Z3427,Z3427⟩⟩,⟨⟨(R u80 Z573 80),(R Z4789 u12 12),(R u80 Z573 80),(R u80 Z573 80)⟩,⟨(R u126 Z1544 126),Z5491,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨Z2596,Z6150,Z2596,Z2596⟩,⟨Z3690,Z7112,Z3690,Z3690⟩⟩,⟨⟨(R u84 Z891 84),(R Z4883 u12 12),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R u116 Z1863 116),(R Z5684 u109 109),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2827,(R (R Z6468 u35 35) u99 99),Z2827,Z2827⟩,⟨(R Z4011 u12 12),(R Z7373 u108 108),(R Z4011 u12 12),(R Z4011 u12 12)⟩⟩⟩,⟨⟨⟨(R (R Z162 u12 12) u20 20),Z4494,(R (R (R Z7799 u35 35) u99 99) u108 108),(R (R Z162 u12 12) u20 20)⟩,⟨(R u7 Z1148 7),Z5251,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2076,(R Z5817 u109 109),Z2076,Z2076⟩,⟨(R (R Z3120 u108 108) u128 128),Z6824,(R (R Z3120 u108 108) u128 128),(R (R Z3120 u108 108) u128 128)⟩⟩,⟨⟨Z387,Z4683,Z387,Z387⟩,⟨Z1392,(R Z5395 u109 109),Z1392,Z1392⟩,⟨(R u126 Z2394 126),(R (R Z6004 u35 35) u99 99),(R u126 Z2394 126),(R u126 Z2394 126)⟩,⟨Z3521,Z6966,Z3521,Z3521⟩⟩,⟨⟨(R Z650 u109 109),(R Z4807 u12 12),(R Z650 u109 109),(R Z650 u109 109)⟩,⟨(R (R u96 (R Z1654 u88 88) 96) u128 128),Z5529,(R (R u96 (R Z1654 u88 88) 96) u128 128),(R (R u96 (R Z1654 u88 88) 96) u128 128)⟩,⟨(R u116 Z2693 116),Z6224,(R u116 Z2693 116),(R u116 Z2693 116)⟩,⟨Z3738,(R (R (R Z7154 u35 35) u99 99) u108 108),Z3738,Z3738⟩⟩,⟨⟨(R Z938 u20 20),(R Z4901 u12 12),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1924,(R Z5704 u127 127),Z1924,Z1924⟩,⟨(R Z2873 u127 127),(R (R Z6542 u35 35) u99 99),(R Z2873 u127 127),(R Z2873 u127 127)⟩,⟨Z4068,(R Z7527 u108 108),Z4068,Z4068⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z4547,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1235,(R (R Z5291 u109 109) u127 127),Z1235,Z1235⟩,⟨(R u121 Z2125 121),(R (R Z5836 u109 109) u127 127),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨Z3231,(R (R Z6864 u35 35) u99 99),Z3231,Z3231⟩⟩,⟨⟨Z459,(R Z4720 u127 127),Z459,Z459⟩,⟨Z1430,Z5412,Z1430,Z1430⟩,⟨Z2454,(R Z6058 u88 88),Z2454,Z2454⟩,⟨Z3570,Z6995,Z3570,Z3570⟩⟩,⟨⟨(R u7 Z716 7),(R Z4843 u12 12),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1734,Z5570,Z1734,Z1734⟩,⟨(R u116 (R u84 Z2710 84) 116),Z6352,(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩,⟨Z3803,(R Z7261 u108 108),Z3803,Z3803⟩⟩,⟨⟨(R u116 (R u84 Z1012 84) 116),Z5000,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨Z1962,(R Z5742 u127 127),Z1962,Z1962⟩,⟨(R u57 Z2941 57),Z6600,(R u57 Z2941 57),(R u57 Z2941 57)⟩,⟨Z4236,(R Z7608 u108 108),Z4236,Z4236⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4248,(R Z7634 u88 88),(R u1 Z15 1)⟩,⟨Z1032,Z5019,Z1032,Z1032⟩,⟨Z1971,(R Z5751 u127 127),Z1971,Z1971⟩,⟨(R u121 Z2949 121),(R (R Z6634 u35 35) u99 99),(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩,⟨⟨Z268,Z4563,Z268,Z268⟩,⟨(R u57 Z1248 57),(R Z5297 u127 127),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R (R Z2161 u46 46) u58 58),Z5841,(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3276 62) 64),(R Z6870 u108 108),(R u64 (R u62 Z3276 62) 64),(R u64 (R u62 Z3276 62) 64)⟩⟩,⟨⟨Z476,(R Z4728 u127 127),Z476,Z476⟩,⟨(R u84 Z1435 84),(R Z5417 u127 127),(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨(R u80 Z2484 80),Z6068,(R u80 Z2484 80),(R u80 Z2484 80)⟩,⟨Z3586,(R Z7005 u108 108),Z3586,Z3586⟩⟩,⟨⟨(R u7 Z725 7),(R Z4849 u12 12),(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1744,Z5577,Z1744,Z1744⟩,⟨Z2735,Z6362,Z2735,Z2735⟩,⟨Z3818,(R (R Z7273 u35 35) u99 99),Z3818,Z3818⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4310 u127 127),(R (R (R Z7705 u35 35) u88 88) u99 99),(R u1 Z36 1)⟩,⟨Z1077,(R Z5050 u127 127),Z1077,Z1077⟩,⟨(R u71 Z2018 71),Z5777,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u126 (R u121 Z2992 121) 126),Z6717,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4623 u109 109),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1313 u30 30) u58 58),(R Z5326 u127 127),(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨(R Z2238 u108 108),(R Z5862 u127 127),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3372,Z6905,Z3372,Z3372⟩⟩,⟨⟨(R Z514 u12 12),(R Z4769 u12 12),(R Z514 u12 12),(R Z514 u12 12)⟩,⟨Z1495,Z5471,Z1495,Z1495⟩,⟨(R u121 Z2550 121),Z6122,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3658,Z7058,Z3658,Z3658⟩⟩,⟨⟨(R u65 Z843 65),(R (R Z4868 u12 12) u109 109),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1818,Z5668,Z1818,Z1818⟩,⟨(R u126 Z2806 126),Z6428,(R u126 Z2806 126),(R u126 Z2806 126)⟩,⟨Z3875,(R Z7339 u108 108),Z3875,Z3875⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z4392 u109 109),(R (R Z7753 u35 35) u99 99),(R u65 Z69 65)⟩,⟨Z1127,Z5218,Z1127,Z1127⟩,⟨Z2058,Z5798,Z2058,Z2058⟩,⟨(R u121 Z3047 121),(R (R Z6772 u35 35) u99 99),(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4662,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨Z1372,Z5379,Z1372,Z1372⟩,⟨Z2310,Z5976,Z2310,Z2310⟩,⟨Z3454,Z6949,Z3454,Z3454⟩⟩,⟨⟨(R u80 Z584 80),(R Z4794 u12 12),(R u80 Z584 80),(R u80 Z584 80)⟩,⟨Z1566,(R Z5498 u127 127),Z1566,Z1566⟩,⟨Z2613,Z6172,Z2613,Z2613⟩,⟨Z3710,Z7129,Z3710,Z3710⟩⟩,⟨⟨Z899,(R (R Z4888 u12 12) u127 127),Z899,Z899⟩,⟨Z1893,Z5690,Z1893,Z1893⟩,⟨Z2837,Z6492,Z2837,Z2837⟩,⟨(R Z4024 u12 12),Z7489,(R Z4024 u12 12),(R Z4024 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z183 84),(R Z4510 u127 127),(R (R (R Z7819 u35 35) u99 99) u108 108),(R u84 Z183 84)⟩,⟨(R u71 Z1172 71),(R Z5267 u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨Z2081,(R Z5825 u109 109),Z2081,Z2081⟩,⟨(R u126 Z3199 126),(R (R Z6835 u88 88) u108 108),(R u126 Z3199 126),(R u126 Z3199 126)⟩⟩,⟨⟨(R u65 Z415 65),Z4695,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R (R Z1416 u20 20) u32 32),Z5400,(R (R Z1416 u20 20) u32 32),(R (R Z1416 u20 20) u32 32)⟩,⟨Z2407,Z6020,Z2407,Z2407⟩,⟨Z3534,Z6974,Z3534,Z3534⟩⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z4817 u12 12),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨(R u65 Z1695 65),Z5547,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z6250 u88 88),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩,⟨Z3775,Z7203,Z3775,Z3775⟩⟩,⟨⟨(R u84 Z948 84),(R Z4936 u127 127),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R (R Z1945 u46 46) u54 54),(R Z5716 u127 127),(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨Z2878,(R Z6554 u108 108),Z2878,Z2878⟩,⟨Z4108,(R (R (R Z7548 u35 35) u99 99) u108 108),Z4108,Z4108⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4271,Z7643,(R u65 Z22 65)⟩,⟨Z1049,(R Z5028 u127 127),Z1049,Z1049⟩,⟨Z1975,Z5758,Z1975,Z1975⟩,⟨(R u121 Z2953 121),(R (R Z6644 u35 35) u99 99),(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩,⟨⟨Z285,Z4575,Z285,Z285⟩,⟨(R u121 Z1271 121),Z5304,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R Z2183 u108 108),(R Z5846 u127 127),(R Z2183 u108 108),(R Z2183 u108 108)⟩,⟨Z3319,Z6877,Z3319,Z3319⟩⟩,⟨⟨Z481,(R Z4734 u12 12),Z481,Z481⟩,⟨(R u96 Z1439 96),Z5429,(R u96 Z1439 96),(R u96 Z1439 96)⟩,⟨Z2507,Z6082,Z2507,Z2507⟩,⟨Z3593,(R (R Z7016 u35 35) u99 99),Z3593,Z3593⟩⟩,⟨⟨(R u96 (R u80 Z800 80) 96),(R Z4856 u12 12),(R u96 (R u80 Z800 80) 96),(R u96 (R u80 Z800 80) 96)⟩,⟨Z1752,Z5581,Z1752,Z1752⟩,⟨(R (R Z2744 u54 54) u61 61),Z6380,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3835,(R Z7287 u108 108),Z3835,Z3835⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z4332,(R (R Z7723 u88 88) u108 108),(R u1 Z40 1)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5054,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z2030,(R Z5782 u127 127),Z2030,Z2030⟩,⟨Z3018,(R (R Z6724 u35 35) u99 99),Z3018,Z3018⟩⟩,⟨⟨(R u7 Z317 7),(R Z4636 u109 109),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1328,Z5353,Z1328,Z1328⟩,⟨Z2243,Z5866,Z2243,Z2243⟩,⟨Z3384,(R Z6913 u108 108),Z3384,Z3384⟩⟩,⟨⟨Z529,(R Z4778 u12 12),Z529,Z529⟩,⟨(R u126 (R u96 Z1530 96) 126),Z5479,(R u126 (R u96 Z1530 96) 126),(R u126 (R u96 Z1530 96) 126)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6130,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3668,(R Z7084 u88 88),Z3668,Z3668⟩⟩,⟨⟨(R u65 Z851 65),(R Z4873 u12 12),(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1836,(R Z5672 u109 109),Z1836,Z1836⟩,⟨(R u126 Z2813 126),Z6448,(R u126 Z2813 126),(R u126 Z2813 126)⟩,⟨(R Z3984 u12 12),(R (R Z7355 u35 35) u99 99),(R Z3984 u12 12),(R Z3984 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4408,Z7760,(R u7 (R u1 Z89 1) 7)⟩,⟨(R u7 Z1135 7),Z5223,(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z2067,(R Z5806 u127 127),Z2067,Z2067⟩,⟨(R u121 Z3060 121),(R (R Z6799 u35 35) u99 99),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z341 7),Z4667,(R u7 Z341 7),(R u7 Z341 7)⟩,⟨Z1384,Z5383,Z1384,Z1384⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z5986 u88 88),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,⟨Z3498,Z6953,Z3498,Z3498⟩⟩,⟨⟨Z615,(R (R Z4798 u12 12) u127 127),Z615,Z615⟩,⟨(R u96 Z1580 96),Z5504,(R u96 Z1580 96),(R u96 Z1580 96)⟩,⟨(R Z2635 u52 52),(R Z6190 u88 88),(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3716,(R Z7133 u108 108),Z3716,Z3716⟩⟩,⟨⟨(R u84 Z904 84),(R (R Z4893 u12 12) u127 127),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1903,Z5696,Z1903,Z1903⟩,⟨Z2852,(R (R (R Z6506 u35 35) u88 88) u99 99),Z2852,Z2852⟩,⟨(R Z4040 u12 12),Z7507,(R Z4040 u12 12),(R Z4040 u12 12)⟩⟩⟩,⟨⟨⟨Z189,Z4528,(R (R (R Z7827 u35 35) u99 99) u108 108),Z189⟩,⟨Z1198,Z5278,Z1198,Z1198⟩,⟨(R u57 Z2089 57),(R Z5829 u109 109),(R u57 Z2089 57),(R u57 Z2089 57)⟩,⟨(R u126 Z3207 126),Z6845,(R u126 Z3207 126),(R u126 Z3207 126)⟩⟩,⟨⟨(R u65 Z424 65),(R Z4707 u127 127),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1423,Z5405,Z1423,Z1423⟩,⟨Z2417,Z6040,Z2417,Z2417⟩,⟨Z3550,(R Z6978 u108 108),Z3550,Z3550⟩⟩,⟨⟨(R u80 Z680 80),(R Z4823 u12 12),(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1712,Z5556,Z1712,Z1712⟩,⟨(R u116 Z2703 116),Z6260,(R u116 Z2703 116),(R u116 Z2703 116)⟩,⟨Z3782,(R Z7223 u108 108),Z3782,Z3782⟩⟩,⟨⟨(R u84 Z998 84),Z4963,(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R (R Z1950 u46 46) u54 54),Z5732,(R (R Z1950 u46 46) u54 54),(R (R Z1950 u46 46) u54 54)⟩,⟨(R u64 Z2898 64),Z6566,(R u64 Z2898 64),(R u64 Z2898 64)⟩,⟨(R Z4120 u127 127),Z7572,(R Z4120 u127 127),(R Z4120 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4288,(R (R Z7660 u35 35) u99 99),(R u65 Z28 65)⟩,⟨Z1056,Z5040,Z1056,Z1056⟩,⟨(R u7 Z1986 7),(R Z5765 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u121 Z2957 121),Z6664,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z292,Z4594,Z292,Z292⟩,⟨(R u121 Z1279 121),Z5308,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨(R Z2188 u108 108),Z5850,(R Z2188 u108 108),(R Z2188 u108 108)⟩,⟨Z3326,Z6885,Z3326,Z3326⟩⟩,⟨⟨Z485,(R Z4739 u12 12),Z485,Z485⟩,⟨Z1464,(R Z5446 u109 109),Z1464,Z1464⟩,⟨(R u57 Z2518 57),Z6100,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3608,Z7024,Z3608,Z3608⟩⟩,⟨⟨(R u96 (R u80 Z804 80) 96),(R (R Z4860 u12 12) u109 109),(R u96 (R u80 Z804 80) 96),(R u96 (R u80 Z804 80) 96)⟩,⟨Z1757,(R Z5585 u127 127),Z1757,Z1757⟩,⟨Z2761,Z6400,Z2761,Z2761⟩,⟨Z3841,Z7314,Z3841,Z3841⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4344,Z7740,(R u1 Z45 1)⟩,⟨Z1108,Z5201,Z1108,Z1108⟩,⟨Z2043,(R Z5787 u127 127),Z2043,Z2043⟩,⟨(R u57 Z3022 57),(R (R Z6741 u35 35) u99 99),(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),(R Z4644 u109 109),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1340,(R Z5362 u127 127),Z1340,Z1340⟩,⟨Z2248,(R Z5870 u127 127),Z2248,Z2248⟩,⟨Z3422,Z6920,Z3422,Z3422⟩⟩,⟨⟨Z543,(R (R Z4783 u12 12) u127 127),Z543,Z543⟩,⟨(R u126 (R u96 Z1539 96) 126),(R (R Z5487 u109 109) u127 127),(R u126 (R u96 Z1539 96) 126),(R u126 (R u96 Z1539 96) 126)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R Z6142 u35 35) u99 99),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3677,(R (R Z7100 u35 35) u99 99),Z3677,Z3677⟩⟩,⟨⟨Z859,(R (R Z4879 u12 12) u109 109),Z859,Z859⟩,⟨(R Z1844 u52 52),Z5678,(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2821,Z6456,Z2821,Z2821⟩,⟨(R Z4002 u12 12),Z7359,(R Z4002 u12 12),(R Z4002 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z4420 u127 127),(R (R (R Z7778 u35 35) u99 99) u108 108),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5234 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z2072,Z5812,Z2072,Z2072⟩,⟨(R u64 Z3078 64),(R Z6818 u88 88),(R u64 Z3078 64),(R u64 Z3078 64)⟩⟩,⟨⟨(R u71 Z364 71),(R Z4672 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1389,(R Z5390 u109 109),Z1389,Z1389⟩,⟨(R u126 Z2390 126),Z5998,(R u126 Z2390 126),(R u126 Z2390 126)⟩,⟨Z3505,Z6958,Z3505,Z3505⟩⟩,⟨⟨Z631,(R Z4804 u12 12),Z631,Z631⟩,⟨(R u96 (R u80 Z1635 80) 96),(R Z5508 u127 127),(R u96 (R u80 Z1635 80) 96),(R u96 (R u80 Z1635 80) 96)⟩,⟨(R u116 Z2644 116),Z6212,(R u116 Z2644 116),(R u116 Z2644 116)⟩,⟨Z3733,Z7146,Z3733,Z3733⟩⟩,⟨⟨Z909,(R Z4898 u12 12),Z909,Z909⟩,⟨(R Z1921 u109 109),Z5700,(R Z1921 u109 109),(R Z1921 u109 109)⟩,⟨Z2863,(R Z6516 u88 88),Z2863,Z2863⟩,⟨(R (R Z4047 u12 12) u127 127),(R Z7517 u88 88),(R (R Z4047 u12 12) u127 127),(R (R Z4047 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z4540,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R Z1206 u32 32),(R Z5285 u109 109),(R Z1206 u32 32),(R Z1206 u32 32)⟩,⟨(R u121 Z2117 121),(R Z5833 u109 109),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u64 Z3219 64),(R Z6859 u108 108),(R u64 Z3219 64),(R u64 Z3219 64)⟩⟩,⟨⟨Z436,Z4716,Z436,Z436⟩,⟨(R u96 Z1427 96),Z5409,(R u96 Z1427 96),(R u96 Z1427 96)⟩,⟨(R (R (R Z2451 u79 79) u109 109) u127 127),Z6052,(R (R (R Z2451 u79 79) u109 109) u127 127),(R (R (R Z2451 u79 79) u109 109) u127 127)⟩,⟨Z3566,(R (R Z6988 u88 88) u108 108),Z3566,Z3566⟩⟩,⟨⟨(R u80 Z692 80),(R Z4839 u12 12),(R u80 Z692 80),(R u80 Z692 80)⟩,⟨Z1726,(R Z5563 u109 109),Z1726,Z1726⟩,⟨(R u116 (R u84 Z2707 84) 116),Z6276,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩,⟨Z3787,(R (R (R Z7241 u35 35) u88 88) u99 99),Z3787,Z3787⟩⟩,⟨⟨(R u116 (R u84 Z1006 84) 116),Z4991,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨Z1957,Z5736,Z1957,Z1957⟩,⟨(R (R Z2928 u88 88) u128 128),Z6582,(R (R Z2928 u88 88) u128 128),(R (R Z2928 u88 88) u128 128)⟩,⟨Z4227,Z7602,Z4227,Z4227⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4303,Z7675,(R u65 Z32 65)⟩,⟨Z1073,(R Z5046 u127 127),Z1073,Z1073⟩,⟨(R u7 Z1997 7),Z5771,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z2961 121),(R Z6698 u108 108),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z296,Z4608,Z296,Z296⟩,⟨Z1296,(R Z5312 u127 127),Z1296,Z1296⟩,⟨(R Z2210 u35 35),Z5858,(R Z2210 u35 35),(R Z2210 u35 35)⟩,⟨Z3353,Z6895,Z3353,Z3353⟩⟩,⟨⟨Z489,(R Z4748 u12 12),Z489,Z489⟩,⟨(R (R Z1472 u30 30) u61 61),Z5457,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u121 Z2542 121),Z6108,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3620,Z7040,Z3620,Z3620⟩⟩,⟨⟨(R u1 Z817 1),(R Z4864 u12 12),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨Z1761,Z5661,Z1761,Z1761⟩,⟨Z2770,Z6412,Z2770,Z2770⟩,⟨Z3861,(R Z7332 u88 88),Z3861,Z3861⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4363,(R Z7744 u108 108),(R u65 Z65 65)⟩,⟨(R Z1123 u88 88),Z5206,(R Z1123 u88 88),(R Z1123 u88 88)⟩,⟨Z2053,(R Z5793 u109 109),Z2053,Z2053⟩,⟨(R u57 Z3032 57),Z6759,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4654,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨Z1349,Z5370,Z1349,Z1349⟩,⟨Z2256,Z5958,Z2256,Z2256⟩,⟨Z3428,Z6926,Z3428,Z3428⟩⟩,⟨⟨Z574,(R Z4790 u12 12),Z574,Z574⟩,⟨(R u126 Z1545 126),Z5492,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u116 Z2598 116),Z6152,(R u116 Z2598 116),(R u116 Z2598 116)⟩,⟨Z3691,(R Z7114 u108 108),Z3691,Z3691⟩⟩,⟨⟨(R u84 Z892 84),(R Z4884 u12 12),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨(R (R Z1866 u99 99) u108 108),(R Z5685 u109 109),(R (R Z1866 u99 99) u108 108),(R (R Z1866 u99 99) u108 108)⟩,⟨Z2830,Z6472,Z2830,Z2830⟩,⟨(R Z4012 u12 12),(R (R Z7377 u35 35) u99 99),(R Z4012 u12 12),(R Z4012 u12 12)⟩⟩⟩,⟨⟨⟨(R Z163 u12 12),Z4495,(R (R Z7800 u35 35) u99 99),(R Z163 u12 12)⟩,⟨(R u7 Z1149 7),Z5253,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z2077,(R Z5819 u109 109),Z2077,Z2077⟩,⟨(R u126 (R u121 Z3155 121) 126),(R Z6825 u108 108),(R u126 (R u121 Z3155 121) 126),(R u126 (R u121 Z3155 121) 126)⟩⟩,⟨⟨(R u1 Z392 1),Z4684,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1393,(R (R Z5396 u109 109) u127 127),Z1393,Z1393⟩,⟨(R Z2396 u109 109),Z6008,(R Z2396 u109 109),(R Z2396 u109 109)⟩,⟨Z3527,(R Z6967 u108 108),Z3527,Z3527⟩⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z4809 u12 12),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,⟨Z1659,Z5530,Z1659,Z1659⟩,⟨(R u116 Z2694 116),Z6232,(R u116 Z2694 116),(R u116 Z2694 116)⟩,⟨Z3739,Z7158,Z3739,Z3739⟩⟩,⟨⟨(R Z940 u20 20),(R (R Z4902 u12 12) u127 127),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1925,Z5705,Z1925,Z1925⟩,⟨Z2874,(R (R Z6544 u35 35) u99 99),Z2874,Z2874⟩,⟨Z4080,(R (R Z7539 u35 35) u99 99),Z4080,Z4080⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4548,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u57 Z1239 57),Z5292,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2136,(R (R Z5837 u109 109) u127 127),Z2136,Z2136⟩,⟨(R u64 (R u62 Z3265 62) 64),(R (R (R Z6865 u35 35) u99 99) u108 108),(R u64 (R u62 Z3265 62) 64),(R u64 (R u62 Z3265 62) 64)⟩⟩,⟨⟨Z469,Z4723,Z469,Z469⟩,⟨(R u96 (R u84 Z1431 84) 96),Z5413,(R u96 (R u84 Z1431 84) 96),(R u96 (R u84 Z1431 84) 96)⟩,⟨Z2459,(R Z6060 u88 88),Z2459,Z2459⟩,⟨Z3581,Z6996,Z3581,Z3581⟩⟩,⟨⟨(R u7 Z719 7),(R Z4845 u12 12),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1735,(R Z5571 u127 127),Z1735,Z1735⟩,⟨(R u116 (R u84 Z2711 84) 116),Z6354,(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩,⟨Z3805,Z7262,Z3805,Z3805⟩⟩,⟨⟨(R u116 (R u84 Z1016 84) 116),(R Z5001 u127 127),(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1963,(R Z5746 u127 127),Z1963,Z1963⟩,⟨(R u57 Z2945 57),(R (R Z6602 u35 35) u99 99),(R u57 Z2945 57),(R u57 Z2945 57)⟩,⟨Z4239,(R (R Z7613 u35 35) u99 99),Z4239,Z4239⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z4251 u127 127),(R (R (R Z7636 u35 35) u88 88) u99 99),(R u1 Z18 1)⟩,⟨Z1044,(R Z5020 u127 127),Z1044,Z1044⟩,⟨Z1972,(R Z5752 u127 127),Z1972,Z1972⟩,⟨(R u121 Z2950 121),(R (R Z6636 u35 35) u99 99),(R u121 Z2950 121),(R u121 Z2950 121)⟩⟩,⟨⟨Z269,Z4564,Z269,Z269⟩,⟨(R u121 Z1265 121),Z5300,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z5842 u127 127),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,⟨(R u64 (R u62 Z3278 62) 64),Z6871,(R u64 (R u62 Z3278 62) 64),(R u64 (R u62 Z3278 62) 64)⟩⟩,⟨⟨Z478,(R Z4730 u127 127),Z478,Z478⟩,⟨Z1436,Z5424,Z1436,Z1436⟩,⟨(R u80 Z2489 80),(R (R Z6074 u35 35) u99 99),(R u80 Z2489 80),(R u80 Z2489 80)⟩,⟨Z3587,(R (R Z7009 u35 35) u99 99),Z3587,Z3587⟩⟩,⟨⟨(R u96 (R u80 Z796 80) 96),(R Z4852 u12 12),(R u96 (R u80 Z796 80) 96),(R u96 (R u80 Z796 80) 96)⟩,⟨Z1746,Z5578,Z1746,Z1746⟩,⟨(R (R Z2740 u54 54) u61 61),Z6370,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3823,(R (R (R Z7274 u35 35) u99 99) u108 108),Z3823,Z3823⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),(R Z4311 u127 127),(R Z7707 u88 88),(R u1 Z37 1)⟩,⟨Z1079,Z5051,Z1079,Z1079⟩,⟨(R u71 Z2019 71),(R Z5778 u127 127),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u126 (R u121 Z2996 121) 126),Z6718,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z309 7),(R Z4624 u109 109),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨(R (R Z1314 u30 30) u58 58),Z5337,(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨(R (R Z2239 u99 99) u108 108),Z5863,(R (R Z2239 u99 99) u108 108),(R (R Z2239 u99 99) u108 108)⟩,⟨Z3373,(R Z6906 u88 88),Z3373,Z3373⟩⟩,⟨⟨(R Z515 u12 12),(R Z4772 u12 12),(R Z515 u12 12),(R Z515 u12 12)⟩,⟨Z1496,(R Z5472 u127 127),Z1496,Z1496⟩,⟨(R u121 Z2551 121),Z6124,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3661,(R Z7064 u108 108),Z3661,Z3661⟩⟩,⟨⟨(R u65 Z845 65),(R Z4869 u12 12),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1829,Z5669,Z1829,Z1829⟩,⟨(R u126 Z2807 126),Z6430,(R u126 Z2807 126),(R u126 Z2807 126)⟩,⟨Z3881,Z7342,Z3881,Z3881⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4396,Z7754,(R u65 Z70 65)⟩,⟨(R Z1128 u88 88),Z5219,(R Z1128 u88 88),(R Z1128 u88 88)⟩,⟨Z2059,Z5799,Z2059,Z2059⟩,⟨(R u121 Z3048 121),(R Z6775 u108 108),(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u7 Z337 7),Z4663,(R u7 Z337 7),(R u7 Z337 7)⟩,⟨Z1373,Z5380,Z1373,Z1373⟩,⟨Z2313,Z5980,Z2313,Z2313⟩,⟨Z3455,Z6950,Z3455,Z3455⟩⟩,⟨⟨(R Z596 u108 108),(R Z4795 u12 12),(R Z596 u108 108),(R Z596 u108 108)⟩,⟨Z1569,Z5499,Z1569,Z1569⟩,⟨Z2626,Z6180,Z2626,Z2626⟩,⟨Z3712,(R (R Z7130 u35 35) u99 99),Z3712,Z3712⟩⟩,⟨⟨(R u84 Z901 84),(R Z4889 u12 12),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨Z1894,Z5691,Z1894,Z1894⟩,⟨Z2839,(R Z6494 u88 88),Z2839,Z2839⟩,⟨(R Z4031 u12 12),(R (R Z7494 u35 35) u99 99),(R Z4031 u12 12),(R Z4031 u12 12)⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),(R Z4511 u127 127),(R (R Z7822 u35 35) u99 99),(R u84 Z184 84)⟩,⟨(R u71 Z1174 71),Z5270,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨Z2082,(R Z5826 u109 109),Z2082,Z2082⟩,⟨(R u126 Z3204 126),(R (R Z6841 u35 35) u99 99),(R u126 Z3204 126),(R u126 Z3204 126)⟩⟩,⟨⟨(R u65 Z418 65),Z4699,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R (R (R Z1419 u12 12) u20 20) u32 32),Z5401,(R (R (R Z1419 u12 12) u20 20) u32 32),(R (R (R Z1419 u12 12) u20 20) u32 32)⟩,⟨Z2412,Z6026,Z2412,Z2412⟩,⟨Z3545,(R (R Z6975 u35 35) u99 99),Z3545,Z3545⟩⟩,⟨⟨(R (R Z677 u30 30) u46 46),(R (R Z4818 u12 12) u109 109),(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨(R u65 Z1703 65),Z5548,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2700 116),(R Z6252 u88 88),(R u116 Z2700 116),(R u116 Z2700 116)⟩,⟨Z3776,(R Z7204 u88 88),Z3776,Z3776⟩⟩,⟨⟨(R u84 Z950 84),Z4949,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1947 u54 54),Z5718,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨(R u64 Z2886 64),(R Z6556 u108 108),(R u64 Z2886 64),(R u64 Z2886 64)⟩,⟨Z4113,(R (R Z7549 u35 35) u99 99),Z4113,Z4113⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4272,(R Z7648 u108 108),(R u65 Z23 65)⟩,⟨Z1051,Z5036,Z1051,Z1051⟩,⟨Z1976,Z5759,Z1976,Z1976⟩,⟨(R u121 Z2954 121),(R (R Z6650 u35 35) u99 99),(R u121 Z2954 121),(R u121 Z2954 121)⟩⟩,⟨⟨Z287,Z4579,Z287,Z287⟩,⟨(R u121 Z1274 121),Z5305,(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R Z2185 u108 108),Z5847,(R Z2185 u108 108),(R Z2185 u108 108)⟩,⟨Z3320,(R Z6878 u108 108),Z3320,Z3320⟩⟩,⟨⟨Z482,(R Z4735 u12 12),Z482,Z482⟩,⟨(R u84 Z1440 84),(R Z5430 u127 127),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨(R u57 Z2509 57),Z6084,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3594,(R (R Z7017 u35 35) u99 99),Z3594,Z3594⟩⟩,⟨⟨(R u96 (R u80 Z801 80) 96),(R Z4857 u12 12),(R u96 (R u80 Z801 80) 96),(R u96 (R u80 Z801 80) 96)⟩,⟨Z1753,Z5582,Z1753,Z1753⟩,⟨(R Z2745 u61 61),Z6382,(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3837,Z7308,Z3837,Z3837⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4336,(R Z7724 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z5055 u127 127),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z2036,Z5784,Z2036,Z2036⟩,⟨(R u57 Z3019 57),(R Z6727 u108 108),(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z318 71),(R Z4639 u109 109),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨Z1336,Z5356,Z1336,Z1336⟩,⟨Z2244,(R Z5867 u127 127),Z2244,Z2244⟩,⟨Z3385,Z6914,Z3385,Z3385⟩⟩,⟨⟨Z535,(R Z4780 u12 12),Z535,Z535⟩,⟨(R u126 Z1533 126),(R Z5480 u127 127),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6132,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3671,Z7085,Z3671,Z3671⟩⟩,⟨⟨(R u65 Z853 65),(R Z4874 u12 12),(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R (R Z1839 u35 35) u52 52),Z5673,(R (R Z1839 u35 35) u52 52),(R (R Z1839 u35 35) u52 52)⟩,⟨(R u126 Z2815 126),(R Z6450 u88 88),(R u126 Z2815 126),(R u126 Z2815 126)⟩,⟨(R Z3988 u12 12),Z7356,(R Z3988 u12 12),(R Z3988 u12 12)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4412,(R Z7763 u108 108),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u7 Z1137 7),Z5230,(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2068,Z5808,Z2068,Z2068⟩,⟨(R Z3069 u127 127),(R (R Z6811 u35 35) u99 99),(R Z3069 u127 127),(R Z3069 u127 127)⟩⟩,⟨⟨(R u7 Z344 7),Z4668,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨Z1385,Z5387,Z1385,Z1385⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z5988 u88 88),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,⟨Z3500,Z6954,Z3500,Z3500⟩⟩,⟨⟨Z621,(R Z4801 u12 12),Z621,Z621⟩,⟨(R u96 Z1581 96),(R Z5505 u127 127),(R u96 Z1581 96),(R u96 Z1581 96)⟩,⟨(R (R Z2637 u35 35) u52 52),(R Z6192 u88 88),(R (R Z2637 u35 35) u52 52),(R (R Z2637 u35 35) u52 52)⟩,⟨Z3718,Z7136,Z3718,Z3718⟩⟩,⟨⟨(R u84 Z905 84),(R Z4895 u12 12),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1909,(R Z5697 u127 127),Z1909,Z1909⟩,⟨Z2854,(R (R (R Z6508 u35 35) u88 88) u99 99),Z2854,Z2854⟩,⟨(R Z4042 u12 12),(R Z7508 u108 108),(R Z4042 u12 12),(R Z4042 u12 12)⟩⟩⟩,⟨⟨⟨Z194,Z4531,(R (R (R Z7829 u35 35) u99 99) u108 108),Z194⟩,⟨(R (R Z1203 u20 20) u32 32),Z5280,(R (R Z1203 u20 20) u32 32),(R (R Z1203 u20 20) u32 32)⟩,⟨(R u57 Z2095 57),(R Z5830 u109 109),(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u126 Z3208 126),(R (R Z6849 u35 35) u99 99),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩,⟨⟨(R u65 Z428 65),Z4711,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1424,Z5406,Z1424,Z1424⟩,⟨Z2432,Z6046,Z2432,Z2432⟩,⟨Z3551,(R Z6983 u88 88),Z3551,Z3551⟩⟩,⟨⟨(R u80 Z682 80),(R Z4824 u12 12),(R u80 Z682 80),(R u80 Z682 80)⟩,⟨Z1715,(R Z5558 u127 127),Z1715,Z1715⟩,⟨(R u116 Z2704 116),(R (R Z6268 u35 35) u99 99),(R u116 Z2704 116),(R u116 Z2704 116)⟩,⟨Z3783,(R Z7227 u88 88),Z3783,Z3783⟩⟩,⟨⟨(R u84 Z999 84),Z4964,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1951,Z5733,Z1951,Z1951⟩,⟨(R u116 Z2905 116),(R (R Z6574 u35 35) u99 99),(R u116 Z2905 116),(R u116 Z2905 116)⟩,⟨Z4200,(R (R Z7590 u35 35) u99 99),Z4200,Z4200⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4291,Z7666,(R u65 Z29 65)⟩,⟨Z1058,(R Z5041 u127 127),Z1058,Z1058⟩,⟨(R u7 Z1987 7),(R (R Z5767 u109 109) u127 127),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2958 121),Z6680,(R u121 Z2958 121),(R u121 Z2958 121)⟩⟩,⟨⟨Z293,Z4596,Z293,Z293⟩,⟨(R u121 Z1280 121),(R Z5309 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2189,(R Z5851 u127 127),Z2189,Z2189⟩,⟨Z3341,Z6889,Z3341,Z3341⟩⟩,⟨⟨Z486,(R Z4741 u12 12),Z486,Z486⟩,⟨(R (R Z1469 u30 30) u61 61),Z5447,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R u57 Z2521 57),Z6102,(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3609,Z7026,Z3609,Z3609⟩⟩,⟨⟨(R u80 (R Z806 u79 79) 80),(R Z4861 u12 12),(R u80 (R Z806 u79 79) 80),(R u80 (R Z806 u79 79) 80)⟩,⟨Z1758,(R Z5586 u127 127),Z1758,Z1758⟩,⟨Z2766,Z6404,Z2766,Z2766⟩,⟨Z3854,(R Z7316 u108 108),Z3854,Z3854⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4354,(R (R Z7741 u35 35) u99 99),(R u65 Z62 65)⟩,⟨Z1112,Z5202,Z1112,Z1112⟩,⟨Z2044,(R Z5788 u127 127),Z2044,Z2044⟩,⟨(R u57 Z3029 57),(R Z6744 u108 108),(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z325 71),(R (R Z4648 u109 109) u127 127),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1341,Z5363,Z1341,Z1341⟩,⟨Z2250,(R Z5871 u127 127),Z2250,Z2250⟩,⟨Z3424,(R Z6921 u88 88),Z3424,Z3424⟩⟩,⟨⟨(R Z544 u79 79),(R Z4785 u12 12),(R Z544 u79 79),(R Z544 u79 79)⟩,⟨(R u126 (R u96 Z1541 96) 126),Z5488,(R u126 (R u96 Z1541 96) 126),(R u126 (R u96 Z1541 96) 126)⟩,⟨(R u116 Z2589 116),(R (R Z6144 u35 35) u99 99),(R u116 Z2589 116),(R u116 Z2589 116)⟩,⟨Z3679,(R Z7103 u108 108),Z3679,Z3679⟩⟩,⟨⟨Z864,(R (R Z4881 u12 12) u109 109),Z864,Z864⟩,⟨(R u116 Z1856 116),(R Z5679 u127 127),(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2825,Z6460,Z2825,Z2825⟩,⟨(R Z4008 u12 12),(R (R Z7363 u35 35) u99 99),(R Z4008 u12 12),(R Z4008 u12 12)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4486,Z7784,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1145 7),Z5248,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨Z2073,(R Z5815 u127 127),Z2073,Z2073⟩,⟨(R u64 Z3090 64),Z6821,(R u64 Z3090 64),(R u64 Z3090 64)⟩⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z4675,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1390,(R Z5392 u109 109),Z1390,Z1390⟩,⟨(R u126 Z2391 126),Z6000,(R u126 Z2391 126),(R u126 Z2391 126)⟩,⟨Z3517,Z6959,Z3517,Z3517⟩⟩,⟨⟨(R (R Z647 u79 79) u109 109),(R (R Z4805 u12 12) u109 109),(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,⟨(R u96 (R u80 Z1638 80) 96),(R Z5524 u109 109),(R u96 (R u80 Z1638 80) 96),(R u96 (R u80 Z1638 80) 96)⟩,⟨(R u116 Z2646 116),Z6216,(R u116 Z2646 116),(R u116 Z2646 116)⟩,⟨Z3735,Z7147,Z3735,Z3735⟩⟩,⟨⟨Z915,(R Z4899 u12 12),Z915,Z915⟩,⟨(R Z1922 u109 109),(R Z5701 u127 127),(R Z1922 u109 109),(R Z1922 u109 109)⟩,⟨Z2864,(R (R Z6518 u88 88) u108 108),Z2864,Z2864⟩,⟨(R (R Z4048 u12 12) u127 127),(R (R Z7518 u88 88) u108 108),(R (R Z4048 u12 12) u127 127),(R (R Z4048 u12 12) u127 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4543,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R (R Z1207 u20 20) u32 32),(R Z5287 u109 109),(R (R Z1207 u20 20) u32 32),(R (R Z1207 u20 20) u32 32)⟩,⟨(R u121 Z2119 121),(R (R Z5834 u109 109) u127 127),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R u64 Z3220 64),Z6862,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨Z440,(R Z4718 u127 127),Z440,Z440⟩,⟨(R u84 Z1428 84),Z5410,(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R (R Z2452 u79 79) u127 127),Z6054,(R (R Z2452 u79 79) u127 127),(R (R Z2452 u79 79) u127 127)⟩,⟨Z3568,(R Z6989 u88 88),Z3568,Z3568⟩⟩,⟨⟨(R u80 Z693 80),(R Z4840 u12 12),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨Z1728,(R (R Z5565 u109 109) u127 127),Z1728,Z1728⟩,⟨(R u116 (R u84 Z2708 84) 116),Z6284,(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩,⟨Z3789,(R (R Z7250 u35 35) u99 99),Z3789,Z3789⟩⟩,⟨⟨(R u84 Z1010 84),Z4992,(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1959,(R Z5737 u127 127),Z1959,Z1959⟩,⟨(R u57 Z2939 57),Z6584,(R u57 Z2939 57),(R u57 Z2939 57)⟩,⟨Z4228,Z7604,Z4228,Z4228⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4304,(R (R (R Z7690 u35 35) u88 88) u99 99),(R u65 Z33 65)⟩,⟨Z1074,Z5047,Z1074,Z1074⟩,⟨(R u71 Z2007 71),Z5772,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z2962 121),Z6708,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z297,Z4615,Z297,Z297⟩,⟨Z1302,Z5320,Z1302,Z1302⟩,⟨(R Z2215 u35 35),(R Z5859 u127 127),(R Z2215 u35 35),(R Z2215 u35 35)⟩,⟨Z3355,Z6896,Z3355,Z3355⟩⟩,⟨⟨Z490,(R Z4749 u12 12),Z490,Z490⟩,⟨Z1484,(R Z5463 u127 127),Z1484,Z1484⟩,⟨(R u121 Z2544 121),Z6114,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3633,(R (R Z7046 u35 35) u99 99),Z3633,Z3633⟩⟩,⟨⟨(R u1 Z823 1),(R Z4865 u12 12),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨Z1762,(R Z5662 u127 127),Z1762,Z1762⟩,⟨Z2771,Z6414,Z2771,Z2771⟩,⟨Z3862,Z7333,Z3862,Z3862⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4364,(R (R Z7749 u35 35) u99 99),(R u65 Z66 65)⟩,⟨(R Z1124 u88 88),(R Z5207 u127 127),(R Z1124 u88 88),(R Z1124 u88 88)⟩,⟨Z2054,(R Z5794 u109 109),Z2054,Z2054⟩,⟨(R u57 Z3033 57),(R Z6760 u108 108),(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z332 71),Z4655,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1352,Z5371,Z1352,Z1352⟩,⟨Z2259,Z5960,Z2259,Z2259⟩,⟨Z3441,Z6927,Z3441,Z3441⟩⟩,⟨⟨(R u80 Z577 80),(R (R Z4791 u12 12) u109 109),(R u80 Z577 80),(R u80 Z577 80)⟩,⟨(R u126 Z1546 126),(R Z5493 u127 127),(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R u116 Z2599 116),(R Z6154 u108 108),(R u116 Z2599 116),(R u116 Z2599 116)⟩,⟨Z3696,(R Z7118 u88 88),Z3696,Z3696⟩⟩,⟨⟨(R u84 Z894 84),(R Z4885 u12 12),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨Z1871,(R (R Z5686 u109 109) u127 127),Z1871,Z1871⟩,⟨Z2832,Z6474,Z2832,Z2832⟩,⟨(R Z4014 u12 12),(R (R (R Z7379 u35 35) u99 99) u108 108),(R Z4014 u12 12),(R Z4014 u12 12)⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z4502,(R (R Z7802 u35 35) u99 99),(R Z164 u20 20)⟩,⟨(R u71 Z1167 71),Z5256,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z2078,(R Z5820 u109 109),Z2078,Z2078⟩,⟨(R u126 (R u121 Z3157 121) 126),(R Z6831 u88 88),(R u126 (R u121 Z3157 121) 126),(R u126 (R u121 Z3157 121) 126)⟩⟩,⟨⟨(R u1 Z398 1),Z4687,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1394,Z5397,Z1394,Z1394⟩,⟨Z2401,Z6010,Z2401,Z2401⟩,⟨Z3530,Z6968,Z3530,Z3530⟩⟩,⟨⟨Z652,(R Z4811 u12 12),Z652,Z652⟩,⟨(R u1 Z1666 1),(R Z5531 u127 127),(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u116 (R u84 Z2696 84) 116),Z6240,(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩,⟨Z3741,(R Z7167 u108 108),Z3741,Z3741⟩⟩,⟨⟨(R Z942 u20 20),(R (R Z4903 u12 12) u127 127),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨Z1928,(R Z5706 u127 127),Z1928,Z1928⟩,⟨(R Z2875 u127 127),Z6548,(R Z2875 u127 127),(R Z2875 u127 127)⟩,⟨(R Z4092 u109 109),Z7541,(R Z4092 u109 109),(R Z4092 u109 109)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4551 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u57 Z1242 57),Z5294,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2138,Z5838,Z2138,Z2138⟩,⟨(R u64 (R u62 Z3266 62) 64),(R (R Z6866 u35 35) u99 99),(R u64 (R u62 Z3266 62) 64),(R u64 (R u62 Z3266 62) 64)⟩⟩,⟨⟨Z470,Z4724,Z470,Z470⟩,⟨(R u96 Z1432 96),(R Z5414 u127 127),(R u96 Z1432 96),(R u96 Z1432 96)⟩,⟨(R u64 Z2460 64),Z6062,(R u64 Z2460 64),(R u64 Z2460 64)⟩,⟨Z3582,(R Z6997 u108 108),Z3582,Z3582⟩⟩,⟨⟨(R u7 Z720 7),(R Z4846 u12 12),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1739,Z5574,Z1739,Z1739⟩,⟨(R u116 (R u84 Z2712 84) 116),Z6356,(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩,⟨Z3806,Z7264,Z3806,Z3806⟩⟩,⟨⟨(R (R u84 Z1017 84) u88 88),Z5010,(R (R u84 Z1017 84) u88 88),(R (R u84 Z1017 84) u88 88)⟩,⟨Z1965,Z5748,Z1965,Z1965⟩,⟨(R u57 Z2946 57),(R (R Z6604 u35 35) u99 99),(R u57 Z2946 57),(R u57 Z2946 57)⟩,⟨Z4240,(R (R (R Z7614 u35 35) u99 99) u108 108),Z4240,Z4240⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p29481 ok29481)
