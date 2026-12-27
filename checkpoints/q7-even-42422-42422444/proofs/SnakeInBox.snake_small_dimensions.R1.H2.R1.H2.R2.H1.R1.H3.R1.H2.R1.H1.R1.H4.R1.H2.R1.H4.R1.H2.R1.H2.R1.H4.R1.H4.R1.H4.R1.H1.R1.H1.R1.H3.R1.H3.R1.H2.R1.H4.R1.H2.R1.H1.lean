import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1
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
private def s38235 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3162391) (lf 7305631303900850290696) (lf 57349)) (node (lf 87046201075363972919820304) (lf 98965375369268) (lf 909834889216999492) (lf 87046201075363972919820304)) (node (lf 136902151184537) (lf 1008889885857890328) (lf 136902151184537) (lf 136902151184537)) (node (lf 66526426882073) (lf 864791190053584950) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 110511187435657) (lf 3178821) (lf 8781325796003048243212) (lf 110511187435657)) (node (lf 56628540137507) (lf 105558217064459) (lf 56628540137507) (lf 56628540137507)) (node (lf 106115691421857) (lf 8633913981795782049820) (lf 106115691421857) (lf 106115691421857)) (node (lf 8634112179769926238370) (lf 963872580610654266) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 14026940553) (lf 3482023) (lf 891813891356016662) (lf 14026940553)) (node (lf 95119232770189) (lf 1053959969609433174) (lf 95119232770189) (lf 95119232770189)) (node (lf 48933166964805) (lf 7379517379178834346028) (lf 48933166964805) (lf 48933166964805)) (node (lf 1071986469458690218) (lf 1035937872303718472) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 10805780617) (lf 837755301926486044) (lf 6272640672762163413028) (lf 10805780617)) (node (lf 3959857203) (lf 774702703892070424) (lf 3959857203) (lf 3959857203)) (node (lf 8781650092566125297862) (lf 8264961099116549947444) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 2023543) (lf 8855446079352376918102) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1335429) (lf 3277089) (lf 7231889363602151653384) (lf 1335429)) (node (lf 123708011454609) (lf 900819990092513334) (lf 936853182003937342) (lf 123708011454609)) (node (lf 102816351084699) (lf 8855491081263790243864) (lf 102816351084699) (lf 102816351084699)) (node (lf 794701) (lf 963870381587398710) (lf 794701) (lf 794701))) (node (node (lf 81000833945388945089052676) (lf 3391821) (lf 7010528436916257636364) (lf 81000833945388945089052676)) (node (lf 11879637129) (lf 109960223211592) (lf 11879637129) (lf 11879637129)) (node (lf 13356277955) (lf 8412616103305648078876) (lf 13356277955) (lf 13356277955)) (node (lf 56631493189671) (lf 1116994970223067194) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 12013756563) (lf 3219847) (lf 7674755344256643710998) (lf 12013756563)) (node (lf 3288719399) (lf 131948912263179) (lf 3288719399) (lf 3288719399)) (node (lf 114912455614601) (lf 7896071249239915102252) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 1117002666804461640) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 18143888236557) (lf 1053928084040663068) (lf 936838888352776228) (lf 18143888236557)) (node (lf 12550824083) (lf 8412526029114077249560) (lf 12550824083) (lf 12550824083)) (node (lf 132506252353737) (lf 8412580087702768582708) (lf 132506252353737) (lf 132506252353737)) (node (lf 2039929) (lf 1053967664244621402) (lf 2039929) (lf 2039929)))) (node (node (node (lf 4630585349) (lf 3391789) (lf 999900281473581064) (lf 4630585349)) (node (lf 15235063971) (lf 1035927978913873974) (lf 15235063971) (lf 15235063971)) (node (lf 7084401006900703232156) (lf 6715425576528734748700) (lf 7084401006900703232156) (lf 7084401006900703232156)) (node (lf 1843297) (lf 1035927976699183158) (lf 1843297) (lf 1843297))) (node (node (lf 1187979) (lf 3440987) (lf 882782498684698636) (lf 1187979)) (node (lf 58827831861283) (lf 117657073008716) (lf 58827831861283) (lf 58827831861283)) (node (lf 97926681079912863791333380) (lf 8634040082585348653084) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 9076870067985174806694) (lf 1008911876090331200) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 47830433718291) (lf 837753102634795032) (lf 828755800259641370) (lf 47830433718291)) (node (lf 16040452263) (lf 1053967664244621323) (lf 16040452263) (lf 16040452263)) (node (lf 1053955576127045770) (lf 1035922479140929580) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 16040911023) (lf 1080981565829988428) (lf 16040911023) (lf 16040911023))) (node (node (lf 4228128799) (lf 963864887317676076) (lf 1071957877524906022) (lf 4228128799)) (node (lf 34638307581975) (lf 9150422813661565763608) (lf 34638307581975) (lf 34638307581975)) (node (lf 14430134467) (lf 1053941275965358132) (lf 14430134467) (lf 14430134467)) (node (lf 15973728446) (lf 9150666053121420951658) (lf 15973728446) (lf 15973728446)))) (node (node (node (lf 188423) (lf 3424567) (lf 8781541966586139164680) (lf 188423)) (node (lf 11611185315) (lf 963872584167505978) (lf 11611185315) (lf 11611185315)) (node (lf 105015911309487) (lf 7896026204447548293148) (lf 105015911309487) (lf 105015911309487)) (node (lf 6913040483) (lf 9150666024534118629430) (lf 6913040483) (lf 6913040483))) (node (node (lf 1140957193) (lf 3359079) (lf 8781370837496880168982) (lf 1140957193)) (node (lf 8633913991695816810634) (lf 131950455947340) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 98531217785703672605851654) (lf 8855464061865049227292) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 2040009) (lf 1053947873035239488) (lf 2040009) (lf 2040009))) (node (node (lf 7896026202252887867526) (lf 1026904286984699928) (lf 765699903489130528) (lf 7896026202252887867526)) (node (lf 12953460911) (lf 6862891440528599253016) (lf 12953460911) (lf 12953460911)) (node (lf 5302214727) (lf 1116987273641672748) (lf 5302214727) (lf 5302214727)) (node (lf 16174948529) (lf 1117018059967332428) (lf 16174948529) (lf 16174948529))) (node (node (lf 14966579351) (lf 819754097288069172) (lf 882806693846089776) (lf 14966579351)) (node (lf 9076653868811560468630) (lf 9150485864056349065240) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122609976631495) (lf 8634085131775761973300) (lf 122609976631495) (lf 122609976631495)) (node (lf 3227913) (lf 7305586267904576503816) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 548869) (lf 3293463) (lf 8781370829800298774536) (lf 548869)) (node (lf 106113677910169) (lf 1026919677798285323) (lf 936857586492899398) (lf 106113677910169)) (node (lf 34638576050203) (lf 1080947480969560088) (lf 34638576050203) (lf 34638576050203)) (node (lf 66526426767385) (lf 8633941017687197483062) (lf 66526426767385) (lf 66526426767385))) (node (node (lf 1138699) (lf 3162439) (lf 6493947545257412608012) (lf 1138699)) (node (lf 88859811120685952352403462) (lf 105559156588555) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 106115557105825) (lf 7896071240443822080028) (lf 106115557105825) (lf 106115557105825)) (node (lf 195719848542244) (lf 1035930175722324026) (lf 195719848542244) (lf 195719848542244))) (node (node (lf 7674638256168252833928) (lf 3424627) (lf 999900282413105174) (lf 7674638256168252833928)) (node (lf 130304007577765) (lf 123151745499143) (lf 130304007577765) (lf 130304007577765)) (node (lf 48933166964745) (lf 8264961094718503436332) (lf 48933166964745) (lf 48933166964745)) (node (lf 16175177963) (lf 963880277460566088) (lf 16175177963) (lf 16175177963))) (node (node (lf 50031738740763) (lf 85767007469579) (lf 7231889378995314442276) (lf 50031738740763)) (node (lf 3691405347) (lf 8412490000317058220056) (lf 3691405347) (lf 3691405347)) (node (lf 53331750395977) (lf 9150404814656219037748) (lf 53331750395977) (lf 53331750395977)) (node (lf 7986798679) (lf 8855464093750886432854) (lf 7986798679) (lf 7986798679)))) (node (node (node (lf 1335431) (lf 3227941) (lf 828759097586614280) (lf 1335431)) (node (lf 8265006124671624773776) (lf 963870384875814966) (lf 8781541999571487998020) (lf 8265006124671624773776)) (node (lf 846779546229620890) (lf 6715389547731715719196) (lf 846779546229620890) (lf 846779546229620890)) (node (lf 1826911) (lf 1035927976699068470) (lf 1826911) (lf 1826911))) (node (node (lf 95118293049477) (lf 3244369) (lf 828759097855049740) (lf 95118293049477)) (node (lf 12416589989) (lf 1008916276754251848) (lf 12416589989) (lf 12416589989)) (node (lf 13624729795) (lf 963856087936237596) (lf 13624729795) (lf 13624729795)) (node (lf 13208400238163494748198) (lf 9150620990736868098106) (lf 13208400238163494748198) (lf 13208400238163494748198))) (node (node (lf 1286291) (lf 100064618266635) (lf 8781587010278994346006) (lf 1286291)) (node (lf 4228243499) (lf 136347495645195) (lf 4228243499) (lf 4228243499)) (node (lf 13490495625) (lf 9150449846254446313516) (lf 13490495625) (lf 13490495625)) (node (lf 13503516619794991923246) (lf 9150593976835685220424) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 10805813403) (lf 810742494416699403) (lf 7453250308979743342630) (lf 10805813403)) (node (lf 20669964338) (lf 7379517368183718068248) (lf 20669964338) (lf 20669964338)) (node (lf 1008921229322158224) (lf 7896107282434980642868) (lf 1008921229322158224) (lf 1008921229322158224)) (node (lf 25233924184) (lf 1080990361923141722) (lf 25233924184) (lf 25233924184)))) (node (node (node (lf 9463472261) (lf 3178801) (lf 7674701293364533772296) (lf 9463472261)) (node (lf 15235113123) (lf 1080963975456096310) (lf 15235113123) (lf 15235113123)) (node (lf 35738356211743) (lf 810733699934355484) (lf 35738356211743) (lf 35738356211743)) (node (lf 6510288977) (lf 8412724203990356328502) (lf 6510288977) (lf 6510288977))) (node (node (lf 1695889) (lf 3211615) (lf 1071933684510818316) (lf 1695889)) (node (lf 90068884532267569981440010) (lf 123154362794060) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 15369576645) (lf 1026906483659063324) (lf 15369576645) (lf 15369576645)) (node (lf 1892581) (lf 1080969471202000960) (lf 1892581) (lf 1892581))) (node (node (lf 47832447049751) (lf 864774695634010123) (lf 7674611231267590848538) (lf 47832447049751)) (node (lf 35737416622125) (lf 1117018061242564708) (lf 35737416622125) (lf 35737416622125)) (node (lf 5167996997) (lf 963864884297777196) (lf 5167996997) (lf 5167996997)) (node (lf 202317723713616) (lf 126450683035724) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 6375596059) (lf 1008900880973791243) (lf 891803991590617126) (lf 6375596059)) (node (lf 105015777091763) (lf 8412580072309605793816) (lf 105015777091763) (lf 105015777091763)) (node (lf 1761367) (lf 8265105214304626065460) (lf 1761367) (lf 1761367)) (node (lf 3195139) (lf 6493884492663606050824) (lf 3195139) (lf 3195139)))) (node (node (node (lf 1237127) (lf 3440955) (lf 8781587002582412951560) (lf 1237127)) (node (lf 125906229436579) (lf 1008908580441292858) (lf 125906229436579) (lf 125906229436579)) (node (lf 12819325087) (lf 8486322014807327686684) (lf 12819325087) (lf 12819325087)) (node (lf 7181492323) (lf 864793389076840506) (lf 7181492323) (lf 7181492323))) (node (node (lf 2214731785) (lf 3391851) (lf 8781388851895389683734) (lf 2214731785)) (node (lf 26941055131685) (lf 136347495530507) (lf 26941055131685) (lf 26941055131685)) (node (lf 118210990497987) (lf 8855491083462813499420) (lf 118210990497987) (lf 118210990497987)) (node (lf 1630363545429098570) (lf 8634085138372831739968) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 18143619768329) (lf 1053925885017407512) (lf 936849888300892192) (lf 18143619768329)) (node (lf 11879686289) (lf 7895909108658213191704) (lf 11879686289) (lf 11879686289)) (node (lf 7449731143) (lf 8855446056262632734764) (lf 7449731143) (lf 7449731143)) (node (lf 974899) (lf 1080992560946430028) (lf 974899) (lf 974899))) (node (node (lf 18144022470681) (lf 864790088797028363) (lf 7305766433879904206896) (lf 18144022470681)) (node (lf 12953526455) (lf 1026904284635693080) (lf 12953526455) (lf 12953526455)) (node (lf 135804653068439) (lf 8855473082258443518004) (lf 135804653068439) (lf 135804653068439)) (node (lf 3178765) (lf 8191029983444245594120) (lf 3178765) (lf 3178765))))) (node (node (node (node (lf 548875) (lf 3162395) (lf 7305649318299359805448) (lf 548875)) (node (lf 106113677893785) (lf 1080962874132037643) (lf 111063023157322) (lf 106113677893785)) (node (lf 1414162721943142426) (lf 8634085116382599184408) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 6376087579) (lf 7896107283534492270646) (lf 6376087579) (lf 6376087579))) (node (node (lf 614411) (lf 3293511) (lf 7453205258689818394636) (lf 614411)) (node (lf 15503581351) (lf 1026926274868150283) (lf 15503581351) (lf 15503581351)) (node (lf 869299194305052832) (lf 8486367050803601473564) (lf 869299194305052832) (lf 869299194305052832)) (node (lf 130307497681061) (lf 963872580879171642) (lf 130307497681061) (lf 130307497681061))) (node (node (lf 5570224147) (lf 3375481) (lf 7305793441184017317910) (lf 5570224147)) (node (lf 6936768500368374268044) (lf 125351037190155) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 48933703852041) (lf 9150404810258172526636) (lf 48933703852041) (lf 48933703852041)) (node (lf 16175177901) (lf 8634040106774604464200) (lf 16175177901) (lf 16175177901))) (node (node (lf 102815008792731) (lf 85767946993675) (lf 792723700276658212) (lf 102815008792731)) (node (lf 12282405043) (lf 6715425574329711493144) (lf 12282405043) (lf 12282405043)) (node (lf 53331750363153) (lf 8264979113515059462196) (lf 53331750363153) (lf 53331750363153)) (node (lf 16712130775) (lf 9150639020528540401750) (lf 16712130775) (lf 16712130775)))) (node (node (node (lf 1597579) (lf 3260711) (lf 7674638242969750470664) (lf 1597579)) (node (lf 2617548835) (lf 100064886997046) (lf 936857580050448454) (lf 2617548835)) (node (lf 12685107373) (lf 7895981168451274506268) (lf 12685107373) (lf 12685107373)) (node (lf 123710025162959) (lf 963870381855916086) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 774704907479523466) (lf 3359063) (lf 882806691430170636) (lf 774704907479523466)) (node (lf 1351817) (lf 1026930675532202056) (lf 1351817) (lf 1351817)) (node (lf 15235375299) (lf 1035913683047907356) (lf 15235375299) (lf 15235375299)) (node (lf 16040911047) (lf 900825484630753344) (lf 16040911047) (lf 16040911047))) (node (node (lf 1482905) (lf 136348502523915) (lf 720660608680460314) (lf 1482905)) (node (lf 7449600047) (lf 1026943869671735392) (lf 7449600047) (lf 7449600047)) (node (lf 58829979623499) (lf 8265042159511796252716) (lf 58829979623499) (lf 58829979623499)) (node (lf 132507192090799) (lf 9150620998433449492552) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 103914386186381) (lf 819749693805658123) (lf 792724799788285990) (lf 103914386186381)) (node (lf 12148170917) (lf 8412535036313332006936) (lf 12148170917) (lf 12148170917)) (node (lf 1080987069898621072) (lf 8486403092794760036404) (lf 1080987069898621072) (lf 1080987069898621072)) (node (lf 1933500) (lf 1117024657037197402) (lf 1933500) (lf 1933500)))) (node (node (node (lf 1155205) (lf 3309873) (lf 7453367386077380771848) (lf 1155205)) (node (lf 55528894275619) (lf 864793392365174842) (lf 55528894275619) (lf 55528894275619)) (node (lf 11732412989545260630046) (lf 8412526031313100505116) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 12986944728738332016672) (lf 8486529194683838267446) (lf 12986944728738332016672) (lf 12986944728738332016672))) (node (node (lf 1302663) (lf 3490145) (lf 6051252714582900473878) (lf 1302663)) (node (lf 102815948431523) (lf 125353386082380) (lf 102815948431523) (lf 102815948431523)) (node (lf 1630279) (lf 1116978477548650524) (lf 1630279) (lf 1630279)) (node (lf 2040039) (lf 8412679173491640680512) (lf 2040039) (lf 2040039))) (node (node (lf 84023517546408279781031942) (lf 83572212465688) (lf 7453376403172240179226) (lf 84023517546408279781031942)) (node (lf 62126769446957) (lf 1080992560946429963) (lf 62126769446957) (lf 62126769446957)) (node (lf 5436448781) (lf 8634040091381441675308) (lf 5436448781) (lf 5436448781)) (node (lf 16175194349) (lf 1026943867054456908) (lf 16175194349) (lf 16175194349))) (node (node (lf 10805829787) (lf 1035922481355735084) (lf 7010555475006696325162) (lf 10805829787)) (node (lf 105015642841239) (lf 900803493458673688) (lf 105015642841239) (lf 105015642841239)) (node (lf 48934106488855) (lf 1008905279020679220) (lf 48934106488855) (lf 48934106488855)) (node (lf 3350935) (lf 5682272789415183171592) (lf 3350935) (lf 3350935)))) (node (node (node (lf 40133852209157) (lf 3309887) (lf 6051207673089068548108) (lf 40133852209157)) (node (lf 12148056197) (lf 1053944574500093963) (lf 12148056197) (lf 12148056197)) (node (lf 1581121) (lf 7084387479601361141788) (lf 1581121) (lf 1581121)) (node (lf 15772459235) (lf 900822185156345914) (lf 15772459235) (lf 15772459235))) (node (node (lf 5436088337) (lf 3162479) (lf 747680007421476886) (lf 5436088337)) (node (lf 1351106279510458404) (lf 117653784674315) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 127008023044291) (lf 810742496027377708) (lf 127008023044291) (lf 127008023044291)) (node (lf 13355938164155175485482) (lf 9150611986836148224064) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 1261056276323049494) (lf 1116976279532273688) (lf 7305793446681575456800) (lf 1261056276323049494)) (node (lf 132503030833297) (lf 8486204919017992585240) (lf 132503030833297) (lf 132503030833297)) (node (lf 14966989007) (lf 8855473077860397006892) (lf 14966989007) (lf 14966989007)) (node (lf 1666396739890462770) (lf 1026938369496268886) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 18143888220177) (lf 98961147199495) (lf 882802289893998640) (lf 18143888220177)) (node (lf 16711622839) (lf 1116976278525280280) (lf 16711622839) (lf 16711622839)) (node (lf 1108003719927611542) (lf 7896044233139708969014) (lf 1108003719927611542) (lf 1108003719927611542)) (node (lf 3293453) (lf 7305604282303086018568) (lf 3293453) (lf 3293453))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3440925) (lf 7305658325498614562824) (lf 77978150488493595035746308)) (node (lf 123708011454621) (lf 837769595309211702) (lf 7305793463174249873470) (lf 123708011454621)) (node (lf 103916399583387) (lf 8634103130781108699160) (lf 103916399583387) (lf 103916399583387)) (node (lf 12765570287405265141786) (lf 8486403093894271664182) (lf 12765570287405265141786) (lf 12765570287405265141786))) (node (node (lf 1663115) (lf 3490121) (lf 738667310608580620) (lf 1663115)) (node (lf 11879637157) (lf 109960223096904) (lf 11879637157) (lf 11879637157)) (node (lf 4765294659) (lf 900805692481929244) (lf 4765294659) (lf 4765294659)) (node (lf 15369543845) (lf 1008908577555562554) (lf 15369543845) (lf 15369543845))) (node (node (lf 1728659) (lf 3473785) (lf 8781532967083465801750) (lf 1728659)) (node (lf 8707709974640019669132) (lf 128651921014874) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 114912455614661) (lf 8633913990591875072044) (lf 114912455614661) (lf 114912455614661)) (node (lf 62129856929895) (lf 1026930672914874440) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 837756402579759242) (lf 1008892087766876188) (lf 7305793448880598712356) (lf 837756402579759242)) (node (lf 12550856883) (lf 810731500911099928) (lf 12550856883) (lf 12550856883)) (node (lf 101553901350691461298454544) (lf 7379562419573154644020) (lf 101553901350691461298454544) (lf 101553901350691461298454544)) (node (lf 2023607) (lf 1053965465221333082) (lf 2023607) (lf 2023607)))) (node (node (node (lf 7158066364012550996100) (lf 3195179) (lf 891813890416492552) (lf 7158066364012550996100)) (node (lf 3422871587) (lf 1026920779659116598) (lf 1071965570348023878) (lf 3422871587)) (node (lf 12953559197) (lf 8486276978811053899804) (lf 12953559197) (lf 12953559197)) (node (lf 15101321375) (lf 8634040096878999814198) (lf 15101321375) (lf 15101321375))) (node (node (lf 385035) (lf 3227993) (lf 101164465717260) (lf 385035)) (node (lf 828759099600830600) (lf 1080973870792310856) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 55530505150531) (lf 963856088204754972) (lf 55530505150531) (lf 55530505150531)) (node (lf 131407143526599) (lf 8633977051981774651456) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 1482885) (lf 774702708119928856) (lf 6272640667264605274138) (lf 1482885)) (node (lf 11745452199) (lf 1080987065200279648) (lf 11745452199) (lf 11745452199)) (node (lf 99740291233317385788735498) (lf 963864884029259820) (lf 99740291233317385788735498) (lf 99740291233317385788735498)) (node (lf 16040943847) (lf 1008923970718318668) (lf 16040943847) (lf 16040943847))) (node (node (lf 846764701413228684) (lf 900814488306286603) (lf 909828290939273254) (lf 846764701413228684)) (node (lf 846777897163571364) (lf 837753098675372056) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 5839151123) (lf 98962086920244) (lf 5839151123) (lf 5839151123)) (node (lf 16040845503) (lf 8634112177562782056544) (lf 16040845503) (lf 16040845503)))) (node (node (node (lf 1613957) (lf 3473717) (lf 8781532959386884407304) (lf 1613957)) (node (lf 55528894275589) (lf 102259682131975) (lf 55528894275589) (lf 55528894275589)) (node (lf 106115691372703) (lf 6863008536317934354460) (lf 106115691372703) (lf 106115691372703)) (node (lf 15101313184) (lf 8634112154473037873206) (lf 15101313184) (lf 15101313184))) (node (node (lf 1695903) (lf 3424613) (lf 7010483406417541988374) (lf 1695903)) (node (lf 129205167055019) (lf 126452897726540) (lf 129205167055019) (lf 129205167055019)) (node (lf 56630687899719) (lf 8855446047466539712540) (lf 56630687899719) (lf 56630687899719)) (node (lf 2040037) (lf 9150548936441364922432) (lf 2040037) (lf 2040037))) (node (node (lf 118209782145171) (lf 83571944144920) (lf 738678305724858400) (lf 118209782145171)) (node (lf 11216124835161333678096) (lf 1117024658312331376) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 5436465227) (lf 1026915279752085548) (lf 5436465227) (lf 5436465227)) (node (lf 132507191877809) (lf 1117015860944044108) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 10671579287) (lf 1053936880133685292) (lf 7453340383171314171946) (lf 10671579287)) (node (lf 9076653869361651925158) (lf 8412616101106624823320) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 103367511432038939215151174) (lf 1080962874132348980) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 3547567) (lf 6493929528659879837704) (lf 3547567) (lf 3547567)))) (node (node (node (lf 9740205138888510980100) (lf 3440961) (lf 7231799293808627335180) (lf 9740205138888510980100)) (node (lf 125905692565637) (lf 1116994971498381370) (lf 125905692565637) (lf 125905692565637)) (node (lf 1441187619047604256) (lf 837755298638151708) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 15504007363) (lf 8412616119798322495546) (lf 15504007363) (lf 15504007363))) (node (node (lf 11879456909) (lf 3375473) (lf 792716003695263766) (lf 11879456909)) (node (lf 97318390292645) (lf 1026938371845161046) (lf 97318390292645) (lf 97318390292645)) (node (lf 8486466157489772093574) (lf 8486313016404165951532) (lf 8486466157489772093574) (lf 8486466157489772093574)) (node (lf 131407411962059) (lf 963880277192048712) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 10805780631) (lf 819740903148535836) (lf 891800693055733792) (lf 10805780631)) (node (lf 132504104607889) (lf 6641602569237720039448) (lf 132504104607889) (lf 132504104607889)) (node (lf 16040714443) (lf 7379517383576880857140) (lf 16040714443) (lf 16040714443)) (node (lf 1859795) (lf 1117010363385856086) (lf 1859795) (lf 1859795))) (node (node (lf 35736342700049) (lf 963869282075574283) (lf 1071953475720118320) (lf 35736342700049)) (node (lf 12416622745) (lf 8486466127796380549144) (lf 12416622745) (lf 12416622745)) (node (lf 66526963769431) (lf 8855274924974350483510) (lf 66526963769431) (lf 66526963769431)) (node (lf 3244303) (lf 6493974564656153624584) (lf 3244303) (lf 3244303)))))) (node (node (node (node (node (lf 90117) (lf 3211543) (lf 7674566185375712411656) (lf 90117)) (node (lf 87046201075363972919787536) (lf 1008905281637974068) (lf 936856486981271620) (lf 87046201075363972919787536)) (node (lf 16711622809) (lf 1026904284635807768) (lf 16711622809) (lf 16711622809)) (node (lf 66526963769417) (lf 8265006136212335362102) (lf 66526963769417) (lf 66526963769417))) (node (node (lf 13490069641) (lf 3195205) (lf 6051225687487578062860) (lf 13490069641)) (node (lf 56628540203047) (lf 105562445021248) (lf 56628540203047) (lf 56628540203047)) (node (lf 106115691389089) (lf 8855274910680699322396) (lf 106115691389089) (lf 106115691389089)) (node (lf 1876069) (lf 102260621803578) (lf 1876069) (lf 1876069))) (node (node (lf 11879587985) (lf 3539313) (lf 909828289865531414) (lf 11879587985)) (node (lf 130303739125925) (lf 1080981567373705302) (lf 130303739125925) (lf 130303739125925)) (node (lf 40136939708425) (lf 819749695282135084) (lf 40136939708425) (lf 40136939708425)) (node (lf 1071986469458493610) (lf 1053952271081635912) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 12416458905) (lf 864776899690758172) (lf 828753601907441700) (lf 12416458905)) (node (lf 3557187619) (lf 7895981166252251250712) (lf 3557187619) (lf 3557187619)) (node (lf 1712209) (lf 8412535051706494795828) (lf 1712209) (lf 1712209)) (node (lf 8121147495) (lf 9150593984532266614870) (lf 8121147495) (lf 8121147495)))) (node (node (node (lf 1597573) (lf 3326241) (lf 7305676339897124077576) (lf 1597573)) (node (lf 7084274890716363292816) (lf 100064618446902) (lf 7453376426261984362564) (lf 7084274890716363292816)) (node (lf 855787295844221098) (lf 9150638986443679940632) (lf 855787295844221098) (lf 855787295844221098)) (node (lf 794653) (lf 100061598548022) (lf 794653) (lf 794653))) (node (node (lf 81000834017446539126980612) (lf 3490125) (lf 7231889365801174908940) (lf 81000834017446539126980612)) (node (lf 1450151) (lf 109957203165195) (lf 1450151) (lf 1450151)) (node (lf 13624713411) (lf 8486403079600620503068) (lf 13624713411) (lf 13624713411)) (node (lf 61029808136231) (lf 8634085135074296856634) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 14161240211) (lf 3416479) (lf 8781559988681230073878) (lf 14161240211)) (node (lf 4228259887) (lf 131950724382810) (lf 4228259887) (lf 4228259887)) (node (lf 13490512009) (lf 864785692495446060) (lf 13490512009) (lf 13490512009)) (node (lf 61030076833871) (lf 8412724213885960978504) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 2214830107) (lf 1080949681804935196) (lf 1071946878650351652) (lf 2214830107)) (node (lf 6863008549520194945170) (lf 8486313005409049673752) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 123709085524113) (lf 8486367063997741006900) (lf 123709085524113) (lf 123709085524113)) (node (lf 206716307161176) (lf 1080989262411497562) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 2483134469) (lf 3440941) (lf 1071957875511640072) (lf 2483134469)) (node (lf 11476983971) (lf 1053942375476805643) (lf 11476983971) (lf 11476983971)) (node (lf 1564735) (lf 6862999529118679597084) (lf 1564735) (lf 1564735)) (node (lf 53332690018385) (lf 1053942375477100598) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 1187975) (lf 3473755) (lf 8781532961585907662860) (lf 1187975)) (node (lf 90067113590792198824411146) (lf 9060433996) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 13490495683) (lf 8855401011470265925660) (lf 13490495683) (lf 13490495683)) (node (lf 16175128805) (lf 1026926274868248640) (lf 16175128805) (lf 16175128805))) (node (node (lf 30238650343447) (lf 837753097467133963) (lf 7231889373497756303386) (lf 30238650343447)) (node (lf 16040583343) (lf 1080989263955099748) (lf 16040583343) (lf 16040583343)) (node (lf 44535388921925) (lf 1053936877918847020) (lf 44535388921925) (lf 44535388921925)) (node (lf 8855513644349823500462) (lf 1117010363385823308) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 6375612447) (lf 963864884028997643) (lf 7305793449980110340134) (lf 6375612447)) (node (lf 11437512784544503578662) (lf 7379562404179991855128) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 14430134419) (lf 1080962874132234292) (lf 14430134419) (lf 14430134419)) (node (lf 135255903944894) (lf 5903588682303826657288) (lf 135255903944894) (lf 135255903944894)))) (node (node (node (lf 319495) (lf 3522871) (lf 7674755336560062316552) (lf 319495)) (node (lf 12148056227) (lf 102260621656075) (lf 12148056227) (lf 12148056227)) (node (lf 105015911309471) (lf 819740900128636956) (lf 105015911309471) (lf 105015911309471)) (node (lf 7181475939) (lf 7379562422871689527354) (lf 7181475939) (lf 7181475939))) (node (node (lf 2214731789) (lf 3408231) (lf 6272631657866327261206) (lf 2214731789)) (node (lf 8633913990596238000266) (lf 131948912148491) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 98531217821732469624815622) (lf 9150611967044938924060) (lf 98531217821732469624815622) (lf 98531217821732469624815622)) (node (lf 1117024664420122824) (lf 1080969471202115648) (lf 1117024664420122824) (lf 1117024664420122824))) (node (node (lf 7896026205551489900678) (lf 1026904284635267083) (lf 792721501253402656) (lf 7896026205551489900678)) (node (lf 16174686383) (lf 7084252369413516525592) (lf 16174686383) (lf 16174686383)) (node (lf 6375989323) (lf 8412724198492798189612) (lf 6375989323) (lf 6375989323)) (node (lf 1085498367919390896) (lf 1053968763756265548) (lf 1085498367919390896) (lf 1085498367919390896))) (node (node (lf 14966841503) (lf 819754091852234763) (lf 891813893100847152) (lf 14966841503)) (node (lf 106115288719541) (lf 963853888912982040) (lf 106115288719541) (lf 106115288719541)) (node (lf 122609976631447) (lf 8855446060660679245876) (lf 122609976631447) (lf 122609976631447)) (node (lf 3260681) (lf 7453160220494521352200) (lf 3260681) (lf 3260681))))) (node (node (node (node (lf 548871) (lf 3326231) (lf 6272631650169745866760) (lf 548871)) (node (lf 123705863954585) (lf 1026919680415924276) (lf 108863999901766) (lf 123705863954585)) (node (lf 1414164371814629418) (lf 1116976278525394968) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 12691792317210438467608) (lf 8855301946572114755638) (lf 12691792317210438467608) (lf 12691792317210438467608))) (node (node (lf 106507) (lf 3211591) (lf 828747003226963980) (lf 106507)) (node (lf 12282290339) (lf 105562445135936) (lf 12282290339) (lf 12282290339)) (node (lf 106115288670369) (lf 864776896402423836) (lf 106115288670369) (lf 106115288670369)) (node (lf 1603336999258325028) (lf 1053944574500241466) (lf 1603336999258325028) (lf 1603336999258325028))) (node (node (lf 1204243) (lf 3506547) (lf 1071957876451164182) (lf 1204243)) (node (lf 103915728511117) (lf 123151745499147) (lf 103915728511117) (lf 103915728511117)) (node (lf 48933703852101) (lf 8412535047308448284716) (lf 48933703852101) (lf 48933703852101)) (node (lf 15906726117) (lf 8265105225299742343240) (lf 15906726117) (lf 15906726117))) (node (node (lf 85231410240267290920763402) (lf 85771235721244) (lf 765702102512386084) (lf 85231410240267290920763402)) (node (lf 3691405331) (lf 8486276976612030644248) (lf 3691405331) (lf 3691405331)) (node (lf 62127843418185) (lf 7379535397975390371892) (lf 62127843418185) (lf 62127843418185)) (node (lf 7986798647) (lf 8634112172065223917654) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 1597575) (lf 3162407) (lf 7010555456314998652936) (lf 1597575)) (node (lf 8265006124671624741008) (lf 963870381587218443) (lf 936856480538820676) (lf 8265006124671624741008)) (node (lf 855786745484361882) (lf 6862963500321660567580) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 105784551419033653416149022) (lf 1053942375476985910) (lf 105784551419033653416149022) (lf 105784551419033653416149022))) (node (node (lf 6346382602072256233604) (lf 3260753) (lf 7010555458514021908492) (lf 6346382602072256233604)) (node (lf 11879620745) (lf 1008916274136809483) (lf 11879620745) (lf 11879620745)) (node (lf 14161600707) (lf 85767947386908) (lf 14161600707) (lf 14161600707)) (node (lf 16040911075) (lf 9150666026733141884986) (lf 16040911075) (lf 16040911075))) (node (node (lf 1482899) (lf 9328754695) (lf 1071939182068957206) (lf 1482899)) (node (lf 7449468971) (lf 136348770959450) (lf 7449468971) (lf 7449468971)) (node (lf 14027399305) (lf 900814488574951468) (lf 14027399305) (lf 14027399305)) (node (lf 132507192090855) (lf 9150611991234194735176) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 88521223397517) (lf 810742500255236140) (lf 8781415882289246978086) (lf 88521223397517)) (node (lf 169328347856932) (lf 819738700165857304) (lf 169328347856932) (lf 169328347856932)) (node (lf 1080978823360086160) (lf 900818887560986676) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16712130745) (lf 1117019159478976602) (lf 16712130745) (lf 16712130745)))) (node (node (node (lf 1122437) (lf 3211569) (lf 855758701897170952) (lf 1122437)) (node (lf 8338730055520019054755) (lf 1116992772206690358) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 34638576148527) (lf 7896017197248293535772) (lf 34638576148527) (lf 34638576148527)) (node (lf 6510288929) (lf 8486511180285328752694) (lf 6510288929) (lf 6510288929))) (node (node (lf 1302667) (lf 3277151) (lf 828747003898052630) (lf 1302667)) (node (lf 96218878664867) (lf 123151745384459) (lf 96218878664867) (lf 96218878664867)) (node (lf 13490495621) (lf 1035913683048022044) (lf 13490495621) (lf 13490495621)) (node (lf 16712081639) (lf 1116998268757835840) (lf 16712081639) (lf 16712081639))) (node (node (lf 84022336846697872777953286) (lf 900803497418096664) (lf 891813891624452122) (lf 84022336846697872777953286)) (node (lf 62125695688749) (lf 1053968765702455398) (lf 62125695688749) (lf 62125695688749)) (node (lf 42336231399437) (lf 8265105209906579554348) (lf 42336231399437) (lf 42336231399437)) (node (lf 202317723713584) (lf 128649974726732) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 4228112407) (lf 1008900883859898412) (lf 936839987864404006) (lf 4228112407)) (node (lf 101717107957911) (lf 8486367048604578218008) (lf 101717107957911) (lf 101717107957911)) (node (lf 48934106587207) (lf 8412679166894570913844) (lf 48934106587207) (lf 48934106587207)) (node (lf 3227907) (lf 7231754255613330292744) (lf 3227907) (lf 3227907)))) (node (node (node (lf 1368199) (lf 3473723) (lf 999873890375893000) (lf 1368199)) (node (lf 12148121765) (lf 1026922976333217803) (lf 12148121765) (lf 12148121765)) (node (lf 12819292335) (lf 8633895967397272535068) (lf 12819292335) (lf 12819292335)) (node (lf 6913024067) (lf 8486367067296275890234) (lf 6913024067) (lf 6913024067))) (node (node (lf 3288473609) (lf 3441003) (lf 828753600967917590) (lf 3288473609)) (node (lf 26941055131661) (lf 136348770959436) (lf 26941055131661) (lf 26941055131661)) (node (lf 118211393167559) (lf 9150666010240467468316) (lf 118211393167559) (lf 118211393167559)) (node (lf 1630363545429098538) (lf 8486529200181396406336) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48930482233367) (lf 1080947482513244184) (lf 101165807894560) (lf 48930482233367)) (node (lf 16174686381) (lf 702645110793535512) (lf 16174686381) (lf 16174686381)) (node (lf 7449862223) (lf 9150593961442522431532) (lf 7449862223) (lf 7449862223)) (node (lf 811091) (lf 1117021358502264908) (lf 811091) (lf 811091))) (node (node (lf 35736342749213) (lf 900818890580885556) (lf 855780692129726512) (lf 35736342749213)) (node (lf 106115288719513) (lf 1035911484024651800) (lf 106115288719513) (lf 106115288719513)) (node (lf 1108007568553951430) (lf 7084387493895012302902) (lf 1108007568553951430) (lf 1108007568553951430)) (node (lf 3195149) (lf 8781325793804024987656) (lf 3195149) (lf 3195149))))) (node (node (node (node (lf 286739) (lf 3195163) (lf 738665111585325064) (lf 286739)) (node (lf 123705863938201) (lf 1116991672695062580) (lf 114361558040656) (lf 123705863938201)) (node (lf 11584834533905444192282) (lf 8855446045267516456984) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 6107586587) (lf 900819987072614454) (lf 6107586587) (lf 6107586587))) (node (node (lf 1155211) (lf 3342663) (lf 720652912099065868) (lf 1155211)) (node (lf 15503646887) (lf 1053947875249963072) (lf 15503646887) (lf 15503646887)) (node (lf 869299194036617376) (lf 8633941003393546321948) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 125909316706469) (lf 8265105217603160948794) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 1237139) (lf 3408249) (lf 7453367393773962166294) (lf 1237139)) (node (lf 8707709976289488486564) (lf 125353654517850) (lf 8707709976289488486564) (lf 8707709976289488486564)) (node (lf 12101460473106039095364) (lf 7379535393577343860780) (lf 12101460473106039095364) (lf 12101460473106039095364)) (node (lf 15906676909) (lf 8855401035659521736776) (lf 15906676909) (lf 15906676909))) (node (node (lf 102814874558611) (lf 85771235835932) (lf 891813892295540772) (lf 102814874558611)) (node (lf 12550840499) (lf 6862999526919656341528) (lf 12550840499) (lf 12550840499)) (node (lf 62127843385361) (lf 8412553066105004310580) (lf 62127843385361) (lf 62127843385361)) (node (lf 16712130743) (lf 9150666042126304673878) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 1335443) (lf 3309863) (lf 792708307113869320) (lf 1335443)) (node (lf 2885984291) (lf 1008906381149601846) (lf 8191291226307494019142) (lf 2885984291)) (node (lf 12685107357) (lf 774704903854850076) (lf 12685107357) (lf 12685107357)) (node (lf 15101321431) (lf 8265105215404137693238) (lf 15101321431) (lf 15101321431))) (node (node (lf 774704907278172292) (lf 3408215) (lf 891813890684928012) (lf 774704907278172292)) (node (lf 1515697) (lf 1035937874518523976) (lf 1515697) (lf 1515697)) (node (lf 8338874188302428700867) (lf 1053928081825824796) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 16040911015) (lf 8265042170506912530496) (lf 16040911015) (lf 16040911015))) (node (node (lf 12147990661) (lf 702645113813434392) (lf 6272631660065350516762) (lf 12147990661)) (node (lf 11879702699) (lf 1035951068658057312) (lf 11879702699) (lf 11879702699)) (node (lf 99739700883462732043010058) (lf 8486403088396713525292) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 16175194343) (lf 9150639012831959007304) (lf 16175194343) (lf 16175194343))) (node (node (lf 10805813389) (lf 837764092583575563) (lf 855785095410728998) (lf 10805813389)) (node (lf 12685090997) (lf 8633895965198249279512) (lf 12685090997) (lf 12685090997)) (node (lf 1728595) (lf 8855337974269622157364) (lf 1728595) (lf 1728595)) (node (lf 16577847519) (lf 8486529217773582450784) (lf 16577847519) (lf 16577847519)))) (node (node (node (lf 11074117765) (lf 3375413) (lf 7674728314962298044424) (lf 11074117765)) (node (lf 29140078338053) (lf 900822189115768890) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115691405495) (lf 8486313007608072929308) (lf 106115691405495) (lf 106115691405495)) (node (lf 123710025113761) (lf 8634103147273783115830) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 1433735) (lf 3514795) (lf 6125039690877872898070) (lf 1433735)) (node (lf 129204227498147) (lf 125351037075467) (lf 129204227498147) (lf 129204227498147)) (node (lf 56629748359235) (lf 8412724189696705167388) (lf 56629748359235) (lf 56629748359235)) (node (lf 1892553) (lf 8486466149786613104704) (lf 1892553) (lf 1892553))) (node (node (lf 100615582834835) (lf 963853892201398296) (lf 891797394520850458) (lf 100615582834835)) (node (lf 62126769446929) (lf 1117021359509012586) (lf 62126769446929) (lf 62126769446929)) (node (lf 5167947789) (lf 8855401020266358947884) (lf 5167947789) (lf 5167947789)) (node (lf 132507192107217) (lf 1035951066443415628) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 10805829783) (lf 1035922481624170540) (lf 792726998811541546) (lf 10805829783)) (node (lf 100617327796375) (lf 7896107267041817853976) (lf 100617327796375) (lf 100617327796375)) (node (lf 47834326425623) (lf 1026919677798596660) (lf 47834326425623) (lf 47834326425623)) (node (lf 3449251) (lf 5903633718300100444168) (lf 3449251) (lf 3449251)))) (node (node (node (lf 40133852274697) (lf 3350935) (lf 6272568601973985820684) (lf 40133852274697)) (node (lf 15369412773) (lf 1053944576715079738) (lf 15369412773) (lf 15369412773)) (node (lf 35738356162593) (lf 7379535384781250838556) (lf 35738356162593) (lf 35738356162593)) (node (lf 15369789635) (lf 7896107285733515526202) (lf 15369789635) (lf 15369789635))) (node (node (lf 5436219409) (lf 3211631) (lf 8781397859094644441110) (lf 5436219409)) (node (lf 1351106279510458380) (lf 117657073041494) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 7896134315035445444742) (lf 7896017206044386557996) (lf 7896134315035445444742) (lf 7896134315035445444742)) (node (lf 131407546245347) (lf 8634112159970596012096) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 1261056275853262856) (lf 1116976279800709144) (lf 7674728328156437577760) (lf 1261056275853262856)) (node (lf 12953460881) (lf 8633778871607937433624) (lf 12953460881) (lf 12953460881)) (node (lf 16040730831) (lf 9150666019036560490540) (lf 16040730831) (lf 16040730831)) (node (lf 2023651) (lf 1035945568885227606) (lf 2023651) (lf 2023651))) (node (node (lf 35736342732825) (lf 98961147199499) (lf 7674737344151785357360) (lf 35736342732825)) (node (lf 136901614297241) (lf 963853889181499416) (lf 136901614297241) (lf 136901614297241)) (node (lf 1108007568553853078) (lf 8264979114614571089974) (lf 1108007568553853078) (lf 1108007568553853078)) (node (lf 3326221) (lf 693629115311538184) (lf 3326221) (lf 3326221))))) (node (node (node (node (lf 1106053) (lf 3178785) (lf 747672310840082440) (lf 1106053)) (node (lf 106113677861009) (lf 837769590141796363) (lf 882809986475393086) (lf 106113677861009)) (node (lf 105015911276715) (lf 8855464059666025971736) (lf 105015911276715) (lf 105015911276715)) (node (lf 794715) (lf 8633977046484216512566) (lf 794715) (lf 794715))) (node (node (lf 1155085) (lf 3162443) (lf 6272640659568023879692) (lf 1155085)) (node (lf 12416508069) (lf 109960491532360) (lf 12416508069) (lf 12416508069)) (node (lf 5033730115) (lf 7896107269240841109532) (lf 5033730115) (lf 5033730115)) (node (lf 130307497435301) (lf 1026922976333479994) (lf 130307497435301) (lf 130307497435301))) (node (node (lf 10403111059) (lf 3506553) (lf 7453376400973216923670) (lf 10403111059)) (node (lf 8707709976289488437388) (lf 128649974726667) (lf 8707709976289488437388) (lf 8707709976289488437388)) (node (lf 13490512069) (lf 9150422824656682041388) (lf 13490512069) (lf 13490512069)) (node (lf 62129856929871) (lf 1035937872303833160) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 837755303000948874) (lf 1026906486007955484) (lf 882795692824231972) (lf 837755303000948874)) (node (lf 12282388643) (lf 7896017195049270280216) (lf 12282388643) (lf 12282388643)) (node (lf 123709085573321) (lf 864790089602433076) (lf 123709085573321) (lf 123709085573321)) (node (lf 16577781975) (lf 1080987063388209242) (lf 16577781975) (lf 16577781975)))) (node (node (node (lf 1089541) (lf 3244331) (lf 909828288926007304) (lf 1089541)) (node (lf 11208532131) (lf 1026920777309929483) (lf 936859779073704010) (lf 11208532131)) (node (lf 12685058221) (lf 8633850931400998748188) (lf 12685058221) (lf 12685058221)) (node (lf 14967038159) (lf 8855401025763917086774) (lf 14967038159) (lf 14967038159))) (node (node (lf 647179) (lf 3277145) (lf 7453340366678639755276) (lf 647179)) (node (lf 1400875) (lf 1117002667811340360) (lf 1400875) (lf 1400875)) (node (lf 55530505183301) (lf 8265105201110486532124) (lf 55530505183301) (lf 55530505183301)) (node (lf 131407143526567) (lf 9150485886046581620800) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 810733705035399300) (lf 810731504870522904) (lf 828753601236353050) (lf 810733705035399300)) (node (lf 12819226795) (lf 1117015861950873696) (lf 12819226795) (lf 12819226795)) (node (lf 113263322349706) (lf 94564040409132) (lf 113263322349706) (lf 113263322349706)) (node (lf 16040943823) (lf 1026938369496236108) (lf 16040943823) (lf 16040943823))) (node (node (lf 1302559) (lf 900814492802809900) (lf 936849888703545382) (lf 1302559)) (node (lf 1499191) (lf 837753099614896152) (lf 1499191) (lf 1499191)) (node (lf 1761491) (lf 1008905279020564532) (lf 1761491) (lf 1761491)) (node (lf 16510730462) (lf 9150639026026098540640) (lf 16510730462) (lf 16510730462)))) (node (node (node (lf 13221798021) (lf 3522869) (lf 7674737322161552801800) (lf 13221798021)) (node (lf 10773132750418740527108) (lf 102263910137914) (lf 10773132750418740527108) (lf 10773132750418740527108)) (node (lf 12953575607) (lf 7084369465202851627036) (lf 12953575607) (lf 12953575607)) (node (lf 123709957996704) (lf 8855473083357955145782) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1695919) (lf 3457381) (lf 7231844335302459260950) (lf 1695919)) (node (lf 129205167022243) (lf 126450682920971) (lf 129205167022243) (lf 129205167022243)) (node (lf 56630687883331) (lf 9150593952646429409308) (lf 56630687883331) (lf 56630687883331)) (node (lf 1876169) (lf 1008911876090445888) (lf 1876169) (lf 1876169))) (node (node (lf 118209782210711) (lf 83572212580376) (lf 828753601639006240) (lf 118209782210711)) (node (lf 11879702701) (lf 6346382606463792283672) (lf 11879702701) (lf 11879702701)) (node (lf 5436465223) (lf 1035922479141044268) (lf 5436465223) (lf 5436465223)) (node (lf 16175177937) (lf 1035953265466703948) (lf 16175177937) (lf 16175177937))) (node (node (lf 12819095707) (lf 1116987274648551468) (lf 7305793452179133595690) (lf 12819095707)) (node (lf 9076653869361651925142) (lf 8486403077401597247512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 103367511432038939215151126) (lf 1116991671688183860) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 3383707) (lf 828744803935240200) (lf 3383707) (lf 3383707)))) (node (node (node (lf 9740205143287027277830) (lf 3473729) (lf 7453160222693544607756) (lf 9740205143287027277830)) (node (lf 125906229436549) (lf 900825483422728199) (lf 125906229436549) (lf 125906229436549)) (node (lf 175926222913568) (lf 8264979100320919928860) (lf 175926222913568) (lf 175926222913568)) (node (lf 15504007331) (lf 8633977048683239768122) (lf 15504007331) (lf 15504007331))) (node (node (lf 14026940557) (lf 3408241) (lf 8781442895090918227990) (lf 14026940557)) (node (lf 103915728511147) (lf 1026938369496236043) (lf 103915728511147) (lf 103915728511147)) (node (lf 8486466157489704943750) (lf 8855247897879028072492) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 131407411962027) (lf 109957203198024) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 10268893321) (lf 819740897712504843) (lf 909815091565248544) (lf 10268893321)) (node (lf 8855301943827497320592) (lf 6715389545532692463640) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14966972615) (lf 819754093328646196) (lf 14966972615) (lf 14966972615)) (node (lf 1859763) (lf 8412724221582542372950) (lf 1859763) (lf 1859763))) (node (node (lf 53330676293657) (lf 98962086723591) (lf 891817192172601406) (lf 53330676293657)) (node (lf 16711622837) (lf 8634040080386325397528) (lf 16711622837) (lf 16711622837)) (node (lf 53332287348761) (lf 7379562420672666271798) (lf 53332287348761) (lf 53332287348761)) (node (lf 3260687) (lf 828750301493461000) (lf 3260687) (lf 3260687)))))) (node (node (node (node (node (lf 155653) (lf 3227927) (lf 720650713075810312) (lf 155653)) (node (lf 106113677910173) (lf 1008905281906409524) (lf 107764488273988) (lf 106113677910173)) (node (lf 9150449853405433594008) (lf 1035911484024766488) (lf 9150449853405433594008) (lf 9150449853405433594008)) (node (lf 53332287234073) (lf 8412580088802280210486) (lf 53332287234073) (lf 53332287234073))) (node (node (lf 13490135177) (lf 3227973) (lf 6125012663782550487052) (lf 13490135177)) (node (lf 10846928735012479320070) (lf 105559156588551) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 106115691323553) (lf 7379562406379015110684) (lf 106115691323553) (lf 106115691323553)) (node (lf 55531981545509) (lf 1008908577555447866) (lf 55531981545509) (lf 55531981545509))) (node (node (lf 14027071633) (lf 3359091) (lf 936849887629803542) (lf 14027071633)) (node (lf 130303739125901) (lf 1080981567642140758) (lf 130303739125901) (lf 130303739125901)) (node (lf 48933703852103) (lf 7896026213243641315372) (lf 48933703852103) (lf 48933703852103)) (node (lf 1062978719843958954) (lf 1080973869248512072) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 828750302635278472) (lf 900805696441352220) (lf 828755800930730020) (lf 828750302635278472)) (node (lf 3557187603) (lf 774702704831594520) (lf 3557187603) (lf 3557187603)) (node (lf 53331750412361) (lf 8486322028001467220020) (lf 53331750412361) (lf 53331750412361)) (node (lf 8121147479) (lf 8486529212276024311894) (lf 8121147479) (lf 8121147479)))) (node (node (node (lf 1138823) (lf 3178789) (lf 7674611221371986198536) (lf 1138823)) (node (lf 8264866511433774596240) (lf 100060658843659) (lf 7674737355146901635140) (lf 8264866511433774596240)) (node (lf 855787295844221082) (lf 9150666008041444212760) (lf 855787295844221082) (lf 855787295844221082)) (node (lf 630813) (lf 1008906378532192310) (lf 630813) (lf 630813))) (node (node (lf 81000834017453136398098442) (lf 3178833) (lf 7453250294686092181516) (lf 81000834017453136398098442)) (node (lf 1515687) (lf 109960491647048) (lf 1515687) (lf 1515687)) (node (lf 14161584323) (lf 8633977032190565351452) (lf 14161584323) (lf 14161584323)) (node (lf 13208400242012121219142) (lf 8486529196882861523002) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 1253523) (lf 3383707) (lf 936831191771381782) (lf 1253523)) (node (lf 7449485359) (lf 136347495645191) (lf 7449485359) (lf 7449485359)) (node (lf 14027399365) (lf 8486367059599694495788) (lf 14027399365) (lf 14027399365)) (node (lf 61030076833839) (lf 8486511190180933402696) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 2214830093) (lf 1116978478555529244) (lf 6494019617145101828134) (lf 2214830093)) (node (lf 1482805) (lf 8855247886883911794712) (lf 1482805) (lf 1482805)) (node (lf 132506252353681) (lf 8855301945472603127860) (lf 132506252353681) (lf 132506252353681)) (node (lf 25233924214) (lf 1117018059967332442) (lf 25233924214) (lf 25233924214)))) (node (node (node (lf 4630618117) (lf 3457325) (lf 7231979435594699227144) (lf 4630618117)) (node (lf 15235080355) (lf 1053942377691824182) (lf 15235080355) (lf 15235080355)) (node (lf 35738356244535) (lf 7084360458003596869660) (lf 35738356244535) (lf 35738356244535)) (node (lf 53332690018337) (lf 1080963973643976758) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 1302673) (lf 3178845) (lf 891789697939456012) (lf 1302673)) (node (lf 90068884478223274941366282) (lf 6040420363) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 125907571876035) (lf 9150548916650155622428) (lf 125907571876035) (lf 125907571876035)) (node (lf 16711999717) (lf 1035933474257207360) (lf 16711999717) (lf 16711999717))) (node (node (lf 47830836387863) (lf 837753102903230488) (lf 7305676349792728727578) (lf 47830836387863)) (node (lf 8781505959783715651750) (lf 1080989262411497483) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 5436448843) (lf 1080958476085723180) (lf 5436448843) (lf 5436448843)) (node (lf 1974385) (lf 123151745499212) (lf 1974385) (lf 1974385))) (node (node (lf 2080595991) (lf 94564040146955) (lf 882796792335859750) (lf 2080595991)) (node (lf 11437512784544503578646) (lf 7896071238244798824472) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 1728709) (lf 1116991671688069172) (lf 1728709) (lf 1728709)) (node (lf 3162371) (lf 6051162634893771505672) (lf 3162371) (lf 3162371)))) (node (node (node (lf 581639) (lf 3359035) (lf 936823495189987336) (lf 581639)) (node (lf 15369281699) (lf 102263910252602) (lf 15369281699) (lf 15369281699)) (node (lf 12819325111) (lf 8264961085922410414108) (lf 12819325111) (lf 12819325111)) (node (lf 6778806339) (lf 864793388137316410) (lf 6778806339) (lf 6778806339))) (node (node (lf 3288473613) (lf 3457383) (lf 6493992586751244533782) (lf 3288473613)) (node (lf 8633913991695749628042) (lf 131950724382796) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 98531217821735768226848774) (lf 8634112140179386712092) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 1925227) (lf 1116998268757950528) (lf 1925227) (lf 1925227))) (node (node (lf 7896026205551422750854) (lf 1035911486239457304) (lf 891813892027105312) (lf 7896026205551422750854)) (node (lf 132504104607919) (lf 7379400274593406222360) (lf 132504104607919) (lf 132504104607919)) (node (lf 7449731147) (lf 8486511174787770613804) (lf 7449731147) (lf 7449731147)) (node (lf 974947) (lf 1080990361923141708) (lf 974947) (lf 974947))) (node (node (lf 8191210140627843104918) (lf 819754097556504628) (lf 936849889374634032) (lf 8191210140627843104918)) (node (lf 12416639157) (lf 83568924131352) (lf 12416639157) (lf 12416639157)) (node (lf 135804653068487) (lf 8486529193584326639668) (lf 135804653068487) (lf 135804653068487)) (node (lf 3293449) (lf 7674521149379438624776) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 155659) (lf 3408153) (lf 6493992579054663139336) (lf 155659)) (node (lf 123708011454623) (lf 1035926879402246196) (lf 999907981276201030) (lf 123708011454623)) (node (lf 1414164371814629402) (lf 8412724187497681911832) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 6376087635) (lf 9150449851752004452406) (lf 6376087635) (lf 6376087635))) (node (node (lf 221195) (lf 3227975) (lf 7010456379322219577356) (lf 221195)) (node (lf 15503515811) (lf 1008911876090232839) (lf 15503515811) (lf 15503515811)) (node (lf 869299194305118384) (lf 8265006121918684200988) (lf 869299194305118384) (lf 869299194305118384)) (node (lf 195719848296484) (lf 1080966172667117626) (lf 195719848296484) (lf 195719848296484))) (node (node (lf 1812127763) (lf 3539315) (lf 7305766419586253045782) (lf 1812127763)) (node (lf 130304007577741) (lf 123154631229530) (lf 130304007577741) (lf 130304007577741)) (node (lf 44535120437257) (lf 8486322023603420708908) (lf 44535120437257) (lf 44535120437257)) (node (lf 15906726061) (lf 8412679177889687191624) (lf 15906726061) (lf 15906726061))) (node (node (lf 85232590831888008332066826) (lf 963856091224653852) (lf 828759099465662500) (lf 85232590831888008332066826)) (node (lf 3959840803) (lf 8855211858086892765208) (lf 3959840803) (lf 3959840803)) (node (lf 62128917192781) (lf 837768491838160948) (lf 62128917192781) (lf 62128917192781)) (node (lf 7986667575) (lf 8855473100950141190230) (lf 7986667575) (lf 7986667575)))) (node (node (node (lf 1204363) (lf 3211559) (lf 7231916385199915925512) (lf 1204363)) (node (lf 8265006124671490523280) (lf 100064618561590) (lf 1071964470836396100) (lf 8265006124671490523280)) (node (lf 12953559227) (lf 7379472334386467536924) (lf 12953559227) (lf 12953559227)) (node (lf 12913153249393756454942) (lf 1080963973643862070) (lf 12913153249393756454942) (lf 12913153249393756454942))) (node (node (lf 702640716170477700) (lf 3293521) (lf 7453277316283856453644) (lf 702640716170477700)) (node (lf 1450149) (lf 1008916277022687304) (lf 1450149) (lf 1450149)) (node (lf 15235342531) (lf 1008892084881031196) (lf 15235342531) (lf 15235342531)) (node (lf 15504007367) (lf 900825483691229248) (lf 15504007367) (lf 15504007367))) (node (node (lf 1286297) (lf 117656804573195) (lf 828750302701420570) (lf 1286297)) (node (lf 4228243495) (lf 1026943869403299936) (lf 4228243495) (lf 4228243495)) (node (lf 936859236700815496) (lf 7896107278036934131756) (lf 936859236700815496) (lf 936859236700815496)) (node (lf 16175194347) (lf 8634112164368642523208) (lf 16175194347) (lf 16175194347))) (node (node (lf 10537361549) (lf 819749693805658119) (lf 828759099599880230) (lf 10537361549)) (node (lf 20669964324) (lf 819738701105381400) (lf 20669964324) (lf 20669964324)) (node (lf 1080987069898670224) (lf 8265042163909842763828) (lf 1080987069898670224) (lf 1080987069898670224)) (node (lf 16712122552) (lf 1080992560946430042) (lf 16712122552) (lf 16712122552)))) (node (node (node (lf 11074084997) (lf 3244337) (lf 8191210127429340741640) (lf 11074084997)) (node (lf 1351717) (lf 1116992772475125814) (lf 1351717) (lf 1351717)) (node (lf 34638576148511) (lf 810733700873879580) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510223393) (lf 8634085132875273601078) (lf 6510223393) (lf 6510223393))) (node (node (lf 1433739) (lf 3318163) (lf 7453178242589612261398) (lf 1433739)) (node (lf 102816082665643) (lf 123154631229516) (lf 102816082665643) (lf 102816082665643)) (node (lf 15369543813) (lf 1053928081825939484) (lf 15369543813) (lf 15369543813)) (node (lf 1974503) (lf 963875879414054976) (lf 1974503) (lf 1974503))) (node (node (lf 84023517438318590189256710) (lf 900803497686532120) (lf 101165405241370) (lf 84023517438318590189256710)) (node (lf 62126769446959) (lf 1080990363466727526) (lf 62126769446959) (lf 62126769446959)) (node (lf 5436448837) (lf 8412679162496524402732) (lf 5436448837) (lf 5436448837)) (node (lf 1657386792661942320) (lf 131948912263244) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 6375596055) (lf 1026915279751708683) (lf 1071947978161979430) (lf 6375596055)) (node (lf 105015777091735) (lf 8633941001194523066392) (lf 105015777091735) (lf 105015777091735)) (node (lf 52232775721031) (lf 8486466143189543338036) (lf 52232775721031) (lf 52232775721031)) (node (lf 3260675) (lf 7305541231908302716936) (lf 3260675) (lf 3260675)))) (node (node (node (lf 1630343) (lf 3244351) (lf 1071931485487562760) (lf 1630343)) (node (lf 11611185285) (lf 1035930177937129530) (lf 11611185285) (lf 11611185285)) (node (lf 12819292319) (lf 8855256896282189807644) (lf 12819292319) (lf 12819292319)) (node (lf 7181459523) (lf 8855301948771138011194) (lf 7181459523) (lf 7181459523))) (node (node (lf 5435957257) (lf 3457387) (lf 7305658333195195957270) (lf 5435957257)) (node (lf 24741897609229) (lf 117653784674311) (lf 24741897609229) (lf 24741897609229)) (node (lf 127008023060679) (lf 6715425585324827770924) (lf 127008023060679) (lf 127008023060679)) (node (lf 1630363545428901930) (lf 8634103152771341254720) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 48929945346057) (lf 1080947480969019403) (lf 999900283084193824) (lf 48929945346057)) (node (lf 106114751766673) (lf 8264843990133075312664) (lf 106114751766673) (lf 106114751766673)) (node (lf 14027448523) (lf 8486529189186280128556) (lf 14027448523) (lf 14027448523)) (node (lf 811059) (lf 1117024657037197388) (lf 811059) (lf 811059))) (node (node (lf 35736342749209) (lf 900818886352863243) (lf 7305793455477668479024) (lf 35736342749209)) (node (lf 136902151184567) (lf 1053925882802569240) (lf 136902151184567) (lf 136902151184567)) (node (lf 999917328870719638) (lf 7379535399074901999670) (lf 999917328870719638) (lf 999917328870719638)) (node (lf 3244301) (lf 5903651732698609958920) (lf 3244301) (lf 3244301))))) (node (node (node (node (lf 548883) (lf 3277083) (lf 828753600028393480) (lf 548883)) (node (lf 106113677893777) (lf 1116991672963498036) (lf 122058139484248) (lf 106113677893777)) (node (lf 105016045559979) (lf 9150593950447406153752) (lf 105016045559979) (lf 105016045559979)) (node (lf 6107521051) (lf 8265042165009354391606) (lf 6107521051) (lf 6107521051))) (node (node (lf 1269899) (lf 3408201) (lf 828752500785184780) (lf 1269899)) (node (lf 127005875298467) (lf 1080969473014235200) (lf 127005875298467) (lf 127005875298467)) (node (lf 869298094524989600) (lf 8855301932278463594524) (lf 869298094524989600) (lf 869298094524989600)) (node (lf 15906676933) (lf 8412679170193105797178) (lf 15906676933) (lf 15906676933))) (node (node (lf 1269907) (lf 3424633) (lf 7674728322658879438870) (lf 1269907)) (node (lf 8707655931444491223180) (lf 126452897726554) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 12101424440460528091144) (lf 837764093791649836) (lf 12101424440460528091144) (lf 12101424440460528091144)) (node (lf 1080994218402152620) (lf 9150548940839411433544) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6862900449933387776138) (lf 1008892087498440732) (lf 101166076330020) (lf 6862900449933387776138)) (node (lf 12148170915) (lf 7084360455804573614104) (lf 12148170915) (lf 12148170915)) (node (lf 101553310987325458780586000) (lf 8486340042399976734772) (lf 101553310987325458780586000) (lf 101553310987325458780586000)) (node (lf 2023655) (lf 1026943867054456922) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1597587) (lf 3326247) (lf 855785093397463048) (lf 1597587)) (node (lf 3422855203) (lf 1008906381418037302) (lf 8781587036667273412678) (lf 3422855203)) (node (lf 12953559221) (lf 8264916049926136627228) (lf 12953559221) (lf 12953559221)) (node (lf 123710025162911) (lf 8412679167994082541622) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 139275) (lf 3490135) (lf 909828289194442764) (lf 139275)) (node (lf 1450121) (lf 1053952273028038728) (lf 1450121) (lf 1450121)) (node (lf 1613893) (lf 1080949679992700956) (lf 1613893) (lf 1613893)) (node (lf 16577781959) (lf 8412616123096857378880) (lf 16577781959) (lf 16577781959))) (node (node (lf 1286277) (lf 774702707851493400) (lf 6493992588950267789338) (lf 1286277)) (node (lf 12819243183) (lf 1053965467436007520) (lf 12819243183) (lf 12819243183)) (node (lf 99740291179273090748661770) (lf 8633977040986658373676) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16175194319) (lf 9150666034429723279432) (lf 16175194319) (lf 16175194319))) (node (node (lf 12684894365) (lf 864785695783780396) (lf 882806693175001126) (lf 12684894365)) (node (lf 12416622757) (lf 8855256894083166552088) (lf 12416622757) (lf 12416622757)) (node (lf 6107619411) (lf 9150485879449511854132) (lf 6107619411) (lf 6107619411)) (node (lf 16577847487) (lf 8855464099248444571744) (lf 16577847487) (lf 16577847487)))) (node (node (node (lf 13221601413) (lf 3391797) (lf 882780299661443080) (lf 13221601413)) (node (lf 55528894341157) (lf 900822184887795723) (lf 55528894341157) (lf 55528894341157)) (node (lf 12953575611) (lf 8855247889082935050268) (lf 12953575611) (lf 12953575611)) (node (lf 15101313232) (lf 8855464076158700388406) (lf 15101313232) (lf 15101313232))) (node (node (lf 1695879) (lf 3375461) (lf 6493974572352735019030) (lf 1695879)) (node (lf 129205167038635) (lf 125353654517836) (lf 129205167038635) (lf 129205167038635)) (node (lf 47834058006599) (lf 8486511165991677591580) (lf 47834058006599) (lf 47834058006599)) (node (lf 16175112393) (lf 8634040102376557953088) (lf 16175112393) (lf 16175112393))) (node (node (lf 100615985504407) (lf 963853892469833752) (lf 7674755346455666966554) (lf 100615985504407)) (node (lf 11215908654132681342992) (lf 1117021359777448042) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12248998395249496195084) (lf 9150548925446248644652) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 132507192107185) (lf 1053965465221333068) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 12819112095) (lf 1053936879865249836) (lf 891813892698193962) (lf 12819112095)) (node (lf 135802505322647) (lf 900803494398197784) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232641372183) (lf 1035926877187555380) (lf 52232641372183) (lf 52232641372183)) (node (lf 3482023) (lf 6051207670890045292552) (lf 3482023) (lf 3482023)))) (node (node (node (lf 9739988966106397196292) (lf 3375425) (lf 6493929530858903093260) (lf 9739988966106397196292)) (node (lf 15369281669) (lf 1080966172666970123) (lf 15369281669) (lf 15369281669)) (node (lf 175926223028272) (lf 837755297698627612) (lf 175926223028272) (lf 175926223028272)) (node (lf 15369789603) (lf 900822186095870010) (lf 15369789603) (lf 15369789603))) (node (node (lf 9731940489) (lf 3285391) (lf 6494019608349008805910) (lf 9731940489)) (node (lf 1351104630041640972) (lf 1008923973335646294) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 8486430125394151096454) (lf 810742496966901804) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 131407546245323) (lf 9150620994035402981440) (lf 131407546245323) (lf 131407546245323))) (node (node (lf 10330573015638421454856) (lf 810733703893778460) (lf 882793493800976416) (lf 10330573015638421454856)) (node (lf 16174817457) (lf 8855139800492854706200) (lf 16174817457) (lf 16174817457)) (node (lf 13893198023) (lf 6863008549512073887796) (lf 13893198023) (lf 13893198023)) (node (lf 2023635) (lf 1053959967663145046) (lf 2023635) (lf 2023635))) (node (node (lf 53328528777241) (lf 98965375254580) (lf 891809489148756016) (lf 53328528777241)) (node (lf 12953526453) (lf 8265105198911463276568) (lf 12953526453) (lf 12953526453)) (node (lf 9076798001593970114710) (lf 8412553067204515938358) (lf 9076798001593970114710) (lf 9076798001593970114710)) (node (lf 3162383) (lf 6051252706886319079432) (lf 3162383) (lf 3162383))))) (node (node (node (node (lf 1138821) (lf 3211553) (lf 8191102041038283653128) (lf 1138821)) (node (lf 123705863905425) (lf 837769595577647158) (lf 7674737351848366751806) (lf 123705863905425)) (node (lf 105015911276699) (lf 8634112137980363456536) (lf 105015911276699) (lf 105015911276699)) (node (lf 745549) (lf 8855337975369133785142) (lf 745549) (lf 745549))) (node (node (lf 42334217805837) (lf 3195211) (lf 828753600296828940) (lf 42334217805837)) (node (lf 11208532105) (lf 963880280480464968) (lf 11208532105) (lf 11208532105)) (node (lf 5570601027) (lf 900805693421453340) (lf 5570601027) (lf 5570601027)) (node (lf 1062975421309026468) (lf 1053944574500356154) (lf 1062975421309026468) (lf 1062975421309026468))) (node (node (lf 12013723795) (lf 3539321) (lf 7674737329858134196246) (lf 12013723795)) (node (lf 1433647) (lf 128652189450330) (lf 1433647) (lf 1433647)) (node (lf 110514274869385) (lf 7379562415175108132908) (lf 110514274869385) (lf 110514274869385)) (node (lf 62129856929839) (lf 1053952271081750600) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 837756402512576650) (lf 1026906483658555403) (lf 7674737337554715590692) (lf 837756402512576650)) (node (lf 12282388627) (lf 810731501850624024) (lf 12282388627) (lf 12282388627)) (node (lf 132505178595529) (lf 7896071253637961613364) (lf 132505178595529) (lf 132505178595529)) (node (lf 16577781943) (lf 1117015860944044122) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 872488965) (lf 3260715) (lf 936849886690279432) (lf 872488965)) (node (lf 11476967587) (lf 1026920779927552054) (lf 999913472794493008) (lf 11476967587)) (node (lf 12685058205) (lf 8855211860285916020764) (lf 12685058205) (lf 12685058205)) (node (lf 14967038111) (lf 1008906378532306998) (lf 14967038111) (lf 14967038111))) (node (node (lf 647199) (lf 3342681) (lf 7305793435686459179020) (lf 647199)) (node (lf 58827831877675) (lf 1117002668079775816) (lf 58827831877675) (lf 58827831877675)) (node (lf 55530236715013) (lf 8412679153700431380508) (lf 55530236715013) (lf 55530236715013)) (node (lf 135805726941351) (lf 963875879145537600) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 1237015) (lf 819738704125280280) (lf 7453232287984164061210) (lf 1237015)) (node (lf 16040452267) (lf 1117015862219309152) (lf 16040452267) (lf 16040452267)) (node (lf 128656686538890) (lf 1008900880974053420) (lf 128656686538890) (lf 128656686538890)) (node (lf 16040943791) (lf 1035945568885194828) (lf 16040943791) (lf 16040943791))) (node (node (lf 2214846491) (lf 94563100622859) (lf 101166210547750) (lf 2214846491)) (node (lf 34638307680295) (lf 8486340027006813945880) (lf 34638307680295) (lf 34638307680295)) (node (lf 1728707) (lf 1026919677798481972) (lf 1728707) (lf 1728707)) (node (lf 16510730430) (lf 9150666047623862812768) (lf 16510730430) (lf 16510730430)))) (node (node (node (lf 1105927) (lf 3359031) (lf 891787498916200456) (lf 1105927)) (node (lf 10773348923200854310916) (lf 963872583899070522) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 12953575599) (lf 7379517370382741323804) (lf 12953575599) (lf 12953575599)) (node (lf 15101198496) (lf 9150620988537844842550) (lf 15101198496) (lf 15101198496))) (node (node (lf 7600842271574581133446) (lf 3506533) (lf 7305631311597431685142) (lf 7600842271574581133446)) (node (lf 6862972516324592599178) (lf 128649974611979) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 56630687948871) (lf 8486529180390187106332) (lf 56630687948871) (lf 56630687948871)) (node (lf 2040049) (lf 1026926274868363328) (lf 2040049) (lf 2040049))) (node (node (lf 6715326495144419672198) (lf 1008889888475185176) (lf 7674593220167616217120) (lf 6715326495144419672198)) (node (lf 106114751783085) (lf 6641530511643681980440) (lf 106114751783085) (lf 106114751783085)) (node (lf 6376005711) (lf 1053936877918961708) (lf 6376005711) (lf 6376005711)) (node (lf 16175177905) (lf 1053967664244621388) (lf 16175177905) (lf 16175177905))) (node (node (lf 14966579355) (lf 1116987274916986924) (lf 882798991359115306) (lf 14966579355)) (node (lf 9076626847213796245654) (lf 8633977029991542095896) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 103367511405016791359471638) (lf 8412724202890844700724) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (node (lf 3178761) (lf 7010438362724686807048) (lf 3178761) (lf 3178761)))) (node (node (node (lf 9731907717) (lf 3522881) (lf 7674521151578461880332) (lf 9731907717)) (node (lf 8412526040113556504708) (lf 900825487650652224) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115691421881) (lf 8412553052910864777244) (lf 106115691421881) (lf 106115691421881)) (node (lf 15772442819) (lf 8855337977568157040698) (lf 15772442819) (lf 15772442819))) (node (node (lf 10805715081) (lf 3441009) (lf 855785094336987158) (lf 10805715081)) (node (lf 130304007577771) (lf 1035945571099918422) (lf 130304007577771) (lf 130304007577771)) (node (lf 1646665) (lf 6863008545114027376684) (lf 1646665) (lf 1646665)) (node (lf 131407411765419) (lf 1008916274136842312) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 12416393367) (lf 819740903416971292) (lf 936836689329520672) (lf 12416393367)) (node (lf 1466419) (lf 7084324427007554584600) (lf 1466419) (lf 1466419)) (node (lf 16040714439) (lf 7896026217641687826484) (lf 16040714439) (lf 16040714439)) (node (lf 1728691) (lf 8486511197877514797142) (lf 1728691) (lf 1728691))) (node (node (lf 87045020344130017658339344) (lf 98965106933812) (lf 104465953390654) (lf 87045020344130017658339344)) (node (lf 12953526425) (lf 8855401009271242670104) (lf 12953526425) (lf 12953526425)) (node (lf 66526426882121) (lf 864791189114060854) (lf 66526426882121) (lf 66526426882121)) (node (lf 3293455) (lf 7010483398720960593928) (lf 3293455) (lf 3293455)))))) (node (node (node (node (node (lf 286725) (lf 3277079) (lf 8191075019440519381000) (lf 286725)) (node (lf 123705863954589) (lf 1026919680147488820) (lf 1071964475802632260) (lf 123705863954589)) (node (lf 1531963) (lf 1053925882802683928) (lf 1531963) (lf 1531963)) (node (lf 66526963769369) (lf 8486367065097252634678) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 7379382255801213173892) (lf 3342661) (lf 6272586616372495335436) (lf 7379382255801213173892)) (node (lf 10847144907794593103878) (lf 105562176700480) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 106115557171361) (lf 864776895462899740) (lf 106115557171361) (lf 106115557171361)) (node (lf 195719848542276) (lf 1026922976333365306) (lf 195719848542276) (lf 195719848542276))) (node (node (lf 14027202705) (lf 3391859) (lf 101165136805910) (lf 14027202705)) (node (lf 103915728511141) (lf 1117010364392734806) (lf 103915728511141) (lf 103915728511141)) (node (lf 44535120453641) (lf 819749696221659180) (lf 44535120453641) (lf 44535120453641)) (node (lf 1071985919098699946) (lf 1117002666804346952) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 50031738724379) (lf 900805696709787676) (lf 7010528450110397169700) (lf 50031738724379)) (node (lf 3959873587) (lf 8264916047727113371672) (lf 3959873587) (lf 3959873587)) (node (lf 62127843434569) (lf 8855256909476329340980) (lf 62127843434569) (lf 62127843434569)) (node (lf 8121147447) (lf 8634103164865969160278) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1204359) (lf 3195173) (lf 765686709349597192) (lf 1204359)) (node (lf 8265006124671624773784) (lf 100064886882358) (lf 891820484265033796) (lf 8265006124671624773784)) (node (lf 855787295844155546) (lf 6641602571436743295004) (lf 855787295844155546) (lf 855787295844155546)) (node (lf 1567305452923486236) (lf 1026920777310109750) (lf 1567305452923486236) (lf 1567305452923486236))) (node (node (lf 95118293082253) (lf 3211601) (lf 765688908372852748) (lf 95118293082253)) (node (lf 1368201) (lf 1008916274136809479) (lf 1368201) (lf 1368201)) (node (lf 15235326147) (lf 9150485866255372320796) (lf 15235326147) (lf 15235326147)) (node (lf 13208400242012121219110) (lf 9150611983537613340730) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 12147990675) (lf 83571943604235) (lf 8191291199919214952470) (lf 12147990675)) (node (lf 3154468903) (lf 136348502523994) (lf 3154468903) (lf 3154468903)) (node (lf 114912455598217) (lf 8855301941074556616748) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143398363182) (lf 8634085142770878251080) (lf 13503521126143398363182) (lf 13503521126143398363182))) (node (node (lf 1279039888305635340) (lf 1116978478823964700) (lf 828755801064947750) (lf 1279039888305635340)) (node (lf 169328347856932) (lf 6863008534118911098904) (lf 169328347856932) (lf 169328347856932)) (node (lf 1080987069898670280) (lf 900818886621462580) (lf 1080987069898670280) (lf 1080987069898670280)) (node (lf 206716307161176) (lf 1053968763756265562) (lf 206716307161176) (lf 206716307161176)))) (node (node (node (lf 4630814725) (lf 3522861) (lf 7305766411889671651336) (lf 4630814725)) (node (lf 12013887651) (lf 1080963973643681803) (lf 12013887651) (lf 12013887651)) (node (lf 35738356211759) (lf 7379508363183486566428) (lf 35738356211759) (lf 35738356211759)) (node (lf 53332689952801) (lf 1116992771199811638) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 1433745) (lf 3162463) (lf 936825694213242892) (lf 1433745)) (node (lf 90068884532267570048622602) (lf 9328869452) (lf 90068884532267570048622602) (lf 90068884532267570048622602)) (node (lf 15369543875) (lf 1008892084881145884) (lf 15369543875) (lf 15369543875)) (node (lf 15504023753) (lf 1053947873035124800) (lf 15504023753) (lf 15504023753))) (node (node (lf 47832447000599) (lf 864774695634010119) (lf 7453250302382673575962) (lf 47832447000599)) (node (lf 1450033) (lf 1117018060974129252) (lf 1450033) (lf 1450033)) (node (lf 44535388921869) (lf 1116987273641558060) (lf 44535388921869) (lf 44535388921869)) (node (lf 62129856716849) (lf 125351037190220) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 4228112411) (lf 94567328858156) (lf 7674737338654227218470) (lf 4228112411)) (node (lf 11437512780695877238806) (lf 864774697379168280) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 1720516) (lf 963869282344288308) (lf 1720516) (lf 1720516)) (node (lf 3187075) (lf 6272523563778688778248) (lf 3187075) (lf 3187075)))) (node (node (node (lf 1122439) (lf 3391803) (lf 8191291192222633558024) (lf 1122439)) (node (lf 125905692565667) (lf 1008908580172857402) (lf 125905692565667) (lf 125905692565667)) (node (lf 12819325103) (lf 8412535038512355262492) (lf 12819325103) (lf 12819325103)) (node (lf 6778806307) (lf 7896071256936496496698) (lf 6778806307) (lf 6778806307))) (node (node (lf 5435957261) (lf 3359083) (lf 738672808166719510) (lf 5435957261)) (node (lf 1417261) (lf 136348502523980) (lf 1417261) (lf 1417261)) (node (lf 98531217821735768159698950) (lf 8855473069064303984668) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 61030076604459) (lf 8412724209487914467392) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1253401) (lf 1053925884748972056) (lf 909828290536620064) (lf 1253401)) (node (lf 12953460909) (lf 702645109854011416) (lf 12953460909) (lf 12953460909)) (node (lf 6375989319) (lf 8634085127377715462188) (lf 6375989319) (lf 6375989319)) (node (lf 974931) (lf 1117019159478976588) (lf 974931) (lf 974931))) (node (node (lf 1318945) (lf 837768496066019380) (lf 101166881636400) (lf 1318945)) (node (lf 101717107974297) (lf 1008889885857775640) (lf 101717107974297) (lf 101717107974297)) (node (lf 122609976533143) (lf 8855464075059188760628) (lf 122609976533143) (lf 122609976533143)) (node (lf 3326217) (lf 675614716802023432) (lf 3326217) (lf 3326217))))) (node (node (node (node (lf 286731) (lf 3490073) (lf 7231862342004387381256) (lf 286731)) (node (lf 88521223381137) (lf 1053941278180196404) (lf 936859785516154954) (lf 88521223381137)) (node (lf 1414164371814563866) (lf 8486511163792654336024) (lf 1414164371814563866) (lf 1414164371814563866)) (node (lf 6376087627) (lf 900819986133090358) (lf 6376087627) (lf 6376087627))) (node (node (lf 352267) (lf 3260743) (lf 7453178237092054122508) (lf 352267)) (node (lf 12282355879) (lf 1008911878707740736) (lf 12282355879) (lf 12282355879)) (node (lf 869299194305118368) (lf 8412580074508629049372) (lf 869299194305118368) (lf 869299194305118368)) (node (lf 15369789637) (lf 1116994970222952506) (lf 15369789637) (lf 15369789637))) (node (node (lf 3422740499) (lf 3252619) (lf 855766398478565398) (lf 3422740499)) (node (lf 130303739076749) (lf 125353386082394) (lf 130303739076749) (lf 130303739076749)) (node (lf 48933166948361) (lf 8855256905078282829868) (lf 48933166948361) (lf 48933166948361)) (node (lf 16175177957) (lf 8486466154184659615816) (lf 16175177957) (lf 16175177957))) (node (node (lf 85232590957989897410068490) (lf 85770967400476) (lf 7010555471708161441828) (lf 85232590957989897410068490)) (node (lf 3959840787) (lf 9150359763266782461976) (lf 3959840787) (lf 3959840787)) (node (lf 62128917192777) (lf 7896044232040197341236) (lf 62128917192777) (lf 62128917192777)) (node (lf 2040055) (lf 8855491115348650704982) (lf 2040055) (lf 2040055)))) (node (node (node (lf 1335435) (lf 3227943) (lf 7305703361494888349704) (lf 1335435)) (node (lf 1335331) (lf 100061598367755) (lf 909835982286176326) (lf 1335331)) (node (lf 12685107381) (lf 774704902915325980) (lf 12685107381) (lf 12685107381)) (node (lf 12913153249393488019486) (lf 1116992771199696950) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 774698310208405636) (lf 3342673) (lf 792710506137124876) (lf 774698310208405636)) (node (lf 1515685) (lf 1026930675263766600) (lf 1515685) (lf 1515685)) (node (lf 14161633475) (lf 1026906483658948636) (lf 14161633475) (lf 14161633475)) (node (lf 16577847527) (lf 7896107289032050409536) (lf 16577847527) (lf 16577847527))) (node (node (lf 1253509) (lf 123154362793995) (lf 7305631313796454940698) (lf 1253509)) (node (lf 7449468967) (lf 1026943867054456843) (lf 7449468967) (lf 7449468967)) (node (lf 1663051) (lf 900814489514475564) (lf 1663051) (lf 1663051)) (node (lf 132507192090831) (lf 8855473093253559795784) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 12684861595) (lf 819749699241558060) (lf 7010555472807673069606) (lf 12684861595)) (node (lf 12416622771) (lf 8264961083723387158552) (lf 12416622771) (lf 12416622771)) (node (lf 8855446076609906933904) (lf 8412616116499787612212) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 1941693) (lf 1117021358502264922) (lf 1941693) (lf 1941693)))) (node (node (node (lf 13221568645) (lf 3260721) (lf 7305793433487435923464) (lf 13221568645)) (node (lf 55528357404707) (lf 864793387331960843) (lf 55528357404707) (lf 55528357404707)) (node (lf 96111964126363120197550110) (lf 8264952078723155656732) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 53332287299617) (lf 8855446061760190873654) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 1695883) (lf 3440993) (lf 693636811892932630) (lf 1695883)) (node (lf 129204361732267) (lf 125351037075463) (lf 129204361732267) (lf 129204361732267)) (node (lf 1026930679425286276) (lf 1080949679992815644) (lf 1026930679425286276) (lf 1026930679425286276)) (node (lf 16711999689) (lf 8265105220901695832128) (lf 16711999689) (lf 16711999689))) (node (node (lf 84023517546408279848181766) (lf 83571944030232) (lf 882790195266093082) (lf 84023517546408279848181766)) (node (lf 35737416605713) (lf 1117019160485757030) (lf 35737416605713) (lf 35737416605713)) (node (lf 44535388872717) (lf 8486466138791496826924) (lf 44535388872717) (lf 44535388872717)) (node (lf 202317723467824) (lf 136347495645260) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 6375858207) (lf 1026915282369413164) (lf 828759099868315690) (lf 6375858207)) (node (lf 135802102669463) (lf 9150449835259330035736) (lf 135802102669463) (lf 135802102669463)) (node (lf 52232775720983) (lf 8855401024664405458996) (lf 52232775720983) (lf 52232775720983)) (node (lf 3318163) (lf 630578720528236552) (lf 3318163) (lf 3318163)))) (node (node (node (lf 1122313) (lf 3277119) (lf 5682272791614206427148) (lf 1122313)) (node (lf 15369347237) (lf 1053944576446644282) (lf 15369347237) (lf 15369347237)) (node (lf 7084410014100092207262) (lf 9150404801462079504412) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15504023779) (lf 9150449853951027707962) (lf 15504023779) (lf 15504023779))) (node (node (lf 3288604689) (lf 3539307) (lf 7674593214670058078230) (lf 3288604689)) (node (lf 26941055082509) (lf 117656804606038) (lf 26941055082509) (lf 26941055082509)) (node (lf 118211393151171) (lf 7379508371979579588652) (lf 118211393151171) (lf 118211393151171)) (node (lf 1630361895557480490) (lf 8855464081656258527296) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48930482233353) (lf 1080947482781679640) (lf 855771896036704288) (lf 48930482233353)) (node (lf 132504104607917) (lf 8412417942723020161048) (lf 132504104607917) (lf 132504104607917)) (node (lf 14027448519) (lf 8634112148975479734316) (lf 14027448519) (lf 14027448519)) (node (lf 679987) (lf 1008923970718351446) (lf 679987) (lf 679987))) (node (node (lf 53330676293663) (lf 900818890849321012) (lf 7674728336952530599984) (lf 53330676293663)) (node (lf 12416639129) (lf 1080947480969445400) (lf 12416639129) (lf 12416639129)) (node (lf 1108007568553951382) (lf 837769591349788726) (lf 1108007568553951382) (lf 1108007568553951382)) (node (lf 3260685) (lf 828747002958528520) (lf 3260685) (lf 3260685))))) (node (node (node (node (lf 548899) (lf 3326235) (lf 7231871349203642138632) (lf 548899)) (node (lf 123705863938193) (lf 837769590141796359) (lf 130854232637528) (lf 123705863938193)) (node (lf 105016045559963) (lf 8486529178191163850776) (lf 105016045559963) (lf 105016045559963)) (node (lf 52232909840411) (lf 8412616117599299239990) (lf 52232909840411) (lf 52232909840411))) (node (node (lf 1400971) (lf 3457353) (lf 7010501415318493364236) (lf 1400971)) (node (lf 8486322024707295297670) (lf 1116998269764829248) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1597507) (lf 9150449837458353291292) (lf 1597507) (lf 1597507)) (node (lf 15906676901) (lf 8634040099078023069754) (lf 15906676901) (lf 15906676901))) (node (node (lf 1466515) (lf 3449251) (lf 882787996242837526) (lf 1466515)) (node (lf 8707709976289488486540) (lf 126450683035659) (lf 8707709976289488486540) (lf 8707709976289488486540)) (node (lf 12101460473106039078920) (lf 837764094731173932) (lf 12101460473106039078920) (lf 12101460473106039078920)) (node (lf 1957999) (lf 1008916274136957000) (lf 1957999) (lf 1957999))) (node (node (lf 711654513434574986) (lf 1008892084880637963) (lf 1071957877390688292) (lf 711654513434574986)) (node (lf 12148170899) (lf 7379508360984463310872) (lf 12148170899) (lf 12148170899)) (node (lf 101553901283135817486237712) (lf 8855274923874838855732) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 2023639) (lf 1035951066443415642) (lf 2023639) (lf 2023639)))) (node (node (node (lf 1597603) (lf 3162411) (lf 882806691161735176) (lf 1597603)) (node (lf 2886000675) (lf 1026920777309929479) (lf 999907975236354118) (lf 2886000675)) (node (lf 12953559213) (lf 8412490002516081475612) (lf 12953559213) (lf 12953559213)) (node (lf 15101321423) (lf 8486466144289054965814) (lf 15101321423) (lf 15101321423))) (node (node (lf 253963) (lf 3178841) (lf 936849886958714892) (lf 253963)) (node (lf 1515657) (lf 1053952273296474184) (lf 1515657) (lf 1515657)) (node (lf 55530236715075) (lf 1116978477548535836) (lf 55530236715075) (lf 55530236715075)) (node (lf 15503777959) (lf 8486403099391829803072) (lf 15503777959) (lf 15503777959))) (node (node (lf 1482909) (lf 774702701744422923) (lf 7453223280784909303834) (lf 1482909)) (node (lf 16040468655) (lf 1080987064931844192) (lf 16040468655) (lf 16040468655)) (node (lf 99740291233317385855918090) (lf 9150485875051465343020) (lf 99740291233317385855918090) (lf 99740291233317385855918090)) (node (lf 16175194287) (lf 117653784674380) (lf 16175194287) (lf 16175194287))) (node (node (lf 12684861581) (lf 900814492534374444) (lf 891813892429758502) (lf 12684861581)) (node (lf 12685058213) (lf 9150404799263056248856) (lf 12685058213) (lf 12685058213)) (node (lf 5839151171) (lf 963869282075770932) (lf 5839151171) (lf 5839151171)) (node (lf 16577716415) (lf 9150612004428334268512) (lf 16577716415) (lf 16577716415)))) (node (node (node (lf 1351813) (lf 3424565) (lf 8191237149027105013768) (lf 1351813)) (node (lf 55528357404677) (lf 900822189384204346) (lf 55528357404677) (lf 55528357404677)) (node (lf 106115691372719) (lf 9150395794262824747036) (lf 106115691372719) (lf 106115691372719)) (node (lf 123709957996704) (lf 9150611981338590085174) (lf 123709957996704) (lf 123709957996704))) (node (node (lf 1433759) (lf 3391845) (lf 828750302432985110) (lf 1433759)) (node (lf 129204361715875) (lf 126450682920967) (lf 129204361715875) (lf 129204361715875)) (node (lf 56630151028807) (lf 8634085118581622439964) (lf 56630151028807) (lf 56630151028807)) (node (lf 1974501) (lf 8855401031261475225664) (lf 1974501) (lf 1974501))) (node (node (lf 118209782161559) (lf 83568923705351) (lf 936833390794637338) (lf 118209782161559)) (node (lf 11216124826914795126800) (lf 1117024658043895920) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 1695823) (lf 1008900880974168108) (lf 1695823) (lf 1695823)) (node (lf 16175194321) (lf 1080987063388209228) (lf 16175194321) (lf 16175194321))) (node (node (lf 14966595743) (lf 1053936877918584843) (lf 101166478983210) (lf 14966595743)) (node (lf 7010591510958326464662) (lf 8265042148516679974936) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 65426780905495) (lf 1053941275965472820) (lf 65426780905495) (lf 65426780905495)) (node (lf 3514795) (lf 6124994647185017716744) (lf 3514795) (lf 3514795)))) (node (node (node (lf 79791760533807327459983364) (lf 3408193) (lf 828744804203675660) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 1116994971229945914) (lf 125906229502117) (lf 125906229502117)) (node (lf 175926223028256) (lf 7896044218846057807900) (lf 175926223028256) (lf 175926223028256)) (node (lf 15772475619) (lf 8265042167208377647162) (lf 15772475619) (lf 15772475619))) (node (node (lf 10805715085) (lf 3309935) (lf 7453250300183650320406) (lf 10805715085)) (node (lf 1351106279510409228) (lf 1008923970718318603) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 8486466154191170060422) (lf 8412526040109193527340) (lf 8486466154191170060422) (lf 8486466154191170060422)) (node (lf 131407546245291) (lf 9150639008433912496192) (lf 131407546245291) (lf 131407546245291))) (node (node (lf 1261056276323049480) (lf 810733698323546123) (lf 7674737335355692335136) (lf 1261056276323049480)) (node (lf 16174686353) (lf 9150287705672744402968) (lf 16174686353) (lf 16174686353)) (node (lf 14966972619) (lf 7084369478396991160372) (lf 14966972619) (lf 14966972619)) (node (lf 2023603) (lf 1080981565830021206) (lf 2023603) (lf 2023603))) (node (node (lf 53330676293661) (lf 963869285364187188) (lf 936845485422542896) (lf 53330676293661)) (node (lf 136902151184565) (lf 8412679151501408124952) (lf 136902151184565) (lf 136902151184565)) (node (lf 53332287348809) (lf 8633913996089433210934) (lf 53332287348809) (lf 53332287348809)) (node (lf 3211535) (lf 6125039683181291503624) (lf 3211535) (lf 3211535))))) (node (node (node (node (lf 1204357) (lf 3244321) (lf 6494019600652427411464) (lf 1204357)) (node (lf 123708011454617) (lf 864791193073483830) (lf 891817185730150462) (lf 123708011454617)) (node (lf 105015911211163) (lf 8855473066865280729112) (lf 105015911211163) (lf 105015911211163)) (node (lf 745501) (lf 9150485880549023481910) (lf 745501) (lf 745501))) (node (node (lf 80999653353768227677749252) (lf 3244363) (lf 828755799320117260) (lf 80999653353768227677749252)) (node (lf 1368229) (lf 963880280748900424) (lf 1368229) (lf 1368229)) (node (lf 5033746499) (lf 8265042150715703230492) (lf 5033746499) (lf 5033746499)) (node (lf 1892455) (lf 1080966172667232314) (lf 1892455) (lf 1892455))) (node (node (lf 14161207443) (lf 3187075) (lf 891795195497594902) (lf 14161207443)) (node (lf 3288719403) (lf 131950455947354) (lf 3288719403) (lf 3288719403)) (node (lf 14027399367) (lf 864785691555921964) (lf 14027399367) (lf 14027399367)) (node (lf 62129856897103) (lf 1080973869248626760) (lf 62129856897103) (lf 62129856897103))) (node (node (lf 1286173) (lf 1035913685262712860) (lf 891802892078989348) (lf 1286173)) (node (lf 12550824099) (lf 8264952076524132401176) (lf 12550824099) (lf 12550824099)) (node (lf 132506252353743) (lf 864790090541957172) (lf 132506252353743) (lf 132506252353743)) (node (lf 16577650871) (lf 1035953265466703962) (lf 16577650871) (lf 16577650871)))) (node (node (node (lf 2483101701) (lf 3375405) (lf 101164197281800) (lf 2483101701)) (node (lf 12013838499) (lf 1035927976698888199) (lf 1071971067906162768) (lf 12013838499)) (node (lf 12684992669) (lf 9150359765465805717532) (lf 12684992669) (lf 12684992669)) (node (lf 1008928926440472734) (lf 1026920777310224438) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 81605370723245044590002182) (lf 3391835) (lf 7453367388276404027404) (lf 81605370723245044590002182)) (node (lf 58827831894059) (lf 117656804573260) (lf 58827831894059) (lf 58827831894059)) (node (lf 11953832472922519257092) (lf 8486466129995403804700) (lf 11953832472922519257092) (lf 11953832472922519257092)) (node (lf 131407143297191) (lf 105559156686912) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 30238247673875) (lf 819738698689216523) (lf 6494019610548032061466) (lf 30238247673875)) (node (lf 12819226791) (lf 1035953267681312868) (lf 12819226791) (lf 12819226791)) (node (lf 128656485138570) (lf 1026915279751970860) (lf 128656485138570) (lf 128656485138570)) (node (lf 16040911055) (lf 1053959967663112268) (lf 16040911055) (lf 16040911055))) (node (node (lf 2214846487) (lf 94567328743468) (lf 999900283486847014) (lf 2214846487)) (node (lf 30239992635415) (lf 8633913979596758794264) (lf 30239992635415) (lf 30239992635415)) (node (lf 1728659) (lf 1035926877187440692) (lf 1728659) (lf 1728659)) (node (lf 16510599358) (lf 8855491124144743727206) (lf 16510599358) (lf 16510599358)))) (node (node (node (lf 73735) (lf 3408183) (lf 8191246156226359771144) (lf 73735)) (node (lf 10773348927598900822020) (lf 963872580610506763) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 12953575583) (lf 819740899189112860) (lf 12953575583) (lf 12953575583)) (node (lf 1859683) (lf 9150639002936354357302) (lf 1859683) (lf 1859683))) (node (node (lf 1187857) (lf 3539301) (lf 720658409657204758) (lf 1187857)) (node (lf 8633859947400709554314) (lf 128652189450316) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 98530627489893313900199942) (lf 8634103132980131954716) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 1974473) (lf 1035933474257322048) (lf 1974473) (lf 1974473))) (node (node (lf 7895918115861830975622) (lf 1008889888743620632) (lf 747685504979615776) (lf 7895918115861830975622)) (node (lf 132503030849709) (lf 6715317487938654404632) (lf 132503030849709) (lf 132503030849709)) (node (lf 7449747535) (lf 1080958476085837868) (lf 7449747535) (lf 7449747535)) (node (lf 132507057660081) (lf 1080989262411497548) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 12819095703) (lf 819754091852234759) (lf 891806190613872682) (lf 12819095703)) (node (lf 9076653869361651826838) (lf 8855337958876459368472) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 103367511432038939215052822) (lf 8486511179185817124916) (lf 103367511432038939215052822) (lf 103367511432038939215052822)) (node (lf 3211529) (lf 7231799291609604079624) (lf 3211529) (lf 3211529)))) (node (node (node (lf 10268844169) (lf 3547567) (lf 675616915825278988) (lf 10268844169)) (node (lf 1368103) (lf 105562176585792) (lf 1368103) (lf 1368103)) (node (lf 106115691421873) (lf 8486340029205837201436) (lf 106115691421873) (lf 106115691421873)) (node (lf 15772442787) (lf 9150485882748046737466) (lf 15772442787) (lf 15772442787))) (node (node (lf 11879456905) (lf 3457393) (lf 882806692101259286) (lf 11879456905)) (node (lf 103915460059301) (lf 1035945571368353878) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535120453701) (lf 7084369473998944649260) (lf 44535120453701) (lf 44535120453701)) (node (lf 1071986469458690250) (lf 1026930672914759752) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 101715631349911) (lf 837755296490422283) (lf 1071944679627096096) (lf 101715631349911)) (node (lf 3691421747) (lf 7379472332187444281368) (lf 3691421747) (lf 3691421747)) (node (lf 16040845519) (lf 819754094268170292) (lf 16040845519) (lf 16040845519)) (node (lf 135255098540210) (lf 8634085150467459645526) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 87046200935750735069642768) (lf 98962086723595) (lf 891820490707484740) (lf 87046200935750735069642768)) (node (lf 16711688377) (lf 9150548914451132366872) (lf 16711688377) (lf 16711688377)) (node (lf 48934106505241) (lf 7896071254737473241142) (lf 48934106505241) (lf 48934106505241)) (node (lf 3326223) (lf 7231844327605877866504) (lf 3326223) (lf 3326223)))))))
set_option maxRecDepth 524288 in
private def p38235 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2334438444f865a018c0e3844f105e4bda436c451105f20bc487886ca7571fa4408c91f10214ea604580e505de010c04f53a783a60372938c4ed0be1499604b92648ff7013c938428780c60a1a05fc7fb017d4e9608393a38ae203729d0c36101b94e7e3a38596a73b22243ee539b920621fc43e847aa733204c445539787de0f629cac0c70b551fde05f87f7113b248444e5393812e0ccc06e437186e20372993c0bf264e05322a0c0990a814e46286859480f701ec9c7d34d04054e260e3808d271114f604c85770a794e362398c84a7170f040095389821a0f049a5537fa6fe15029c3c03d01454e0e2ac805f093e4e0a9c2c05f2707141c2705381914a165a9bfc02b01b91ffe3ff80be8feb02fc3fa891f0fba01e29bec05f02d205329b5c64726d54dee3f088a8a6f31fd405f52fba5f60a1a9b8d371017d241e49189070ee14cc602f9330889f102422753778fc221329bac0e926e7017c03d5331807e01d2983c16901d20c84009483380be4bca404c6470b31004e02f8809119a20cc1428013000e4c1a404c05f0fca202499853718ff621be47a886ea61702fc9858202a61f006405f930f0f914c4604b9310910b243c442536f82264d42449c87311254db63fb80bea4f302fc93c8594a6d702fc2cc9279a4f21fd29b4d2d708f54d9e9a681fca6cb1f843f65363821a052a161c08f0585219e4918866907b23d441e5361843e197296bc91510f11f3e3e788ae917f248c45f4865a5ae219248ac91712291ff63fe80bea6bf0e041d4535d87d212329adc4750fb71f6c432429985320f629acd2e1074d4d5e10c8490a6ab0e041d3532181ee4c829a9c57301b923fe06280cb11fd4d4603481df079a05729a4c381269120de48f8836a69f243c417534d903e1f8648787e0a697018405f932702a14d261d392d508194d1e4928864a68b0e9c9a1d2e10f494d0641c932d06ad4a6e025929aa67f4b8c3d247eb92421faa97ad2f506ad02be04980aea6031dc498088d4a67b12d42e35335811e018c11b9335058a20b499dc92110714ce610c8494a64b024c02980af81f602ba415c0990a791f4604c856d0a791f3e05f87d10ffd1f1e41588330f8e1f3c3ee889126491fe63fc80bea64b4c9403c488d921e223299bc833119a224299ac237050d4cce24f85d509cd4cc603a800502954cbe04f83550fd64cb6490884aa65702642b680dca6534c9c05f4805921e2012993c805121e1fe2428c7cf10a14c9600484e0a647024c0575321812606cc47f4801923e200298fc061007e03a40b492f380ea02fc97987dca63b23d440a531b8a32133a98cc09301594c0e981882aa62f07140a55315867e0f72989c91f1055204e4908812a62308f41724889923e2222987c9210fed4c3640d81fea6174bcc40d4199812a0662984c11302b9201e40388f510614c1e0a58075260b2004981c91f0fb94c064928904a5f3025c97c52ff8f9e20ca97ec2190cb523a649188e8a5f720cc05f87cf0ff94be619d82e0833b02540ce52f7846e0a120cec11b03394bd605f884925e7247c3fa48ff80a202aa3eac7d511fd4bc604a819ca5df15ec32a52ed8e661ef2431c79f07d6055c1cd83da8fb31f6443152d5a5aa2192975c07f03094ba60ab83dca59b4b3443252e787024b963d392e387524b864898855924621523e9c9150fa621e423a52df92221e9a96ec34708e94b6e3c484d90bb121d694680388fb71f6c43a52d983f611da96bc7db10ea11da42ec92510b9215e42b84770fa621e296ac92510a54b4e1bf83a8a5a3051c1e24d639ac6188469f490992121dc2967c78f0f79203e31b92c28faf1f5c40752cd924a2442965c2190cb922c649288b0a5931094213839f05bd4b1e40c92c5922e215a961c37906ca0372960c033006a1a0295fc249067a0b7a95ec1470bb54aee19d82dca5730d4c0fc847aa56f0ce416f48cf897e0064440891f0f8916c648a8917119d169e2d380c90b61430686082ef23e14ad62128429012e08f419d82de85ff08f417f82dca567115421245f3895217ca958c0990aea12a42a052af87ea4ab621a83b8a55705e4954c11302754a9e2188428a54b1e5c2f852a38af607842f3863ea54310dc3d8529f819203641125291a50a4a442f8529d80da13d43cd84f2a537019c07e8181010d4a6647a8806a52f13d494ac6ad0d6a1dfa949c42f07260ee2948c79725094a3e06780d500714a3611f82410efd4a2e036857509e54a262bf80dca50f15c4942c1d70c7d231e48f88c6845b030c0688228844f08b40628226a5071e3c3d652818ca615c42d7527f81ae08a293ec48902060dea93dc595111249e648f88a4a4ef1e3c3ca86e28be702642ba853a8bdb17cc3ba85eca4eb17bc2f6879b24e549be04c84a324dd49ce2b7806d0a32128427a527180ce04042938086a4df15b429d427b8ade1484279426984f609a401c526d8f0e181c3d3526b887e1ec2934c4390f61499e37b9265867a0b82931c24305b9498629886eca4bf1e94344925d9226235e49188d6a4b71df43ba83ef05260f7292cc59b0b46037292bc7850c021e9a92ac3f30f59494e0918196a4a31e1c3d3524f8b7a16fc01c524d86a21d3a925c387088a102a924c24306720a5a923d2471c22180c71952478bf217f470a524586a20bc2921c58b0b1e3d62920c4d90a25) (ReplayFast.packedGroup 6 0xe9aa4bc393085152563cf83daa927168432e5491886a1ec241fc8e1107d523e43492c526bd523616a92a6a91719c437f54898432123aa43c79f02ae17ba2d8c5b10f4d52161ba8494a907220c453548192261e9aa3dd47b075151fe25a8686a8fb19d43398038a8f71da43d343718122023c376435f86be0dc2a3cc4310f6151dea36865aa8eb1cdc39a80dd28da51ce2d2865aa8e31cdc06e546fa5ae11daa36c217040e037258bc35105e52b6e58b8adaa8d70d0c3a14b178c3a2c5aa34c84705e9519e2218476a8cb0b54380546385aa108aa30c3810821517e11e82dea8bb02440479454a8b72454475545986ce1232a2bc5710b4a0372a2ac6630ddd514e3cb87c29123018c448888d25fe1fe40078286a8a302442b288d2a89f024c07b80dca89b03eca25c05526314fce08293f2a8931fac445544789c24e7403c544583ae04149d154438cee1bfaa20c0410a061384a1fd39d00ed47b68f891f50a1e47b28f8c5030a1247c2a1ec5730e8550ee0ec811b03294f9e04f93e703fd50e60be815ca86f0454a1ac1d103520652a19c4a10bce4f82a18c0e7008a153c05153e38e164f8a9a0c2e904664d02a17c055264550b60e9848504554ece33f93b2a8571a043bf54298f321eea256c4ad09561dfaa13c43d07714d8e1e09363100e0a12244c4890f6150962b784f4a84716ec2e353fb83664fea23fc47f0f6150861869322a83f1cd43dd541d80da0372981c23126624c0c142541b87220ee227dc57b09f5506628d84f4a82f1574469541580d2077c06e541380a24c8aa08c6530455503e3cb86330f7d503601e850d0a9e502e03b9409a6ca0282a03c17d027550160f0815ca8071d842d654018e761eea412c82504b54ffe38493fd8e5a1c0a9fdc17904454e9e03493a6a7f31d7c3d853f781c200f403a53f581b616a29f9c65304514fc60f1846ea7df0cd40f193a4a513078c94453ed8c9e16529f5c49909bd4fa60898164a76f077c03493b6a7cf1fac40e53e587aa0f443bf528986864a229f1c6710e094d369a681fea7c315ec27953df8702102a9eec54f01414f6e2b784f2a7b30e9c42a887708e94f5e32781fea7ab15bc2d453d38eb61ec29e8c037099d4c36469930ca703234c9c053cf806609f29e1d3c308dd4f3611b9313106e0a1416483bb080e11ba9e5d28d04f94f263f08078a78f15f425084f4a66b03ac2889334a78b1f3442953c386861eea999c3cd26654f0624c84e0a77f036c23753bd8e1a0c4a18ac11302b90c4618a87af06214d0618f934105894eee4528594a723128426753898fb21dc29c3c05101654e163868316a6fb129c252877ea6f30724469533780ea4c1498b53358e8e157c2cb5333a6a2058c08e842908de0d0c997c797263f18cc3dd530790ba214a97dc3211243039402182ef12414a5e08285a8924b0f7c0af40ad80a202b21efc79f07b10f5e1eb877707bd248e99b84e080f7017c03d492181164cba48fc06325f5245e03692968f8f01943e3490f837e4c7a486c0ed272120262ae880892170cb49c449098ac64cca482c1bf26f924060df930691ef156c9c248f581164e1a478c327266901e602f807880eb017c03a407780be01da0c5c08d03150a1603182848147022c05142c5811e0b120c6c08d0319063e046818e89c7019427144e180ca138204fc08b013d14d6048853489bf019426f44e780ca139a272c06509c90a26031828882a301840a8414d80c205320a7c061029d052e030814a8a6702442994537812214da050c08b0141029604580a48593023c1644539812214e2163c08f058d23b648b890890c3245c43048d9922e2362450c9231141210649188408f97243c3e548b9921e22e2414c90f1051234e48f93788f8b247c3e2489b923e23c243fc91f113521f643f887c90b721fc42d484790fe211a468c8d311a122d646988b49147234c451489991a62262473c90111d9239648088e4912f240444b48db9202236a3e6c9250f99238649288e6917b2494470487390e622f2457c873115d221e4398886919b233447b48cb91ea232a45dc8f51175208647a88208f9324843e448839242220a413c921104d1dc64868770918b242c3b847cd920a1dc2313c8c50c4d00663e680188f971f2c00c47c98f9200623e2c7c500314d9e074805f26cd4c5e0868061262d4ee63c887aca57f025c95f52b7812e4ada95dc09725750bfe04b82fe84f701b413d5281820a4a0229dc0990a7502ce04980b28a7f026429f429780d60a5a172c09705c90b7604b82dc85bf025c16f42e1812e0b82931c09724c50b8e04b82e2a4cf025c93344f580da13d20aec06902b9058e034816282cb01a40b2408780ce021a055c093015502c604980b082c301a40b0415f80d2057a929c09524a5065e04a8196832b02540ca419b812a066a27bc06d09ed13e603684f889e701b4279536f82fa4dba945c4a9251549260359248815b06cc05653b786864d4a9dac16f03fd05fe03481d302fe05729b3d36700e94c260e9806902f24c2203dc64f0a2201ea9d9c67d00710d1639e8344a7630bd49d7c859108b240442253ad80a24c629b8c43706254cb619180ef08e60d5241cd32d10714d8e0e3806307824d8a943c653250d02b604980f701594bde34c84ce907b4dc422844fb80da13ea40ac83d102921c608285aa905f)) (q (ReplayFast.packedGroup 6 0x21541d54a05940a2602534c093012e1c4c13b8318940b024c04b8367134f09ac1884981934e2814534908929f62602502c61b14c9269e09e9283167a4224502813d13ba269c049809515d602748458b2a967b28149368b3ca117061c84552ed8f2a4bb29a4c4430f794b46177909ea4e321a4206507d8b161d2283cd27120fa150c83c52718a8e152c88a526d8f1e04f43d651d9828e442250ac7570b5d281650a8a05214246928e8c5bb0c661e5c2f751a5932618744c5518f843e12528c3c0850309460638493fc940b42245028a34a1571c3c3d84a058f0e422409b8a05166b4d0c9af4a15812602543118b35142a542c31190aaa26709549aa4a15942a42ae30d8992942b04dc30d895b140249b44f3c91313cb21549af413d87fe285409e89e713ca271ca8c90890c36272a4f2c36713c94286312861f158d279621b8093012e0c5c188870d0e262792507c5b32679279612683f513ca1e9448988d710aa4d545079511141527963b2878713ca28f49aa909b8d12425e46d885893cf0ffc4f38a14943b10dc049809706de544a09ec3ff142a04f44f3c9e71439422621c8093012a44ca841c79b24e1279e016801d07fa0fd409d89e706fe251421c9505043229a4971926c948b21541d4413d87fe285409e95190872541410c8a45146a2cd630d8a30948b0ff41fa84392a0a122c2418219148a024c04b8b3521060a9484482ef20e60f0484d5089a1ea0f048d250838126025c8e882ef21412d662b28b498e4e23343fe4b3587fa0fd421c95050916120c10c8a45012e2cd41528b48966b2cd45ac885b26aa18844fa4b59923a49b43108950966b026404b82e7003a00bc13e93e3053610e4a8282190906420c5664a4585ce0264049801d012e00bc15e8b35081242ac5229096966b0af41738099003a025c017908916b2291613e93e3148a283c4b48b3526aa4b84936513f805a007409d508da58a4d52842d06f210a0f0484650ab85da0ba48555135922621549aa50898126025417682e92111425e84b82eb231d44ce10c81b8a107026404b8a35161a420c59a4b49a30e438c1e0918094f31e349684a1594f228545a489a7030e2caa841c2bd0a62476487b83c123512d2621c950504322cf659e861b1655293633182bd0a621bba50ac093012a546c4d3843907ea2854526951f13ba547404c8093012e02545ac825516924f8c5aa82bd210e0bbc89f4b598126025c04a908322660bac89a4a4d87ea285421c8a4d070e026400e8097005e0934154934926aa110c4298491268e08642088b5913ba09f415e93e316a92d6621c8093012e0c5c3888b591655547e21c8093012e0254188951d891606e2a8dc19f2a3300b400e950d87fa0fd409d413d827a543401680cb02ba05940be95188d571aac3bf5519a772545e4d3861f1655542621d9508a2ab1f543a44b5996b22cf406780c101320254a8a8b5515d616b4298858d22a9545638692a0aa271c4418b47d9878a1f643d253fd8132025c9fe55118cc61a22a84c26b063126663c38998aa07087ca804999878a1e9c3ecc7d9123904f6065802d02ca5434a81815d027a4c24a8884432a02542430f8998aa1328c4a8481311401544601680cb02ca5434a888993281e188c5865511805a032c0b2950d0c3e503c4ccc61b1331543e01e807726ca23d2a86c02d019604b40ae550b887208440dc55098f0e0e1c1d49307a60e0f12a83c093012a084c0dc5505812602540dc5503805a032c0ae94fb025a2602a54c437295154063198658a9ff1324a1154fd8e5a1d8aa7dc61f14c953e648e87a4a9ef091c124877ea9eb1dfc1248428a9e702bc21f9318a9e3018c11887c4a8331284a0c54ef821a4c9aa76c0910ac6234a7e1c0e501de3f0aa75c23104b553a60b6814ea9cf076c20f8194a9cb040c0eb80dca9c715f427c54e18ade16aaa6fc23d05b945968b291e323f6075419a848508dd05fe0bf81d5044604dc20254dd8d1a536e92e87a4a9ab01a4a6a54d98cc61a2aa0ed4c901ba025421453b7a8b61baa999c74b0a6f1f5448c42c9a8de49420bfc1d5044608ac3c885370f5a10cc9db817f0efa107499982c882ff4edc3c8853703aa08ac11184330f5a10a404a819302fe5072a6bc5bb0be150fea1f84dea9a714ec383541d88ce18cc3dd86550bda15cca0e53b783aa08ac3c880970c661eec32a93b729a6535603685eca9a71e440ea822b299218cc2f694d18afa1eeaa67c03d0a8e0282a66c6170a6546ae19291aaa99714442869116a63f18cc2f7453783aa11bc98f80c704550b262f785f10af61b8436884f5031712842e34189838a04340c5400b8aca1b9c19580e70a8e02843f4883710fe14d429b800b002e51440c482c8a993025c19d80dca98f048420e92f0a98b1f243ef532780c24c9aa61c05b00714c7e2378343263d530633c94bf8f3a1dfa41cc31f06aa20e416154bd863e08cc17482c4a977076408d8164a94715ec27c45758aea528a994c1bf2652053aa5cc1db083e0cec23754b7883e4aeaa5ac4430576108aa59c30d01f24c8aa58d2c510f152bea578494a943087ca5054afa7de1972a56c6610d1152ae45e88d4a9530d9c24a54a784d60ee217fc33d05fd529638487b0a94712a427a54a18cba196424a93ef091d527e3ba85c6a93b1a1c46c88eaa937210447d549990b6) (q (ReplayFast.packedGroup 6 0xcb49c5523f80d6472c03491250642240491f8286a24f24c42849555081213f406a80c300d6572489385af23960abc8d0803f04620acc8fb80eb0642572c03a93030fba48fc9898286ab9701ac8e5832100d2449406880c302ce05a48be82250456067c0d984711242431aae4c931124e1b345a784d92b8f4ca458355bfa45628549164931924e24c4ac7c6030c0a25c40968623134924c6aaa95c7081213f449380d5018601b40359231239216bc50a8761247247d419795c9169e0abc36b919f126245e40c1958f27a524c601f806d00d6472449880eb065e01a488f80d301a205a40df8901121e25c49c5807507761c8c1fe83f9243e1f745a993cd2b7e11bc16a91deab9301b403591c924621d848fa80eb00d2447c06980d10f52244c48c891b10aa225c46885130ca201040b481bf1202188c9c583bb077e4f4c9b3921f07520ecc238846f086625d2ae3c40909fa249c06a80c300da571c91886cd0b5d571e30185f72b8b2c1cac9c79b2b25570e42a83acaaab102427e80d50186570c036840909fa035406185092aa9570e2d49212927724ec9af8940ab83140c90155b789fa562aad3c1b7015555562d49208881301b403384092aaa40e4288920aaaab55542868511081216242c784fd00da489c015801b15c255fe36b84ce8bb31dbc3b485d8aaab1024493806d00ce555430186050c9e25c40c19000aaab1024033806d20b924a6241822a921708c4abf44098b1e10242c48ae08fef00ac00d870f099d16463fb8532881313fc283850500ce102482a4585838a53ba204c4fd2b6e141c28285850b22163c2c1892701a60344035806900ce00a4ad38fe7203640fc3d8959b1252561caaa8ff3011a07145a4872d0e661ee4172904b204e242c20484d914d92d26035806720360174836959d065e2d22494c3b300d6019c80d80691fce009c00d95c10276059c0c190051252412c3dc82b30ec524a622183c112524bb426c8a40ab3701ac033901b00d23f9c3cc87b30f2a1edcace959b20954ca63cb9592925301741e0832d12524ca2ae0c3b3087204b420255bf93b6284c12a8b46ab7b198434355bb93ce1ea2adcc2550d1956de015801b2b6b1a5426755b3ab5640e2a23c017000e511a441c04100ee130626088830fbd56c621b836f092956be36e8b02ab5b050c09f930eab57141c28691feab531f7444484dea8935124050559b8782290253ec7132541287e38987b0924f401cacd892714fa569c94183ff07e2287aad3c06d00ce41ac2839236943f0344061822b00d2019c36886dd2b4a565cad38fe7200a287c0a383c12096568c3dc959d15f9569e03680690a0e447c0b49178ab4b25742c7896a94fb1b84803959b01a2030c034894b25060ffc1f8822b14fa288486f81470f1e564c54e559ba00e1b84acd87912b294f661bf93d8a8831264a2055a38f22564aad0c06d00d6019c28285112031567e9e283a6924f4a0c2018926a117422ca56559d80da019c83686a320b948fe0368069224a48c41e086a324421ee491f49278f1e413494180d501a2030c036806b00d2019c11586e105660abc36886dd0b5e566c8329125239648c48d0917d23ee05a453e8321124e259426b890eab37564caca5599a1ce404c0b49158ab2f01ac0348067203643c40b4915eab2b5654acb8af50c0a2a72acbc5fb0bfe2aa2acac95d129617dc4a9559380da01a4a6b5591910612fa826c3ff2505401e20192829fd301b4034806720d63fa42e8905e880301a40338fe908020fb44a98a2902d641342419006a24f01a403685ed01aa030c2d7923d224e48cc28485d11539201e81f816b1fb50546144880702a1563e06880c32b1b08ac21c8224ab17035406185a8a09b01a40338fe90782413250fca3303f6287a53ecaa9129607ec53e558988aa10b4248558780d601a4232839907c15616035806907220f728b4c06900ce441481e816922d1285606a80c31429560e035806908b60f5aac0c7e3111e141c26f800900ed55fe190891e8f8f1f1c143557d8ef21df4125557b85ca0b7c1cc957988621092abbc4990a02137aabac32f050d4f262ca93c91151012602480f5010d55ce2ac85432ae314cc25f8885113d55be94784f4aadb15f427a556b8cee1c1aab4c4a30a75559e3cc87bcaacb0c9407287f8aac710cc3d8418f8c2e063aab0c1cf06621142aafc061039a1ff2258c4b10efd55760bc815eaab706b40cc555983f6555ea3787a8aaab06bc0cc55538df21dfaaa8c0dd28da03ecaa7c43f2a9b06e408a92f0aa9355243c091d08df315e437c954b896215028e8c633265e503ca8091d10caa4c241e885bb0bd6171c93986b90efd55263c28f770f0a18747a0554791c2214aaa2c02b0036524c267554380d2057c01680dcaa83244ca9fc8d70d0d54f633186691eb554ee3a892ceaa7310b43d855378e6654d63ca87baaa6716eca98c79f0efd54be3c983f10f5954b63b683aaaa57198c34355298f3e17baa93c79908b61efaa92c4bb0d0d548ea9188db0d121d943b69344aa47216448c952187561da43d253578f5e4d5aa8fc1d52991504e3d7941303710bfe33893e305fe1bfaa8ec79f0bd55276331949d0dd1546e38c86690dd1546602a80b2aa1740548da8503236d53ee8d391b90dce4702a4cc8d911f94ff6331926d8d12422ea4c88de967b) (ReplayFast.packedGroup 6 0x3f0c32c4ac98d8647c2244c4fd01aa030c2d78af50e8a180cad78b0686171ec4243865885f7097c5a482fb0566105a183c64520050bee3d783470c5213f406a80d301a2030c036806b00d2453ca2887610b5e19640f381b5091249f411182fb08620c1c1858167286e2b2488091b723264754859914b007e08c419380e1266e4d8c1dd9164959301ac03485670a12441c8de90b923ae45340e685d50116038456454518c5213f406a80c31f8619642d451f18d462bf28a7c2b30c52535427e80d501a6030c036806900ce40e47ed85d50ec216bc32c81b524fa2634218943714ba2bbc0c38fee969313f403680670566105c8a79039207e14045a49036a29f105c27e806d229e482c2878b4923fd453e20b84fd0a0614249028b49a4461ec220bc06d1692105c28485d78a0e484a20bd20b0813144490444018c5253540348067200a41947f386470baa2bd212fc5d70802097c28385090812105c1599212882f13f4281850901a6030c0348067004e006c20b92230f62514415981850ec2445c1bd8439086a04ea88bc027003610ec21f813a882f0acc90244098802097c28485070bae102420b92131f86197220bc5d70802097c20485090a06034c068806b00d2514432c958f22ea481488b91c523e203a40b481bf12020c849c583bb243611f423787b9082e1054916914f23ba15a4351808d046e247aa28c6531f8648529e6c01b00520edc13e531384aa0eb4917d0970d191026204917189fa225606a80c32aa9102628485030a0e13f4015801b262648aa12fc5d7080213f4036802b0036097c204850f0a224894abf9208881301b427e802b0036482c918850d2afe489a12fc40100d201b48b8911f0bae5684329917902d203a4905840904be489c020807500d201b488f865322f206fc0b480e900d6472406a805d00561f743f1882104060acc8fa832108e6487c3dc923928a214ec917425f80d201b48b8911f0bae1004ad0865322f201ac8e4920b0b0612d41578513233e225446b88550566097c8fa5171880213f4036850f22e2561c8ff522381aa030c3fb85aaa2e3100428785d72b42194cad395b52b7e551407587570ca6035406980d100da01ac034802b22e244448e1922902d224041e0832129de4f4c1dd9219217a11bc01e841500ea14ec8ed87dd24461b9c9e655bf80da01ac034954522e244448e1890107824f4c23e9218ab6b1d8403691ed2a8b1b5caa255a7818613f406a85aa952f2d5c1a88a96ab4313f406a80c300da48dc9068511246619647e195548803175c27e806d00ce10045a495a720ba416c28595a1209d569e5a4806709fa00ac00d95a720ca13fcabf9054ab4f2d2403384fd0a0a140482995a18056006cabfc65d1f864c4eada87b09f87060c013801b076606d409d4b4980da019c81c903f0a0a40f2200c5d7080201b403480670ca62d2481c8fdb207e3fec0c2863326252d262eb840108122d2406184fd01aa16ac03680671f86561ca778fcd0a023f2a7e1cb49018613f406a85ab00da01ac033802b00363f0c80c85012afe405a7e1cb49018613f406a85ab2b1e3f0a425c8271095561e06195869fe30bbc97a4fc38ca601b403387610eae3f0c7f8904f0d4641627f8c06d00ce14047f8902e9f87194c03680670ec21d5c7e1902d2b3714048174fc38136022c036806900ce01741908fc31fe2413c7ef8fff20b217440b581bf0ad24c9c468801509cd3fc6033809b1f8601b40348501008a3f84800816b037e3fc49f382ef055e40427f8c0d100da019c0cf81a11fe2494c2e34b49818613f406a85ab0e8a194c036806900ce41747f39005037e53bc7e7808b01c61d5c83685691691563e06184fd2b0f03542d5802b003655faa77c0c3003653cc057923f8e221ec28b9c0c30036569a80ec7871fd34d0c9694ac9864e53ba200c0672082019c036905f20d614148338fe929aa01ac80e84fd01aa034406186590306254c3048b070802088c0da955492631e64ac34927a2e2141c8b945d7ab4210244938b3b00da01ac2eb85070a12563cadf8b332b262bd43c287a31226246446b87d5247e1e5436087170e661d2459b45d7ab4210244938b3b00d2019cae7906b1fce24c4adf8b332b262bd42eb959b0f4612d4036806b1226246446b8897247e145c3608733159156fe26c95ccab1f140c28384fd01aa030c035922b238a56fcac785ae95932cdc2c58ac8ab43568406a80d100da573c91b85c70b7618faad0c409124e568459d52fb81a2030c0368183044a08ac0cf81b308e24bec86255cf8812249cae78b3aaba7244cae8c85525a5568627e80d5018616a4015801b099e574456451c780da01ac8e495a1238d46768cf85112339574603686d7166e162c91895cf8bfa57369948af4ab1f1a8c3668b32aaab4f4c2d553678f9a2442989c16b0ba2254a91fc4b50cbe1a3c3438b2c91a3223c44692990ff200340a644098c82234449384092b1e13f4033958b20c9449e3bc87730be1415e44c891a9263035406880670b8e16ec31f906b0a02415a468d555081213f44988509224e1ea448d891d11a221f43288623055e035406185a9247d097e1188321007e03a40b4890100ea0efc3ee87df07524c4c413825f2b7a0a1a91fc0e900d601a489291cb247a46840b481bf007e08c403a93670fba4c4c91f84752b93)))) (q (q (ReplayFast.packedGroup 6 0x1f4e3e987a4acdb0e6421554dba9b654aab1fd63f105559ae30d8ccca9030dfc4839480ac8f0a4cb23566980660b7ab32c4d90bfa5992a2dd45b0dd15996b3287a6accf22f4488566592322394352546783ce519ab31c2552cc319843c1925eacbf0dfc3c587cca5bb110c96e565d86ea123284bd0970759596e3ce83dcacb3035c111565784aa4d669ac9250acab1e6c27685eaaca70a4c9cb56518f1e1eeab27c7830f49593610f8658ac970954b0844b1895e12c2b24c57901b9591e3ce95a0ac8b02747b0564380a64c62b20c347062558fe2b68654ac7b03ec98c563b8ada15e43b156398eee4acab1bc4652c6b1e643df56338b421952b18c26f0625579625195e4ab6b56d43df562f80262aa29acc37f26b158b63ab87baab1f563c2f6562b8f2e1dfab14d35f07520dfc6fa56278f361b02af6c4372bd958963d4891310aa4d7c1d4837f1bed588eae187a6ac431db4377561f825200e2970d2e10f515876b0e8f230c123032b0ec6030c0e2f62b0dc1f716e558661f483d6ac2f23ac46c952aac2b045409d42c9888a0b22b09c01315752ad60098ab4ac230dfc1d5560f8b8200e29b4d3690f4d583647088f8ac171e1c3d2560588ca5812b04c10503710d7e1af8762ac0f160c3a451658cd21e0c8b256058f321f0ab00c579067a5802b01c7950d81580617280370a8153be3c194ef2a3557fe0ec811b032d57f608285ae90af215c96955e98f1657a2afdd2c507593ffe7ff847aab87570c48955f980720e84afbc5c30efd57d696994b108f54e060799380a5af4b5c3d255f3a7d20612a30c0d704554b56a3092d526a957c626c86a4abdf23b447586eeabdb0d9c18d55ebaba6494213cc2790d3957a647688eaabcf0dbc3b155e584de1a72af1c867249527ae00989eaa58f4b1c1d655e18026261219cc24306720b92aefc78f0f7d4f2607693c8aab3181caac53e781c64f9a03dc0ed00f556060769580aae7126cab95565811655929dac0e9276957760f194c6aa831decaa051f18e1a47c2a16c1032859243e021890e85ff1ebc17f418f8392063aaedc2130cb153ae01f94eaa7bb039c9ee540d81ce5032404c0f11011242603289088a67156429955d983ba065aaaec1d32ab947463cb91d0a9e703eca7953f383ae4fcaa10c0fb284123d607088f4a56710b4959555587265552a45c70b291550a60ee942894d310ec53455d783ba494a95fc6fb257d498e19c9262abab186c3108ac4ab4f1c3c3a295a715a5573eadf8a6aab97133c2e355c98d461f1aadfc08d011e5182adbc57f067a0372adac777084556be12a82f4a8d351a44e6870b13ad51a6389870d168123bea2e825528d223baad3d5a70116023c57189bd0e12095456e82f5107e5172ad3c71115c556861cc83d8ab2b160c32e5591a67a1a1aac7d51d2611561e4f9861d13fd55fe22a87bcaaeb116cab35555885e108aaa2c7970f795506212842b08624afaa12c4ad284953bea2d87a6a9071d3c29b87a8a8a303ac3e3417f890605faa23c0fb016150e62bc833d0dfa1d0a3e3d4470f8d3cb67b184bb1e5950a609192f0a7f707740cc53cd8efe4df49c5c67b00714d9e8f191e526c712849ed45338936150c299534d8d6255b299bc1010a56021a97dc21328da18c40af52b784864ada97bc1d301ee4fea93ed42908dd488e21f923ea3ff044c1e59438a3e30b5418951d5904e20b28e3c50b0a9e01142ad8499238e55dcac8888aa38f142c2a7804501ce17ec25f94830b294676046810d038a4c3a8b9c04f0a52021a8b8c7830cc255043d25165a6ce1e928a7c6a32ae942ce3e987a8a0af07342ea814c9fff4b5c3d4482985de08c419089211ffe11c43f68829269e53ac14283a5077610127ffc2ef013d3f9630f89589f870d4423d4b498396572257ac1eb06a924a60df80e912512b267ff900309fe400250ad11722e524b627f8fe492030f04480492982d24d3403a490f85de028a244c9190f51105e15e924a880310cc0cb4307a0ae144a17dc5032409097e3c287a68027097c31494d500d601a403382fb0026105c244890f0ace0c1c81990651fce406c07983210baa24b4157955f20264bfc11882850782412c32a80d1018610040c18928860f243c31494d509fa019c28285cd0caa565457a8183060d243e03680670c525354034905b20ba3f8432185cf0caa2bd2244c4170c52535403680690912243c288911d02da173c4a9840303062c1c32b860315e9243e03691c70c5201a491891f5223e157419082af233a195497d91790c8e24bc4874489882e18a4a6a806b00d2142428391cb224a47dc157848923421954ae5401384be004c5a495b68913159c02e81cd0baa24b4075832111a64c9c3ee800500e9004e564825f0c52535427e80d5018601b403480130b5e28547e185092202173c2444fc38c525354036806b00d2482c88391bd242e175435186cd15f9004e564806d05f613f403580670056006c009920b0a06481497b82b8802701b412f862929aa13f406980d100d601a4033850f0a1247fc8f19101236e488c07581cd02da173c19080132716254c15c83bb23f6061410f869908de1ec421893cc9593097c31494d509fa0354061806d00ce3f0c81c903f0b9a140481b85ab00d6019c80a806d207200ac00d8757099e2b248214fc3ab6e097c5a4c62922e2) (q (ReplayFast.packedGroup 6 0x5ae4bcf97112d953e76b5c96cd1f3a198cbd697ab1f3a198cb5c97a52de25e8cb6457adaf565ae47b797a50f0a5e8c71e574d8f361dfc9c5c67927153e76b5c976d2e9a3e72bd5d6b9026e36eabd4d1711bbd5e9e31487c0ad73186cb5c53cd8f364f32244c4890d115e6e6dc95251b555c5e1f4965cad735ae4bcd9711926254cc2dd879f08665cf4b608249026a171c9be9716ad735e6c21984652d725c42bd2c12d2e215e8e12a959f0b665e7abcdd7a32f365e1431085bb2c56197c711979f84aa0dfc1d3885911b64cf4345579baf465e7c3108d3b04aa5e74096979b2c455e8e09b9724af430d44926864d08f55e3612a837f2f195e7ebb696a4a7630dfc9d8579d8f0a1e1c718579b8bf2181c5f9579984c609c401c579787fa5212a78c84110ed122646d8488904b53c41188824ac2f585cbc1579581e61d1c19292f4a9031e1ca40579385761c5c375525d8f464974a8848c58f1a0dfc46248cbadb20372459c3a91166176a315c0bf119618aabc8c8df11ae21f447d84752ea21d2abc7c61d1e71567e1bf959eae2b10cc0199714af1b1e349e29610a6ff02649bf576dac0a10ccbb687b0af170dfc3c688ecaecf0954bb3578991322372bc3c5430d0d5e163108d3aae8f0d44ba353b184aa4ec2bc1c6630dd557ee12a95fb05e953d6a7a969aaf0309549fe577f86a24e6e9cd874eaefb0d44926975f08e95deea4c874ea5b34b64a58d4b107515de642a880caeef4b3c2bf95de89d718ec27585ecaeeb15dc31f577389d61d0abb8c6211dfd5dbe6a1964b1c555db636e8714aed7237444c8516aed34df4267576786fe422abb2c7150f615d0e3c29742aec718a42ed57618b1e520abafc7d510f5230e06c85a891832304461891511ce1e943b286eaaebb036c19e975baa8a18fc3e05759823e0582babc7950f795d56082822b2ea703642d657518e2e110c967574f8b8258aaba6c61d1eb15d2e2e0877eae930d443a548f9917a23e2b7fc4552dfd20ee2bb85408f9708cc3e5883b05855c0611e9700ae8f07ec23d531d8f2e5baa00cd31d003152fe33794beae8b0d443e953b7a76e1e929d8d3b1074d49d69849274ae8719a438c9664ae83004c4a5573fae1a108ab9ec095005e5a6a480d107237a40fc8f3916b120247f2964d4bb02ca035c964573b8cea099434e573980262a643108aa8adcb15dcb7257378c062e5ab9ac82b0aee15e4b2857338cd21c6437557318f0e1e146be572f8c42370ab96c61b1b555816b0281372e4d5ca6b948b9f0c023722b95c48f05521242b94c6070bf22e6ab93cdbb2e4b188430d8db8ae47109421380972e1935565c785fb1aa95c8604a8097084d5c7e2bf9284ac0b5814219971d8d2a1ec25e9c6070bf2180c5e9571b8b7658aab8cc0c1019608aca82571788665c3401c971583265a6ab88c4332d8a064cb885713ae2618043048f0aae272f5c2fe8bf4ae2310ccb62969d0322057ab87c0c90c7d5c361cf83a100715c2e33a824aad731e64b5c8422ae131e1c3c28dfeadff109c21280970eee5bfab02d6050b8d58e6b1c96eaae0f11542474a97952e276ab82c58f2499581636c9604adf72fec2988be2add3188430d8be4ac0b5a94b02812d2dd216ecb7d85f90c0e18845f156fbabd65bd6310861b1c455816219839908ca1e64211960505be19d4a7b96372d225bd2b02c4650732108c19e96052df6171ab81c35108e95c0619982deadd35ba436c96a4adf716ecb7d56ff88aa4b2421396fd867a1ef2b78c7850f0e38cab74d4232dd2171ab4ec39908ca1e64b4e83e0add35ba4b7a96f0adf71df43ba842503ba5be631f96f78afe1ef2b7ac5bf0efa1dd421984652d8a108c0ee92b707c204b40af56e9add2171ab79c423257e1dfab74d6e92de34074b6556ef98025bb630e8be6add31194b7456eb88aa1efab74c7750f7d5b9e3108f6aadcb128c2a056e3873e19d43bf56e18c0e180c0968bdcadbf0ab434e56dd8c423cdab6dc6211e995b6610a8490adaf1dbc1d456d586fa0e9ab29c79d2ca5455648c858b22a95b4e33a866f2add5b462d985c6ad9f18240968c10ad9b355c30e8d3cad9738f4b64c61d1c4957eeafd8842ad8f110c3e056c58732119421256c385765b061cc8465084556e6adc949924995afe01c839f279922ce42a88b2ad7b128c29f56bb86a209549ec52e1a5c20eb2b5cd2b7272d5adeb5a86210c363d2ab5acf990c3a3d52b35d66b19ad5aceb5796acad63188478156af8c4659aab56cf550c4a335ab55c62318d55aa612a8d5aad4f188430d8f46ad4b5a9430e861b1eb15a967ce86211e9d5a8e3ce96a18cf61dfa6ddcdbb0c3a3742b4fc9152c9d5a7695b8422ad3710a4212833b05bd5a66b4c8ec10c3a3b6ab4cc61b0c423afab4bcf510c3a3e52b4ac4a3095e171ab49d24f0b8d5a461cc9532ad1f17f47bd43aba58a0eaab46c4b529b55a2e92e87a2ad13128cb43c059099d5a163108cd4ad0719a4b3256818f361dfab3fc3ef2c8d59f63ce829307c159ee146867b049559e62e384b52a5559de0a39100a137426c1d65675873211842115673ace632dc3108cdaace718943118f5899a7334c3108623195d3236b398ec10c4a3232b39c6210c46321ab38c71128f1334e7a8862519a5313eb388dbb0c4a313ab38c6210c463122b37cdbd0c4a3142af3c7112bcd) (ReplayFast.packedGroup 6 0x48542ea920aaf875ef4be157e99e42186c7944aad857a4f7a4afc95f0c06181c4a6495f92be182455657e78ef61dcc1ed57e58516092abf1c61d16555f863008609153d1af635e877eafbf1e7c0ab85f0afa704b4b8c5461818e5182ba5c39d25e112ce2e084b2a3231e7cba54127887a06e40939190879f0f3c3bf42f1857a0bc26aacd551ad54f362dd93ccaa8f551c37555f785d211d2968d2d11d32187474252d18c36188474151d3a6aa0ba49ef51cf8f3657da8c8c0950071462e04a8097085146168e792d1230942be04c97d2a14f078c2125099a132474c85782ed2321426684c82e905de429a84cd09905d6462a199c33305b95f7615e840a9187031446157db83b2057a9eec04527b95f6611e82e2afaf076408d815cafab076c97857d3894600e2be8c4a32c7614eabe7c36f06355f362be85f4af970cec17244af895e14eaa98c3dd07b2077c0af51f38af613d28f7c3912a61249649283d6a06340c48f7850323e509a60938268af931e74bde877eae271284be04bd397a65c4abe3c3dd2f8b047c3bf57c38f3e57da398c7050e620b72be0c395072e00e2bdec39b2f795efe0f08184af7b0e7401c57bb8ae216a2bdcc79f0b860e743bf57b790aa5b52974c79f25d15ed60ab83d6af6754743cf97b18efa0f62bd7c58b24815eb68fe91e708e645aabd1c3a30efd5e6e3dc81e107ad5dbe08b95e582321dfaa9dc0c901b208aaa49c39d07b14ff61c0837f1be54bee08e85f0a56b029c0dc522fa8da0374053954ea32b0b54338870d0e0a1c042bc95e50a75461e0c88426a22b352469785ff1709426e331909aa223055c1f79186a137095492f876927f9397e12a909a93571e1cbd143658efa171a00cc43300321ec41b28714902f48bc1d3480fa22a3f7c2839110803304dc00c8e5f0efa1ddc1d083990b8e04b409a880f102e133c250942f2a75205e00c8e5f12d21df42e3812d0f4204dc1cc8405073e04d41d08433033e101c27e84c3251e150490897650e8a1684a499213035206cc9848559229a42e4883818901ce151c40b88af0b2d203e09b8e5f073e1df409a827d00321e841cc812d080a171c1d0877706fa46544d5880f25f6133c25092b5285f17c4a0285eaa5f725a43be85c70f420e640968405026a0e841cf9493098606a4b86928f0a8245344fe8615242126ae04b80931356475c17690b897873abc6fd814717854ad6b9887a71b82244c33188d72f36241c2da861d1b6d38267048bcd028e3b5272fc96900324ad440792fb026e47443d4891311ae215436f8e5f285d5cf6695861d1a5d5c56781861d1e3954eea1787a91226235c42a8e5f9cbe198ca88952504aa34ec69c8d0329eb16d4a40542fa85e18746979475acae384aa17cd2b2cae383a95ac80f003204dc95a541d9b5618746d352b592d24bec09686df25694b263319524a56b47446e097310f46246c3eb89111162244c46b866329b65e6c30e8db7173235ec6d385b5028e17742818172a40b11ec7b5c1e70cb9397ea3a861d2edd375e6ec861d1b8537066e0861d1bad378607d942e9817302c30e8bf092033ebc30e8f6a90570a2c1ee4019826e25a421987b1101e00644158777073e3eec3de82df0ea65eb4213482b92d210cc3d880192a764744b9e9715084a108c97d92c9256e20ac3ba85c7025a06a4202865d27f21fec480482b8866108cb9e89691f761efc3de82df0c6e1d4c0148de0803325a421987b123a2119423486dd00321ddc1d0841b2f5e059409686370f7220ac72f401988d2119c4b484330f625cf400c9205256a06a432c865d29261fdca2b52b588d2119c4b484332d3653d401487b7283a1952902c5c50031397e2029107242e48448eb86e71cbe3e440a38c22845f084c32e401992d2474423284692e2a0594219973d08ce1ec42e387750b7a04b429f97af0dba10148839211240a024424d801903521974a49961328ad00660308433033e101c95a969b229a46541178189021a011c00c57af8caa1d4c3dd57ad83521972bd5c6550cba18dca3657a58a864f22bb6c4a109ed50762cf85a528395b2633186e8ac0b1874550480f88665d921b2c969043210cc1b287772d921ec21b2c96921120864219960508aa108c248836527f20b7c97e8029101d52161fa9484ae231c54a48569d828e441aa3ad7a51bad4beeb0289692e2a10ccb9e969d0f3224c4b1b8fbb25f651d2b7ec78729b55b9ebcc83b8adc312d48b856c988aa12443aa87bca7574eac0c4417f8c6605fca0755f18e3257c2860d0c1233505fe9dc95db0cb2085c0bf56b5815e1972b02c43308d206442125475a8ae19727ddc4670e6e1ef27cec6370f813786a36865c9b7751d43dd4d6788ce5bf42114969ac0a25a4b4b960512d25a9a5aac6211b7925a6bb68f9d06fa0e4c1cc896916aa37847dd8d671c9a09541d3885b123a582a5aacb550cc625a47ce83990efa5ad4b664b559f3a0e4c6dd89699f3a0e841cf877d2eda5b24b7385c7025a04d45aa96e10c0e130c4b389692e192d565aa8b53184600e430284c31e655b9eb648f9d07325c44b73861b2f4b390cb2b8d5cadcf5b24bb696e6af3f186cbc25725a5861252b64cf9d2d920e643be861b0cc65e14bcf86211c455c467ce96c987265c92b5cc44313315ad6bcf96ca9f3b5ae4b5a96b92d9a3e742dd86632f56))) (q (ReplayFast.packedGroup 6 0x1c5c9a458b984aa548a9e8c02127a162de39c9574b16b03f411257c3af8600e2bfdc57f2ff55deebbd868cb1671e5c31e87beb16315fc2bb9442a14f0774853484b80be212ac56c0eb315962be1c183a8b15b03bc0799002909701840328fe0846703ac18f8233007e0ba41aa884b04b562ae3238200817f017c075831f017d62a63d781b8a66300dc0178029004210ccb9f4ff39fe64cc2c1dd83b08b6559c249821b28e15f7e2dd97deb14f59449f792ceb14b187465454078b76171c02c9406a90f16eca4358a380b2171ac50c2d5084e108c09095d8b13f1894487541b87ca506a395c72b288562762e397b18eea5ec2ae4c5692b911306020849b0a961304c4dc0e100f11ffe0e080f10ffd62663a1857f0f7d625e19e82e4b12b15bc27c535ba49611149ad58938ede1772c48c655020a1962c47c5370e9d0ed621a83b50929623601f8076b0370804427c821109d201e403816f02d2441a7eccfd902de05a487c4fd9b11a3f627eacfd502de606ac46c16b20653f56809816b1fa9622e019813ab11300f404f58878c3a30cac42c10d0299620e086818cb1030b5c380587f887206e2c3ed4f705b961ee2bb9568a6ef0bac18f8354a19f53dc95d4ff3a6ee0d527e8cfd11fe605a4867587986464c2ac3bc821040561d69fc81070b5561ce2e8860aa6c714649b154078226501ac38c03d00ed3f460b7816b1fa161be3c387851c2161b606280d90b55619e00f9866b0d70e1c206586983c2058a41cc23305d220e2c33c035099d61962679863806e00d41d1937c98c7318c30e8c5eb0c346dc1e091fab0bf221c3f9585d887e616e38687b0b0b333545b881fb19214f5e07893d6afb7046cbed52a980964aa2c2bc0fd045561560088017123d4fb628293ecb03f1c2cc0f585380920ae29b8c71126e1614621b83fd2cb9613e0be984d82260582c25c1df02c5612630d8d3ab08f084421c9796a5f74bec3bf45978ab2165ac21d8431a75611602d827cb087186c69e58418aee14eac1fc77d0eee17bac1ec58b097652663a494990d0d58ee2a187488e5f58ec39786feb077082422c8492860f0c1c3d15839886a0f8ca0d5837886e0dbc248583580b642bac19c7112a715c8e0349723023600e2c18c617227551461909450a88b51142b785eaa73f03cc9cf582f835a065a3fac05f0fe960b6709861b1c2955de2b39576b057156c2e89576a747040403381e3274560a62b0849f09bd502e287854b2815609e17082dd04921bfac12c64503864ed2c11c11b2bb1608624087b0b03f19c4380581d8e5a1c0247cc8f90d49606e0b490e6b03346f41e091fcac5f1c4495055cd87d2560a59ec2e7013d2cee2fc878525cd2cde2e987cc966719dca324b2d85061a9a491c5690462248a554c6fd0a81299e5338006951f186c311898e94cf186c3108ac294670354069870d0e221d0a501c6df0b592656003862115cd2576108892f87fa0612003c0072b9914de29b87a4800f001c59980130da62aa21dec24d25c1001e0038a332c5e2cec3c2801315521b6c59685cb077a280a406c3810f99172e035806907ca0e443cc83dc877b58bc59d87a512261984488893114ce08b642a83812dae1f32003c0072c5e2cec3c2814712ba08b41fc83bc845b08b4b178b3b0f0a01ac03382b9068e58bc59d806d00ce004c3d28aa912321b7c36d87d5166e2cb48b8874f091712d42c1852c845b58bc59d8785049a004c3d28aa912261b6c46b94ad1659001eb178b3b00da01a4003911f0c021e144ae806900da44041fc8a0307de28cc1bf962f267e2cea003d62f16761e14116800707de0fe451983bd9fd2280a003c22d303258bc59d806912ba18041de90df000e0fd454781f3026e2652003d62f16762574300822d0f0a280c003840525ca0e044988a66800f58bc59d895d0c02019c0349819045a0ef400d80270276067c5018fe721be03a4009892f00ba11c41f48a33091607041968201103e206c3f0934f11a601e426e800689170dfcb17899916750ef6034895d01a2030c1158483044a11c41fa83e90916443c5018a3321f20ef4196819f03ce06cc0b8907f101a248459e422dac5e2cec034822d12ba1804883422d80d2019c0c298192c5e2cec3c28131025a280c116958314660dfc9698013220e214c55485cb0f9a1a843698b32b03301ac03490eb303258bc59d878507de0fe45198a0306fe0f1c522885eb03301a4035962f1676257430090f0a98b531403c562f8dc258bac0bc387088a0f0aa31c43128c551963869464ab03156cac05485886a5212b00c6fd2c0147c621891f0921f0394487555d8226557292ac79324a920a60708828ab5b0184ad64b5981222d62468c06111a1248e3518923229d6056286804100ed50fe03a8007800e0a1a482c1692b02141c94c8905002a0014a1f4585811a16121b6c04d10e90d761b6835d01b9604e0258086a94f10eca5358118f2a1d043de580f820202142d5580d8e2e1d22c05c43b0f61602631c865ab00f07541a18655020a4d4a6b3c7bd067a359c21398058242065ac01ce430c3a38aac00c2212ff15ffea3787a4a8e31cd4a3857fd8c3e390abfdc33729c95fe622f845d01b95fde22e87bd066e4d5abfac22109215c1e2169706afe71c0493186c0afe305642f891f30bdd5fbe0ac83dcafdb0f6c14d83e0afd7) (q (ReplayFast.packedGroup 6 0x50542e192592a020572a5fd1d10e821cfc58c878515de2bcc78495510f7252faaa8c7810f7e18e43c28aef15e6496432e946d3309540610e8656a8cf116ca074b198e7e1d043c2878728ce2c7458c8f751c8618cca0794bf88da624406e5467a3a2519c3c287871c623b3422d94bf29126612a5fc7850f0e0fa471854678e7e1d0438b87850f0e1e043b294672a021efca0786391c622bbc5798e9107320374aa887a90c122fcc10e865d0b061d2479b88fb307a23a47b886eb297e0aec2df966d0803100421155519226246447487d50dd61d2c15d8351084610c46a455018f0a1e1c8e88e3108ca3a42a33c73f0e821c5c3c287870f021d9420399870b061d2447d890311d221f437582bd33125544a339500aaa338c45778af31a9211b4aa859898f7e503c31c8aef15e63524aa8d5513309661e39f87410e2e1e1432a86330c722bbc57980dd330e182432e821d17e5661e3c287650f52244c48c88e90faa1ba43a485451e6d66063c287833301661665c86251e6d660e3c287830e7266067cb91d11ee55526aa48f9ab2ff00d4011813a9ae735cc6b5858d1a8d592604c806b06825922cbec7af09195dd60ee9774b2f70774978597997aa186c5eb574b87325d2acbbd4d30a8165d63ba877d07b565ce1518492a91310e4a445971a0aa143482e596f8cee19c4371596d8e2216aaa4cc6612931638ec9798e301b93fee4038ffaa75f4ebc1d3596b8e321d22cb4c7130d39659e38b981eb2cb131c2e3578faf1e3dbacb1c70d05aa1c12cb0c77b0ee60f620e7c55d039e234ac17c115305d226e077889ab2bf10e4248595d866e1d641bd541781e2505a317c6470c5d656e020850d30356566283981a91370c943fc4849913621229e0c55b09fe4f02cabc3ef09256556338869cb2a70704ca9541f8942507aa76c1c329d9654e2398202a6a7041c9a958558dfa625a448c89130aa139a982d30502991af61e082848d771aec35e5951aaf24adc215594f8f761dcc37f536b83864daa1e7c39d023e0f3a9a9c33726a56536074816f00ed234646884dea6e7008c043487389fe4faa405c80b10e6182a982d30526e5652ea7b82e4b2931754272594781da1fd2ca2c1df02c94e9e08193a6b28715642bec49b0a690a861a0857d0e8505461508492801b00340078150a7031d1c9c057c5823a5f129b5c55d26d565063a38356b27f070419188d2b27b023c19487f884f712b413d53db8a3e4f6aa61d37d298564ee0f0815eb03703b403c5667867a15e437e94390a8200dc172967105bd2336079832f0a0e5722456c8cd11594cb699684730382606a355c6af0d55507e28d934ca4570374a38941f0ae21d8a82ad66720aa141c915566789fe140c832559f8c3e3d1a86bd64f2cce43927fdd16b1ff605b486b50e58cc21aa283ac4312b3d41c683882ed05d241d2838d07105d64392c9cd7bd292964de0ad9528b26b12ac2e35933980664c630e8be8b25f18dca0f550f81c2543a2cbc5430b2d647ec8f8318a6f703b4288859926f601da993d32711a264b600a84deab3f4a9c0ed84228417082c32b5509841619629adc2551b3d4b360809812a34b383c3128c5ca10f16ecb404a938cc626d63c3959e9307260c4da4a8b857a0d449ad4a51a4a24b34925498393062a4c5458a8314a2049e15e812694e7024c04b9508824f02640498097012a027485290870a62061c5394025804a024c018801d005e4284c928127234964ae55299298c3a2a6ac93cad50c3a2c4a566c093012a61fa563d927159a186c56359278c3a18845865925940218744fa591f803a00bcc8f592388b612324d1cb230c3e268ac90c4830279647e1b5827cb23b12d4a11591b885a462a502c909140955ae04c80972ad564661268310aa27024c04b9512a60f1e340a39306b22f16d4b2f5915887e5412c89c097012a0e64953500db226525a7e4c46f0f793f1e38795389f8b3f1c8068fc505d23f22806c2eb05da4032a4bc13d292d644e22a83671301644606680cb130211bac87c097012a1194b36590d834207fac85c031003a133a3ffc8930ffd525ea2c93991301516604b809520154e6621b9458a03f025c04a8431084d04f604b809507d204f4805c42d084d242604b8095085e525a0c7c9092732063a7e3cfc720160bbc80f5909806e00d41d159078b6a14c4bc588eb0dd15a863ca96a0b20b1e1474cd68b2a55232e21f88ca98f731ec74c862318f131ee30f861b18f5640e2bc853ab203025c04c93e284f31c4c2668278b1ff0b5421891f1063203e498c58fd870a0ea2c7dca1d13015f36be687bab1f3067ca244239846208e41d358f78f0e4d0cb0858f5911222dac79d5e712d1232e1ae88caa73b4e74c1458f184321962980d3010d0d63be1908286b1db222444058eb8cc2597aa24c0e73052151ca24581581da6052c74c54727915e5e10f9796b1cf1e1cbff58e58c76507ac71c5a531c3087432e58df8f3a0f82c6ec38131b70af420858d98e1a19dc38053b78cd21c649db58d787ea5972c6ac1d703a258e2c69c4212bae5bcab1dc7192c76546ab20c445249611d415d9640b1a321641d458cf8cc6631c3d258cd8886632ea4793deb1932154b6b58c7922608b448858c587b20f740ef97c72a66057ac61c43708b65162c60c8df317f216c9af58bd88aa1232c5dc4752693) (ReplayFast.packedGroup 6 0x186c30e8efc825f5e242894125824a04bc01c590d837a6432cc6c67733856576089998ca5d70ff497546bd865a1af2ca4c56732914dde0729376b14310c4c5056d988725b62872c78321c902fe04780bea823075ca08539f8abe4e7a397c7090e5d00663418018aebb035cbae48738a86650a35fc55b10e501fe320807e85431afc15058c3820e6572954c17b255161c61f498c2a6e30384c38436f86de4dc2c4dc03d313555de2e69576b03b1c24c0e57cf8e225f3a0e8c1a903a163963cb98e48e571c2439559e58b76628a0cec1d90339359e2338d6686db019c1b657c7873a5f1a398c7090e615e562af9794b3c71e14b32519d80c24672baec45d2eb901ee0b7807aaf9f10dcbe756ff885a5bfab69c6732da55a8e1cd96a2b3c345c466559718a324f5243ac05710e96436071990cb10b0714c4258898412124a913c2eb31114896219843f0665416e02b803904fa131cb494ff181ca3fc282ac1db2991414e19e86fd28bd413e82790550a1214142809052a09f489c827850f0a16416a827d2250a22413a913d971244d56cead99208ac3704d4094938aa637128498d41f5ac3607d40fd8c92ac37586c5e659df82fa4ee2c06c7d53019677622299d4b3b70fa48ff5773828e28c2b2ac7970f7e59542f5845d2ee5676621c8373042a1252399c7332ae95daea9284bb2ed5675e44993c0852b0a5412559d5870e29e292ad3e924aa2bbaa57c439295e5222ce9c28f05261d0a999d3330f49672627f99c8b3a30a4cb0c4b1989da1e6c58c59cf828a0504987569d8c025a7293ac5bb24ea171ace6d81711e2492ace5c46b2acd672633086a4b38f18e431b92c30f7251c41108492b2e365c491856318e2610dc1b39630a5e762442d5865489cf1e0cc63964e829f0954845407581c200f403a87dd10022224045805f039a159c82b85d525e600540a7828309cd627e41687eb313e4ea2ce2c79b0be12496492815cb3871ce4a2187070e1a498ace0c7992a61438e33b867b05c941ce871907120e549d632a92750cb15a063379680b37f17c4089942eaef3051cbbc59bd85b6092acddcd310c4234aa84bd09729590cfe8ad90eb02d2405214bc2b9067e0a5acdcc43507ee0ee43bb87acb36f116c14c51ffb32e1efa0bec5bb0b8e01642678035094e12842f585f103c205f40ae91ff2a6566d622a99972dd566ce22187c2b363086ccd459558e166552c5ec42d317966be1c38906b35b1e0c29bc5370e91617e02284bf30be028276dc2551db566ae030805f02e90fce1f993b884bf17e412f59a986e61252cd3c16902d63f3acd2cbd50c3a2f42482c55b1209668e0df81fe8eab1d543d859a1b2fe1a0496080210275667e33087890ee1205e1c08816b33b5fe4c599470b3371e5431b99998e7e1eea9a2c7832689665e247848d2ff61ef2b89c06d2e2543d683c9112a1c7026c83890e305de43d2ccac09b05d64612cc9c03d0086011480744ad895a13cacc8c33f27e159660639658a3130bbc1759188816303dc05858f58ace19142e684df31ea182acc7c7950f7d4f0e9e187beb31b613c0be936f31660572cc5c56d0a7553362b194cca80703640629402ab5365642ad95a8b31301440dc598780be0c84979598583aa08a4063846eb30703040658228a5d30a2c9745981857a5ccab07c1192c1d05460a89618a5d7086c97558d187de0a3c22b97b484ef51f413b9968af3b04540cb563d80a258f20e8c11503a2065abbcc1712ef24b4abc3c7050af255a2701c7090e1a0dea3edce030c4237f223cc44524961f6c23c568b8b164e6aaa8d68b0d19552620f9428aa5b078c97655018e1a0b542188318a97f16343a44edb91ae2154a9686889ba31cb43de4a2d888a07ccc73448980ae60e21f3c07f0f0e38f4516956700fe52fc6ab87831f2e28b43c38e3d0d923e543c28f6f0da63c5c14995751db6110c3b298b91ba20e441f283e718021824aab848903e60934a138cc6a97f01fc7a2807f0f0e38f43b48b0d1ba21e0c7cb86c91f2a1d941d4885911b61b4ca928f16a82b07ccaab407f8f0a28b4997807f1b8e1e1c71887810f063dcc3dd863905260f94a0a813117e550561c883dd15e7059c577c11302bd01fe516932f0f0a1e0c7b987871c621b247b887810f7a116c76684650f7618e431b846b088601fc5f98aef0da63c22577caf315de1824c5c95571a9207cc9178cb880ff1e1c3c28a2d265e38c41f787810f7618e45798aef0c6e1ef423580dd00fe116c76687831ee61b247b8829308861da41d4885510ee11d41a382b9279b0934a914a318f5205c43eb891a87cf0e441f392e8945b1c5ccc199810e6655245168a311e2e1d943648f95307a3d12586c43b04d6506a518d9810e665524cc18a2d1f321e1c71e87170ed21e04a0a87b914623b6c586829931a2374214cc435072260e41f1829909192c363b288e70faa1ba43a485451e8928c67cc876514622c3446d88e70faa1ba43a4874b06a2355c3898f452f0e3e52586c7871c7a1e147b787690f0263446e8839109da2c3400385bb284604e42f88113279928c67cc87b11462426e66386251e8928c621e843f1ba2355c84d8a30a82b1e14cc199810e6655245168f6f09da1e0458cc5bb0bd528c63648f94945b1cfc3a087870f022c64a5f8a31145a5e747098633281e13b42f685eb03be))))) (q (q (q (ReplayFast.packedGroup 6 0x4b44bc485784d60ae2403c80710ae256430e894e90af215c06880c300d2019c0c2812d0451215e036806900ce061410989fd10ae5f7c4c68625157d215e9d589fd23f6019c0348857030a084ca379a4b144551be036806929fe508ca6b9593096a1e0499f837f27e728e48b88a40a3f7215c09889f729fe508cac98a07096a28368b88a0c93fb019c0348185042647ec098897592ea187c4fe51fba7561e14033806910ae061410981e700da01aca3783d727e652c48fd97eaa96301b40349101220e173488453f38f0a01b403393f30a5a12d4264933f0f4a1db41bf89132a7e28e28fdca7f03ce47ec035880700da019c2e885cf207246dc90693f3241203b45a451fb80da01a4a3d91fb21f951be53f84432ffd288e53f81e700d601a451183d70f32110c1ee847706fa52c2511cfe912f325e43128a22a7574a0c0969369934a187c5934a2981d203ac9b448cd838607fa403d5e1119a059c53f80d1018601a40338ffb2652088c0d981a9033e201c80e969d13ed201e0348067100e51bc203893113c2692c5148601220e42e48a693692c464eac9d4546f80d601a4afa89e113ee0f5c92b844328dd57d60b3806b004e57d49af83a914320df4ce055f580d601a442d8855123a21dc92b84771452110c1eb55e1a506465e573861d164d442ec0c9106954316d42ed48cd82ce034406188cd026e088a466c06900ce3fea42bca7f2506215c46681e700d201ac1eb84432c26004c06880c300da2a84ba08223026e27aca3d8601153a1e7ca6b4aa180262a82466c06900ce06147fd974090af004c9948a9d144229fc0348067232e110c46681472e8204c40c289eb03ce215a466c013144229fc941961300da01ac034806722023f6c87591070c0217e42e69741000e442409881850ca61ee44f581e7220a442c46695f4a32f004c54e92832c2601a488691070c025d04550c12d2bc2187c550510da21a01b40359861078217448de510d80d2443487e85d123f9464e8cb9192a21b01b4035806930c24432acdd02d2b3640cad2ccfd30a0643728cbc6a3232d2a1e388980a94ff2a1c30e8a7eb4af18cca6a5a5580da01acd29c6770e72580ad28c6a3223d4ad610a92b4a267237c42d9132b49f1dfc210987cb36b10b422a9721336969363ca996f0e7254d49f086c0b4971e143c38a28b4935fe48ff59b187fa66c2d23c6ff0e0a0cf4c3e5a458676679ad21c1f926d203ac0bb5a41870e0e046c05751aea211d2d1fc71b0b0e1d22d1ec7192dc768743a455f9adc657e2d1dd76f0b8a21d2d1cc79729a217c2cced99d2ff25512d1bc4651ba14c9e2a388f4a3cb078ca9a40e581ca42dc07990a881cb039407391e4a12b0ba484a48d1a64e0044468508f8116024484753bb8aee12ba456c64727751c9ed1988ad0e4d68d62b484e48e4f157c19287470e4d43d63cf85f1224e1df487a57c3a4621d1c8fa51218c3a3d7a852c08f0116024485250f5a3225f0a83cd07921ea41ec2a79120a3f717448fd5a338abe1d1c2cc5a318cba075c32a58078f7e601c32c57938f5e1194b6097930f7920e63c187192c9e4edcb309333123220e43ea80f30e9168be46b88e92a561524a8d5a2d8e1a1c44b6084650f320b34c4c9566a76f1e0c9db5a2bb2c615e4a325a2981b214ead13c21d02110c9e30485fd17f90b162d28762846f08dc19382c4b44b06f40e290dca60b05b49825a2382da45fad10c16d22bd4e1621882d527091006200842a99b3336465a86231ead2aa62bc8aa8ab6f025cadb5379811a4de2d0fc5cf31094eee2ac80f129da4eead0ec5430dd1686e22a842d0845686677f862519415de66968b7f1a025de467753818abe4e02d0bc5d1236d68562e89828b427023c18f87f88b5f041c2d75a118b922f4c79485fb17c1683e22a995eb41b65f4c008494b32f549c22d83e3332d682e5e98bff1e2a18147c158b1b16218facfbc24d26a9334621f8cb70c3a3342bf2c6612a49334621f8cd0a80f0b4c33f97e4a2631874668512f895a1b0266bc5bf02750fce21f91d133ee59cc21f84310876682c1f9940690cb061c43243f387e61e442dd942319ae44bcc319130a80f16eca118cd7225e65fc898c51b23e544be3c885bb280d3fb68978fed0a1244c2cefc79133bd682ecfb91d1087e68263689672a80f4ee4a0385ee90cb111443299ecb40716ecd0154d18f2e1284a6884f4b407171cbef9a09290d67de21f99f733fb188ccfe59f7b40667dc1c091d1087e4cfc1f399f98c3e67e2d04c4a123e5681e2dd97df03160492d02c47b26d221dc3b48a44b407474421f843b189d680639c9442b3ff5ef401c867f2a6567f630d8621195567ee3108cb0b3f3187465659f7886210fc8e88c7ab2074f8cc81981eb26f18d4c9b59f581260c42977c56f25dd322ecf2813a990f67d4645861d190d67d630f86251d7d4c5630f8c5a8c570334bde93148ac7023430b85630c5564e6130826d0071213e0778355109e080a98ac79f262a64e2cf9c1d531656246c4882230cb167c63569418a8f711dc43b887910aa2454a3d59ef81ee088a66cc6210c4a3362cf6c44530d567ae1f893b8b3d30a8c19c83109dd30ae4924831099af1e449dc94070be10ca61968329234d07d60fa8ee919ae07cc60859e78eee1df4ca554d18c765342ca2c11d3289670e3bb87baaf13) (ReplayFast.packedGroup 6 0xfa44d786db317228e2014c06b00ce006c01482b90db609f23fbd01d0f8f039403680670fee14b45a386d3169e005c3e383e914960ed450984b52b7a237c42d92d28fef1b6c07247c7876a284c00b806b00ce0ae436d86d3049a2d1c5a794ad11be216c9aa98bd14ed0ed636d86d3168e2d3c00b843507ea2654035806705720934a5688d5268e005c47b848d134a110cac198bd149629dcc358187164d0396b099739002e01ac03380270036039432e821f043204ec4a7949105721a5c1da85fb8bf618242fe89528bf7252c3008a9c876b564ca1187f70dc50396b9c8923049a005c036806b00ce009c00d8013125e253c270813b076a17ec1399321155e479c905903f242646f407296610642156c3e3494f802e009c00d950c925f004c00b813711ee27ac1f493591441248e00b806b00ce009c00d82b907fa0fa41fa8013144227ac09d878725ce0864d078a5291ef10e499c48b3a94a25a2449c9590c3e2b0a42bc4e1002e009c00d84c9027652442e3877d0d2e4ab2414c21f125d201e28191768bf7005c035806706ce215a270c01700d2019c10f818484b7051c1bf88b2828b3fe486a816d22c505067e2909902da41ca069c7192e9101762ad84de80571c4c935401780260354061801704b6034c0a08ab300ba16ac0154141802e1b4c58a861d15b1034e55c86d31699017636886d3157500ae4038013002e0504159894f01aa034c06880c30f4201742fd814529aa6954319937f0da600acba041458da62a720a0c6c90db62aca02ec7a104b61384414889300da019c29684b50da61e143d289190faa244c46b8017129e004c036806b00d2019c4b28adb167e25d430086870e961d24333866501e6017482e901b1fce156c0a2890a80bb01b4034805d007e606ca6287dd0282222447b911e9127138440387850f4a247443e82b3002e253c0368067112614b425a86d312ca18044c797c30e2e29fc40387a51226219c46b82b3002e004c035806900ce017415786d315b62cfc4e8897516961a1c38691f10cbe1db433386650e0229b449182bb0822406c8788a29021a00fca6248938f42096c414c6e334aa2ad2270c8070f0a1e9448988d70566005c4a7801300da01ac03389672e822abc300951129b620a438d97c30932138449188932036472c3f3995a90531e9448c87d510521d224b3c06d00ce14b425a94db0da62cfa414c7a5122623a40098aaf0cc6536cd0e8a9884b7005c12d45fba6522bf212dc0130d9a1b7c559402b81a2253c061822b000e005c0098a7f03f600ac30385fb2b8900ae03680672b2e40148bc917b22c61584a28401784b6005c4a7880714fe01b40348067005626dc4b88b470dbe0acc3308b571052276c54b8984905329fc00b89b700561b7c5ab825b168e253c4b8882903e63344573896714dd20a600b89b700561b7c5ab8807055e0acc12d8b470d3e270450a8a23105228cc9354829929e10fc0cf880700d601a45708b01157e43a487990fb036600fc4149080960301a40338abf1fd52b86068894f018608ac21f897100da019c0b68abf20c217449978b06957f1c64537d85b16a5288e21f8b570d3e29bc5118abf0e3261745a94abf833e253c403806b234647e48e6803f105206cc8644a1596ae270421f894f12e21a7c0368a152b2e45e43518a6f22fd285621f894f12e21a7c036806b00d2285486990dd0d464384537ca330f612856036806702da40042e895c693832b9c4a780c300364c644b38b530e1a445c18d49b78dc200aa4c2c98f1fb24e6c43b858311ae51fc296496780da019c38c9a2f11f61d242c1852d096a25062a2949c8057096c00b869f129e201c00980d501a6030c034802b0036584cba08aaf0dba0fec1f88661157227ac510837f2116095412c89b72b462a740a3894130ba2ad43a185411532133c2d587192246446489499072ae525064a78027003604ea12dc0170db61b64b094017802e250412d8967100e0acc0098aaf15321e0c3d2891d10fa253cba0898f136e1c4c312926b1309259e36d801712cd263e53f806900ce0d447ec8fc292cf2b4430e8b0e9283005c00986df0dae2aba12dc01315721b6c5a14017802e096a49ac4452bee492a498c60103e65dca12dc01304b624c436f96049263187458f425b80262a6436f8ae0802f29fc403964f123a21f4489886711ae198434187a10d3e253c03680670e8a52b4343824d008e12d44988405074a263c1a3835306a21b8c2968583335a1c5c38f8719002e270449a8967127a10ec8f8870d2c82250200bc7172c9e244433087830026285451180790fba1f7c444882704b653ac00b823521ae2cdc26f4a2380d6019cace901a942b01b4035806934a243c24e0c607000e180499789c1160227f6386980a931f1d1434187830f421a7c24586e292631d1434187a10d3e1b8c53f88072c9e244c46b86610d0e12d43c1806d00ce122c29683510b060f94cd687170e3224c44c749d581aa030c2d6498f80da019c296894f01aa030c01580270036171c29d85b30eea1de409d87bb2822263c50a93230f621c345378dc10702241a4c7c0d1004e4bc4aa798a90dfe27524a7c80707de253a4c6c7830e324cca4bad4dd167d2566312861d131d253e096894f100e0fe420193690f0e1e94489885525a625d2245c06d00ce45c4245988e929f)) (q (ReplayFast.packedGroup 6 0x639458f472f88aa5164caf96d9040a2ad4874975b0f821dcc2b8872f31e53e7650a8ab51f3943a622a96f92dd52b9e1b98ae6a1af63c450c865d0c6e4e5286ac2210cb94326aeb819707425bca857c22101b92866c788a19136d420622a94590432683c1b098f10cba286631c8a1893b7276c77e4007800e68ea83bc0072b6d416e00390f4a0ab001cd244ff9800e66d27f2c007300d3c6600395f89b77001cd034cd1800e67fa43ac00710e92d5e0039938824b001c092462b800e18aa5a9c0072c352d3e0039054969b001ca574b4b800e671a5a3c00723fd2d0e003905a84ef001c13b4b3f800e583a59bc00727152cce003974c964f001cc714b1f800e667258ac00726552c3e00394c2960f001cc1a4b03800e4d4a580c0072455232e00388ca95fb001cbe44af9800e51f2573c00727412b86003983a95b3001cc534ad1800e5a4a561c0072e7d0d76003835c957f001cbfc4abb800e600255cc00728892ad600394709567001cbfd4aaf800e42ba134c00704d12a76003961e9533001cbe04a97800e5ef2547c007245d29fe003972494ef001cbcc4a6f800e5c32536c0072d7d299e003951e94bb001c9c94a53800e5392525c0072991290600394a09473001ca274a33800e51b2514c00728ad288e00392889443001c9f74a19800e4e9250ac0072585037600380dc9427001c92c4039800e00e2506c007249d281e39682d5140d238e47488e2940f02ac3dd4a038866488ca52801893ef1194a0749eb8e2e54d249dc0070f1e18cc49d49e18cfa5d3a4edc61d1e2d275623296c10dee4b3a0bfc6332c6e05fa4e8d7db07b527062459464936f001cbd549af867637424d2d28b0d81267e00387990f7e11b46dd499b870e67543c69388932b0f34c25498f800e0364c36947692cf1e644b349858e2e66ca4bcc85b333d1e2e0bf8d791b520e1c222878b335e217c53c47339e4a1ccc70a497585ca625c19d87bc92e311149ec496ba5165fca4b3c00708b6676a4b2c799336d0d7e003992f28ae0d7a4b0c33b304e253c86740aba7fe02acc0e495d886a254a476c3870f0e23b24acc61d1e31254e0038799332d0d0e00387952a6a666c3df87170686581ca3b494f8eea12bc9dd94009297001c3d79a4906e6683249ec6770e721c1a49dd807265d24ce3ca87390f7924be33093009247189430f8efa912b02cca8c805332a9224e47d974890af4b3c37b8426907b1bdc3e04829988e095465047f79a3a2dfcbbc81f318591f1e232967e8b97122c3bf45af87420e4c09d448b800e4eca1dfc73916650ed600396e681ab119c068c73d0f79030e7e1975f2e9102ae33e984080db6844d05406b8576659a034c3fd0925019e39c953480530704999988f0662157c078883c804f107c0cc401ba2aa1e8a00bd7c502bd001e003801707fe4a0c00340138cd257c2003c017003610e401483670186001c0098a670b8e0864c7887b128265c1ca144013856600a2003c0070036005c29292cb14cd001e00b801b000e086421c802901aa61d432e4007ac26005c1da8007004e0fd41f480132e8227ac51086072bd5009e00396130052005c1ba83b5068e009c4b5894b2b4a180c3a788fd122a1e8c3c395831279009e009802901aa005c1ba85af000e2ae40338485004e45a2033c0072c26181c00d806b00d20f5c510878700ce43f48d983bf026e4b944f54067ac2601a403583d714421e1c014801706ea2ae406a85af068e01b403380ab220243ac7ed9105065a03b4ae493328157001c034806b07ae2884014801706ea2ae406a85af078246ec013c58d1531006e1da801b1fca24ca00dc01700360fd403480671ff602ac1da80d10186695c112401b8036009c1da813a8157006c01383b50276172c1da801b002e0fd4061802906ce02ac034848b12e2276c4d28b071496051c83b809d15cd17ee24c84be89170ed400b83f500520dd41a39a4b0f8e17ec3fb896b12a617e4003885712c2122c36989648fef0ed42fd9a4b0052005c1ba83470c0e18040038b0310ae2be424586d315f91f1ed2587a712361f5c4bc83b50036005c1fa80c300520d9c05587c71266254c00b8069220e42e48868485034a45aa3e3c01707ea00a403480671ff6005c03581e7090a60640b844e18c025dca1dac01700d2019c4148a6681cb087c2474029802e01a403383b512ba0ed4072802909c2465c3e385250dbe1fdc4ea87a5122222c442e891310aa005c10c98f132be18a422194230b8e16ccd07893b11264d7c4f099d513ed224e52e8a190c024af23e3c017076a10e444a802889c3573400b43b581ca009c00d813b00520354061894f09c2280cac540e58052039400b843507ea125432993d301aa4bcc072801707ea23dc033806b0572093413983b50da624bc44987a481cb001c09b8a8e8053256401487c701ca005c035806707ea1b6c15c892f049a259a449c91311ae224c4914967802e23dc03680670a5a12d4a6e8ad10c4a266a4acc0290f8e039400b806d00d6019c003852d096a0fd436d82b9049a24bc09889590c0e17e4994895292b31e8c48988d70d1a1884568492f8f0256143fb4923933652b44cf47f78f0e1e0c3698a4080531f1c072802900da019c29684b50db61b4c5068a0680531f1c07287f70052005cc38806d00ce14b425a86db0da64fca014c0170052) (q (ReplayFast.packedGroup 6 0x3bf28e6cc9f0c423262738cc730c4a39c28bdc35b06d203728b4ce7f1d76111470f5155818e49fa897c7c103aa49f286bcf070c4a329a756cc850f171894756417f82fe1e2c8059a0f2e0e1154a2c84390f62435c09a94b330fe064493b817d21d1402e22a8215040a06a4b1c92b320161ddc868d0770f793fd63cc9792861b18ec06e41ab88aa0c341829a0f0356402a7eacfd51fea45640b690d09feb3f547fa478b82fe41343c550b582122afa858d12f216a151c2a190b0a16b48042a790b4a25f42dc907854b240543d622d9911157d3c9e31c8f098e861f024bcc7970c7666623c5c17f08721ec43c589790e2a04a409a8f270b7643d43cb8439158e3c2424581b92c560854102912f0f7e1ef431d873d01b944be55f863b0e76670a87ac5bb0f2e04d409b812908721ec404980ad264652cc24580c70192657c24a962b30fa116c9b7990929a61ee42f74f2782fe25e421c87b10e2a3c9c2de894f0dc66634d264f27826e171cc85917b02fe27be21c896692f349dc09a81290f1605fc4bc87790b7627bc5638a0d1e4e61fc797d7d528521efa793c2151e4e1efcb8f87bc9e4f2afc793857b0f721b8c14696029e4f45543dd49ef826a05fc21c87b1012602b4187830d060a283424a82a52af925e609a81370f1605fc21c897913de0d9c0be992322d13c26bea98b325e13c06bea995e93df10e42e391693216133c22d95272aea4df42508b470afe0f2c948863f03ba61fa4bcc0930b8e04dc0bf84390152133c4b398628f1705fc21c87b10f1625e40948135043227bc97e86390f6e4bc49ab987f01f2504a4f7d86d015e266e978987e92f30864094813512f218e497896b530fd25e610c92fd0f7e02bcbea987e8f1705fc84482190872435cc7884910ee318dc31c845d151d05fe4cd8d330f164a0c3b8817f2ac610cc78089590e2a04dc4ea86d112f236ac709837f13dd25e630e89791df13c06941817f2ac61c3409b895912e25c5433189791df636ac1f886d11c263c6c9699a2f10b223ec46d88e7347a54aa4bcc5b50c3a369c1f886d11c1e3c041bf897925a51e2e096878a92e33c2430e8ef88f1725c43c54f1f9b6a2e5c3008da89e1f3cac5ec86011e191e2e3c5895921ea3c2e783861d1e413bfe30e8eac9a673c7c30e8f0492e31dc4219878b1a663c8c77f96c105a20b543b884332d820aec23283990f325f4c4b8806d0b7605f4a4a81350b8e4df4b914971ad4a548c3d48f272d6e244c34288e90dde15244b88efc9dff34cc93b8eff00da16ec2e38135272266fa77fcd330f161dc479196a5305a3bfc1df86e29dff1ea448988552d6e3ade3318eb5adae5202699c78b0ee210cc8e887b10e1a34cc1cc84652d8a68b4bed967c9a6747444ac8d331c2e18747838bd11cfb180477c4e179e422f543008f089a675c543318d330c3a3c1c70794f51df134ce3318f211c261ea4a4098c9122525664ac8efe8f1704dca0e4771825a1e2c3b8912e93df34bc0a78f1a93b70af438c97332c1a5d223c5c9ef2a5e1e2a4cdc9db0c4225c630d8efa8f1727bc36889ef0f161e3ca1185bb29a266fa3c5c1370ee244a487e997926be214c42e8381305a111496c8a791e151dc670b813713de47443b88e631d5e3ac42da8d9907021b4475b98bf333d1dc64f791d11c2e1dc473e8f131e3e16d4a978bdf1c3a1b442228f2f0cc2266a3b8c9ef1c2e04dca9791d11d6a1b442d9878b23f20e043b88d3306a209544b8908b1c3134ce6998b7e8ee30e048e8985d26be214c42d9715239a198cb2f87710f1a3c3a8fcce750c3a39c23c5c78b1b15479e7ec9162a39b3864ccf8e109a6734cc6808d2d0cc211144cd478b972e36c4330878a9d6b171c09a878f30c9385e4f78bd91d6a04dc6d78f2323a23c34a978e791c2e1114cea885f10aa58a28d1c46b3021096e3c6825a9fcb1e3c7f29650a25f3ab43108eb293df04b44f751179bda344cb2b8d8a93df04dc4f791172fd216ec036912ea22f27bcbf489ef222e465e4ed917f8c0e5ba288bd17f0f3227bc09b81350b8e133c9be837d222d45fe09b917ba4ee45a609a98650b8d455639f86e2a25f43f4add91299cea186c73b5119a1fa62e4cdd51178f52244c42a83a921fb5cb46d64f23aee23c8a87dc28d2af943d6c5c973c9e4f1ea448988d72a565ac47934f25a1fa36d26f0c7430f852a7e79285f91e1d27be8e8813713de446487d90f5153e559c8e8812d0c7204a40af86370dc61accc08873907ae637c5478a3305c20acc15b82af0efa0df42e3865d096a3784b9e909920e63f1488b816d172d2a7e0968137080a47444f7911921f618e4094815f026a18dc87a86e324ee60445a987bd151e28cc359873905c22a7c3be8a0d049609341588ffb17c2548c5cb4a9f8d566424ae549ef94ae2af454f89ef0702448e3c2933ea23343ec31b91190f721edc09a91d10dc60a4c5a9910d15fa062c3605119a1f61ee43db81350c7218dc096813723a21014cc8846f018e0cd404381290dc62d4c88682b90efe642443a511784aa5e0440b8e7aa21b1de43be912ea1fb095469b50fbb25643f487d8799220b3f943dd50fd8196263e06b898ea1f749dc9e150f5825a39e47958bd9026e36bc1c091d11e1a1e1430092e4a1e718e47ce97f515693e761bc8f9c8eb31d643e0472f88aa5164b6c872f163f) (ReplayFast.packedGroup 6 0x65fcb4350d59976187c7b74fbbafb655025aacb551bb93cae50989b69e4b284c86a80dc9c2f666c8d18e169e470f641ee8f1583be2bba788c1150335362eccd91a31b153c3ea93857f2ae9378eb978de29e1b679426794229e07056482d4ef98c66441273dc12b007139e61108e7187d20dcc249442b87321194b1b83e10c725f6c0af842b006655ea657ccc90c3a32ba70bcb7f14264b0a6dacc8f1b5f187c76e4d8b946634d64db86590c72284a698c9b716fe284a696c1351539344e1cc84332d8a1194650d7db07c11cfe3a0873f01b9326622d932898e7015c9e54c2d88a60fa4b234a77872229dc5ecc11307b92e5ebe3953094ef29dcc1c4b4d89da5f7a5a5c5c116652af611099a89527283c3e64a4187fa1d5250ac3fd231d26ae1c983f5294d26963cd817c92d70ff45204953985a18946954923886a635a034c21f00d123c61b398532bd923b610c995e91670d444784755843242245a698f08e67443c825816922dd1cae4d294428b4b0e640f081dd081f65441f043ababfe0f820bfc17f0dba05fc20785a5075623b439988b32ce50eae2d283ab194e1cac90043ab8b4a23b469b8e7f1e56103c0bf8439294a3c1c79981371b6a3c941d5896b1c3d0eae1c38f21149a0eac475472b8b4a435c2d28e7f02fe103c55e89231c3e0e1c8e88f150f1a58bc7958439026e3c84a528db51e4a16d479993550cc64f122d2c40f0b4a05fc3958b970e671154a2c842d0f625294b7f87331f3a4d5cbce473388aa10b431c98d50f821d54248472b82fe103cc1985a58b4a103c0bf872b12a626ac1dd879908b661c414c896b193a188c73b8d310e6636b44dac66104aa44cc34449ab82fe103c4a9872b0b4a26d4b17982d239a10e4a528f1721fa188469589ab1e0526d63958137239925ae0bf957508b610e43aa935c92a71cacbc448ed82fe58bc2074829af762c54ca7472b8b4a103c0bf88ed142a254c414872b154a248a395c17f136a384c3958dab070e09541d3934510a64d1c78d92ed08862ab478e472bac5e47443958dab070e09549a28f1a8e571c2439687950cee25ac39549b5ac5e34ba414c17f081e20a4c948922905316944768a1512a605fc207962f23a22d2c5ec89b50c3e311c64d8829194a16d454949b5942a05fc2d291d111da254c207962f16962f641c3861f02fe1c243968c47193620a42da89b5268a197c99c8ca297b3187c62e4b4b8c3e30b24a9c17f081e474421a8131294a2d2c4a98bd919392f863128ef897b358bc4b28d2f23a261bc5ec82bd070e385c21a87a31226219c205844331ad2f6621a94a50c4a3c0a5a5d62f12ca61bc5588b4b17b2187c64d4bd9870e16d430f8c99194a14c433182bd2bdd2d2e30e8e0e942b23b47384923aa4e55d41f48b4a91db05fc207962f23a216940968439026e52944918a1511da2f646978e1728e92f66558861d17a23be470786012cad2ac630e8d2a91db36a46778da71b5637046bc85b5149a198c47688ea942b39cc6898e751b1639ec6f685b504aa2a4a491c4392112116ca9390f32ae9169679189231b5e39e4558840f02fe58bc5ec821f2c9a18e431b865d142a169487a806897b34744786878507023c3c9724923826e6862207c40f12462f8409690d697ab488c4594b97ace222cc8e64b7f8c7254224acd5372a5a62c2491c923025a4a22273c66109cd248e491840f02fe2e5c5bf922312b22d925cbcb9731722f625d4c62317ad248e4918131081e256630f8bd492470e94491812d24fd248e207813716c9103e491840f239a103c0bf813717522562459c43311652ea65d497e897870af4bc14ba9a44644624accf23081f05fc8e89225081e329c6508c4719362564b3886cd185a598c6514959a4ae24444898785188e32840bf8c730d9a480a207d1d102ce05fc4ac840f1406385c30e8e7d1e0d103e20783bb12b205fc91191d1175234dc6da91691e2a592c1bf93069753103c4ac817f244647440b38ba90c023c7c8fc8d2d1e2226ae33189aa9753103c3c383bb12b205fc911816723a2494488b89131222219c42e88b117522f0c68e96571b312f0ecee924b1a5a0af47884ba9870e0eec8e8817f0e5a1c244b087730e020aec92584111d5e2f0c2ed8eb0881f25640bf922302ce47447dd8ba90f3225842078d371e4a36d473f8f331e424d5415e885925aa239c30a9454881f05fc91191d11a6a474489a9715057a103c489925712e1103e43388e92f06515438b956708864f7c20786151b5544d6c5c8d8a9a6b33bc6968d351a261e1492b8663070224443e685b51a5d2ea66bc8d011bda2ea412a9134a44b04dc92751f9a4461cb438494a512c21dd43b985c7303a1bfc9e892252fa13eee2198a0326a61e64c8796c51f7606448fc53539c3e180470851f9933e28a44db49618e5a02ae3848dd10f7625840554953a6a6187c21a91f9154a254a8fcd1f926a710d44c3895318b94ce6d00879512d54cae1fe9398a6531e641f58b46a64328e418852d9b1321ef282ad9b120a94b0ec7080dc82ff05fc944c923249d2ea670f8ba924ae384293fc131188d49660f98fc2a49f326430e8c9ca45f1e5459b877ea457005c1eb520f9232160cc0652039946198411652018c463ca22edc5b50c22176a8ffc1f3057a0d4423c51fb857a51528fcc61f1c2547368e686250c46)))) (q (q (ReplayFast.packedGroup 6 0x44343d4920f209d30aeb218cb292731e5449c497d92fa649c85084bb13152f1609c9768967359acb0d4b3386ca529a0efc6c903bd2a562e2877e83bf1b340ef4a85ac82171a4d1c5fd1789247e6308c6b18be12ecc8244b38f3616ec2769494887b022c7f842c98182032c1158024850f18ec82a41df82620a1c21e879d07220a4c1f283dd0592044c1c8879d07ca0a4c1ec83dd03be2bbc09b89a3123d0b2621e83910f3a0f9414983d907ba077c14384b302be0b245cb44b38f3a0e441f2829307b2110cb3e91d112de2a54aac8b38887b5c4425982872cc656743d2891310ce2a14599861f087a30f2599cfad1dc6391474f94711abd2a161938a778da605fa49ccb372269247ec1c826309122cfc24483910f3a0f9414983d914ee2cdc278951d0f72589a459d30f0b721772160d71316650a1e0988795050e0b041c883e505263c8a164c0332c250b068e8828707222b1cb3e4287ae22598c0988286857f1e1c3d1891d10fa244442e89190faa244c4338c7b2d662944164844533da605cd1f808f057e0b0423a81bd06a6247a143c9390da605fc3ca90f316d20a1c21e88b3262a3802459c8b30c3e2d7c6148c61222e495a459c07f1a0e445c3d142878f2a1b4c49c817f16d21a7c21e88b30f0e1e8c48988e9122230ac6da866324ba3a64a2e84bd050e187c6448c710b6a66ba143c7871d9a39a45e38a85070e66bc2dc8286887b10f4bb248b39166324c30f8ee091671e1c3d1891d10fa244442e891310ce22cc88b8d1898571e1c3d1891110ba244c43381a3222e30ac30f8d16a22f247443e89190faa0d44c5d974896d317f4304813716d2187c5f950f382fe59ac09b8c8d18f65acc3d489131222219c42e81a32a8124e609884b30f2a281487983951cf613c4ab944b38b7612cc4848393222d12ce369817f026e4744b5991d12cd624e48e8966b2cfa1deca648cd32a8213c48e887950f0e1e8c74c8913122212d4474885d096614bcb6487170d8209fc646981718f528d6b558e4c927328d46468c7b28e211144e59559127159f62dd9117a10e5a8488b566b8c061824b775663885e5d92957c147312629e2459c787034629442229817116611d2879c7952cae4abc3bf827121e5595e1fa84350efa16fc2de83b4ac8f590c666861d1965590e30f86251e9525f6c9390a113425bf44be5641898639eab0fcb5f0c462eba51ac97d0c4628d20d1d47133da111416481a3186267545ad561b8f52244c46b954119a63234a9596af2cd630445168ea2ac2700b488b560f958e58362e396078b7a39eab02d5450c762afaafcc45525b157de10c811530fd57d61bf8a78abe36134b4e55cb851a572a953d423314604a42618a6f16ae00e416892a7035a0c42465da0f08aa67cc4bc9811119557beb539696abdb57ac6ee55c7ab8e32f2336c1472d710a1e42e814714f20f1c118832d050e20b43e4866d0b6e1f32af0c38731b541563cb9054ab9b18cc32b4c838c46304a61ecc6d19d230f464a8417190532be657959f8c4a567aae5c2d1049543ee87d8a0cab8f189479d55c588aa663aadbc61b1959569621b8367142951aea07946b265d568e3c287871c6956763c287871c7543ee16890fa99af335c2e35597953a130c56846518ca2216c48e87a71beb1e1c3c18e508ca34d54b088df4831f04340c745b18b6219426c7cdc11b3a363c67984171af929fe21c98e5163e031410a8a7e9c6f1e0c71b55939716181c6b2558b825a13b2ac2c4cb09862a62276c79b09da560e2dd99beaaf700d42e0942eaae71df41cb942e8267509c0998a98aa835284aa0472781e61c9aaa0cc5f0c423192a9fc6252d0938de3c287871c6d54de30e86211f2d54b63128f62aa3f31a43128e28a6af4d5c189550d81ee0c5aa84cec90c3a3b8aa7ad4f5196a333e30e8ccea9eb189430f8f4ca9cb3b243128c94a9ab38b43128c6ca1930774864494b8f2a666c4a587b0a9a7131ca64c3951cf5530e31a9274a963312430e8c4ca95f189430f8e22a943188c3128e24a93b1e6c2dd94959e1a13c4cdf547f9c4e187471f5477a8ee2dbaa3ec61d1ba551de3128be8a8eb319c3128e26a8e30af4528546f843225a2a36c11332752c9e9f7879926a62c9aa32d7db28af5d2c1f054518f0a1e0c6e6544f8e7614ea1aec35d044210dc2485445899a131c54b95330b76489457c541d8f320f8414792d8a80318746ab53f38b8648929f7c46b0e6e559a899c4c722654f6679e861d1ee54f1679e8625197d4ece2de85bf27414eae13a826515a14e96139941aa74309d41328038a72b123c32c8a210cb94e4e23e87b0a26719bc2669132a717187c3128f48881f044c08a840e988f1894623537f8b7664da9b4c6712f7105561f5845902aa0f5a912c79f2fe107dec2c81f303ee303a901d20324494d5eb2183168453032406c8228a6a71e6423686390f7d4d1664886251d894ce6761861d1db94ca666e86251eb54c1e38b9566a5874b04bdc527f86d647c2912ccd50c4a3d4a901c62333f5114e21684532e2d480600f9322a3f316eca1192732b1d463ecc4932330fd45bec138702a2d32bbc1ee5135941a1dfa899ca0d15f9446623580dc88c3118423180dca22f19e473d4e738c0218247394e7b827239ea887c7790cf2628cae549d1873256844e89950a1e704ac59b50d78b8e) (q (ReplayFast.packedGroup 6 0x3bb25eece370f46308448988d718a630745ee8c651831314e0f9952d1f0e05fcbf28c4389c23cfa610c91311ae32946728cdf2fca32ca5c9c6290e2e5b1a528c7a10dc528b60f9847b18420d442708d508b5f3efc1a88d6e82eb16bc36b81748ca35b44a40417598a616bc388807d1c6e1e8c48988d728f205fc0ba8651145a26b43128e3725ce37ba516cc4118d2319c2738c588ca337049738df682eb1e842d7871128f205fc629840500fa38dc3d1891110ba31546218175049a49743288d931b963684cee8ba082eb1c44a3c95eb0f4618941b5891b0fae24644728a2d0cd231f413f82b900de012418882bb1b3629445c981f3282a0f040ba4c7d8d5213646db4a2d9b462e8c5168d949887310c59c8c4596de32f464799dd18f9310e6258c4516ba67746214c558f46244c42a920e923f319c48f8c5c98a72a1c2d7c7a124ae10148ea826f00fa38dc3d1891b0fae2444458891911ca16bc629951f0cd244d470e8e0b1b0e31b471d8bb5148e1364b32941525ce07cc97285d90e4655843928171348620bcaaf4c538e261e8c489885518a64b4c6d28c55174a28b4a3c8d9698a71c4c13787a31232239489a95eb18a544d633493b70e32263415d86a7068e0c4413f985298a7368c5d1913518a5495e8ea92278876287a13bc12b027209da907d2d31b8147563d0807d0dc544d651694791b293ad69ac86851d69443e72a8e511ca6004c71a50f5aa564b2471690f51c51443625a90fbb26a13da7c3ccdf18323bb44988f86a1eb1c64ce4996aa1e75f947634c21984233a44988f8e98cb5f945f64ae187d62b8255cc0db157116960708c6488c7118c2d24ef98f2e3be2847c45521e927563d789d4a0ab10dc95a40f381e668ca7f9d4d12ed93fc60709226801b02e4006462f8aba18ba51ec0f1147928de0788a36920b03a44824fc9a6fe530a013c1db004d082e31a820a9e470414a084e99811a423a721c41b348937c61e899449bd70184ce74de7883e634a6bbd7870e01359e02f94c499fb03accc34c81864a4e0255cc0cf157131c606b8d6698cb0114a054c5f8a0e56a261ec347332905461f48150801b02dc0064c2781de64fa5d3c1c3282d18be0e1862e96f303bc9964b698e1a63fa561c0eb1fe52a8619795c8947b156c9f64a37838662aa13bca6904ed09a6b908ac280271e24009413384d204ca03ec6d300f9289ec5c86631a0a33f4505c785045926165bc8417172501f6366807c8ccb366c9118dbd19e2280c20b8d8c80fb1b2403e425da3aa097203ec98502fe19943d4891d10fa244c42a807d25c257acadd83a9049a0df43b48a0b2c5239547028a371476289c6858fc306a200a43e94a27947a01f409a812916a6572c49c4a0b8f52244c970824d2b7657ac46b952b259262e425a8a0b003233f2505c135144e37bc87d85c6930b077cb98817f0cca1ea448d87d7122222c442e89190faa244c46b8a0b1b4a36846bb8d9d172a54ac0a381730f2a140c28685df255e1d243148984941705fc5b481df2e621ea448888b112321f5403e8de71416360c5d08dcb028e13840fd95ed068618a45508dd296d3077c3d4891311ae19949648d7b2e4e077c03e87a9122222c448c87d517325cc46e189f51b6e0d0c0a38db90c522a82332c6c902fe077c5b444b7896e19943434b699b821ea4489885511ae57ac1d48e530eda5494715407d8da601f2518cc6503f62d7a03ec6c900f9285e2c5924c93d7370c7e18cf0935b360c9648d7a80fb1b344f5807d02fe077c3d4891d10fa285caf589ad1caa342c5d88e0524b2319a4d6c7a9123a21f448c87d5122623a446b98b92a2254aca2e82511a1e33fc5bd8c29135a341412c8a3096731ea448988551d6d285e3d4891d10fa285c6bb8d8719da2e4492c8c40942f1ea43ca8a170c3e367c3d48b3916f2445c5d24b3983e613846e34a17984e311488b8c5493d7077c2d7cdc12bd6600a03ec6cd03be01f42d786c902fe1ea44898919123a235c42a87d510fa27ac97095eb2b7658a4c578c591be237e46f58ba7142e286c12c952b146368fc95c81f3282a12dcd028a310646673a4f5c1df0f52244c46b86c92cde1b240ef807d0b5e05fc96485af1b1a27ac1c38d7a8b5f58946e0407d80fa077c62782fbabd6550203ec4310d92077c3d084052ce205fc3ca999b25e6443c31c8d6732fe16bcbb784f301ba04ec905807d00b20bec81f45af803a16bc8c549eb8f52244c46b885525920ea462489ab8c3e36e21cbc9ab072d268e30489a2934b1dd488641df8262077a148c61f180e3dd472184e103e63b820efc2910726077c1358139121204ac59b90fb0f2a1dfa4becbed0c4a2dca148c1df05221b4c1cbc36707ea09ac21d813702722694cf4931901ee12521adc31b06320d6c17242bf8c3e3202148c1df057e529c36486d3161a04e414883970eee1df42e3957332160b02148c1df057e04e409b94a70eee1df436486cd161a1b4c14889a5068e0da41ad817f16d205fc3d489190faa25f499e8b3892fb666c4be94f501ba1d2c31c89ea85232c3413599e905221acc9d680c51f912696a53826b0572012404389a7018e679a15fc6c90da6269415f4bc5ad6e54acaf742bf854a0adc0ef86c90d9a2c34369817f0f2a0ebc09b8bc50d3e53d42e38c3d2cd6323415f9540987b1e54ccd8b69095a) (ReplayFast.packedGroup 6 0x2b6c3d1891d10fa244c42a8fc306a211d49af802883471c4c13799692e7619cc69641779cb239449648e2880c705c4031813702ee57ac6cc417780fa05c40d18063026e38dc3d1862d2e2a05fc36b89190faa244c42a92d319de034c6d9406382e201f40318137062605dc16186691c6e599426c87a3122257ac38b88b110ba2e540a38c19255d05deaf58d9c80c7018c36b878b02ee07d40d1807d1c6e1e8c489885505024b4c26c891911ca004c48888b11736051c2ef85dd0c1a3762140ce370f462464489885525a61f544728dcf01a62d8a031c78b02ee07d433481a302e201f471b87a31232239452887f709b2678c35487230e4a018c14084bd1226219c42a92d328fa199225ec7a3122222c448988e910ce235c00c952b28ba12dc59c8985097a13840a381ed03f222ca3fbc91310ce21543fb88c9a5a6372a3fbc0191672363a3c5c13702e107d60bb81a302e201f471b813703ea1b5c3d195eb12321f546f48cf9249a162c6df41f58f46244442e891310ce07d4313801916722614cee8d948c4f57ac6f241a38346189c0b8462daba636c2313c43f143e05fa0d1c1712446068a189d5eb1b45068e03e8e370f462464472817103460b0c09b95eb0f150b0e71b87a3122222c47048ed51de613642ee85b51dc1068e0b89223034507d66e68b391f09068e03e8e370f46244c48c88e502e205dc09b8855034607d49698b9a83eb068c3d0807d02e205dc09b84051c6e19a421f82e70f462444458885d123223940fa801309b2051ccee85dd0d524abc2ef85b5050211247a6866933c61c943918919112e244c47486210c5a232499d82c30dde15142a4924083eb1e8c48c87d50626373c59c8a1f03e90c4e33487a312321f54472871932d644d4352801b049a09bc27f94dd1e75068e03e87a11c6e1e8c0b88177026e1014ae98de91b7e38dc3d1861d1226235c964843f12321f542c5874f068e3e7c1378713034507d67c48f3b0e3241f20d1c31306364924c29417782e201f471b87a3122621540bac137241d05c603e8e370f4624644728175034607d431386251bfa07d48d2807d034605d40fa8e370f462464472862714621e84202817117622decc5c8b9082e338dc3d189130c4a247443e891b0fae2464472885503e6505423d8347064635ecc7e92e5075a690c0bb81710eda093403781cb057209fc3fb86a909b2135c515934a8fef3434c5c8e508c4f30a46208c6b18ba189cc5c86d718cd07d60d18a350c4a07d44f5478b9b3a368c0098da483eb07d403e8e370f4605d40d18a350b221e2c3fb86d712321f545c98bdb01a62f7a5c9c91d10fa244c42a92d303e63f0c6d9478b83ea28d40ba81a300fa38dc2c886d70f46189448c88e50f162fac5c94b9b974a004c5cd4b93abd62e8a3c5c78b0f452d8e679801319f527aeaf58d9a8f17247443e891310aa4b4c0f989ea8b2357ac6e041a380fa16440d1878b146338dc3d1891911ca5ff43128e0f1c4238a400986d729a91e2e0d1859100fa38dc3d1891911ca31ac62e86d70c4d068e518859102ea01f471b87a3146a068c3c5807d1c6e1b5c3d1891911ca1894a728ec500263af20d1c9190faa189436b8b63034634ac0698f048347244c312891110ba246447288e910ce068c5b18bcd17262fae5f1801317dd2e4e0f9941508862e4a5e6ce8d00263a025c9d55505761384b998f4096c72fac0f98b62946b28d49274a31972616440ba8a3118aa3ae25c9c59102ea28c46524b63923a21f47b28fc31a8128d60ba8591146201f471b87a3122222c442e8a35192232245b18669172528d60ba8591146201f471b87a3146a1b5c3d18c21123128d648c87d518721b5c6738a17196128c603e8e370f462444458885d146a307462c8ed5179a38245184c5980fa38dc3d18911146a315603e8e370f46247443e862512fa350c0f986d71f863da2629cd5117f649647c74c1d9f1630744988ef2946b22c442e8b7319ca33040a38a3189b2177c2ee92af0c521dac22199e30e2e1f022c8c07d0b2207d4a50817f044e31846348c6718b628c48b884d9221a45e20fac17f0b2232342c881f500fa28d4311861f1ede24c46004a359c6e334c3d1891311ae4b2448fd5b7195507d63d0822702ea01f471b87a3123a21f40fa916b0dc60abc15982a5056e1d148ac916322be4014075934122c2247c86f8e0908ee0f0451a491f82c2058c01980d705bd16462c8891e97bb38149648dfc923f52bc48f462798da31840098c688b2305d403e8bdd02fe16443138daf1c6e1e8c48988d70c3e4b2475f459182fe189cacf8e370f46244c48d87d7123a21f4313862511d2235ca8884b70c3e2f94a2e81f3282a11eccd58449088e16442708d3896b307cca0a847b33561124223834f05d251545ac97828c4f38dc3d18911116221743138c85191e32446448b630cc62e4a313ce370f46244c629817f0f46244c46b862716de4b245b346278f462444458885d1226235c31397e5195d189e3348641195213640a399e3255e177c2ee87230892183431688c70c4d314e46b8ca319ba4b246584591869e0ba4a2a97830aca1642610cc5318422dd2629c7d511ca1c6400997491861308633487a3122222c442e8cc3172713640a399e3255e2e4c2ef4c198bbe110cbd34bdd80fa38dc3d1891311ae2f7475c8ef321e6))) (q (ReplayFast.packedGroup 6 0x244c46b8137046b508c25a952b195d068e11a801905020afc0d195eb18a22e84a0a86230886503c6ee42bf8f0e1e8c489886710aa068c9698cf7082e364c8e8896885031e1c3d1891310aa068c9698da0846b006411a949d0f421b8c1f9923e83471e1c0d187a2846b00642dd87870f46244c42a86d30dbe08d414082bf25a636f215fc7a312321f5448988e90c4a33740b98ce085031e1c3d1891311ae59e211ac5bb284604a428d8797285d07c631e830c8347244c46b991d2a5501f60698d3880531134cea401980321b6c014980300fa00a4087d4af18c501f609b87a1080a00a400c807d1c6e1e8c489984d220e1b7c08787a312321f5448988e91ca2389c72a81738e32546c2a28748821f018427e88e911ae5444331952b28ba011c25a85c70b6616f429f8907242208d4087849b0f8a22042a484be8053006436d802882e33cec3108f7a805300a400c807d0f4204dc2028e370f462444489885511ae483cc26910702e257c40b984b50a3654ac9058c171742174c334965e82e7171c2de853f25a648445cc8531173905c60b884b52a5623220b8c5c70b7a14fc96992111b6e14c46e3402980321b6c00c807d1c6e00a40b98171050236d43d1891311ae54ac25a9511008e23a4a2e891911ca095c0d1866909fa246c3eb85c70b6666bc41c82bf03e2187c5e342bf8dbe3252140cc890c4a3af20b8c17100fa006401481731c6e07e414087a312321f5415f862512622fa215fcc3701a61b7c67042819c6e1e8c48988d72a56544402388e928ba24644728257034613f448d87d705020a4614886250c3e2f92148cb6b0c3a2d9a142ccbb0c4232a2119cc4b0c3e371a0fcc1770c4a187c79b4177b14a32e20b9c1730522324a0b9c07d1c6e00640b8817302ee0a445b94177b09a38dc3d1891d10fa051caf886df056628b467490f906a230ea0b9c7a3123a21f46608ed50dbe314a0b8c1770f4201f400c802902e205cc2028e370f46244c42a88c92be257ac5d041778f4201f400c802902e205cc2028e370f46244c42a88d72a563ad40bb95f103eb2d743128b9882ef01f471b87a31226235ca9584b50cd2006448c87d511d21b7c3288dcf347a36da0b9ce370f46246c3eb812b02c205dc0fa81f91792051c13583a5150e439c77793b7131a08cc0b941f99c6e1e8c0fc891283e3051c270817303d207c43fa41f991ae54ac25a86691c6e2a1c2e385b30efa04e4cd794a71072052c73641f59c6e1e8c4898ed111ae54ac25a8669150e171c76b85b3335e20e20bbc26b1c6e1e8c48c88e5034605dc12b81f528ee04ac0b087a312361f5c0a384fd21ce13840b981f303da07e401f899d0fe907d671b81f48503051c270817303da07e43fa42578cd21c8c26e86a483eb1e8c48988d72a2254ac02384b511d2517433484fd0b8e16cc3be8139335e4594a53838b0712052c0fa8bbb0c3e2d820bbce370f4605dc48941a38cd21c9459641778cd2235c71b95c7027254ac25a85c70b661df4cd794a702963a4430f8c7682e316447c380290cc201f471b87a3122604e48b884b50b8e16cc3be99af294e052c15f8e9c8053006403e8e37005205dc0b893450f46244c46b88e912361f5c48e887d03464ca43d1891311ae5444331952b008e12d456d84fd0f46244c2e385b3120e0e2c1c481f516e2187c60241f58f46246c3eb89111162051c27085dd02e607e424c8d668347353c7698cbf17f23e140f995111f862d620bbc7a1080a05dc3138b392be22e8a0bbd5eb1b9905c6173807d1c6e1e8c48988d70052006448d87d7074a04ac0b093c502e232445e58eeb2a2254ac02395f1028e13f4270817303e201e43ef82a5104e53ac878417180fa38dc3d1891311ae00a49e281772a5612d40b88b3282ef33744988c1682e3235c71b86632a5612d409c85c70b66052ccd78bbd126231fa0a5c5c704d624241528063941a0b44abe4029983a339200cc17100fa38dc3d189190faa23943d08063003237ec70c8e1b02fe04dc20280291a02034c36b8e1c805310fc13790ab226a387200cc06302e201f471b87a3123223943c5802902ee00640a58dff00261b5c705414b80fa05c4031878b005205dc00c86d700c600a40bb866900fa38dc3d1891911ca1e843ea81710f16101400c814b03ea136435499e30e4a068c489885504720a14418886f25fe1c8c0098d0f148e0a020facd0501a61b5c71d41a39afa004c36b8d86829738dc21f826f215644d45248e3b03461364bb6920a803338dc3d1814b03ea006467f98b91c0900663348e370f462464472825709b21aa448988551222678c391872504720a1441892ff10de006451d8d0b0503678c26c87a3122222c448988552dae08b496d85dd2abe55841a787d28033006451342579c6a62e468241f58cd22464472891311ae35f44f189df1b0633b426c99e32a22006425b824f04ae1aa43928d75050a20b43e485b9071e241a0a5ce370f4624643ea88e51226235c0fa874505022f741738669122222c448c88e512262154b6b8907101a0e141c182c309b2678c96d86a90bba1c940e6828510624d3c94c886f109a052cab087d32aae07e41ab42c391ae38d49648e208503235c4d641f59c6e43d4887417780c6600a014c0630f1605c403e8e370f46244c46b8d851c0e05dc0158d0d00521b5c72d4029947e) (q (ReplayFast.packedGroup 6 0x2d8eb2b85c693bf1b743d6c9df0f5a09cc37149df83be6822036c9df00d90e5e098839696c329242494b5d8b12163c5f749df97a6277a5acd1bd02da43aa59cd0190a02405a59bd9470fea038485b418f8d46063a2ebd20b0bae40fa599d1b70a0e46ea55bc33d05b92a9638087030132122a54dc3750d9a0a5a52bd0132342141c8cf49bb84422ad203ad107241601d485c4987a55a0e5414b4127956e2a6c52b89bb130e049c5524b2d81c64c2a580c45d16012986530901a80eb01d490a4a99a036472428391ca9527478c8f08503205129ce5d48b6494c3471428191c89493031c06b82248dcf428c85f86e721852136075832106aa21343f0934f287d28fe3d081df0dc50be617c970088b30e443ce83d908b20e443ce9168946b40b427f902e9463408482c86e720a128b6286850322390a5e14b848c944f41a483186e72049283e2b8865893d704e40434955ab662554ae0903c93bf277c30285f717fd277e60a85ff1f051026204903d0a0a40e2204c5090811246eb2b891b0b8d26b6118989f31dd26ae2d3904e8f5b04c43d646798cf219ec73d499da946538cb2849858b165daa4bec5891ed92556ad584ff206d251608285ac92630cdc3a1491f86061ec248dc69929a64ab21fbc36525590a663c9839130720fdc14c8459053e45a23d6c3f70f5a1dd4cdc85c729221a641cb8714920f2984300894491932be454b953291675f844aa85fd129921be79b861f195120e62df8f2e906354dc7a4861b1ea520b69c58cb0904f10ec3fbc91f0c46187c7a247d7b46267ba3e5cb850c3a2e023e4c6090bfa2fda3e2c7c50c4a621a3e2cc2f0c3e34ea1e2c7c50c4a0f123e2ce830c3e31d23c5c78500fe187cc5246d5a9822cdc57e466fa8aa5e0c24d85652ae119463c296828467093417a401984660064096810e8c4f04b4aa0459186a64c3a2a2c09701260c6226ec711012e024cc8f8316897b4b4c627444da51217f40fc432ba8ba5b24a2a832b0f950f1630e8c78846708cc1e2443b8c4a18743108cc6882f180c2fe8f7c878b006480e812d07170e2ca5843b99d021884749438b8c4a26aa189c44902920f1213bc0c1019a0dea119c131003107d63318a930d0d05d63319300829704b400cc019029605d45d986010c1238e470d942309da53fc25a8e5922e2394a0bac14b02ea07d44be417583ea05d400c860702964744b5641f582961e1c09b8fe91b8105d600c860102961e1c3d2891310aa05d4660861f1ee9052e0fa814b175618745d641f58032052c30086090c0e07d413b91d1046509de71994ff1c2907d600c814b0c02182430381f523a21804119ce210c3a38c20face491c66385427694232dc2392a0bbd9a50bfa2f8c30e8bf28297052c148814b026e189a0a5c14b00321804304860703ea08cc2c8827723a2006430086090f0e1e94489885502ee0c4c5f08c9a862704dc9698da882ef00640a5860103ea08cc3c387a5123a21f4489885525a61b54189838b02ee07cc3128fc31e810e2e6a4861f18610c4e09b84dc84ef09dca7f8e771dfa25a432842779d2625a486a423383ea006430386090c0211348e887871d9a1e94489885525a6367409b861f191107d60fa91d1003212f409b860103f107d600c84bd026e181c3008276829707d421d8a1f04660c4c3128be9046607d421d87870cc6105ca6d925f06fa0e1c25a824d0c3e04e41dc814b17750c4e11981f5087615143c38b6f0cc6105ca6d925f06fa0e1c25a824d02720e2c5b04235898e13342dd8312846707d421d8a1f0cde474411a86250032180479d82330032164430081f508761e1c331841729b6497c1be84b5049a187c09c83b902963a4211ac78704661e9448988d70032164430081f50a8a08d421d8cbd18ee198ca6d925f072612d412681390717052c1dc4233803218240fa8545071608cc756438b8f0e151400c860107161e9448988d70c4a1e2ca1184b52a563b0a3c5c0190c0207d43c38ed1082e0e1c7338ed10cc6536c92f8139096a09340a59292871732241c58c8e8cdf006430386090c0207d42a282770466199677e86518c4a327a13bc78721aa0e2c6694233899209da0fac545046640740fa462d97c617f45e842338032182430085450f0e1e843d2891310aa08cc31694ff251118b636d92d31e3d08ce3c387a51226215446b8233284612d4a9592d32cdd08ce3c387a51226215496982328a8b04dc2a286278f0e1e94489885525a618365ce861d1731174e5dc861d177516463c387a5122221741c38445078a05acc734545887e287c25ec019097a18048e8901d09bb36dc30e8dc6897b181c3c387a51226215446b84bd0b76171c25a92d32a56377225ec7870f4a244c42a92d32e51113676794ff1d65105e3d289130cc6536c507890687175a34a1143898cde421a1c1c7172ead0d5e2219756869f04d40948af8834764748b840198032068c186d6f52d9500668e880188587188472742bf8932317a140d2c12c55068e00c91d103460b0cb5941a3869e1e1c14087a312321f540d182bf03be0b0c00c830d29fe474466c91cd240653bc069996b0a8a163c69e430d80320b0c186434f83461c4c15f8a73003216ec13b84cd098e1a3c189ca992c550c368e88c8c858704dc15fc7870f46244c42a801923a24b4cb9342818dae068e0d1801924a2) (ReplayFast.packedGroup 6 0x2aa5adc387088a266241ec4452e890ed641e842283ef10bca528137072624245ca842f16ea110c2128115076a27849498271049a108c16d82bb1796334c0988cd9022a0e4c484826b127259845ad954103ee54fc2708b6d1e712e5666c8393085e2dd4221842508460b6c15d8bcb07f20e4c484811519a62d6c5b6813912722e544f08e370f4a246448e87d510fa2f4461a8cd5195a49342a6917097a307cc3128fc31a792db631186210c0e07ec3d4891d10fa3f0c6174b5bac3e2d6c3c383510f4a244c48c891d10821f5443e82f32f423f0c0d28b6c96eb2f2c0988b7519b25504aac878731ce5d140f98c3496eb587c3c38b5b2e8a320c5ba4b5b970e188c5ad4bcb84d632325d8c1fb03e6336a124c92704922b26b4d8bcb2f39249e2148bb12f39201e56489270a1a201a5e6c5c731464e425e5c0d705be2ec2550c3512efa11d48d7902b23d221ec07685070faa2a84ba44bbd896a56f25ddc1f3187d2ece5d9816f02d63f725d9cffd02da43625d8c42303b610a25d2c67717492ea62ba93c70dfd2e9614699bc974331146334a05940a30925ced1132236140c7f14b9b8b0a566417791e6972b242473d418f831e3f3a5a5cc3f0c3e35823aec5750eba00dc5a54b93a84601b25bbda31044619725b9d86902c6074c32c4b7182722a125b3d2ef09f110d65b88b6708692dc690c90450a12486a5b7d7bf2be52d9e2878501208d2d96d2c90da96c738345e78d2905323b62344c6610d4a52ac3444b5d84e665525a5c67d0e612d265a485050a2241825a4d0690a1248d223ccea91dea11e472e4459a486116258fd9550e162abcd234a85941a2a12502ce61028e3e4a4c3d0ed0a123f5a4b2c5ab12a92576910904b0a0e487a491cb770c4630523aec4f52ada15d406d916e8e631c2439886fe86f7035c062837a886b412c281921e84d7259413543b1813a061c83742c18e761f02135c2c1076201d421a827304d61b7cbb243b185820ec41318075140a39ec261949e8763281416082631cf6595c33e83b10efd13be65b83f58c3e3d3a1eecb770c4a2fc21cacceb0c3e3ec21b2c6010c0e3ce2160c3f5255a60e450280752b0a0d9203ac3f500e908ee188831b0e1a652a03ac075086a4a6c24a8075009603fc098808680eb04dc160983900ea1e7c1fa8391072a0f7411d8489052613ba35bc03527e513bea11812b29ae4df4ab7439580ea60e43cf839102b216eca119533251a2c3c349990a858313bc1ca843505820fd424a822112462c7c03a44ef86ea0e561ca826b09de1d741ca8057086a0fd424a930900ea4ee41398263167e1b8c3cd86b689df0b043ae84ef06c210d416083f5157a01d4247820d01ba18c493a491ba8461284786439587ea01d41ca8a05255a1ddc3be8435092a246c98486b78d6e17c21cac3f5058228141ca8485086a4e52277c435090a2a6a1cac36107ea10d4956839505822af450287770efa01d42479309041a17c406e84ef1cf5248e21a89092a26260235bc6b700ae0ec413186ad13bd1ade35b82b8923710d44c342c192ca0fd416093b900e919e649185ee858319e416083f5140a246c3714679940a01d44ae84f10cf25324843495d940a01d433c90870f3604c4ab942c186ea04c41604359b1361f94428835926ee46aa160c43507ea123424a81d5044a03044ae843507ea123424a81d5044a030403a9309169201643cb85bb025666fc1609a389693508c03a418f831e431a599d1eb21f246c48f38b489537197432c810727f228fe2b885aa945b4cbc2b9946a93d7150c77e49dfa39e2d2c01c492381b20c52355d12529963f9a03ac13700e9175e81991f70a0e47d22c2d07f334e424a22ccf351e0e1634794407587ea01d21cbc1d12f3a61b432e4299828e41ca059cbdf17a216345eb4075826210d403a89eb06e603f424a4075886a0e5ca528397053201649418075025660e49569293140a0e54a698aaf0dc602cc22c998d057111663718333127902ce386836728861acc15c4075886a0a6402c826b072e4a0c098827308b2281405982631cf6128425196570dc66134156829f32de0ec435594430e0e65f4a5b849503aa4aec2c28abd1496155c944840700e916162eb91cc80eb01d4204418f8a22141c86240758b064a0403a9041202a3fbc81c90431fb6063c81d407580ea2d642c2816d0a1244022c2d215220e482c90b9211031e453203ac0750a124d9c8db920d2296440419080eb0b9e161203ac0752379175e2d384098812175a3d6c5051fc10fde5ae8c130b162f9a14cc3f7053204c41398459140a2d8a14cd9b904d609c413182990eba2b423a8d28b29c6522a14cc13105310e5e21a83970ea260e4956875d072a52443d694d315361c523d6c3f70ea31d441cb843513be25943ae8263124639ec3d693d30caa0ec43db937c925b2ccc80a480f901e28b449649df8f5a277c34d949093bf0e5cb8847ad872e171c4b296570ebb24244c044598dc60a7c22c4751872e04c421a87ad30724ab4949984d0efa1ddc1ca89811cf628fc4ef84a129221d443ae8495253e4a443dd4a3f8f5a4ab41cb9839252626044ef94d3337228fcb3949df8f5a0fda496c92d1fc11eb63d694850262248c5b289df00da4a7c94b827302fe04c40ea82250182098c73d84a10bad2d963d694850262248c0ea82250182)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x21dc43c810f11ae2184cea952b1f210ed6b16865a8727499497c87bc85af338c0f98fa519c63a9c4328e5684972f046128b8f176e2f3c5458c22826727f409b813307260ecc49382db121239ec12594a507f62dc4371424b898e2d72099c13702650796bea94290f85034616e92bb01a104ce1fd80250266545c1da4133804a0fec0f28961072a04e41d982af02560f94c27826b004a0fec1fc8b4b270e0ebc0f282b7054a0acc0998b631f8a41cc3d8824b0f7a6444245877f129e1c1a125c7170de6030c125816912e62fba099c139076604ac1f2826b075e079404b848b0efe283416b87b10dee04ca1d8c6f716d9079609c813703c90bcebea92f103ba1f020f2c3fb004a545c41e83fb055e1ddc3b982a50d821c2c37181e504962a120f2c3fb004a09ac0f282f30f6e0cec89786592ce50bce1f281e50f820aec1fd86c10e161b8c78893870f2e613c3ba82a507f200941359673150a0b5c2e386391426197425a81e70f8a0ccc1ca83511f8611e443b887911ae210443095bd05e659145d041e5855e0ecc788938707ca1e5cc27826b07f6009415b82a505660fe438b872d0e7a1cec3d987b50762079c0f280dd02121ec438592670dc6147c33949838e021c0c33e853a92df4d443df4965b0d21efa339cb630ce60ec2483c19903b607743df47dba5760cec2378037345119ce3398fc520e628140b48aa1178211145db467397762e3a199c3331d950ec61d88d291a36344461f88651ac10ec61d88f6d01863b2a1d8c333018633ac7d88a0507623aaa199cc971c1a39bc772809d06650fde2f9960284e700e459f81130bdd077e5b480512a0100960128b0d04d627f400c41338f7a049e9f887ba81670fdc059402583be1b2409887db03be09cc09983e5252600949d283910dae1ebcb9d869d0db6509c3398139025639ecb69928f0182049c0438964804b04c4099839103be1e6413983e5284e09ac02c83a5025617143bf802515f11f6e0ef813307222d74338879915291a3601f99588667061c842413383be09cc13580190ce22d74c80813307264a4c15299bd098e39ea099c1df04d60064099870b0d8105de3d2891310ce05dc30486011ce638449258eae846b1ea44898867021e0f149258c868267077c13580190ce209cc5ae9901026608d419941338ce21c2cc808133284e128c2528777348d0cce0ef827304d6006436b86710db61c2c5ae990129a6131c73d8131025617143bf8333076f0d8c1bdd2f301b262421b1c7b330821bfa199c161099a006444a86d70db62f4c1138333018a0dec04382b91ff64924c0f90990f6a5eb45be433380321b5c71b86db17a6058426386710e160ccc3da988108dd0cce11380190582522c9f187172492442c1998ffb056a5eb43ed433394e62eac00d8bb4858314ecc3d82c083ef1cf4a4541df83be1b340fb42c98f46244c46b868d24ba52b47964271a6a62ad20fbc27103be1e640fb85bb02720e442e3937d0dbe133a0fbc271066607dc1c8879902620d8c164827105160e440ef8bef0dbe22ca164c27103ee0e44199813106c609fc0ef813705921b7c0bf878b195e1e8c489891911ae23941db86250c3a4b2466643b790de20b426c90e485930ccc0fb8271072204c41b1828b0f3209ac1d282c917dd0d8e3cc99c125822e5a012c0c10196088c012433383be46040fb8271072204c409c8bdc84e309ac00c81df04e20edca5242718262077c135801923021c2439681f7252604e40958aa509161bfc93187090e5a1b7c1388363066600dc13142718ec64b3415c4263b08214ec3e080d924f9077e0fb8b750722077c0988b7503ee0e443cc890723a225bc131827113062f849618b0f2c1d260e8e88ac692df2dd41c889070b7647440fb8131026e4a4c09c812b0b8e12d45638ba5178a23544708c7b10625acca7a99810f89241e0fb8b7507221e640988bdb120e25bc14f98c492df1e649608bea920f2f6c5e8826b02622dd40fb813707220f643cc9293025654c496c828b08da2fbc06080cf120e260c3a187bb0c7e2ddc2c1896f13a623ec47490a10f8a262c4d08993149a32ba4b7cb050c0225ba4e9d24d0e92276438c89d297df04ac09c803926fa58325edc13116ea07dc3cc839117b609c45f0802d17d70a7ca984be187222f760958ba497b709ac0988b7503ee04dc3cc8391283604e409587af174a025c04c80cb0e062bbc1ed87b931222b1a1ecc79908d60a3c1ec41df8f3a0a4c0ef8677026263125e8cb75026e09ac3cc94f5190e1f1488b87a897971e143c18f84974b1e64245877f318a0a2c50646a78cc21a9a5bacb75072607dc9498263121209c43d0812b16e224e43714b7596ea04dc4134b6da19e1ef20fbc26b07ca00640fb883d8e121b061d987b0885f59ac53b43b58b760ebc095813916d907de09b83e504d600641da81f7003210bc3ca87390cee0a9436085f3126624f48f2846f05ae4aea217c42f107a3232217c78310610ed609b83e504d600645e583b5072624243ca8677055e2e94b03877e876b09ac64383e523a238dc5e5842f0f6209ac00c8393085e1f14a7a9745088610941da90a72f392f2e1f28b7584d604dc8e8801916ea2e563ca87390cee019cbab863908de664419d86c10be624f25bace37190e20f63e294f5078a20f40874b6d891658aa055c72d0f2e) (ReplayFast.packedGroup 6 0x1974c3687fb16060ae20fbc70b0f6210cc93499010a4a0ebc0fb89b6901f39947318e672f5e39aa403c34f32d11f6eccd956934011d663cb84788d831e0c3c38e4a8baf30d43128d3c8a6f3e74c0486390eb112f610689ba890f4cfc7f483811bf1063e3d2891310aa12f2084c18f14fa042223ec3fd043e0214a81832796fe57ca084c6d702121b6c193843b08fa180c8e6447db3f23d12193c1090db64744193886f0bfa4a22193d1d10c4a187464e85fd1971042608487f708760426a7a86db0d9247440848e3706174a241858c2b105a5d0c437430b8c4a187400d8ccb0e323332084d955099a131c08485bb0ce264043cb971b1e32175a084c18f0212209ccaa84c70d9238dc36d86d70e1619c43d8824b249211f41fe830b2726121c1b1865d0f7a160c38b8537064e3c4c3008bde8413082410d86c088ff1154216970705661242084c70b0f62063ccaa86c90496492436b80250212209c23ed955099a131c36d86d70e1664041db845d08fe608415c865d266e4e8cb2643b784960b04a45873b076e124c1b98a5d0b5660221dbc20d04421b02084c6c9098e225415982b708fa121c160948b0e2e209c1db810930121b021dbc5831c6e1e8c48c87d5076e1f6c3a48cb48fb7187c71195eb1b710ede48c87d50c4a1d2466742638c72037211ac32308e6213a0c7c18f00326554338827916d208d426384c9003219c413c870b3202640c36482cf05a62ea41318a0d00720edc3ed879725f51f6e0928bd2876f04941db976e84c71cb4131948a846b063c00c867104f22da4caa84c732060aec11a418f8d921b5c00c818f32aa1334c8084c714de175e3be87770ce21c2cd2399030a76036cc3e44bd821e4b4c1c5418f831e009400c99550ce2132426384cd2e3638dc14292470f4a244c42a84bc850b1c2c33899010f62203c220418f8fb60064338995509925c6c41e85a7031e33620d2c2ef2189063e71b87a3123a21f400c870b0ce265542648ba92a32131c01299010f42063c8e685d7241642e490982850b1e069469e8fc31d81175e20282a5337a04920c7c7a312321f544038861239a0acc15282b714ae063c54c85d72f8608c4c4f914e90c347342c592090c4a0a1241ec7db0032655426684c7099219c43859901101f640c16d8a0d024a0edc3bf4807a0fa254cba48eac8fb7009400c84410e161ec21d5c3ab2af11f6606297528f67029cb04472ba6fa13aa356c4432acd0b8e356912681a303441714681805e00c4340446d8f32035c23692d887bb0f746aa46f38e72607a360d90109891a26062970e816302c4a23865c8bdf494caff85ee8a6315cc2b887c089df19dc395434588ce0b641a2409d85aa027450344eba51a50aa262c73d0e760372179c2192bee0bccc5444b98e1253f223cd4f712e90fee22e981087f31e1c1c387d8865712e419543f5849200621f2ca130cb90f761ee86070bf22e0a1eecb870c02352a1d9c72d0e124ffc37f8773024d0a1690184d905090ebe2629903072f1f6c1604395a16a12421bdc0d701b2117c79343779efe1804608406daeba537a012c06d0da204dc01242498e7263640339757059e0922199d38933b90b5e1bb82c4824f0e4c4d7812685333d843108fb680db04dc036428189b21a22093c72d024e3742135c7050dfe1cf4a6f424bb206128c9f1406d80da4a0c012c02503e313bc312913083372a9409cd44f0e0904ce0f897cc82574744b5240c38b860a0204ec773303901b609b813300da0274543812b02720ebc1f285bb2c56066c3cb83f907f6030c37184eb0be267c4a11419b94d22be204ec06d150e0fec012967300da0acc1fc83fb004a066c4d3809d1815066e056963d0cb9027613583e5013a1b6c012813307f604e403682bb012e2a1416882cb072a066c2e3877525b24414124c63908dd066e25a85250cba079c0cd8ef11dee3bd438c961683370b5c08783c5088a11e204ec06d07f6489c371406d826e0f94036802502660fec1d783b3056e0acc15783f9270e1e5ccae91d10b7658ac124839316960504491406d87ca01b436b86df32ba009409983fb075e0ecc15b82b3055e0fe4135813727a60f749c3817f033634a464b8e0d1d963b6404e85ff028e41fa0cdc24b02fe2b2401b93d109ee203c08781470335092e9c38b4b021e0f14222819b028e675483895e310bd066e7a1861d1ef1030e18a936f0226501406b80d91bc101b603683fb004a04dc8e8967280db04cc1d9976502660ecc09b83af04d600941f283fb07f20abc15982a5056e613c095938703362b2401b853f0db6302c1bd80c30b4e01b41138333176235cc8be40c3804a0fec1fc86db18160ecc3d8869507ca04cc1d98137075e09ac01283fb07f20abc15982a5056e613c095938703362b2401b84f70a7e0dec0618299072e413c21285830886092a061cf35194e3ccc7988d3703e61c64061437b9a52325c7068ef71d963b64772809d028e14c483d42999f823db47d88a050a622e72125d77d0f89066e0cd976504962d2c36d8299066701b41138b9a8533092c3d886950532528c1bd429996960e5414c8ca71d763ccc73f91ff1c3d0a665a5839506662d8c8398fc505320d440b4968b07e90cce17092f9018e036cb2c83330b560d444078807206205a451a4673a80a25ba14ccc6f187e0a64662447988ee)) (q (ReplayFast.packedGroup 6 0x38da0c7c02523a238dc0c74483821229421b9c37306c2403406e440b8d9a102a0fbd49703ee1242205d62f0dbe120c39b8581292e12f432e840b0cb1160639a84550f7264448478abb28e5120e1ba84832f2e01a43d782c4890704240bf8375004a160424186390c6e5e74b7f98fb21ae1dd43de845d157624222c0c7092a720b144b087c10ee665fc1b14483a65e1f0422a82c532221d6c32d8abb0906160494d997f09ee2552162c2c50ec6167c84742578f12095a33dc67b10ad0a5633d829486bf1c441af495f8b764a9a215c9f70855106620c8de6850f0ff4143435d81820d724acc0252795158e0e4856292531c346bb48b381e24daa42bc39f2b9520f658c91f8881f0e84207480f8f32344a403c70912b11ffe8448a188e771ebc42b46e78b76563a309c21b092516be07d80af10ca007cbea43b1b4020ec449e444d85aa6284ada440d88aa0b34c1b98d514721cd429895e6881718e4514437786ee17e43038bfa87271ffc26f430b8b460204d134285b21212c2084c6c90211083664387c5222e53d20b9c4332d81042636d8109041a0a140b98393087e5f4c40384cd2fa6131c54b879906162a721c9c173050a1e841c9840b025a2e4a205c39302e60424226840a87270a141c9817312d200943d4891310aa4b4441896b72e4e0e04b6b916488172f4c4af944487276554338810932020d063cc84cd098e2a5c54a41738db60a14084834123a21b5c09681731166184c3cc84cd098e2a7454b830b8cea2a520b9c109050a0d0436b935323a204b4206817300561e641858393019a16ba0b9c20d06820a1401586d702124d4c8e8812d061600943d4879902e6103448c87d51222244c1c98641033e4b6422195572166079c4b986370a7a1ee43098095003a00b404980c11336021c0af98a90b561a7432f840b0dce1cec88b89d30a9a26fa39dcdd7045a20f2373c0930dce28c4cc99189125241e44df417392321f5448988e92a1226bc39d861d02e63b7a39dce651a3e6604762461380561e649a991d1025a0c2c1c985af8b8e04d43be873b1419103625a86d70f52246444b891310ce04241428341004a0834015935323a204b41858799081a030406680cf0b564b64221880f1ed6555a206c4cd098e042454b8799050a00ac36b834126a64744096830b07261cec506868f0efd102e489886710aa24446e085af0f0625d41c093550816103440682e90c2635724bacd19222e20f24b9c7bb287a196a407c80f12ea25cc55689af9d8e187477049a7aaba64ec32c44258732328421249538516018a1a0c1090e166404caa8671089a1e649a983411326133426382a5002e2a5c1f0877f12a644124bac9751a41203e4078e6c92eb34744ba8d1e9343283c32e49739b3a25cc6cc444d825a0a121a0c79932aa19c426684c7152e57945d24285850a0d0436d844c93371e143c18afe850b0a14413430b8f320e642329567283a3eec00b4285850a1b5c1a086db0f160c2a0a9c79907321194ab3941d25b2054c19e8400850b04243cc820d004a6404caa8671099a13242638a970efe283412582db05a62584142882693276404caa936911290d0608494ff004a0d04427498bb406213a4bacd272f5e34924b9cda51b365ebc6d1496f8b6a20324a9c7b927761bfa108c2110929248e0ce9456841b1b6c10649099452197244ac4cd098e23222c0d76d2d7a16021a0c5bb290e5f7ccb291f2866f628cb0a420d841a04241a0845b0f3255d419b83750d926262437d20107b5219610c8439231d2186b269361020e28fa227d14d23ae113c8fe43418d920d0214ac39b052917d64ef80390efa13c42fa4341868210e4084845b26b91cee145970a8683083408480250e762184a93845b0926075caba8799109e1b5c96c834132c248aa185c30b29e9218639d810908b6549c78783b70926680c942484fb3ca16eccbf9225027520e6a49993b07ad1cee1f481088c5b0fa415c43db843257dc4cd43d987d21dcc3bd845b07b24b621dbc21f32ad0836084867132aa131cc8084cd152e54cc10683e908b61e64aba952732060f6c34481e120ed08361068108872f18b43048e7c841b1b5ccaa84c709920fa422d83b683ef0834857417788b61e645a3414b825a5cdc5cf410982ee0c341cb8109029610e485592690e7607da3edc77510711cee084839702961b6c437439782ee0e5c18645db8c4237ca243c6211b010e5ecaa84c732021c2c0848177004a1b5c93487db23a200acab18e370f4a24643ea848704960e5ca4587170e7a1cec3a48a332b29121e71b84871b0d05de0bb83af804a1e1c7f4972686875e7cb6642f38c4236420bbc1770e2649ac08441778dae04240bb814b24d242040fbc6db31e24b2c2b8821908722a6c2d588ed01f61ee41794177868604243c3870b3202655493487b11df207dc1258433057604b40bb4343821200acaf581090dae1e1c3d189190faa0ebc0a582192112213c1a18911116223944898867004a370409686db10c22194437861d1b1a36dc5cc95e1028e176a437c21908722a6cd074865804a371c6d580130d923752430ccf10c3a33d21a1c6332b9a0d0c516484f8f0e1e8c48986d7004a57446eb483d9d3e187474643af8dae042401287a10e166404caa92690f62092c219926303ee04b42638405072e522c39d873d1466) (q (ReplayFast.packedGroup 6 0x7d4751434b90aa4d7c2ed430786ce0fd434182192b4a23b4d07844326be4744a8a853902fe5494964876d177e600c53c8e9685e71cbc3d4891302223b6c1fa868305e6610c681837f0f0e35143d4891111622174934812d23a21c545c08d3914f2051c22183c711da24cc1a38d4126661a8c69d85b50bb90bce3d4891302223b6c17995eb0c423422179c72f0d060fd408892690e2a04b4179830702fe42042d143078f0e474437287a912263b6c488885d12321f5444b88d708e212ecbf295510696162c83e8307311e145c2b48325158601cc394884906a90d2e1bf8683171a354c20685d714f10bce3d489131db6187468341118e5e1ea448988e911ae0fd4934834b06ce1c346e086632a2254ac12682f31b8635ec088845503560c4415d86eb276e1c5cbab8dbe82231e1c023824d24d21c3417395871222217448984391b1a0e1ccd785b3093a04b45cc83570922110c1fc83c3022220921abc1e7015a138418887591b6d0bce39787a91226235c1fa926906961c346e0952b096a5444126866306ce23a434192c902fe04b4a118539090e0bcc0d583110576152437742f38f52244c46b952b0cc6244442e89190faa23a46f1963b2dc60bcc38b8621173e37246ef835733a914e610c908911da117469a434b87ea0d2cb938d7b025a1ea4488885d21022e648e88db7043210e46c685a333aa110c54d88ec86975c9c1fa908107ea1cbc3d48dd723a25cc493486830e2a1b94ac3891110ba24643ea88971226235c238819f105a168c0bf84b709765494bf2858b20fa144c28b95510eda199cc47856901d600fc1a388ed088626641e1834b064a56b4426434b922622841a589210e5218742aa88f3113a14e22d1c2190cb24b2c31c85a30e6d20b630e8d7e90535b3c0bf47f7ab16139c7dc478b87ea04b43419729173e16ec30485c702fe13b425a97a88eb75ca42768ba28e7b07744c7473790ca21bc978472f8dbe1a0c1fa8439244652941ba87370e5e63ecc23817f0d9a1cf45e9879702fa29fa39ec30d0f0e1e8c48988d72e4e3b6c39e92c91a82139c68a473787ea0dd410c908911da683c22e845f07b6488c39b473d9ade5f946a147378b5e26da318c5250b8d049e093981c8baf110c49945818b02186c30f8c348b03355c3118c3287eb00941fa447d806a065a21dc057279e04ea206cf8d1ae23b6c48987a90bfa18040bf847d183d0fde3038b9087eb0e2c1afd3cd031d0bee80e8e26831f063c0848cae841b1cb499741dfa6a61e6426287bb2ace18dc88c418f804a08340c787f683371e641fa418f831e066c0ef8399071662e43cc935308ca559c3e284312ce20eacabc8c713132494c35d41df833608341c591d1078a1e2c20687a50c3e244c2c08910833708340c7819b05f6077c21d873719e21e642328dd106be370a17dc20d031e0bec386838b07ee1e648e883c509ce0fd49c543f798ea139c65886770e72680414983f68b0332cc6248c750973198c116443b9b3662e468f442f8f3268da14bc79926a61cb48c082968817518c96e91f0841b0094205818f08ca1884312861d041a10ec30e862100fe559cb23842f0f4a1c5c331854928b508360c784650f32066c0ef8dd1041a313cc5c8c34841b01fc10687a4885f591c1f394da8817102c1c5861d078a10ec206c07f319e591a205c18f05f61c341c586250c3a0f14273843b0f32474466583f58e720a4c36984ee86bf4744499911728a21e9214bd3ef06be1eea124c3bf0491063e0c78025189e4074aa0418f852e066c0c7810f0f0e1e943ca820d033600640ef83f487b345ec8f842978336006414b927f06df009417dc73707150a5e01282970d9a0e2c1e284e710590a5e08486df02fe12ec36686250c3a67820cdc19b0212334c14b83fb05f6066c084840b086e0d9c1b783fd265666c4369849508be16040bf89790c0617f486a436f85f60a5c084819b085d0a5e3d0819b05f6102c1b3836f021261c414b84b9081a0f6225cc43708aa47c424898d514924a7c3a1975a881b45fc36093fd267d0dbe1b3819b06de5f3c318840d07fa1b7c5e984b90f2e16ec23c440b83360f6420583d9033662e42eb44b98e221cb425c82cf01f6230c41442fb8eb60f64c38819b05f50a5e1b3843707fa1b8c042829700421cf23adc19b07b2102c1ec819b0f52244c76d85d688171884205473d86ce0ff421b8ee933624c62318d7cf015a56c2205c40b317234f2205c623317230ba1ecc025189e066e20583e90eb60f6410f845b2a4e4d4caba8f0f076e123c738907706c21ebc06e88610da600c4016801d0f324b640cd8483854665821ecc75b081660e422d87992a4e519c9a98f0f0c56120c147913f1e490a3e22d87992a4e18acaba83e90e7a0a3c1ec922a8c570fa414999d1292664ea139c79f28463f24cf284c3027600cc016811304e618ac3188f248eb7102c1ba875b08b60eda3adc40b307204241f4837523a2116c9a98f0f27de124c11086df2a8665d486b4327843e0ff4042832689671ce4997440b8816042425983fd043e4d84b268571301e2dbca1184b5195e56942cf93130f8912ce084875b031e12ccad180252cde3fa4a3a475b831e04242cf8737086e0d9ca8a84b333360fec0fb96470f16115433187a5318e0f1239bd8b90f89167e012838a8b03299c99044bda3a2) (ReplayFast.packedGroup 6 0x6fc8df913b21d6001c8c193a905de2bd2003c11b0182001c2e485e90bc6137c24b8874800f046c06280c127d237c41ea8b0f26fa090400345efa6c6146406484a1253a041c8d683250202405407d909d007a022c082915b237a05bc2f7943321d619142b28833a4de46e2322c1bf01be20ca2f7c101202a04148ad91bd02de041c8d6832500be03ec84e808b01be03148df86450ad6070c986819f034217bc89d484d862a0cfa325c78f2ca24fc43de42f185e2423442146498c9619343248ffe8c97520c325939a90570754115475984c259ea37fca4b21a10f7e54b83de86b709bc1ad46b78382234a355c0a703bd17062da978a8a6b3eac30e8f6689f3077457344598b761164a94437392ba0dcc42644f78bfe4b6a272c7fb025a5132248c3bb02ce051c241984f223d120e27e84f92eda13dcc4a803502c21aaa1ebc12d031d0f4e010988a86e71444284921c85471c9429a429f87d205da139d901053e1a749b48272853f0a7c0728490853f64041f4837284e7640436d869d13264e84c80869d0d924da4385867132021e7c1f48025142600dc01185c1232209cc1e9875916862c7a139c0230dae1c2c33899010d6e1e7c1f48273006e116c82d83d70952128414f86fe84e700e454b882a82a34fac27292070d4646d2072c45b07d2054413980e5076e1ebc1c380970132120c382427387d21a7404b802d0132032c0af96192fce1c14151997c82a309cc1f48157043e05440c2427387d252241394a19855a063a509c42d0732646c4b34a0f826a2832503c7970f75281610c972a93fb4ecc3bf49df8e1654e24ecc6d902fd274e4c798f693a30af4aa3935e93770064b6193b6935f09bc08448939db6224a4d2d6530849266621896c0931f0934084497d8d0605fa4bcc10902fd25d623287bc92e7666c9a991a301b90f261e48404888306d4220495f82264df443a492182220062486d0410c2e3fba479c6d711e524262f0891691e708f4012837691e308f4012827c91c752343bd9962919709540128d88914317942f0928c861f014ca799325061e1ec2437c54f24f64f02150c6b129c50a7e150829f32a921962ac85431219218620e83a28acf200444485d50ace64b482b4857808201dcc0a80e922b907560ea81d72bbd1cce5d98732909b411c28290489093409c8ef850323b913be39c84ee905b14048164829a2ea45e42819004904b1a24bdd47f7aa7657f23c5c0c727e91de6791910489f313e427b80c926e51dc6cbf813b152e2f623add4a329c61eea3acc26f11e112461f484908e5f4d0c1d643b18eea0ec234ec3e90f32116ca93883905460fa422d95271e1e09c494284928ceb00cc13cc01f04f9099e13382790b8d0b46168829484cf1c4c33a82670d3909e63bc827914191ca6a8693568d835f7c274812489c31e7c2704153a6a6054a333c125141a65922edc2b10d39175e1c382708b671c2c93445af91c61baa0cdc2930e72694ca9a857b0335168e21896c48a734d1c38b86ad27bd05de21b81768a2f1df41cd839d3146565c09d448b8cfa064c2458b5701525402270c39d2fdd1246a938f0f08b655d494284910c7d12763d7849487bb3c3c31f952687870e6c1ee4273804a09cccf283c302751246cb9979a84e71d54139884e8503095414043b18ef21df45cb419b85261e640cd9a530e721b4c386928b134a0ec2243d8a32b2d11660ac8cd087870e7408983c2882f162cbbd440d88b23ef44be8f3487ef0e64232946287bb0984a03428f8f3268dc4b04271a8ce55d422d8f0f26a639e4138828f01b90f0e149965a870f116c787935315ce01a21bbc05704f90dcec68845b1e1e62cc573861301b90d5e3cc846513a10d2e1cd92e8860f63b42fd42f3882e2a7a164c1352b2d08463cf815724b64c7a0d5c09733e9049e3ba8779024d0446012811082671e5c2dd8132829728342e541118222052c16483f506ce08440d582f324d21c34183834b0c0e2eac5f68bb90f0e633a1a5c68306ae0d2a179c3f506ce08440d592690e1a0c1c31082f2860f402cd0742f38d060d5c3d28913060e0bca1abd6f10d8259ac276817e860f4ff446b830d0f0e1e940fa891085e70fd43418ea310521fdc1bb42c98d06052c1fa811103561e84c5c812d07ba1e5c2dd85c7314666fc25a84a122e2133cac59592835706ac161c3670591052e08883f505860d9c10882c92e521e2c2dd86070b8e052cb70875a8593086484498f111da683c3b842c382220fd40d582c30f0e1e9448983f5022206ac46b812d0f165ca430385bb02961d6c5de85c68587360409683f683570864c7892cb0c6e18e41b988ed341e16bc1ed411182221cbc3d489111226235c1fa82f306ce0b0c10892690e1a0c1c22a9a0f0356525c0f383570f0e0dfc16481f518862fb21abc8e911ae38b47159511049a0c4415d9783276e1c5cbab8e28860f1ea44898855060e4d7c3d4891310aa3adc745434b9d0a633c7aa430790aa4d7c6f7421188720ff410842c385e6044439787a91222217448c87d5122623a442a88d707ea0c1c934870d0696115496982c285930d9cd07820508aa5b6493481ab0e1a4c74465895f2a8a41dcc8c82c885870b0c3108e4d0cc654acb1d96e30706392a1a5c3f524d21c343d4891311ae2154488885d060e0d2c1bf862126be1e1c488891311ae)))) (q (q (ReplayFast.packedGroup 6 0x3242a781cc80ab01540458065000e46ec2ae835501be03240e1811b174e1fe49b688a501064cec2ca90150a8e153c07f91b9236a46b40278529013d046e02a8007237615741aa811b202a03fc8d68323063e46cc8d381cf1152229c446889d0fd60f548dc849f0a8e60a4a6685d5227643ac20f819c87ab001c8dd80df018e1bf4151890f230608f4a2f985505ce107c2b580a48547153c55484a32369073e1aa80072376037c2ca85990a8e1d1425891b88237001c8dd855d06aa037c04188a90aa21652041c03d06aa1f8435c405580ca001c8dd855d06aa037c8e08055235a040c07f915b202a020c8dc849f0a8e165445688a9114e046c44e82a28107470402a91ad01fe4054081915b00ca0d5400391bb018a020c0e78809115222943f088c726e218bc0b3833f0b922bba0e7c007237615741aa80df01921c8443781cdaad246d208dc355018a22343f09a3532924dc42e48af321d5020e80a803d22b6022c00391bb06aa2e9c3ee86b880ab022c0328007237615741aa80df01920314192874701e622cc45488a7114a456c3f087eb11a6073c9bc80fd0a6607348d9913b202a1ad4875803d26e246e408d856502ce153c0ae91b507aa12bc9468b06802301e48db8065237e0d5400391bb01f203dc8d6915b002246e4048805523820c943a388b280ab46e407a9015000e46ec8df8355010601548da40838aba0104bd24055a372127c07b915b038603e48d68065000e46ec2ae835501be01548d39a13111a137c2e691bc80ab01548dc80f722b603e48d680f5202a001c8dd80830a661a3618085418d3223c2299d0150d1a460a041c49f0122070c0328007237615741aa80df0192031406387dd0fc61f9c44494ed184e2084457938309be46cc2cc869f0b9217543a2834d0e8643ac10187b50df6059c00b401181ee456c0e180f9235a019400391bb0aba0d5406f80110fba1f9c3f08889115e684c04180f3234e125c55491c0802303dc8ad81c301f246b40328007237615741aa80df002216640798745238212c48d39a130a66223404144b1955250e435784b08a6703dc8ad80f5202a0d5400486b881070d5400391bb01f246b407991c10aba1be406480c509be17242ea90eb095e14ec3bf80350f320592008c0f722b603d480a8065000e46ec2ae835501be22a4452888d0a662e9c04193790022059c19f913b09be1724bed453381f246b40648323064a0c7c8d991c1234e1bf42a087b5096101e68df853300f125f63f0989a8a6714cc120456b834244ea299c007237615741aa856b1152229c3f0889d0fd614cc8d680f9020603fc84e915b202a00f435cd94d237914ce1aa800723760c8c192831f236647048d3897d213a151c4879183047a14cc8da805b31361ae480a45338a664f7430b819f004e44ea35cc0c90182128428e803909ea4a7435c976e92fb03d480a91c1000e46eca0f995b236915ae1aa80072376037c2ca85470a8642748da80f9235a0c944be4079800e46ec8df835500f2427407a80f901ee40548d6856b01e617cc8e091b9283e21948da456ba02a456c00391bb06aa037c0f5808380be22a445287e1174e000c03b4079800e46ec8df855d06aa037c045807921d601840e6856a80f3001c8dd91bf0aba0d5406f80c9018e0304041915b01fa4e9c80a91ad007a01e49e487e70a9e22bc8da80f312fb507c8e046b5a02a00f400391bb0aba0d54c744083a37e070c0458007237615741aa80df010615ae46988a502021652041c1e706aa001c02f90150106195c553435586aa001c8dd91bd0a22405407f91ad0a0a46dc28591b5283e4704192855f09fa03f48ad864f01ea427404580df018a50cc875806102d606fc4ae930c86ab001c8dd91bd0a1646d428291b70192506435a941f0f7504062a38240813f128c5548541099e469c3728699297a460a003c0fb0202427480a835527ee001c8e08101202a027c8de850f0a1246d4260d41f236d041e3dc91b2813f1f7c3f580072382040480a80fb213a00f4082915b020e46b406f80c50982257404f93a91fe20b9c2b5495d833e06843f2d79d22751916aec913a8bdf543c48782e705d615ae8c19053234d13068dc856b236e147c8dc856b098246da2b5d1bd0fba222400391c10202405402f80fb213a022c082915b020e46b42b09829184e17348d987b9237d13068dc80072382040480a80fb213a507c8da897d09810d560809015020a456c0f5c16f2379001e8de8007236a041c8d683250202405402f80fb213a00f4045810522b6037c287994d0fba07ac8df856b0386234a0f5c0df020e040407d909d020a456c00391b5202a00f4287994d03d61f8c41087df0fd61f840b7805f235a03240638355227606840de85a51fe2027c0fe95652372469c17384730ad24eeca6f91b3236e106c254851f122d0d563ef87eb0fba041c8d683250202405402f80fb213a022c082915b01be0d5461388d3236606fc8759823033a067c7f8841f234d159605180a105d6067ca7391a686ab15a42b291b7048317cc8dc41eb8fca21443ef87eb0fc246b4192901500be460c9d482ef033e06841aa913b03d60454ab295d90ad646fa003c107235a0c94080901500be03ec84e803d011604148ad80df0bde46dc2b491bd0a1265343ee87df0fca222461388d30fd621448d981c3037a) (q (ReplayFast.packedGroup 6 0x21d41239183297a469a10dc005018e030417382ef05d6460c8d3823f00b629bc16e41c786aa4dc43ef87eb000a1ddc3be80c70182543c48782e705d6460c8d3823f00b6256416e84c714dd01ee06080c9018e294c8d680c51472427407e9015000a1ddc3be8355000e46ec06f854f00f6543c17382ef2306045c02b887512b2125c341888280f7031407e9015001200143bd877700ab059c00b8b58809f01545ac4009800a001c8dd85c9001246d403d81c7202a60543ee87e31112200441086bf236e179c8de90eb009e62148d9913b0396048410d81d122b5086e32793b5033e57620e3c07b001246d42e48355000e46ec07f80f501fa071c8d6909d22b646dc045854f0bce46f4875864f00c206fc64091c104361fb445c860a843700143bb800723764f74a18819f03420b9c175913b234e10649fd407b80f603f48ad81c7236e179c107d1bd02d643aa0e3c009236a03d484e8045000e46ec2a785c90d7e222c3f583d480f7172400491b5000e46ec80a807b236e010415f407b8bce2d62004c007237600242af855b09824702008d01506aa4dd2004d1bd0012001403d9015002205bc5ac915b07a24c2203dc0050eee1df41aa8007237603fc07e91ad22b6193c03d85f1094214748f9869f0f721c9c8e0407b800a1ddc3be83d1023a179c0bd942e802300242e48355000e46ec80a801122b6193c03d90eb0bce46dcac0809f9176182a03dc01122b60d54027929900bb1f8c9ba404f8b920014c4295dd227500462e4800506aa032406280c7147242749b887dd1112200400890eb310a531c89d40118b9200143bd8355000e46ec06483d1023a179ca0291b7043a086c107805d305266143dc84972372106ccbb40098b9200141aa80072376032406380c12366004484e800922b603f45299015235a0c8c02781c7039644ec87585e7236e01549b887dd11120174c14849700f361048dc405582ce5f5c1cc9436809f405401e808b06aa037c3fa4009a366079c004901501fe013c24991bd0012405407f91ad08e60c8c0e08011213a022c2e4800506aa001c8dd80c50182193c02a816702d643ac2f38315236e2a5c0328497072501560458b2d151a29ec185894680130704008909d011617240028355000e46ec06f805f007a46f4327816f001265343ee87e31002234c4108329088e64349da94e92276067c87584212875004600391bb01ea03e407b9015235a456c23981c100f646f2004c64f02de4e3cca6400586aa001c8dd80df002246f40049015013e427407c80f7235a456c327816f096201e40028055329a46cc3f18473038261da03cc55f0ab615648e091b7237217842f2955280ab027c84e91bd0012405407b915b02de001c8dd864f01f246b4008800526f61d1c02a40058962172403c91b5013e427407b915b00124054008800723760304002803f230614cc8db890521d617a42f1895e8a6712c42e4809f213a03dc8ad8009202a46f4008835501be179c87581bf260912c68de8009202a027c84e80f722b605bc00391bb0c9e03e48d6805f06aa037c06284b1236e156c29991c1064a1d1c079937b114a000c46981bd305e44ea299c09f213a46f4004901501ee456c0b7835526ea001c8dd809f213a46f4004901501ee456c0b7864f01f246b400880df0fc620843dc9953236512c603c91b501920a86250851b09e501e68de8009202a027c84e80f722b605bc00391bb0c9e00441aa807910ae1f9c45781cd90ca0902083c473020d027e0049015237a004400391bb018a07348da809f02ce2d648e391b70bce2bba04fc1cd236a073c06080c90022031c04f915b14a646b40049015237a0d5400391bb26e2543c3ee87e705ce0bbc175887f115e460c8d3933528be470437286fd10e646e20e6c1cf0182032400880c7013e456c52991ad001240541aa81cd2a1e0b9c17782eb2306469c02d8540839b073c06080c90022031c04f915b14a6002480a8007237603140b38b5915de044c2f485e70bc64df443a81cd236d073e00385512375027e0049015007a46f40088355000e46ecca687df0fd6073c8da84b1013d073e0049015237a00f41aa994d0fbe1fac00391bb018a25749ee4009818a03d407e909d22b6257407a909d000e46ec0e791b50a9e00248db91bd01fa456c32780ff235a00441aa80df27ba1fbc3f98821115e16549cf80bd23824f5c0b585230542179c87541cf801246dc00880c90942147448484f2801303d484e91bd0022001c8dd81cf236a0024258c5470235002600391bb0ab603f48ad91bd06aa031451e88a9114e22343f583d50012137c2e485d121d605ec57743d581ea427407e809f22b5073e07e915b01ea42741aa80072376153c0228a3d115222142fd41cda35a460c2999365121d046ec3d91b8813f037c062895d0141020e2e4982880f303dc8ad80f9235a03d480a8007237646dc2ad806506aa037c06480c70082510403b869f0fba1f9c3f0887f115e01e43a2874723821ee43a191b30dca0704c9e8873234e1bf48dc4079800e46ec44486bf0b9203dc8ad80f9235a156c032835501be165c2cc91b90c825dd489d808d037a309c44d91b300ab1ee48e04011800e46ec8df80110c8646f2008d1bf00f246dc008909d00aa456c07e80830d6a46e2041c0fd202a00f400391bb0aba0d549e480072376) (ReplayFast.packedGroup 6 0x4c2207ac4fd01c21d142d0859d0456563423887b1091a1d4c5258358817f028c80a800922b62d640e980052376059c00080bf0b421d7c1129269045502fe004915b014640545ac955d000a46ec05f86531079013e02785f32276158c8dc40bf8012456c051901516b25574984879f000a46ec0b3942d014b5ec455c8944814700148dd81670a564b3203dc1190b8d0016002804d801202b48ad400b80a206cc97b8075255500160058005236a059c0008b5922e64052005c00b001255748ad400b8012456c0e98167062a13842e4800922b6074c0268005236a42742c18167000201648b9808100f6025404b80992276469c8dc800b033e088c09d848507222492005d015007a039c2c194cf00161fb48e0888d283e46dc49698288103405401e80590b92160c25284a7094612848f791b9236e24b4c7c92aa80f701640e983df066a1214a1689b70445016e2e49695094246e4a2491b680ab026402c85eb0b965b92026c005236a059c0009173000a46d40268025213a039c004915b202a0ae401e981b00b61a643ef87eb16b2557498492ab0b8a1e7c0cf8b3d12b101360b3800122e600ee80a80178a2246f2002d09d01ce059c000854f000a13f427f850d236e40541588087056a460c01191ad05de243c9a687f1238221441929940800b42742a78045002e00ec002804d013246e424d84be809b40542a780450012456c008995b27921f7c3f5862327b9001600b9015213a221c002403b802e40548d6909d12fa153c3f6889f115223d4487939f05ce0bac8c191c1234e08f4829833d05be46e43729942802f427402a8023009a460c2a7803b056a46b448787f3115e4e7c8e0934d002d015684e81670002021c01dc523002f46f48e391b68023157c2ae91c1156646fa004c20f02ce07ac80a800122e6044c0b394231e2a62740b040078b8e508c1d89758800b1f9cc4d4001818203140028777002e000484e80f50022067c0038167109a0e440288770800f000484e80f5202a017c07c91ad001246fc00b915b0386001c8dd86470aba00141aa80df018a01548d3803b05ce4dd411a87dd0fc61f9c8d98821115e531c101880922760d349bc405580be070c2ae9a130fc24dd201dc001213a03d480a805f01f246b400491bf002e456c0e180072376191c2ae80050ef61ddc3be80df018e091c16e9a4f083644ec8d9808d08e661e2008c001213a03e48d680f5202a00248df801722b6070c00391bb0aba0d5406f8055103e20843f080bf234e004442b988d00ee46d48c1803b0d1900460028001213a03d480a80f9235a001c8dd8009237e157400b915b0386015441080bf234e091c008811d018a031c0b3884d07320e4402882dd014e04ea02ac001213a004407c91ad01ea00248df801722b6070c00391bb0c8e001406f80c5146e07fc239816723660f444264001801246fc00b915b000e46ec323855d06aa037c04581cf0b2a229c45288ab0fd6208402a8a3701420004021803d174e460c80a82ab235a0d240524055802e456c062895c802f00248df81d1227607240028017047e031406380c91472427404580fd202a00f408191ad000e46ec00491bf0aba0d54c4d8b370fbe0c8c192831f0fd646cc8e091a71c86106c16e86fd05ce4c9c8dc4017818a031c0648a39213a022c07e9015007a040c8d68007237600248df855d06aa037c8c1989b166e0bbc3ef8325063e1fac8e091a7264e028c15191b88023001c8dd8009237e03dc8ad864701ea037c875833f3346207c3f08010801300141aa800701be002402a915b054205948da8017202a01ec42b87e31042086c0b291b506aa001c02a801700f6405442b87e7115e1f8c41080050012456c15091bb01be020484e80f9235a1a2432080f30406041c8e0408180aa08048ad8005018a020200bc20100aa456c00280c501ea427400b80818342601489d401782ca46d400391bb01ea42742a780ff235a0d549ee87f3115e4e7c8e087b9000e46ec07a909d02ca46d49ee87ef104203fc8d68201000a002402a915b05421dec3bb835501be03148d98493038e11cc0408c8903fa005c41c90eb028e316a100c165236a0014004805522b60a841aa80072376037c0cf821d01fe03d48d6909d0a9e4f743f787f3104222bc9cf91c10f7246cc23982010c9e46f210ec19f02ca46d4002800900aa456c1508355000e037c80a807b10ae1f8c410821b83fe1904344416582ca46f20e3d1ad22b646cc249938c82cb059480a80f5213a01548ad80c512ba071c0b2901501ea4274002800900aa456c150800723764f5c41188af0436087425084a3236e46e42a38a3c8437001c8dd81c700aa456c002800905424f5c40e87eb0c9e059480a80f5213a03fc8d680df27ce028410d8547094646e2150c1c1037e46cc6f890ea843b03d484e80050eee1df406080432306045c1b641c780aa456c00480050ef61ddc062816702d6005c875416580aa456c0048007237603240b290eb237a071c15091b6838f17444824165800a0024062811d02ca0d540608059152e130c263817e80f7015400480050ef61ddc0628167002e0cfa02ac009000a1dec3bb80c501fa405402a807b236a030406480c714a646b40628a39213a03f480a80050eee1df41aa800723764dc43ee8837038e151c8dc84a310761b9408b80590072))) (q (ReplayFast.packedGroup 6 0x1f8c3d8888910424bc43e881ff05b21bd405e967502a217249f440a182f6508cbed40458352456c04a8045033e002c3208005000203d405087e90fde21fc41081ff017a070c0e091bf236615ec2f98b4f144646e4a7d857c814b01140cf800b0c82001405285d1236e03b40d4915b334620743f580f5014103b689d810d038a01140cf855301421fa4408818d0be618548dc40a580161d54022819f01da223c3f780a5014246dc07ac54b048103b60cf800b0c82001494c8821310a668c89d81a922b5029624c8501008a1904002982b2aee138c26f9829237646fc34f80bd0ad246e432991c122b64f9c17398c3235a0bacb3391a681474dc4070940880eb15fc06e40159112200426f801502990186078800526e21f7c3f594cf02350176000854f00ab4eb484e400b800a01d48dd91bd014a002c8db805521d6016c02e901501da018425080a317ae04c409681851b5a327c0f380f30c1622dc45d88010fc662149b8988d258e069a079c5c90b9e13cc2bd91be8147002c8db80610942171403a91bb00ba405407691bd014a0154875805b000a0004327864322b646fc2bd81d723e613cc94e85c9014644ecc4292990fc64dc4c46909d2306024c0d988a1024a0892051c059012a06a408a8a6d27f5018602e901500ea46ec8de80a5001646dc02a90eb00b600148da98150fba2004030864f01fe456c2e4810280c30014c0a87e7115e1f8c45d860b10ca1724051405d80ea46ec8de80a5001646dc02a90eb00b6018494d915b01e2193c0df8aab01e646d402e84a913d646e2079c075237646f4052800b236e0154875805b2536456c3278aab037e03c403084a100bb0ad49a691ad238203cc2af83250f9d016e03080010a1614448da901505620ad4a0f98132536460c8d691c1025a456c2af83250e8e06fc21e944b2139015605291bd00ea46ec00080550a2240540bd981280ab46f403a91bb014a002c8db92a3237e190c0028bd7025a05ec02d901500aa4a2a02dd1b9237e3c5caff983080ab46f403a91bb0a22002c8db80a5000a17242f391bf0c862f5c3058179117601748ad400b814a46f403a91bb000a0004268850501ea17242dd8165022603f4327864322b646fc94d81d7001605e498485e9202a42744a6822501ee00f4004819f026a46d402d91b9152e01520b2c0f50b7613449524103b10a074489d40fd81ea17248de807523761414052800517ae182c0bd88bb2b02405207ad1bd00ea46ec28280a512e2174405f90eb025a55748ad864f0cc902968de8075237613f405280f5236a040c8db852d020e03dc07e909c820f174405f817b21d5040e0028523202a60543f388af01fe073207ec0f5236a029427e91bd00ea46ec00280fd236e148c80a98150fc622ec30580ff8c9e190c8ad91bf0af64a1207ec0f5236a13f48de80752376001426886bf0a5a223c45d860b0c9e190c8ad91bf0302075c0d998b481eb029427e91bd00ea46ec0028001098614a428d9015236e01e484e80ad275a456c096864f017e2fd203cc00526e21f9c45780f50b9a17448df90eb2aba456c51e854700f103d600280fc814b13f48de80752376001400085c901ea46dc07f812d026a04a4a11917309864054ac088bb0c16193c8ad80ad213a00248dc8099014903fe03a80f5236e172427e91bd2376001400093ad213a03dc8da84c30a52405407ed581001222ec8dc860b0c8661048df40f78d7e01142a7830681eb146ca1140bf8b9a17448df946d21d5029629d853f3082036466883150bd9028e94591b880eb000403a91b5014a46e424d80a327aa5eec8df91b7000a46f428085cd31ea25c4373915a814701d48da80a52372126c002800109fa46f40518131025a4eb484e80450a9612fc440888711121f9c9b890150a424aa48db9a1521d5028e03a80a52372508c8de91b5000a028c94180bf01ea42742a58be70bf22fc207ac005014a46e403a9423014602fc8de800100a24eb405785c724460ec42d697590ade685c87540bfadf62fca051d1bd09fa46e400280010a56147c80a91b7014615848df8571250e18fca3685ad22b606eca0190eb0e5a03a48d685d123820c9446840a58ada01d425785c680eb149403a40a3893e00142e698f50012456c056909c80eb0004cb891b700ca46f402c800511861e2c2d385a92f762c543a285570ae646fc8dc91c10b9a4f4c3b094f3235a42741928009202a4a6c02782b122b643ac8c181bf0879013e0bd87fa80131424004404db10a44ea004d39d26e10016004915b000a46ec051901516b25574984879f009a013c2dd8ab9252d013e004915b000a46ec051901516b25574984879f009a00040b381d30226013c0da86530b762ae42f592f321562f32027c22300ea322a026c00922b6028c80a8b592612044c0e9800523760004052859b009e013404a81a908c20652026c0bf235a00248ad80a3202a2d640e98005237602942cd8001009e292c8d3831f0ca646fc320955d0b92013484e80e100be44ec2b191b92d2a662a027c005237600248ad80a50ca646fc32080bf235a028c80a8b592aba1724984811303a6013484e80e100be059c8d989252f660c8c02740a58002059c004915b000a46ec026909d014640545ac81d3017e46b407a955d26121e7c052800922b6028c80a800102ce2d640e9822b08b6) (q (ReplayFast.packedGroup 6 0x1194212403db4423fda01dd605140d005e01680331e050056cb680ae802334cc005c6d702fd002626289c0800f09943334005812215642a192788003002c004800121d60014a11955d0cb9001600b91b70ade00240028007284613ca003c017236e0024c9a4005802e147c8db40018002002403d4001802e46dc00491b5237a000428591bb2846171c2de93da8003005c8db8009000e002c01e913b0022000480a804b004a04eca1185c70eea1df413d86570af602142564001a2b600248da91bd000e002c32080050002005401d4011801246d4003800b000201048df865323760174021901500220152021c04b0302009409d4041807a44ec8de800b0c8200142e7880b343d00f60e8803d237e46f42e78017236e00248da800b0c8200148ad86570082405401d809f0fc50106290942312e100f600480072bae171a01dc0413299005e00491b5237a001c0058641000a14042e38119002e43ac2e89873116e20042b398850c8a46fa00bc00b0012171c08c9423236a12648de8501000e190400280012aba57fc8ad913b31ea46fcc9d817b202a01040748077002b1f8c410990d00a900268de8007001619040028001007646dc03280172376513484e808b007a46e42b08043002a40549b880e100121f743f185c90b9a174405f8821237e43ac2b8865303c2456c5b7990d227602540cc80dd08c20c7435b91b2802b010c01d91b7007a46e42b08007002e46eca26909d237a002c32080050a4e013c94d90eb22b61744071801512e206842f686350fc9010e01d91b7000e005c8dd944d213a46f40058641000a13f42849015009e4a6c15882b521d6456c8c191ad037e010c177823527ce46cc0d0913b03b65e7201ec01724de46ea00bc03b236e46f4282855b000e002c3208001002e00d425191b92896427407385470022165480a88a9008a22340414017a36e00f40229015237a141400b8079213901168db91bd0a0a041c2948970807b17148db91bd0a0a160c0058641000a172430588b7111260a48dc98412b1e195a01dc059237a001c0058641000a0004250803b202a1474043817b21d603cc01e91bb00b6182c4b888b704162004bce804c807700ec8dd803d8a3249cc2b7805900024c6c36185aa8077005c84e803b0202004600291bd0a224dc43f388af0fc620843ef87eb01c2001c00586410b2a15742af8559237e47048dc95d9013217bc89d91ad321a00448ad403b800e000402a84a10a36044c87581152276071408c8117021646f40058641000a03cc0a688052532207c3f1990d22b64a6c80a93710a2246ec2b78916802f00049d680078016001c84e80170366197200bc017236a001c84e81b322b606b489d81bd036e002c0cf8641000a000401d9015008203a40ff881f0fc201dc27e950b27a6538201dc007213a0144000803b0ade148499192230b5500ee8db8017236a46f4003909d0366456c0d6913b037a06dc028819f001600049919223007650843d8403b8c82001400091ad01de07fc40f888d2aee46fc2b8852b0b55005e003909d0366456c0d6913b037a06dc028819f0016000400b80810076139480a403ba36e190400280e903fe207c3f0830f2306623428491bc802f001c84e81b322b606b489d81bd033e002c3208005237603c40ff881f0fc2005c01d9015125a4dd201dd1bb002e46dc2ad8007213a06cc8ad81ad227606f40058641000a067c07881ff103e22e48de86570a0a0054875817b03c22bbc2e4860a802f001c84e80510002005c0529014802f001c84e81b322b606b489d81bd00161904002819f237603c40ff881f0fc24dd400b91ba800f002c0cf8641000e46d402290150076456c01e91bb002e0384002937100c21f8c8df8821119900f601e913b035e00ec8ad8045202a001c8da8059001646f404a80e1033e19040028001010246dc28493710fbe1f8c3f5882103fe60940e091bf236615c45a78a21234e3fc48d640818a3215bc98d90ab0b5500f601d915b008a405400391b500b2002c32080050002643440f87e126e213f432e91bd0cb214242b891b70b5649cc361931a8077011480a803d000e46d402c819f001600140d48207043244ec05090eb261255742e480bd2376020401d80a30a8e46e404c853f30f6116201dc03b237502f610980e100be1904002865324de46fc8de91b90012158c30b91b7063a256c2b78a32814300140e280a10ca646fc8de9a1f1006204cc4186171065028608681c5202a038402f808b000a46ec05e8801014205342ad85590b9246dc8dc851b251502f68dd9015000a1f7400b93708143071400288011022234c98b8189063a112c1dd840708de46ca022c007236a002c000804522b6084c8b94045814246ec0058007236a011400091bd033e190400280bd236e14142ad801521d605ec8b94015837e668c2e88015103502f602c80a58a3a04b404340a1800e46d409687fa808b039c07191bb22b6084c3fd40078016001c07380e101c646ec80a915b0096084c99b4007a37a12d40cf80a521d60114050901502f6001a050d13b00161904002850f281a16949b891bb23721f8c2b68821321a456c32993092aba1e7c25785f30bd5011605290eb022612d40cf800b0c82001400081d9035206bc8ad8045236e140424c985f0a9e152c8dd91b9162a028480a93710fba) (ReplayFast.packedGroup 6 0x508c25a84c3019e056401c91d129ee05cc0be41598d021dfa067c0e90b7604d40948049245e03a406783f323a25c62074c5bb0b8e628c0ad40cf848e084402480cf02a254cc3409839334203dc12294230a520d9c31640cf842216ec84181590092033cc5186d4819f08442dd908302b22c64c1c8151048e0fcc04a801d0126033406784dd0a8a04ec07498a884531ea448988d7178908460a8804903af1e7ca11818b80b25da20adc02502b50546389942300920fcc2dd95332d021a4c2a2815082fb5c9c9688165a6be216446d8bc482b7090c09d4087826a2b42024d42333ca0e6c1ce8087012600e425097df07220124911997e820f47444134049a3a267941cd839d010e024c01c84c309425f7c02488950f3e05f41144087b3ca041c1ce8399072216ec04399372a9e04ec88882111315021e3cf85bb33ca0e6c1ce81d7007212842f883cb02ca0e6426197df03160fcc0ad8229010e031c158823a8453169c204817e82b71e7c2dd99e507360e740eb8039094217c40ad85eb0c7645ea0ebc18b07220e74cf2810707e6642c0eb95050275075e083911083170e6c1cc824707e61c4c1ad4165848e0e641f987110f3e16ec1b5831727de652a083d9e523a20e6c083879f04ce08a43898dbb044e03dca30817d04ce08a4388839b020e36eca9d82470b76062c1ce839b0ef61e7c3dd87bf0e864f940b2418b8736041c13382291b76089c07b87112eaa1c4c1ce80390b76075cc2b817f03161022114c267020e0fcc1cc824724d6089c8aa8229290e679c529872884cf0a7c083c3f3012e4744133963107e647440678267143a251408380310722091c13d84cf0132024c1b383e9035642c41268aeb15aa548c4fa427b819e03341c885bb284603a428d951c81d316ecaba845b0e86420c07492aa84cf5f4ccc1413982721c02130c0392e3204ea123c70d07e61ec2121c1590f3e090c2e1931e8487090c264879f073a05642e182432106091c0128033006a61141f9985b09d5091e121818f0dc259ca121c243004a213c3649866848700cc016803502490906970972680eb075c03a422b84564f8211fd5d7066d08ae36784fa844b43740b78fe08447675410ec9e510bd086eac1997f09ea47cc2dd867884274f4c827420fb2f617b2105c167028e13642ff8483309a447a101c6d91ef508065308b390a1e14248e141ff83fe48e4916850320d907fe0ff92290a1241620ffc5010a1e41820fac5110f59072e19681cb078221b435e407980f21ea2052c17f0c060802051c2c3014602920e3d913101e05cc12182c8837f00946eb4063837e04b4101892103ea18740ff81bf072e071c3008ac100c612d48b88d8b1e79018e56081370b8e04d46db8a0d2a4662e41268d390516018c74084e70da63cf20e3c92112a22fb45f186630f0a1e94a6d925f122612d412688d710aa04dc2e381c7026a18345068b8126be254c2e9420383ea18740df8203025a0e5a101c1f50c3a07fc0df820b021204dc096824d040663dc1d6885b123a1e943c287831c422b046c593d88407080c6db420b83ea18740df8f3b0c0204b45f441f5841607fc0df807f025a083ca6d81370f4a244c46b9511008e24440fa866311d2086c3008dc71e6e2bb4c5c82128437235ca8880470cc623a40e3860d12ae2f94109c22d070a1524195420f9eea1804603420b83fe06fc096820b1ee21804601420b80fe1e944898855021204dc12683ad1b8e080e300860c83f33fd43d841bf840607e43c287a51226235c0df9646840707e42fe92890db632ba0ffc1ff104d0806b47817e83ff07ac09696ef0c023dbc30e836483fb4d7c96841eb8c0e18842fc812d17c50796012972683c30abccaa403d807a434a0edc16f02d63f7a0ecd009344643820e9d2830b76508ccae9a38839f4d5496841cd825a0fd20e4d1ed2b35071ea88802504aa18320e1c025080906fe0709510837712ec20b41a180b265fc09d96870d1e5dba0cac0c708d6077ca0e40458f12011200bc01f002d04860908860831b13241334189887e1eca08dc775023506160e2988283031e644ba417b87de0d2a0bcc2610cf505963cd85f482bb43249fd4151899251120a6d655140d044e08989a682630b0429f41238ee60d8a08ec7990855046e09181e482331c243ae41158f1a0c4a086c0c506b9042e4c79354820f0fb49dc410396de15c4c07409b8cc2162c25d97e5307a237446b87170e32228c47d8dc10e9e1c3416a83470e064e14297809b0aa904063d289131232210407fc7d500d74914035974881fb09cc6e040f78b76121a07ac2bd26be274429c885281e764244f040ef97864d24bee40ed89b217fc24840e98f2a1ef4074926925da1ce436d93990e2903a60748215040a648439f40e9959a49a4caf8135296613e4c3f40e797863eba02dc05b1a21032e06583dd31f50386126818e817f618cb4340bd8b761a542e340a5b1e24b2c31c80af07b5028e22a896928de657c1b087fe8143284c088409f823e00d49a685ea810717b4c1f86b12849020626c849080f70e641d54079922621541d6838a80ef2ccc81940659b3e18746cd40618cd216bc352405d969248e202dc8cb1cad0156c258964802b06e4cc480fb0029013e0728dc0809b057408e80c2809711941cc8400808b136c33586a4808700dc011827c8083))))) (q (q (q (ReplayFast.packedGroup 6 0x6140d780fd1226061450988672b7e09cc53841af80a2023c9db81a78d922b6a0c2c867004a2824adf8a1314d50186540861d1511014611b8051030a0182028c051035e069c01289a8834f06bc0308051040a023404581fd126e07cc0d38819258a4b4ca9789b083fb401c10241af840a07f480381af2a5e24fa0d7c205035e07f480382110db2258a108c08b011e4ec20fec1af00c20814045808f03e60844afd825e835f00940308205200e18340f98211035d018603089910c3a2622028c06100a207f44c8861b132d0146012806100a227fc30f897680a30224102878f220a009403081b3047610c450f985b2c8e32bcb9a945d0cc623ac46c8687096a401c66b823f00a23a6211dc97f0c3e298a0fec61f0c4a2b120c2c625150101860308b2903fa018603081848423022c04782428363523416a83a1084e11a40044185abaa0612030c237011a02440478061087e1ec41088305036206b48a34211b0ba0844b9a90a4842302247f2808b012206c474c843f0f620c0c17e90ad05ce19040cf821121762de40d490908423552419d94b9083e1e4c11d41b1b0ba14f4b1f4061846e009403040bd815a5ad2030c6e100c227a44f689a913e602f40d7c6dd142102f6045808f0b162c5c1a8949b0e9d01860d787b100c202f4cef8061835e06c43d8808b011e06dc10886d70e161b1456d806115022b8c56e8b17107e5cca030c08f0c3a2a8c5788b1b164213643c4871900c10846108824595a6187458842118116023c10895af10864b141228add2c96275451242458116023cad78843258a1874b25952f145d06de4de861d138906c60d782670f62098452a8a4f0362210c423884511b2240c43d81b714ea42acad386cb14d65f9456d41b786a23f0c0f3865d0b061d3a0d8c08b011e56bc5358b170dae29d20d7c12d036210cca118441036e06bc32e926f1d3106c6219824504ce09840d88a5f0bfe2952133c1b3136506c613086d10866295452f808d01162b6c5b384d9218a06c48a94261811a022c04795bf25aa21ac12a884504be2c5c36c8a9084bf1b7436c8b44848b022c0478949126e250cadf886b108a56bc58b89630dae25b2121cb1729e23f0a11bd04d04090846045808f11dd081659481fd8c3a2ba20d9d48f2b7d0616585861d159505f6342822c82b724840ad985d07e9056e0a6815b075e34220adc621029a610c0acc3f530ba248201cc5bf0b7a056409a803882a30444b4c830d029a056cb6681b302a20614a5d817d07ea056c08889210f4204b416a813703865c9c0fe8f4517ce16d4300814729024d6432f8685125243fa0fec3f50322044421997d312421874600860109164d64d15824d07b106ce0ad81512f1d06160ad811107ea24840be84332fa606cc0c2814d2801061616a81848367056c1fa817d08660544490814d1a7a3ce409682d5291a2f9c213837d0c0219b20adc62102a2056c30d8f3682b705f41fa86210f0e053412f861b123a34ec43e813702b636e20c2c135086610a41cf959682fb05440c283b902fa18840c2815107ea04dcb9384e70da63df20c2c17d25a218840c281a307ea04b4b7741a38c02051c5ad41858f0a0fd43138baf026e1804d2092e52e4d05f61fa815102221e840be81a3030a37bc09681c3309a5a745dc4185ac9e244442e89130cc21e0c49086e507ea067c0a68185004a139c6bd418590ce111492599ed302e66bc1fc82370b6a20540c2417d82a20fd40be81a39e723884740812d088a55645f1417d82fa1b4c744417d924200940a687850f4a244442e891310ce1b94ce68e25167635ea0adc92107ea4f3416a870d086647c4a80840b0a8a0d1c07c80a907421f4c0048443230d054602686d302a2056c0a6984882f708b468a415b8da618840a8c14d034635920a6d8b903c904ee22b8b6082730ddc0c74133a912117c39b412b8c1a4d7c2e9411783fa5c9a083c4a12d0d03ce8588ad480770fcc083812d23a200ec38692690092045c0798025026a04a409c826081e700940794117807604ac0269223022e0efc8ca86e2825700ec16a804d07e616ec2e3892704965a1c3bd84a332c500ee01d811787e6013450f99de8077041c024812b003204cc024812b003200ac9119269009a0c2401d8acd022d00ee49091d100320854102803b1662188456a403b80760062099c02b244601341b381ab022e0854102803b80761cfc371411787e6657c24a936f2b12657c094817b20aa2afc06d8132819f09a423e8426809b012406784ed02b654540ad836702b61e5ca1184c9019e01241f985bb0dbe053431e863b009a17c428c851d022e04ec566995f072a029c55f413b8b7604a402494230992056c3cb84c3201606cc23c8311251a054208bd423019e132401284cb0276045c061417ba86a3c020add1d1019e01241f9815b02f60fd400c971902b203da0bdc6e12d49056e370942309920094024829916aa0bec3108df51fd239220acc03702731c3433f82d30271054627580250745033e096810680930844123804902a2033ca11879f0b761b4c39540e982a25f7c0749a0309e23c32074d7df02ae033c0a88049048e1e7c2dd908309d213aa067c1510092091c3cf85bb019e055ca1180e9210605640bd86c081d3033c0a893d1321636ea067c1510092091c3cf85bb042203a409b8129026a) (q (ReplayFast.packedGroup 6 0x18610f85370925014e1bc861280a31b840e1401f8332065c00f80ce809f0864c3f873d07b500ce10c84390eea1df4bfb80a30042662416f9a1b0fb5005e0ec816b02de3faa006c06300f1000e028800d12261e943c18adb0d9200cc028800d12261e943c2802500062becc5c89f8800700cc028800d1226005c3d2878315b61ea400184b3029a2cbc303860312c62d340bf403380a2003448980170f4a1e0c56d87850f52000c019804f138612cc4e486070c0624dc5a689b8809f01440068913002e1e943c18adb00060fdc0cd8051001a244c3d2878315b6000c2598a7700a2005c00689130f52180c3d287852cd603a457b403380a2003448987a50f06069a00bc00d12260144b058003006628ec3858017145e187c3d8843312f500ce01289e3001a244c0018051009e11c40ad964f15b662e412489b0802f014400b8a1b001a244cb054017801a244c028960b001a244c0018051011a023c01289e325aa09343d287850f0628ac56d84b302b6042451d400d804a005c001805307ee003402880330f49014e00b800d10ce01443d2878500a656fc01d8a5e80a7000c12389f88067005c02887870f0a00ec5154017804a014c00b800d10ce21040018051006601844d495bf2c9e26cc3d28adb0f0e1e1433b89b12d22270a030c04f0116023c58b8a1104aa2d12019c8410065014e4208051021209340128033840a003442a80512a4226a200bc00d00a2593c0c2400d804a561c00688672b7e01441d28017136600cca9189af03f900ce43395bf001a005c4d9805100060934c2e818e802f0e94433884100a2022c04795af040a263c0fe400d90aa0034007c24d0759003600680511082022c0478109048a56bc0db400d809e247443e885500060034126840b06fa0ea2006c003232a0914a9180508007000c56e861d1635000e028800328ba23ac46c952b096a24543d4942300c5000e0068adb0006244c4748867004a0244047800f002e06b2007c00f001a2b6c001891311d22104028804f0116023c0198b17276e275ca34947880671b5c048808f16a2005e33486ee801f003456d8003122623a4433802500a2013c23880190122023c5a081fd0cd2119498386f0801b000c48988e9117e219c028804f08e200643cc8025011a024404786c9168207f423283710e2e1bbc3e1876b01fa2c42001c051009e11c400c87a50f521e0c0318adb035e000c1cc87c700a20034a7f8060801b0e24b0e400380a2013c23880190f4a1e0c56d800305260144027847100321ea403187a50f061e141dd8091011e003c0ce8017256243dc00691a8801f0144027847100320eec00780b9011a0244047914722725af495887d10512450c8a2914933ae20d2001c051009e11c400c87990672000c01980d708d6248a019c19d06720b94cf380332faa0f82001c33900a60144027847100321e943c18adb0f52018c1dd808905c2438c00192b12c02589a001c2e7001e000c05c808d012244dc89e825d05110226028804f08e200643d2878315b61ea40318785077602d405d80b70172023404880db08d61d04a298089227a003486688910bce4542029c051009e11c400c87a50f062b6c3d480630f32014c11e83392fb24c44c4b97cb0602035c06d89231d320226958954b2c4d014e028804f08e200643d2878315b61ea403180890366067400b84f12562429417186b100a6046c57e4017833a005c10741b3811a023c1579140835f01443d4806301123be2030c9630c0e2cba027c051009e1e940288061011a024404787670f0e1e0c56d81af036600944ff95752a4e62dc38b8629037e37020d9c02513c506be028878315b61e143c3876700c20234048808f036606bc5178a2b1436571422a86292a8a186438b87391182290a0d7c1b300a21e0c56d8061185a01840d780510ece0234048808f14c629c4aba95270e2e18a40dfc8c10c3106be0288783316e2b6a07ec6290c31013e030891310ce03f40d781bf004a23a44338091011e58bc02781fd085a52945a086ef0cd206163668ada809f23a4433884100a2022c047811128ba06140a695af009d07f6ae78a08837f01445a280a114ea56fc0df41af804a07f448988e910aa06bc7e38051142208ec52341af84e6114c5088b51035e0934048808f2c420e9a0fec91303fa29d438792a100a204244d988410116023c11941fd804a244c43395bf0dae375a07ec06101fa244c0fe821100a2044411b9515168108ee4c79610846f01444d781fc842323a4048808f0dde5ccc1b8876b0eda2b6c38b88bf10ce0234048808f0f2a54d43de86290886115430c841314c507f60288111122623a4433808d011e07f4b99837115b61c5c1088a3b139a57843ca957f14d508460288109049a009447483710e2e023cb998adb10ce08444d487952b7e1ef422a89b284232104102c08b011e0bd20fec051022207f44e69469136204244898855049a5244b0889a883fb081401281fc840b244c420808f01160bd412680510222215408492d3147507f6028811112262104045808f141208cc0d7c10900a103f6028891311d2018407e945d035e0534c5c8025009d06be03083e900c2244c43380fd030a02240bb41ad9b8256fc53841858d060144046808b011e02844d995bf135212241f1983911e2427c8a0955b035a23fa07ec0251226) (ReplayFast.packedGroup 6 0x59c005878f000a13f436882a50566074c02a899d0022059c368878f000a13f402a899d1ee638c4766837f2116096412880a3016e261c7f081f50d461404a4c40b782d64b4c42c885511b621dcade8477096a0f0410040a38006212c7f3905d203640cc09f814309ae134c1418590802317fc7f3905d028e1364720400ba506100c94183f100163e6c0028c090c0a4a0c27e8e450da23ea40e980811eed002e941800523a23ddc8038c090bfe0fc43688e4501023ea2002c0050022002c7d886e11a6500dec6a95888023002c00880371a65022e2168455140900de01b808b02221b6c7d1408b9646175a008c011001600946ec8e9f01163e8ca91824d031e02ec047408b9e9a00946ec8109049a4d5405b885b00fe53e2005c6df0015004604580110db6028a05bc6211f35028e01286df011f37646af98b91f45022e008808b0dbe00da045c08b086202e4218846507ee5b044fb95670576018c38b87a9122623a436f8fa32f063eb2045c431143d00deb6d8f9a800b001401b89af011501ee00c879926a611941cc85a313ee03a4ab3807b24a61aec0a9408b800a00dc051808f02fe022c05b80e7279a10c403f803b30b60d7c00c80db038d03a6218879908ca0fdcb1b84252ace18dcce940e7816e548c1268025016e0d7c21f807f0e8a036c01d985b00324d4c073950507ca2bbc28b80e312e60652073c43f30b6006401d806300fe00940f382172aba4b9c0738a650886145c4b9941c81cf4b9ca3d8e6881c7031c0648a8e81b710fc3d289190faa541c1178d310b06623c3a483470e2e672c00c82cf277902de05b8e9b195e02ee01d985d00c656ea05bc431162602dc05cd85b003102de21893532d8258dc1668637195e28cc1f2408b811605fc0a880b700764b441fb80630452023ca9182590076054405c80630f52244c47492d10c4210c4b6082bb0cde5ada05cc08f07ce4b443d2843107ee5b0448995231f320aec47482590cc6536c37785490cdd02de0bf8151011e101c05b83e70f4a244c488803b09ce3e5c0cd84b91f3102de0479523049a063c05b803b03d502dea91824d031e1ea43108913122200ec46b985d1e6e2f143c2817c8147023c53e9871022202da01bc005006e023405182c303e1028e04696a4806f023400280370e1a49ac0f84037811a3c845958005011e3ebc0518fa50cc600dc05c80bb10b2236ca56868b0a6a12d42e3877d0eb2283c0f840bba6aa584475089991c8d02e659580b8806f02347908b2b006e02e6b5281f1026a565c16589b71a6a166c5194037811a023c790824d0e8a3b9459596a503e23be47bc81350172565c72380371d4204b4605821d33b900de01b8a6f266241d42338f2a817305cc3cc91050c6e4d4c77c8025025a04d4acb851702260a540ca8a8e81472cac0c64005811a028c0428f210db60012048d3af248900160468d611dca0d445928091011e3e9412a80b91c8e0dfcb2596bb029e216442a84430892111c29a88db108a239c3ea887705ee3f0c07197570e2e1ce43a68faf0cc65364374864d000902e60c08d610e2e224a042c0a30122023c04298b9017202ec38b86db016a3b7205dc18131721b6c05b40b99d620d440bf808f016a1c5c05c87d30886559c80e8e1281731e0c3648f1a816b0d4405d9332810b023c69780851ab2042412680b90e5d02160518d23138e024404680b5010a056c1fa8d071df2352409681c32be22e12042cd2f01721e9448c88e5138e1e641cc8465010a3be49a995670e2e036cad083e1272e51940af966d257e0f3a06dc27f05261a9c6ad4085800611943cc8d2f01721e9448c87d5069a0d4c047952304b2355c3698d5b22e212d42c080db0e3e039c23981ef03f61fd45c2808507de40d2073c7170f8618a43a3942303d616c206dd4bf1a7502e63c180da816b19241f387d32666623c22187172eae356c8b8854d1a750246046808f0172024436d8d611f4a3a8412a83810169024604780b90db60244c5c8e9b070262e4045807f267d02460488d5881b71b4c6ad40b9811a023c790817f1a5e3ac473a8351017209341788f1d019f040405dc64907cd02e604689791e41028e047808d01463c8405c8e75070205fc77d8109049a0e9c42d8621123a0f9c3d240b982fe02347908455085a1ec43858109251251bcb9540a38db6028c7d28b13016e27bc66480bb04e202e205dcb1313de33241c380b98c463e5205bd01d1c7d028e05181111c8e0dfc6b08255016b422c3698534814755d438b83e90f323fe40518d611d4209541c093552116216429a88e7316e039a051d8b90123345c36984e71ab5023e04680251bb628046d58091011e33d436d8dd30222175c0a6408f804a61c44d7808e812300940468ddb1b56367c048834706a233d44d78dd301460fd4c2e80188147028c01289af1ba628043698dd52c9e45c4489891911d21f5405a8dc10e1a063c21f831b0d565c9a05ad63b1b71028e01289af1ba60934b3080a2812302340128dab1bb602443c180a38da63752048c003004a02346ed87a5123a21f4c4793330abe367c4fd809108f611d407881c10662193493c40918b0616341f380252e4e4b5c01292051b3d023e0888dd2811b1b844ec408b9f2a18847a34089a30a30f4176918c80c31f04581865a80a70184029997d31122ad4bad85310ec5))) (q (ReplayFast.packedGroup 6 0x7c3cc845b08da4b641ee80cd023e00dc0348f0f2aea24c43cc845b25b200b41f4813a805b00b436f804280d31b7c0164043806e00c43cc8f0f08b655d4a3392d9126203341db869c806f1b4c016401f885a115402180370f2a0fecae287bd0e725bfc0ee801e806f010c03496ff08aa028406b80d9006e07741ba8f088143010c01280692dfe065c33a818e80d3010c01280691ff25c1c3bb98d534364acc16d819704f2063a034c0691426010c22a842d004a063c33a82a9053600dc1a2819703ee18dcb1c40698142334a021c043009a00b2021c42d08aa113403487952b8a010c874803703ba109c17c818e80d310b422a844d005a063c36f80690eee247cd0d406998e257e202ec57310e1014e07292d88087666c1fd84552b8a51640868262805b05fc238802d0f2a0fec02180530776116ca939575316e1accb0c862b07d230b4c3895ff28ce0004170966b089d014e0888cd302220094021802d031e1b3421d843733360abc13694a912962af498c88710132642c0794043805a1b34021811119a60ff402195030145010e016845b2aea0fac35981552f6a0f7450c806880630444657402d8f421b8c1ba817f004a04e41fe98bd00ba05f40168ae100a6010c3db87af093a02fc143929b0eb6084a016c02f003a00b401880cb31f655bcbef40438f421b8c09c817d030201741fe8375004a014c3dc87b70ec6055c0c780430cea16ec43a418186ea009421b84dd0e226144cd8845f0f6e2c020bec7a102721b8ca93805d02ef0444669405d86ea2854ad2821f00d21ebc16287b500b904e63d086e3004a0f4cb17813882d710e4caf848f027a2b9a0b2d61126aa37ba0afc1cf2e4d02062e4808082af1d5c41287ba829f1e142ef40f78f5203dc031814f126611940cd414f81ee1e940a7807f0f061e140ab414f8f4a1ea407b815f0f06053c5e586db05e5053e0af80f70f4a1e140b887a901ee018c39c948b0de61c2cab5814f0f4a1e143c081090d8e08f44b884ef251644cc14e89aa82bf00943d480f700c61e943c1878502be37340b587a50f0a03dc3d48063004a1e0c0cd8dcc82bf1ea407b806302be05940b5c73908ca5d5a0b2c7a901ee018c0cd815fb1721ea407b80630f4a1e0c3c287690eca266c6a783c30752216446d8687096a171c50793c482af187479e4151806a042207bd1d10f5203dca7f81512cd6465a0a8c12d104d03de01280490b761ea43d2878118e603dc0bf86030c120f5cb7740f7809200942dd87a50f0231cc3c1818f106216ecb518ac701ed03c60e0855f01e21144073c82f01cd053e0a787a923a205120a7c7a9029e018c3d287830dbe201c179414f8dae00943d487a50f0216ec0248c73029e181c0c7812d17aa508c2e9860d015612d40b2414f80921b5c3d28783029e1b347d9414f829a1b346b2414580c61cb4384918105ae077a08fcf0f2aea116c1f58c9902ae218c0bb97b50f5e5f9c9758ab733a659243824085939605345984035849a050c47e884305ce01ac042823d0f3219c4c808275006a4e8454b877f01a2047c23297ec806b1e64c808035029609ccc80839905ba031c0ef9698810b09340a188fd303e1c5c3a485832e924f8c17386f30af209ccab486db0aea0abc15889551dfe02120a1d2c5122a548209fc6032ec1007e0cb9669003d000e00188ce8237000c6f54115800633f2081c003261d03f6001979481db000c9b640e780061ff206dc00325e902ee8f6902e81733f640a240b78c6e1bfa051c21f2c9a040c9b0409bad523752038c6dd001501be3c4828080bb1ee41da405596062b62008c78f2772503c319932f079a020c32a400ba00e002c008805500ba00ec5f9806f00060014941904d17ca2f1c25d858b0da20fc46028bad0cc213643c497e529320dfc46a88dd0e3e49b442e88bd1132096408a86a919fa1452037c005209a2f945e397912fca1b44602405d80aa00440059007170a41345e383511db6224c43b975080ab004401290070c19004682680050022009400581e500ba015402fc58b1b7101560128d9f19ea0d448e88a010f1e441431c925525060154bbe81e70886197496798c3056e3f6202ec00b002207940128a010f1e441431c80050c6e367c27e8db90b1601540f381f30cba31342d580e301361b446ea4055a3a20094500878f220a18e492a80051b8e17fc9418d9f27360d4c36883f1055e0a946bf80bb0921004694183ff07e2001427e80110da2074a008c01107e2001402e81670f1e015400584fd0da2267405c805f00de38f40408f9680df059c27e858f03f601bc26c8e41028e44943fb90de80df48c43fb917880bf5b747b7405d8bfe18147b7401187e2059c008806f001600143c784fd23a2613436882af054a0acc4ce80b9016e06ac882805d0a2214240b682252502447202ec003000a13f44ce80b9016e06ac039805f00de1e3c051834d00e2467c88f91c904a205a48bc81d12502454cbe19231038a01742c387f90f724d3c35e837280e3000c1a6800500e601c42818507017638c47b9837f2116135c269949904a21a8cad690f08177000c0b3800509aa1364720814721ce43c4892890b0ef207b486f40b99d9a38040768ede816f059c27e80b70a2244540b7977e816f028c1a88d491a0e02046ad40a380de47d47ec8507273500461f882b707fe) (q (ReplayFast.packedGroup 6 0x1cc1268265141a025468380f70f32244cbdb877e812b007c1a880ce80e7042400f406b935e00946bf8cf501ee244c48c88410faa263c035404f803e26bc012878702120934027810131ee33d2027c01f02120934c7b8dd880835e146ab4029800e007e0128ddb003e3e947a7800b2d4a00a400291d109763de40208d61025a095460585ff14063ec42c581bb2b720d1c77282192b110106b5291d11ef23d3c00f8fa5000a12ec005802908661ec40128ddb2ce204b43868fb118163ebc331952b307a235438b871910ba238429a8ff52eae391c22195f48053002c020803b1ef2013c723878d087e00946ed8ea107023d3c00f8fa5164a001491187b109763ec4386812d1f5e302c0ba86632a5617fc2db85b9307a261446a88170e3a1c6c039803f10ba09440148102809f0104b52801f1f4a3d3c595800b000a488c02193531f623ebc071866312e660f438c8534808300147a7801f1f4a12ec0128ddb1ac2095440b8ea0803f007c389926b0015007e0128ddb1ac2007c75086d71f62010477283811e9e00142c5924d148a23ea020c00509fa007c36b8b2b00165a942d9804f008261b407d8736808335847508faf057a002c10c80251bb6602439b80f9319a23b200fc041003e11fa020c0411c8e0014005809512d247440968f79309a302c0e181470bfe441a04ac02f00150106005802f001610cc0b9879912d24adc4fb812d008102262c58062801702240f8900700162dac3128be481130fd4012838b011219041f3809519920424126872e812b567c0c7824d012a0266ae180f6812b274ca57400b800a002c0f8859f011219041f3860901c2588a005c4fd004a059c36880952a5e1b7436c800b1c7e3dc41058f9e812b1e44cf5821a8117001407b891d10fa24643ea83bb249a5d247e197032e0a157c2c983310382114458480e6811367f484d408799ea05346e9408587fa028a025c085085e1194b1a83992ace1e6497684630e6a063c043863f01865a4401d92bf0095021ec8793ef085e2c9c4fb811d05360d5a042c07907ea51d203cc18f049a00941fa98f72cdd018e4ec806280eb216442280fe80c705fc785807500f202148e8810900c60ef2042c007004a26bc6778dc10dae34cc6cc8351131a1b246d8407982fe021403a817f1e1601e407b891310aa021c8e68969021267dc8944087804a43f203cc075005a3c2a03ac17f1e16009403a808700f21b5c699407981ee24643ea891310820544084824d00d601e2043c0750ce264040438f0b01ee244c42a8799021209341d3837d13f9021e7858025135e33ba03cc2731b3101d636b80251e1634cc03a8079010e1e1c0448109049a0402044cf0b021200141378ab0810f34cc3858d7923a20424c37824d02021e94680891328f221540858dec80f301e4c164085935e3c2a03cc0751e1634cc084826f33763c2c084824d0f0e040203acf0b004a01e4489885500ea042412696111b32369c2d98c4680f33c2cb058075800e37ea036c6d703ad01860b3984c80af09d4084400985aa10cc386805706324e141b4826d0012238c04c81b080130b54219870d00ae0c64136938506d2025400440578866024c05380a9036200260c981910011014e4fb80e880870fdc9a980e303bd00de003807f0f4a62e488b8edc805f1c2cab1401d805e0074c80827c806722c442e837f322e051c1e386a10bb900c64299610805b001c00c401f803e0864011d04d000e07c200fd00b209a007a010c4bb025e5f9200fc0072ce500368c28089212a42a2003c01f135e001c00f80250212003401680210e1619c4135894f050a4a3406899028043003401689810042007c0848007006210e43d8805700664a34011403180424744031801f005a0424126802507164d64087402d803e0084364845b0dae001c02980cd0bad00864138007003e0424006826504ea008422d9911004700949348a0d0d225dbcbd14021803e04241328439004249a434d8086804304f4156848c801b007c084800708aa5164b7587bd001a00844b480d508fe085403a4021803e001c22a87bd2dd610b40ae89df2dfd00360038455006e5baca2c842d011618e463880dd044211fa003c01f02120034021802d00621e644c080070042008c0924007805a1e644c08031003e001c084402d801a007c084802d0dae1e5421c85b30f62022c02b837b2a9a02bca5992fd0f6e23b2018c02532fe003400f81090f2e009402180313206018c084824d00f100c600f810929be5f6411e8ab708ba1c2c0184043885a1154b95400d803e042434b802d043e0864012997f003e0424016821f0f2e086412680250f6210b4240804302620bfc0064043821209d40128cd6805b007c0168061008611743da981f29be0422021c043004a018400f802d010a04240369903303e0824cbf408580c200b43b9808481431c2c2ed4085803e0424036824b00d20abc24940698e165b7a030c01f13be00b2021c01f0b6600b63cb8063003e0094084824d0481007e0168111003e57ba01bd6f70f7d00c609187c0803f007c161801f006218e4c784031803e00c422a83db0e6e03ec965403184324224476816b0c6e0182016c0f712321f54aba8717003e116c21c987107d2259cb2e848d291202141a3874b0c362c8a00fc031003e0394413401f805a05dc034802d006e) (ReplayFast.packedGroup 6 0x4854820816f22d900a603080150d3200a2030c015005a64049d5802880831874000402982120056012802907ea04b400a40339af63b6c68140158052056c000800700320fd4c2e91d1006618741cb80150f521b345018913122212f442a80370cc204ac0208d8d1af6068c6db40419db605ea01bcd41317236fa00ac7a1000e006401483f502b647440e18041006e65bc371927700ce24ccccd873901aa55ac519806134a60a9c1468015141e1dfa00ac7af00c6106c20e8707002a61ec4aa4061a5164f842559295083624f201bc02902b6001c00c87a1006d010601487a1000e056c00c83f52ac600de02786e280670004014815b00c60fd400380190f4204dc09a8129025a01ac03880732e1261343d1891310aa00dc25d803300c21714083804080675c243d1891310aa235c0ad83f50032280c0194073a846246c786957b27a22abc33e879b0dc6280c3984071a3a2268a020c029000e1e8437199c52e120102030c3f5025a04dca11806080d705640144061ae12268c020c7a31226215430e80379bfa366cb258d1e806756f40278da31a4a592c7034029800e018c01280291c0a36843c3837f00663b9c30192e48067001c0148e05004a36841bf80790032018c8e8812d00023b445e489a3028e00cc77596b9126500ce2da878700664b7a014d47f006e00a4020803b1ac501060148787000e01e43d08025014a1e9c4898855025204b496981610386372cb4e860c806f01e40968029004a587401b95eb0c1900de3c38007005258743d380790032018c01b82e700822f54055404192321f540208f51142e3ed2020c91d10fa1884ba38f5e806f001c3d0802903860184b4e81708053001c03c802500324744c2e812d006e33dc6e5860d034600a46c940378f0e001c03191d100f20064c2e812d0f921e9c488885d00020dfc01b8b891a9a16d453c8033088624cc6b6403780c647440038079003204b43e493590f0e1e9c48e887d1226219c4888001126a64cc0148e95009e16d40198ea480531e1c003806323a201e400c812d0f921e9c0008433294a18747af9277222d007e03c94748037186c000400f97aa169a002c4c7099a2a5a000c005200e0002005c60500c5001600086d9000201c4007800b1c7e2c4c0028f470c423e5449d8f710bfe000403892830da202047cf400f800201c436c8c02801754bc000c00b003e003c00280250dae488c000801b0f0600a46e98b131c7e356407b93ef12262464488885511ca22c41478fa10cd257bc9a9812d23a205144cf863718063dc431480dd09b2194427b82570b6e037c35485d9029e1c9411c83a704a6046a014c005003e006c3c180250f4a244c46b97e51b72006c002801f0f061e9448988d72fca002c0079223317234ea00dc00b001e007c911802500361b346ad98b91ba9006e000800b001e007c91186d7004a00a46e98edd1c7e35647cf80f725da244c48e844308ca2154433887d08ea474c74d400180360004005800f003e488c01286cd013663dc6ea40018016003c00f802907760064a5284330e5a488c00284fd0d3e046400d8961025a1dcc0e1981d057649244798001232600dc434804122e2492c25d8e828083002c0079223004a00a49ad8d22806f5a7c00f401b8016003c00f802907760064a5284330f0e1b5c0128dd3166a3a6a007c01f003626bc01b801f0052003c00c80f71226235c01280051b82374c9648db8806f007c002800b003600a4007801901ee244c46b80371f422c747a586212fca3e6402f8fa6806f007c01b800f0036002c01d80050052006407b891911ca01045898f7100263e7caf7805f80764d4c4b9812d01d2038a020c01f0036002c01d8005087e00a4007801901ee2464472891311ae244433192c91e6e1e14009822d1e923a0c2328034806f007c00780050052006407b891311ae3eb47d192c91e9900d6149879d0732269200dc00f003600d401b80411aba007c014801901ee244c46b8d590cc60014a928d3a8083007c014801901ee247443e89190faa62e476e8fa12e06034c05a844307063e7a01bc035001e00dc00f80290132006201bc98f003d00d600d801f0052003c00c80f7123a21f448c87d5004a367c6e08cf52e06034cba484430706375200dc01b004a376200dc01f074a023c4c78029003e003c7d6801901ee244c474885500160e9c9aa876d1d3e10cc0fc400f803e0094007801b006a023a00dc01f001e009401480050036367c01a8cf5010e0d4403f805f311d00d6c2e800a8037002c00f8037005262e400d985d1a45006e00f80373172002c01a825904a26174020800509fa002c00f807f025a47443d28b851a92445469d89131232244448e801b0b1612ec46b88970faa22c443e874f2b7a1a1c28984b725720d346ad876b0ad2046cbb18066809f2e54259819a806f007c00780250052002c76e8dd3000a013c74d985d1ab20d4401b8e3f0f0e11143e940378f3204fc01b8f94809f00946e980291dba007c00584070012356480e8e3f0f3200dc0454035803e003c00598f72a4638fc07b81431226210c43c885526aa0e9c74d837d08660fdc6ac9245296a5c0a007c0250052007c4d7800f1dc6367c6918073049a00d4c7b8e00801f007c084801f009e01ac72280f712262154012800f1bb101ae027801f0ce2015cc8089af00d6)))) (q (q (ReplayFast.packedGroup 6 0x16d44b987cd1b7e0e341c7800280a7012c07b891311ae5444a9580470cc6246447288551222006c00a803b04a25b5c0298a591d02296c3c280370f9a25cc1c28e890007004c38c800280a7279c07b404581ee4b44b9389111226282c489885526be3a0200dc015009600ec02c8431003203dc00d891311ae544412680530e8a00844dd8830800701140014053831e0064c8983990f3a014c5a9877e80a70b440c79913141d006e00d80150076016400c804b0e8a014c3e380208037016400d8f5480b3005438694788097012c00a800700d63b22025c01508e200ec03280590862012cc2d8ae500f6006402f802080b3016400a8e8d00d7488c1fa406580b24b44025801b1ead012e00a86832446012a02cc3f5002a01641c0803b2446448c7a04059802a00946eb9223071500de06280e280673a249aa8dbe802b001c0128059006e005401980f73172246448e8dd70faa21f4ba497030e2e1ab2019c037317200ca02cc059004a0192019c037029a0fd43d08025025a474403581c300022dcc0194059b17200de03883f50f4204b48e88001006e01ac0e18b7300dd00de038800123a2009402c80f71226244430e803719e2350c03b8d390cc601ce3c2896e806f01c400080f70c3a244c02c804f004a0164678807709ce00da038c15b01ee244c42a802500b2045a00ac3f500e2009400a80010c3a649476d89be802b0104012807900e61b3400a879901ee2444458807111d2219c46b803709ce56f4b308cf11b8227c425a8047029a093c07791fb284605144cf876f071e126c6db862925b6000a03cc02500e2016402080779a2a3b6c6c64073851e005602c8683002901c602c8683122603dc00ac0151242056c1d981272c6615dcab485c680b301640a6834280b30dbc21987a1039a00943d891d100b20004c2681c300d600ccc5c806f8c3a340cb4e8d3880675cc43d289130c3a00ccb4e8db680d7009430698b90f9501763d88059ad82119440792b70dee559a02acf431d1e38bc1118dc4807b01047b04027b226385c074402182a603a2008c087200e01dc0389283004e008400886e100c61b7436883f105660204028805500f203ec01e40559ae2343c6a9805917190086803802100231b84997863325061e3c00886550106027c339403d80ee0724038878f00f201fc049803d1fc9008636c8745200e01dc0389283004e015438b92cf2ca2265431b86e10da20fc415982a50102022c031805101f604140e4820100f21f2c028858300e63f5404686a300d60084681820b1a71008625d81db0041015602a819f0e8a401c03b80712506009c3208135022602f437083f105660a94040806300a201e40e4820103fe15cc02e92f30f7210d45bc882916ca0f0468285ff16f50156013900700ee0094cbf80b1227e3f9431c806f00a20154013807700e21b8403180790f890206370808080ff01fc047809505d24664284919a812b476c2848848811f01fc287850310920ba48cf407f811e01fc17490270a02408a047d00f05d2408203cc1c900f2023c80782ef1f95023e03f82ef1f9e14047e6407fa0221404809407980f2143c28181a5233d01e6860850923320bbc85e4077856e4a0a013c02700e30abc941406f8c6608aa028d04f0a5a018a013c02705664a0a013c78f035601441888027220a00f631c80b6804f1b840319007018a031c0d5805112760c443c792831fca1b741f882b70da2528c01e904f020a009cc2e954f0312107c96c4027a5060adc80383f1007a1b8403186d1035624ec7f294a3209e0414152820130d21e3c82680df018a031c17380010c82009c218890708de10d403785d300e201e403f807680df02e430f8b79314a17fc414406b96ca01bc4144027a5060adc80383f1007a1b8403186d10356014449d8fe52946413c08282a5040261a43c786dd01be0324063831105ce616c96c8743004e07fc1488fd50172591c197884b011a1c64351872300d6036cd1281e91fd902364d693d90bfe1612040c6d1133901460d5893b1fca18e431b8081018e0144911808701174a0c3c786e10da20adc03185ab0eb6413a043d28307e2100c01e4051a00e0142040ca3901ba03ec32e407f817647b4416405183563f9431b904d00a203ec04684fd0dba16aa03cc1c1046901c65b28fed0782061c5af40518fae197201ed04d25060144012878f007a1b6405f403da09a4a0c02886d90f1e00f4c859104807b1e3c0389563007a085c0ea9283209a0a9415782b300a21b7436c86370dfe01e4056831080f3642c38a834501b901ce6b68d4d00b2342a038d04d25060144012878f034101ae6618c6d19ce01662ff8080807b41349418051004a1b6432e85830da21e3c36e80010c82474432c89a10b56031c07d81a100e21d0c3dc985d004a413436c878f0e2e067c941805130ce0584c8593d10da23fcc15b82af056612d402c80bf0296101cab1837d0dee00f4039860d00d64c4cc98406b97062e245c58b7b0b6a01aa039c733017205045bc917921ba01be0b69000807b4134941805100c6009415b82a5055e0acc36886dd0db201bc3998fd5017205045bc803d0462072c86f85091fa501be031860d075221643ea8749171a2ff460d806f183d01c63c792cf0c9610cc0dc841d031501ae3c6892e80cf1b6c014405b80b6395c84b8d8880c3) (q (ReplayFast.packedGroup 6 0x26604c82cd203e008c04d87c1008e18e431b8a3307ca01b43de409b81320aec011803d0012198c012806b0e2e1bac47580010076187401b85c10051026680f8023007a0024331802500d610cc211933100021df43bb87bf0c52187401b803b005204b424385b50f1a231402c807b116a4af2004c0090009008630e802080b7187401340238866287a00ac61d0085003600195a5004a015c00a803d0132008c312800c804729040014015807a009400195a50132198472f80150bae000cad28025007a016c969885911b656f425a80672846008a04cc6610066397c0164023864e000e011800331e1025e82682c300a5000e826809907d2025c0128059000218cc029821911da562422180028133025c82688f700a5025e82683610ffe014a04ad26900a5024e499805680071874001408f8c3a00ca046d5df2eee01c406b863e802f005c0ec912b02d241b2045c0410041018631880010b7e16f4cc5852b025a0164045808d1ff65f6cc9d8061121a185c896816f229902360d4955d250e0234486816d242a185c8a6408da196185c884408ba42240ec0b7816d22ce55748814087850a14ea031c50500c5020e283806281031424031407f8b1e018a03ec51100c501ee2ff806280f3136403140778bee018a00dc9f7003501ce101803880e300c496c406f802220aa036c03124ed01ae020802c80cb187401640458e721e54abf40318dba011403286d7007a00943668057006201a6009802d136a00ca018c04500ca1b5c01e80250d9a015c01886df00c65c9cbf288df0c42216c00c825502bd0116022803117a9019e25d8062808b1b74018804480cb00c491180448063019400886d7007a00c4002866300820004012802d006647440148067002603d400985b504aa198c01b878d101a214c0b240678002004402091d1005216d40328033004a00b402186d7007a00c400286632f1a00dc9f78b27023a0a941ab4065a4460044029403180221b5c01e80312c5e0a5c12480570cc26174012820d008200040168029013a009c00e80370b6a004c1bf978b030e111493840318e5a083438480410002004436b803d004a1ec40168029051e00cc2da803704aa00c4c978dd112c210544c1403180221e5402b98eb0061017e3c6833280bb00b412a803280ab162403140038006015201ec0030079016e001805a80b3000c6054057800614d2029c00303e10136001840c8097000cbf1404780065a92022c0032ce5010e0018aea8073000c7c14037800638ba019c0031a8d00b60018dc48053000c7a1402780063b2a010c0031ed9007e0018f58803b000c65b4019800635aa00ac00313b9004e0018e8e801b000c62b4007b3b204ca002c9010007000c0068067073200140c7826504ea643c2328799141a1dfc338840f15f1000e0028003000e00a436d801e800f001c006c0050029001e07b891310aa0014012838b02160f12002c00d005203dc489885500c6001c01280130f3200644d78109320219c438580570dae09341328a0d003a1dfc135837d000a2a5c1d380a100d212a46eb81e1000218745498cf106a2366a00cc00d00521e6400980f7000e000c000985d051e18740168ec3222e34fa009c0130dae004c911800d002604b40148039073201b400d40138002000c0099927001a00a44d7861d000e03dc4898855004a2a0c57289bf13ea24ac0858036802700040098018803b0e643bf4013869e042413a8265141a0034014861d00261e643bf4013821209344d7800d005203dc4898855000e009400296d52846375c6e080131b35006e219805c802700a407b89190faa239403186c90036004c03e401b81ee244c42a80250066350456b804480330004006802901ee24644728063000e000c01695ef0c3a3b0c7ae91d10f323cec88b80131a7e017c7ad400d801a013402186db000e000c00e86df0032649c00d80270041010ec2e800c803b1b6c00195ee801b000c36d95ef0dbe000436d8003025a003400e861d324e3a1c69f8be91ebe010c71380f70f32445a021c00303463be479d401d800e000c99c400d825a010c00380030db610cca52800d008e4ce2006c007004a000c3d080970126462cb9089cf003a09dc1e4800c808f000430e86db008610cca52812d000e000c3d08d3f17d23d7c02381c31c4e3be45b9969d1e75011e0018acf008b101c01b4043800e000c36d80190086101c000861d1d8634fc56786df006e00b2021c6db00730004003801901ee244c47488670006009430e8e871a7e36f47ae98dd07025f7415e861508864c1c3764037877603dc48c891d0faa21f4ba4924d1f865c0c19880f0805b000c890401b800200ec01680f71222009400180370c3a25cc7438f5d1b7a3ceca9e8072802b32bc001c041000e0fd400a843f0006616c490400381ee244c46b80030efa0df41c8801b007259e46e04039a5c603da00dd85d0029000e07b891310aa235c00a843f0036000c02197d3008a00e43cc877f0cbe5642022ce8b004a4d7c6e040438006005421f801b00961d1401280452a46093402380431d16139c02f8f628087000c00a843f004a0114a91824d0086011e06080cd15be151470181aa808b37044fa8042800703dc48c88e51226235c4888015003600ec02586632a2254ac0238137008a014c6c689f513e236dc3c28001006e) (ReplayFast.packedGroup 5 0xa00cc6d90005005602a80891ad1004e8268002802306a4113400da7865be49df863e80131b440014007a46648f40409066800b0044001c0030c82011a001c0030062022a001c0070006025c0234003800e000c002800d0002004c01e861d0cc600040128009080e010c01680270702014c21f87b1006604b401480590b6a017c01b935302524d7c978885b333e015c4b98217014e62a2009c02b00a500360198039003e0024012972700060014018800d007a004c02b86d300ce6304a9540138e3268bc47d996b0a9a2502006c6db0d92013402b87190cd21e2403c88f932d5001e00180070002023c00d800500120af41c08001004a1874013809100ba00f436489db00ad001e00680070d92015a003c003000e00140048019004a5c9c38c866913a1001e0128005000200540328009057a0004203838126be632c42c88530886239c9a399810822015c0c397570e2e4984003801c801b000c01887150129000e001985d00a5000e009801b008e0024010800d3202175c001950300c1008620380250f2a1ce4ccd89330cee62dc22198cb0576021c38340138026006e012806a8027011c029800100b6004c00a80010012101c02780570c3a00cc36d80290ea201e400d824d00ea4d5200dc12d006619c4c8099550682016401481c3006e6134b3b4013800200242038025007a013c02b861d00d10026000802500ca014c01086290026002402380230066187401485b5025a1b6c02c801b00f6096c01b4021802600bc01080570f2a012402240218042004cab19637005e00140048047006a10cc01980490c3a00a401b85b506fe00ec096806d0c1e01640e1816323b100860188020800f012c00340098012004e0208012810b02048bb4071a00a400c031900080130024029404b87fa000a019d1d1008e1b643c880330dc2401c48d9582806700cc36c804b026a014a025c04b0252014a025c0332846131c46480498096010a019c02533d6012401e9423096a000430e8033262600b2036c96b00050186018808500050116004910512d100be0178022807719a4af4951a8047008c0234035818a081c0c89412804700940188001004200242198035007600f40118009025a006c0358041004e00dcb5d97670886024a01dc045001900d601897648047002400ac0410065002600a8173059a10cc3cc846500121b94038803b00690056023809900c2119c01186370002005451940238132008c233846900c218dc0188433322a0f9406e80a7025206e409a841d0dc605e449c4061808e576c01d8023008e026422a843300c2171c3ba877d23164412030c1c30caa0184c85806d2209))) (q (ReplayFast.packedGroup 4 0x8c0c18015020a010a00ac023003a0acc00a401d854a008a00ac031004600cc2e28183004a435c0da87b1055e00bcb43955d006a618c00a80050076010431f8038802b008cb4480ad2536060c004800b000a011401d87432a021bdc05981410029004e00e8012802b005469e807f1a89009e1598022803b01c403e808322f1001e003801d20be018c835401d80fa020c91b400b80460abc00c80310e2e01440118027006612d40028009056600740059065239648ec8fb9125234248c4190856101d600fc008811500520524981400b801600a403b8c0f29323032014d3d929322fda005c00b00f601cca4c93d8803b00140118027003a00a45fe800b1f01007601182b3000a00740139065239648ec8fb9125234248c42b080eb007e004408a8bb502922ff2014c07b00ee304a008c03f005208c41908011010205b488e40118046009c91d9125246205a424f856122fa467400891568027400c042917c801b004c0064003811a000a023d0070005011600994608087000c009806e80830754001403d8e76000a01dc0132a7500e6b288002806f577c0014035aa5e000a017c7ab000500b63c780028057004c1134029a39605bc0b6915d2aba43ba013c40300050046009801080474a0c00140218066007ebb690fa803b0fc4001401b8dc2) (q (ReplayFast.packedGroup 3 0x140078051005a00640c58135099e129c00a80132d124f44ab18033008e00d4c26884b005200740138031004a101c20d81210f72078c00087070c7e1c542ab82e700163f5405c8fd1002e62b419281bd01fa03b4008933b204a289c163400b8c365bb2003c00d004600240108005001e0144016801903160054009968927a200cc0238035309a007401880250002001c01b8121003e002c01c401f816618447e8400d803200240198035005a006c011801f004a02fc01a8031000a00b401980510fb2003200ac0090042008c00a805080470adc0114029855e008a00ac015005206d4b8e40298046060c002802a802b) (ReplayFast.packedGroup 1 0x6c00480210062008c0128047000a000401681a10b4e0142000c005001200b40038001001a558c01996f90006064401e4001800e003401180090042)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok38235 : (runProg 6 (evenMask 217) (s38235,get4 s38235 0) p38235).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z302 := (m.upC 6 0 [7, 4] (by decide))
  have Z308 := (m.upC 6 0 [4, 14] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
  have Z310 := (m.upC 6 0 [4, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z440 := (m.sepC 9 (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z496 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z497 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z575 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z578 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z584 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z656 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z679 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z689 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z690 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z695 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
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
  have Z759 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z769 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z854 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z856 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z859 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z881 := (m.upC 17 0 [21, 25, 1] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z883 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z888 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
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
  have Z915 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z945 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z947 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1002 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1003 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1005 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1006 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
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
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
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
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1253 := (m.upC 24 0 [28, 16, 56] (by decide))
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
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1326 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1352 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1434 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1435 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1565 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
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
  have Z1597 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1598 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1634 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1635 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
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
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1715 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1718 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1771 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1802 := (m.upC 34 1 [32, 38, 42] (by decide))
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
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1841 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1895 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1947 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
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
  have Z2035 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2041 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2047 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2048 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2049 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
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
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2191 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2296 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2297 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2299 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2302 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2304 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2321 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2351 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2358 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2370 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2444 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2465 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2467 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2479 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2515 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2516 := (m.upC 48 0 [49, 56, 16] (by decide))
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
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2593 := (m.upC 49 1 [48, 53, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2651 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2657 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2697 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2701 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2702 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2707 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2708 := (m.upC 51 1 [49, 35, 19] (by decide))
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
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2748 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2757 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2758 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2761 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2766 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2767 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2769 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2770 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2771 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2831 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2865 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2866 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2868 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2874 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2878 := (m.sepC 55 (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2899 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2900 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2902 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [58, 48] (by decide))
  have Z2956 := (m.upC 56 1 [58, 40] (by decide))
  have Z2957 := (m.upC 56 1 [58, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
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
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3208 := (m.upC 61 1 [53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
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
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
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
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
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
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3930 := (m.poolC true [37] [2, 4] 0 1 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3984 := (m.poolC true [11, 21] [4] 0 1 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z3991 := (m.poolC true [11, 26] [4] 0 0 (by decide))
  have Z3994 := (m.poolC true [11, 28] [2] 1 0 (by decide))
  have Z3995 := (m.poolC true [11, 28] [4] 0 0 (by decide))
  have Z3996 := (m.poolC true [11, 28] [4] 0 1 (by decide))
  have Z3997 := (m.poolC true [11, 31] [2] 0 0 (by decide))
  have Z3999 := (m.poolC true [11, 31] [4] 0 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4006 := (m.poolC true [11, 37] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4016 := (m.poolC true [11, 42] [4] 0 1 (by decide))
  have Z4017 := (m.poolC true [11, 44] [2] 0 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4020 := (m.poolC true [11, 44] [4] 0 1 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4027 := (m.poolC true [11, 49] [4] 0 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4036 := (m.poolC true [11, 52] [4] 0 1 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4040 := (m.poolC true [11, 55] [4] 0 1 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4072 := (m.poolC true [13, 31] [4] 0 1 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4079 := (m.poolC true [13, 37] [4] 0 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4090 := (m.poolC true [13, 44] [2] 1 0 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4108 := (m.poolC true [13, 52] [4] 0 1 (by decide))
  have Z4112 := (m.poolC true [13, 55] [4] 0 1 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4193 := (m.poolC true [21, 26] [2] 0 0 (by decide))
  have Z4194 := (m.poolC true [21, 26] [2] 1 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4212 := (m.poolC true [21, 37] [4] 0 1 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4232 := (m.poolC true [21, 49] [4] 0 1 (by decide))
  have Z4234 := (m.poolC true [21, 50] [2] 1 0 (by decide))
  have Z4236 := (m.poolC true [21, 50] [4] 0 1 (by decide))
  have Z4238 := (m.poolC true [21, 52] [2] 1 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4240 := (m.poolC true [21, 52] [4] 0 1 (by decide))
  have Z4246 := (m.poolC true [21, 59] [2] 1 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4253 := (m.poolC true [25, 26] [2] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4269 := (m.poolC true [25, 37] [2] 0 0 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4272 := (m.poolC true [25, 37] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4281 := (m.poolC true [25, 44] [2] 0 0 (by decide))
  have Z4282 := (m.poolC true [25, 44] [2] 1 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4288 := (m.poolC true [25, 47] [4] 0 1 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4300 := (m.poolC true [25, 52] [4] 0 1 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4313 := (m.poolC true [26, 28] [2] 0 0 (by decide))
  have Z4314 := (m.poolC true [26, 28] [2] 1 0 (by decide))
  have Z4315 := (m.poolC true [26, 28] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4326 := (m.poolC true [26, 37] [2] 1 0 (by decide))
  have Z4327 := (m.poolC true [26, 37] [4] 0 0 (by decide))
  have Z4328 := (m.poolC true [26, 37] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4371 := (m.poolC true [28, 31] [4] 0 0 (by decide))
  have Z4372 := (m.poolC true [28, 31] [4] 0 1 (by decide))
  have Z4374 := (m.poolC true [28, 35] [2] 1 0 (by decide))
  have Z4375 := (m.poolC true [28, 35] [4] 0 0 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4377 := (m.poolC true [28, 37] [2] 0 0 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4386 := (m.poolC true [28, 42] [2] 1 0 (by decide))
  have Z4387 := (m.poolC true [28, 42] [4] 0 0 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4394 := (m.poolC true [28, 47] [2] 1 0 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4402 := (m.poolC true [28, 50] [2] 1 0 (by decide))
  have Z4406 := (m.poolC true [28, 52] [2] 1 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4414 := (m.poolC true [28, 59] [2] 1 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4421 := (m.poolC true [31, 35] [2] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4426 := (m.poolC true [31, 37] [2] 1 0 (by decide))
  have Z4427 := (m.poolC true [31, 37] [4] 0 0 (by decide))
  have Z4428 := (m.poolC true [31, 37] [4] 0 1 (by decide))
  have Z4437 := (m.poolC true [31, 44] [2] 0 0 (by decide))
  have Z4438 := (m.poolC true [31, 44] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4441 := (m.poolC true [31, 47] [2] 0 0 (by decide))
  have Z4442 := (m.poolC true [31, 47] [2] 1 0 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4456 := (m.poolC true [31, 52] [4] 0 1 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4470 := (m.poolC true [35, 37] [2] 1 0 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4483 := (m.poolC true [35, 44] [4] 0 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4485 := (m.poolC true [35, 47] [2] 0 0 (by decide))
  have Z4486 := (m.poolC true [35, 47] [2] 1 0 (by decide))
  have Z4487 := (m.poolC true [35, 47] [4] 0 0 (by decide))
  have Z4488 := (m.poolC true [35, 47] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4518 := (m.poolC true [37, 42] [2] 1 0 (by decide))
  have Z4520 := (m.poolC true [37, 42] [4] 0 1 (by decide))
  have Z4522 := (m.poolC true [37, 44] [2] 1 0 (by decide))
  have Z4523 := (m.poolC true [37, 44] [4] 0 0 (by decide))
  have Z4524 := (m.poolC true [37, 44] [4] 0 1 (by decide))
  have Z4526 := (m.poolC true [37, 47] [2] 1 0 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4528 := (m.poolC true [37, 47] [4] 0 1 (by decide))
  have Z4529 := (m.poolC true [37, 49] [2] 0 0 (by decide))
  have Z4530 := (m.poolC true [37, 49] [2] 1 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4533 := (m.poolC true [37, 50] [2] 0 0 (by decide))
  have Z4534 := (m.poolC true [37, 50] [2] 1 0 (by decide))
  have Z4535 := (m.poolC true [37, 50] [4] 0 0 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4542 := (m.poolC true [37, 55] [2] 1 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4544 := (m.poolC true [37, 55] [4] 0 1 (by decide))
  have Z4546 := (m.poolC true [37, 59] [2] 1 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4548 := (m.poolC true [37, 59] [4] 0 1 (by decide))
  have Z4589 := (m.poolC true [42, 44] [2] 0 0 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4604 := (m.poolC true [42, 50] [4] 0 1 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4621 := (m.poolC true [44, 47] [2] 0 0 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4624 := (m.poolC true [44, 47] [4] 0 1 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4630 := (m.poolC true [44, 50] [2] 1 0 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4634 := (m.poolC true [44, 52] [2] 1 0 (by decide))
  have Z4635 := (m.poolC true [44, 52] [4] 0 0 (by decide))
  have Z4636 := (m.poolC true [44, 52] [4] 0 1 (by decide))
  have Z4638 := (m.poolC true [44, 55] [2] 1 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4642 := (m.poolC true [44, 59] [2] 1 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4652 := (m.poolC true [47, 49] [4] 0 1 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4660 := (m.poolC true [47, 52] [4] 0 1 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4664 := (m.poolC true [47, 55] [4] 0 1 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [11, 13, 44] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [11, 28, 44] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [11, 28, 50] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [11, 28, 52] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [11, 31, 42] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [11, 31, 44] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [11, 35, 42] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [11, 37, 42] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [11, 37, 44] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [11, 37, 49] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [11, 37, 50] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [11, 37, 52] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [11, 42, 44] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [11, 42, 52] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [11, 44, 47] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [11, 44, 50] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [11, 49, 52] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [11, 49, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [11, 50, 52] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [11, 50, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [11, 52, 55] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [13, 21, 44] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [13, 21, 50] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [13, 25, 35] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [13, 26, 44] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [13, 28, 35] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [13, 28, 44] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [13, 31, 44] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [13, 31, 52] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [13, 35, 44] [] 0 0 (by decide))
  have Z4995 := (m.poolC true [13, 35, 47] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [13, 35, 49] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [13, 35, 50] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [13, 35, 52] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [13, 37, 42] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [13, 37, 44] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [13, 37, 49] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [13, 37, 50] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [13, 44, 49] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [13, 44, 50] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [13, 44, 52] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [13, 47, 49] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [13, 47, 50] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [13, 50, 52] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [13, 50, 55] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [21, 25, 44] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [21, 28, 44] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [21, 28, 52] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [21, 37, 42] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [21, 37, 44] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [21, 37, 49] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [21, 37, 50] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [21, 42, 47] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [21, 44, 47] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [21, 47, 50] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [21, 47, 52] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [25, 28, 42] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [25, 28, 50] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5356 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [25, 37, 44] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [25, 44, 47] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [26, 37, 44] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [26, 37, 52] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [26, 47, 52] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [28, 31, 44] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [28, 35, 37] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [28, 37, 42] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [28, 37, 44] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [28, 37, 52] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5551 := (m.poolC true [28, 42, 44] [] 0 0 (by decide))
  have Z5552 := (m.poolC true [28, 42, 47] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [28, 42, 49] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [28, 42, 52] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [28, 44, 47] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [28, 44, 49] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [28, 44, 52] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [28, 44, 55] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [31, 37, 52] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [31, 42, 47] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [31, 42, 50] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5625 := (m.poolC true [31, 44, 47] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [31, 44, 50] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [31, 47, 49] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [31, 47, 52] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [35, 37, 42] [] 0 0 (by decide))
  have Z5655 := (m.poolC true [35, 37, 44] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [35, 37, 49] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [35, 37, 50] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [35, 37, 52] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5673 := (m.poolC true [35, 42, 47] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5680 := (m.poolC true [35, 44, 47] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [35, 47, 49] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [35, 47, 50] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [35, 47, 52] [] 0 0 (by decide))
  have Z5691 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5717 := (m.poolC true [37, 42, 44] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [37, 42, 47] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [37, 42, 52] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5725 := (m.poolC true [37, 44, 47] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [37, 44, 49] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [37, 44, 50] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [37, 44, 52] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [37, 44, 55] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [37, 47, 49] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [37, 49, 50] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [44, 47, 52] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5821 := (m.poolC true [44, 47, 59] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [44, 50, 52] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [44, 50, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [44, 50, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [47, 50, 52] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 10, 12] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 10, 36] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 15, 43] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 18, 46] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 10, 12] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 12, 23] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 43] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 33, 43] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 34, 43] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [10, 12, 27] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [10, 12, 36] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [10, 12, 43] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [10, 15, 17] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [10, 15, 18] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [10, 20, 36] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [10, 33, 43] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [10, 36, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [12, 18, 20] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [12, 20, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [12, 27, 43] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [12, 33, 43] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [12, 34, 43] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [15, 17, 43] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [15, 18, 43] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [15, 20, 43] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [15, 27, 43] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7470 := (m.poolC false [15, 34, 43] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [15, 36, 43] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 27, 43] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 43, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [18, 20, 36] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 33, 43] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [18, 34, 43] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [18, 43, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 27, 43] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [20, 30, 36] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [20, 33, 43] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 33, 43] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 36, 43] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 43, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [30, 33, 43] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [34, 36, 43] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h28 h30 h46 h64 h74 h84 h102 h106 h108 h109 h116 h127 h128
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u10 := (R u74 Z440 74)
  have u20 := (R u84 Z970 84)
  have u42 := (R u106 Z2136 106)
  have u110 := (R u46 Z2348 46)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u63 := (R u127 Z3211 127)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have good : Claims4 f s38235 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3422,Z6786,(R u1 Z3 1)⟩,⟨Z782,(R Z4284 u109 109),(R Z7742 u28 28),Z782⟩,⟨Z1439,(R Z4876 u109 109),Z1439,Z1439⟩,⟨Z2252,(R Z5435 u109 109),Z2252,Z2252⟩⟩,⟨⟨Z185,Z3632,Z6916,Z185⟩,⟨Z932,(R Z4427 u102 102),Z932,Z932⟩,⟨Z1635,Z4975,Z1635,Z1635⟩,⟨Z2556,(R Z5533 u102 102),Z2556,Z2556⟩⟩,⟨⟨(R u71 Z367 71),Z3830,(R Z7250 u28 28),(R u71 Z367 71)⟩,⟨Z1108,Z4606,Z1108,Z1108⟩,⟨Z1820,Z5210,Z1820,Z1820⟩,⟨(R Z2767 u125 125),(R Z5658 u102 102),(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u74 Z583 74),Z4068,Z7489,(R u74 Z583 74)⟩,⟨(R u57 Z1242 57),(R Z4773 u102 102),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2024,Z5320,Z2024,Z2024⟩,⟨Z3018,Z5799,Z3018,Z3018⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),Z3472,Z6821,(R u65 Z22 65)⟩,⟨Z804,Z4322,(R Z7787 u108 108),Z804⟩,⟨Z1490,Z4898,Z1490,Z1490⟩,⟨(R u62 (R u46 Z2362 46) 62),(R Z5455 u102 102),(R u62 (R u46 Z2362 46) 62),(R u62 (R u46 Z2362 46) 62)⟩⟩,⟨⟨Z269,Z3672,Z6973,Z269⟩,⟨(R u84 Z1002 84),(R Z4482 u109 109),(R u84 Z1002 84),(R u84 Z1002 84)⟩,⟨(R u65 Z1689 65),Z4996,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2629,(R Z5564 u109 109),Z2629,Z2629⟩⟩,⟨⟨(R u65 Z430 65),Z3868,Z7278,(R u65 Z430 65)⟩,⟨(R u7 Z1135 7),(R Z4639 u109 109),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨Z1851,Z5238,Z1851,Z1851⟩,⟨Z2832,(R Z5685 u109 109),Z2832,Z2832⟩⟩,⟨⟨Z654,Z4108,(R Z7557 u108 108),Z654⟩,⟨(R u121 Z1280 121),Z4793,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2073,Z5346,Z2073,Z2073⟩,⟨Z3071,(R Z5824 u109 109),Z3071,Z3071⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3528,(R Z6845 u28 28),(R u1 Z39 1)⟩,⟨(R u65 Z847 65),Z4350,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1547,Z4937,Z1547,Z1547⟩,⟨Z2454,(R Z5483 u109 109),Z2454,Z2454⟩⟩,⟨⟨(R u71 Z318 71),Z3737,(R Z7012 u108 108),(R u71 Z318 71)⟩,⟨Z1041,(R Z4520 u102 102),Z1041,Z1041⟩,⟨Z1735,Z5025,Z1735,Z1735⟩,⟨Z2665,(R Z5601 u102 102),Z2665,Z2665⟩⟩,⟨⟨Z497,Z3994,(R Z7333 u28 28),Z497⟩,⟨(R u71 Z1174 71),Z4679,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R Z1923 u109 109),(R Z5263 u102 102),(R Z1923 u109 109),(R Z1923 u109 109)⟩,⟨(R u127 Z2869 127),(R Z5722 u102 102),(R u127 Z2869 127),(R u127 Z2869 127)⟩⟩,⟨⟨(R u7 Z713 7),Z4218,(R Z7596 u28 28),(R u7 Z713 7)⟩,⟨Z1358,Z4824,Z1358,Z1358⟩,⟨(R u121 Z2123 121),(R Z5369 u102 102),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R (R u127 (R Z3261 u125 125) 127) u128 128),Z5869,(R (R u127 (R Z3261 u125 125) 127) u128 128),(R (R u127 (R Z3261 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3575,Z6868,(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z891 84),Z4388,(R u84 Z891 84),(R u84 Z891 84)⟩,⟨Z1590,Z4957,Z1590,Z1590⟩,⟨(R u57 Z2509 57),Z5506,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨(R u7 Z335 7),Z3784,Z7201,(R u7 Z335 7)⟩,⟨Z1073,(R Z4542 u102 102),Z1073,Z1073⟩,⟨Z1788,Z5044,Z1788,Z1788⟩,⟨(R u116 (R u84 Z2712 84) 116),(R Z5628 u109 109),(R u116 (R u84 Z2712 84) 116),(R u116 (R u84 Z2712 84) 116)⟩⟩,⟨⟨Z543,Z4026,(R Z7430 u108 108),Z543⟩,⟨(R u84 Z1213 84),Z4737,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R u7 Z1990 7),(R Z5290 u109 109),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u116 Z2923 116),(R Z5741 u102 102),(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩,⟨⟨(R u71 Z749 71),Z4254,(R Z7689 u28 28),(R u71 Z749 71)⟩,⟨Z1393,Z4847,Z1393,Z1393⟩,⟨Z2226,Z5399,Z2226,Z2226⟩,⟨Z3353,Z6757,Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z3428,Z6792,(R u1 Z7 1)⟩,⟨Z790,Z4291,(R Z7749 u28 28),Z790⟩,⟨Z1461,(R Z4880 u109 109),Z1461,Z1461⟩,⟨Z2262,Z5439,Z2262,Z2262⟩⟩,⟨⟨Z194,Z3642,Z6921,Z194⟩,⟨Z943,(R Z4439 u109 109),Z943,Z943⟩,⟨Z1646,Z4982,Z1646,Z1646⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),(R Z5537 u102 102),(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩⟩,⟨⟨Z386,Z3837,(R Z7254 u28 28),Z386⟩,⟨Z1115,(R Z4621 u109 109),Z1115,Z1115⟩,⟨Z1827,Z5215,Z1827,Z1827⟩,⟨(R u126 Z2800 126),(R Z5672 u109 109),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z615,(R Z4079 u102 102),Z7504,Z615⟩,⟨(R u57 Z1250 57),Z4778,(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨Z2041,Z5325,Z2041,Z2041⟩,⟨(R u57 Z3032 57),Z5804,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R Z6829 u28 28),(R u65 Z26 65)⟩,⟨Z808,Z4334,Z7802,Z808⟩,⟨(R Z1498 u125 125),Z4922,(R Z1498 u125 125),(R Z1498 u125 125)⟩,⟨Z2401,(R Z5459 u102 102),Z2401,Z2401⟩⟩,⟨⟨Z290,Z3691,(R Z6982 u28 28),Z290⟩,⟨(R u84 Z1007 84),Z4486,(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨(R u65 Z1698 65),(R Z5003 u102 102),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R Z2637 u52 52),Z5579,(R Z2637 u52 52),(R Z2637 u52 52)⟩⟩,⟨⟨(R u106 (R u74 Z473 74) 106),Z3915,Z7286,(R u106 (R u74 Z473 74) 106)⟩,⟨(R u7 Z1143 7),(R Z4643 u109 109),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u116 Z1860 116),Z5245,(R u116 Z1860 116),(R u116 Z1860 116)⟩,⟨(R Z2851 u63 63),Z5691,(R Z2851 u63 63),(R Z2851 u63 63)⟩⟩,⟨⟨(R u74 Z679 74),Z4191,Z7572,(R u74 Z679 74)⟩,⟨(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),Z4801,(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1311 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2078 u102 102),Z5354,(R Z2078 u102 102),(R Z2078 u102 102)⟩,⟨(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R Z5829 u109 109),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3097 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3545,Z6851,(R u65 Z62 65)⟩,⟨(R u65 Z856 65),Z4360,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨Z1559,(R Z4941 u102 102),Z1559,Z1559⟩,⟨(R u46 Z2465 46),Z5488,(R u46 Z2465 46),(R u46 Z2465 46)⟩⟩,⟨⟨(R u71 Z322 71),Z3752,(R Z7033 u108 108),(R u71 Z322 71)⟩,⟨Z1049,(R Z4526 u102 102),Z1049,Z1049⟩,⟨(R u106 Z1752 106),(R Z5030 u109 109),(R u106 Z1752 106),(R u106 Z1752 106)⟩,⟨(R u116 (R u84 Z2696 84) 116),(R Z5605 u102 102),(R u116 (R u84 Z2696 84) 116),(R u116 (R u84 Z2696 84) 116)⟩⟩,⟨⟨Z512,Z3999,Z7338,Z512⟩,⟨Z1184,Z4688,Z1184,Z1184⟩,⟨(R u46 Z1929 46),(R Z5277 u109 109),(R u46 Z1929 46),(R u46 Z1929 46)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R Z5727 u102 102) u109 109),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z720 7),Z4227,(R Z7614 u108 108),(R u7 Z720 7)⟩,⟨Z1368,Z4832,Z1368,Z1368⟩,⟨Z2189,Z5383,Z2189,Z2189⟩,⟨Z3319,Z6720,Z3319,Z3319⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3593,Z6877,(R u71 (R u65 Z125 65) 71)⟩,⟨Z899,Z4396,Z899,Z899⟩,⟨(R u127 Z1595 127),Z4961,(R u127 Z1595 127),(R u127 Z1595 127)⟩,⟨(R u57 Z2518 57),(R Z5513 u109 109),(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨(R u7 Z339 7),Z3803,Z7214,(R u7 Z339 7)⟩,⟨Z1077,(R Z4547 u102 102),Z1077,Z1077⟩,⟨Z1793,Z5051,Z1793,Z1793⟩,⟨(R (R Z2740 u54 54) u61 61),Z5634,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨Z551,Z4036,(R Z7448 u28 28),Z551⟩,⟨(R u84 Z1220 84),Z4742,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R u7 Z1996 7),Z5295,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u57 Z2941 57),(R Z5747 u102 102),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z759,Z4263,Z7698,Z759⟩,⟨(R u84 Z1425 84),(R Z4853 u102 102),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨Z2234,Z5409,Z2234,Z2234⟩,⟨Z3372,Z6761,Z3372,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3441,Z6799,(R u1 Z14 1)⟩,⟨Z796,Z4303,(R (R Z7755 u28 28) u108 108),Z796⟩,⟨(R (R Z1472 u30 30) u61 61),Z4885,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨(R u46 Z2299 46),Z5445,(R u46 Z2299 46),(R u46 Z2299 46)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3649,Z6940,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z950 84),Z4447,(R u84 Z950 84),(R u84 Z950 84)⟩,⟨(R Z1656 u128 128),Z4986,(R Z1656 u128 128),(R Z1656 u128 128)⟩,⟨Z2593,(R Z5551 u109 109),Z2593,Z2593⟩⟩,⟨⟨(R u1 Z402 1),Z3858,Z7265,(R u1 Z402 1)⟩,⟨Z1123,(R Z4627 u109 109),Z1123,Z1123⟩,⟨Z1836,Z5220,Z1836,Z1836⟩,⟨(R u126 Z2813 126),Z5676,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z628,(R Z4091 u109 109),(R Z7518 u108 108),Z628⟩,⟨(R u121 Z1265 121),Z4784,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2048,Z5333,Z2048,Z2048⟩,⟨(R u121 Z3047 121),Z5812,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3503,Z6834,(R u65 Z30 65)⟩,⟨(R u1 Z814 1),(R Z4340 u109 109),(R Z7823 u108 108),(R u1 Z814 1)⟩,⟨(R u126 Z1535 126),Z4928,(R u126 Z1535 126),(R u126 Z1535 126)⟩,⟨Z2432,(R Z5473 u109 109),Z2432,Z2432⟩⟩,⟨⟨(R Z297 u102 102),Z3716,(R Z6993 u28 28),(R Z297 u102 102)⟩,⟨(R u116 (R u84 Z1012 84) 116),Z4492,(R u116 (R u84 Z1012 84) 116),(R u116 (R u84 Z1012 84) 116)⟩,⟨(R u65 Z1704 65),(R Z5007 u102 102),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R u116 Z2645 116),(R Z5590 u109 109),(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨(R u106 (R u74 Z482 74) 106),Z3967,(R Z7303 u108 108),(R u106 (R u74 Z482 74) 106)⟩,⟨(R u7 Z1149 7),Z4652,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨Z1879,Z5251,Z1879,Z1879⟩,⟨Z2855,Z5700,Z2855,Z2855⟩⟩,⟨⟨Z686,Z4195,(R Z7584 u108 108),Z686⟩,⟨(R u74 Z1322 74),Z4807,(R u74 Z1322 74),(R u74 Z1322 74)⟩,⟨(R Z2082 u102 102),Z5358,(R Z2082 u102 102),(R Z2082 u102 102)⟩,⟨(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R Z5835 u109 109),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128),(R (R u126 (R (R (R Z3210 u110 110) u122 122) u125 125) 126) u128 128)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z66 65) 74),Z3550,Z6857,(R u74 (R u65 Z66 65) 74)⟩,⟨Z873,Z4372,Z873,Z873⟩,⟨(R Z1579 u63 63),Z4946,(R Z1579 u63 63),(R Z1579 u63 63)⟩,⟨(R Z2479 u64 64),Z5494,(R Z2479 u64 64),(R Z2479 u64 64)⟩⟩,⟨⟨(R u71 Z327 71),Z3762,Z7188,(R u71 Z327 71)⟩,⟨Z1054,(R Z4530 u102 102),Z1054,Z1054⟩,⟨Z1765,(R Z5034 u109 109),Z1765,Z1765⟩,⟨(R u116 (R u84 Z2701 84) 116),Z5619,(R u116 (R u84 Z2701 84) 116),(R u116 (R u84 Z2701 84) 116)⟩⟩,⟨⟨Z519,(R Z4008 u102 102),Z7377,Z519⟩,⟨Z1197,Z4711,Z1197,Z1197⟩,⟨(R u46 Z1939 46),Z5281,(R u46 Z1939 46),(R u46 Z1939 46)⟩,⟨(R u116 Z2905 116),(R Z5732 u102 102),(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩,⟨⟨(R u71 Z733 71),Z4234,Z7634,(R u71 Z733 71)⟩,⟨Z1379,(R Z4838 u102 102),Z1379,Z1379⟩,⟨Z2198,(R Z5390 u109 109),Z2198,Z2198⟩,⟨Z3328,Z6748,Z3328,Z3328⟩⟩⟩,⟨⟨⟨Z156,Z3611,Z6903,Z156⟩,⟨(R u84 Z904 84),Z4407,(R u84 Z904 84),(R u84 Z904 84)⟩,⟨Z1606,Z4966,Z1606,Z1606⟩,⟨(R u121 Z2538 121),(R Z5521 u102 102),(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨(R u7 Z343 7),Z3818,(R Z7223 u108 108),(R u7 Z343 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R Z4591 u109 109),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨Z1805,(R Z5197 u102 102),Z1805,Z1805⟩,⟨(R Z2745 u61 61),Z5641,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R (R Z569 u10 10) u28 28),Z4042,Z7461,(R (R Z569 u10 10) u28 28)⟩,⟨Z1224,Z4746,Z1224,Z1224⟩,⟨(R u71 Z2012 71),Z5304,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5790 u109 109),(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨Z769,(R Z4269 u102 102),(R Z7708 u108 108),Z769⟩,⟨(R u84 Z1429 84),(R Z4857 u102 102),(R u84 Z1429 84),(R u84 Z1429 84)⟩,⟨(R Z2239 u108 108),Z5422,(R Z2239 u108 108),(R Z2239 u108 108)⟩,⟨Z3378,Z6772,Z3378,Z3378⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3454,Z6811,(R u1 Z18 1)⟩,⟨Z800,Z4314,Z7769,Z800⟩,⟨Z1481,Z4890,Z1481,Z1481⟩,⟨(R Z2321 u61 61),Z5449,(R Z2321 u61 61),(R Z2321 u61 61)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3658,(R Z6955 u108 108),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u84 Z997 84),(R Z4470 u102 102),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨(R u1 Z1663 1),(R Z4991 u102 102),(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u116 Z2602 116),(R Z5559 u109 109),(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨(R u74 (R u65 Z422 65) 74),Z3862,Z7271,(R u74 (R u65 Z422 65) 74)⟩,⟨Z1127,(R Z4634 u109 109),Z1127,Z1127⟩,⟨Z1845,Z5231,Z1845,Z1845⟩,⟨Z2826,(R Z5681 u109 109),Z2826,Z2826⟩⟩,⟨⟨(R Z649 u109 109),Z4096,Z7539,(R Z649 u109 109)⟩,⟨(R u121 Z1274 121),(R Z4788 u102 102),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2055,Z5340,Z2055,Z2055⟩,⟨(R u127 (R u121 Z3057 121) 127),(R Z5819 u109 109),(R u127 (R u121 Z3057 121) 127),(R u127 (R u121 Z3057 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3519,(R Z6841 u28 28),(R u65 Z34 65)⟩,⟨(R u1 Z825 1),Z4346,(R Z7829 u108 108),(R u1 Z825 1)⟩,⟨(R u126 Z1542 126),Z4932,(R u126 Z1542 126),(R u126 Z1542 126)⟩,⟨(R u127 Z2437 127),Z5477,(R u127 Z2437 127),(R u127 Z2437 127)⟩⟩,⟨⟨(R u7 Z309 7),Z3727,(R (R Z6997 u28 28) u108 108),(R u7 Z309 7)⟩,⟨(R u84 Z1017 84),Z4502,(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨Z1718,(R Z5021 u109 109),Z1718,Z1718⟩,⟨Z2651,Z5594,Z2651,Z2651⟩⟩,⟨⟨(R u106 (R u74 Z486 74) 106),Z3984,Z7320,(R u106 (R u74 Z486 74) 106)⟩,⟨(R u71 Z1167 71),Z4664,(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨Z1897,(R Z5259 u102 102),Z1897,Z1897⟩,⟨(R u127 Z2862 127),(R Z5718 u102 102),(R u127 Z2862 127),(R u127 Z2862 127)⟩⟩,⟨⟨(R Z702 u110 110),Z4207,(R Z7591 u28 28),(R Z702 u110 110)⟩,⟨(R Z1336 u122 122),(R Z4815 u102 102),(R Z1336 u122 122),(R Z1336 u122 122)⟩,⟨(R u57 Z2099 57),(R (R Z5365 u102 102) u109 109),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R u127 Z3257 127),Z5843,(R u127 Z3257 127),(R u127 Z3257 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z70 65) 74),Z3568,Z6862,(R u74 (R u65 Z70 65) 74)⟩,⟨Z884,(R Z4377 u102 102),Z884,Z884⟩,⟨Z1585,Z4952,Z1585,Z1585⟩,⟨(R (R (R Z2503 u108 108) u110 110) u128 128),Z5499,(R (R (R Z2503 u108 108) u110 110) u128 128),(R (R (R Z2503 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z331 71),Z3778,Z7193,(R u71 Z331 71)⟩,⟨Z1064,(R Z4534 u102 102),Z1064,Z1064⟩,⟨Z1773,Z5039,Z1773,Z1773⟩,⟨(R u116 (R u84 Z2707 84) 116),Z5623,(R u116 (R u84 Z2707 84) 116),(R u116 (R u84 Z2707 84) 116)⟩⟩,⟨⟨Z535,(R Z4018 u109 109),(R Z7407 u108 108),Z535⟩,⟨(R Z1207 u20 20),Z4724,(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨(R u7 Z1981 7),(R Z5286 u109 109),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2914,(R Z5736 u102 102),Z2914,Z2914⟩⟩,⟨⟨(R u71 Z742 71),Z4240,Z7654,(R u71 Z742 71)⟩,⟨Z1389,Z4843,Z1389,Z1389⟩,⟨Z2210,(R Z5394 u109 109),Z2210,Z2210⟩,⟨Z3339,Z6753,Z3339,Z3339⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3616,Z6909,(R Z164 u20 20)⟩,⟨Z909,Z4416,Z909,Z909⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z4971 u109 109),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨(R u121 Z2547 121),Z5526,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨(R u71 Z363 71),Z3826,(R Z7244 u108 108),(R u71 Z363 71)⟩,⟨Z1103,Z4598,Z1103,Z1103⟩,⟨Z1816,Z5203,Z1816,Z1816⟩,⟨Z2757,(R Z5654 u102 102),Z2757,Z2757⟩⟩,⟨⟨(R u74 Z573 74),Z4062,(R Z7470 u108 108),(R u74 Z573 74)⟩,⟨Z1228,Z4768,Z1228,Z1228⟩,⟨(R u71 Z2019 71),Z5315,(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u121 Z2961 121),(R Z5794 u109 109),(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z775,Z4279,(R Z7729 u108 108),Z775⟩,⟨(R u84 Z1434 84),Z4871,(R u84 Z1434 84),(R u84 Z1434 84)⟩,⟨Z2248,Z5428,Z2248,Z2248⟩,⟨Z3385,Z6782,Z3385,Z3385⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3424,Z6788,(R u1 Z4 1)⟩,⟨Z783,Z4286,(R Z7743 u28 28),Z783⟩,⟨(R u84 Z1440 84),(R Z4877 u109 109),(R u84 Z1440 84),(R u84 Z1440 84)⟩,⟨Z2259,Z5436,Z2259,Z2259⟩⟩,⟨⟨(R u84 Z186 84),Z3633,Z6918,(R u84 Z186 84)⟩,⟨Z935,(R Z4428 u102 102),Z935,Z935⟩,⟨Z1638,Z4976,Z1638,Z1638⟩,⟨Z2560,(R (R Z5534 u102 102) u109 109),Z2560,Z2560⟩⟩,⟨⟨(R u71 Z368 71),Z3832,(R Z7251 u28 28),(R u71 Z368 71)⟩,⟨Z1109,Z4610,Z1109,Z1109⟩,⟨Z1822,(R Z5211 u102 102),Z1822,Z1822⟩,⟨(R Z2769 u125 125),(R Z5659 u102 102),(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u74 Z584 74),Z4072,(R Z7491 u28 28),(R u74 Z584 74)⟩,⟨(R u57 Z1244 57),Z4775,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2030,Z5321,Z2030,Z2030⟩,⟨(R u57 Z3020 57),Z5800,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),Z3475,Z6822,(R u65 Z23 65)⟩,⟨Z805,(R Z4326 u102 102),Z7797,Z805⟩,⟨(R Z1495 u125 125),Z4899,(R Z1495 u125 125),(R Z1495 u125 125)⟩,⟨(R u62 (R u46 Z2364 46) 62),(R (R Z5456 u102 102) u109 109),(R u62 (R u46 Z2364 46) 62),(R u62 (R u46 Z2364 46) 62)⟩⟩,⟨⟨Z270,Z3677,Z6974,Z270⟩,⟨(R u116 (R u84 Z1003 84) 116),(R Z4483 u109 109),(R u116 (R u84 Z1003 84) 116),(R u116 (R u84 Z1003 84) 116)⟩,⟨(R u65 Z1692 65),Z4997,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2632,Z5568,Z2632,Z2632⟩⟩,⟨⟨(R u65 Z431 65),Z3875,Z7282,(R u65 Z431 65)⟩,⟨(R u7 Z1137 7),(R Z4640 u109 109),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u116 Z1854 116),(R Z5239 u109 109),(R u116 Z1854 116),(R u116 Z1854 116)⟩,⟨Z2837,Z5687,Z2837,Z2837⟩⟩,⟨⟨(R u46 Z656 46),Z4112,(R Z7563 u108 108),(R u46 Z656 46)⟩,⟨Z1282,Z4794,Z1282,Z1282⟩,⟨Z2074,Z5347,Z2074,Z2074⟩,⟨(R (R (R Z3092 u52 52) u58 58) u64 64),(R Z5825 u109 109),(R (R (R Z3092 u52 52) u58 58) u64 64),(R (R (R Z3092 u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3530,(R Z6847 u28 28),(R u1 Z41 1)⟩,⟨(R u65 Z849 65),Z4355,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1553,Z4938,Z1553,Z1553⟩,⟨Z2459,(R Z5484 u109 109),Z2459,Z2459⟩⟩,⟨⟨(R u71 Z319 71),Z3738,Z7015,(R u71 Z319 71)⟩,⟨Z1044,(R (R Z4522 u102 102) u109 109),Z1044,Z1044⟩,⟨(R u106 Z1740 106),Z5026,(R u106 Z1740 106),(R u106 Z1740 106)⟩,⟨(R u116 Z2693 116),(R Z5602 u102 102),(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z499,Z3995,Z7335,Z499⟩,⟨(R u71 Z1175 71),Z4682,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨Z1925,(R Z5264 u102 102),Z1925,Z1925⟩,⟨Z2874,(R Z5723 u102 102),Z2874,Z2874⟩⟩,⟨⟨(R u7 Z714 7),Z4219,Z7605,(R u7 Z714 7)⟩,⟨(R Z1363 u28 28),Z4826,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨(R u121 Z2125 121),(R Z5370 u102 102),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u127 (R Z3263 u125 125) 127),Z6716,(R u127 (R Z3263 u125 125) 127),(R u127 (R Z3263 u125 125) 127)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3579,Z6869,(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z892 84),(R Z4391 u109 109),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1591,(R Z4958 u109 109),Z1591,Z1591⟩,⟨(R u57 Z2512 57),Z5509,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨(R u7 Z336 7),Z3786,Z7203,(R u7 Z336 7)⟩,⟨Z1074,(R Z4543 u102 102),Z1074,Z1074⟩,⟨Z1789,Z5045,Z1789,Z1789⟩,⟨(R u116 Z2713 116),(R Z5629 u109 109),(R u116 Z2713 116),(R u116 Z2713 116)⟩⟩,⟨⟨Z544,Z4027,(R Z7440 u108 108),Z544⟩,⟨(R u84 Z1215 84),Z4738,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R u7 Z1992 7),Z5292,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R Z2928 u128 128),(R Z5743 u102 102),(R Z2928 u128 128),(R Z2928 u128 128)⟩⟩,⟨⟨(R u71 Z751 71),Z4255,(R Z7690 u28 28),(R u71 Z751 71)⟩,⟨Z1421,(R Z4850 u102 102),Z1421,Z1421⟩,⟨Z2228,Z5400,Z2228,Z2228⟩,⟨Z3355,Z6758,Z3355,Z3355⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3430,Z6794,(R u1 Z11 1)⟩,⟨Z791,Z4292,(R (R Z7750 u28 28) u108 108),Z791⟩,⟨(R (R Z1469 u30 30) u61 61),(R Z4881 u109 109),(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨(R Z2264 u42 42),Z5440,(R Z2264 u42 42),(R Z2264 u42 42)⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3644,(R Z6922 u28 28),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z945 84),(R Z4440 u109 109),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1649,(R Z4983 u109 109),Z1649,Z1649⟩,⟨(R (R Z2585 u54 54) u58 58),(R Z5538 u102 102),(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩⟩,⟨⟨Z387,Z3840,(R Z7256 u28 28),Z387⟩,⟨Z1116,(R Z4623 u109 109),Z1116,Z1116⟩,⟨Z1829,Z5216,Z1829,Z1829⟩,⟨(R u126 Z2803 126),Z5673,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z620,(R Z4080 u102 102),(R Z7508 u108 108),Z620⟩,⟨(R u57 Z1251 57),Z4779,(R u57 Z1251 57),(R u57 Z1251 57)⟩,⟨Z2042,Z5328,Z2042,Z2042⟩,⟨(R u57 Z3033 57),Z5807,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3498,Z6830,(R u65 Z27 65)⟩,⟨Z809,Z4335,(R Z7808 u108 108),Z809⟩,⟨(R Z1499 u125 125),Z4923,(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨Z2423,(R Z5460 u102 102),Z2423,Z2423⟩⟩,⟨⟨Z294,Z3692,Z6983,Z294⟩,⟨(R u84 Z1008 84),Z4487,(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨(R u65 Z1700 65),(R (R Z5004 u102 102) u109 109),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2640 116),Z5584,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨(R u106 (R u74 Z476 74) 106),(R Z3930 u102 102),(R Z7289 u108 108),(R u106 (R u74 Z476 74) 106)⟩,⟨(R u7 Z1145 7),(R Z4644 u109 109),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u116 Z1863 116),(R Z5247 u102 102),(R u116 Z1863 116),(R u116 Z1863 116)⟩,⟨Z2852,Z5696,Z2852,Z2852⟩⟩,⟨⟨Z680,Z4192,Z7577,Z680⟩,⟨(R (R (R Z1312 u10 10) u28 28) u58 58),(R Z4802 u102 102),(R (R (R Z1312 u10 10) u28 28) u58 58),(R (R (R Z1312 u10 10) u28 28) u58 58)⟩,⟨(R Z2079 u102 102),(R Z5355 u109 109),(R Z2079 u102 102),(R Z2079 u102 102)⟩,⟨(R u116 Z3106 116),(R Z5830 u109 109),(R u116 Z3106 116),(R u116 Z3106 116)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z3546,(R Z6852 u108 108),(R u74 (R u65 Z63 65) 74)⟩,⟨Z859,Z4362,Z859,Z859⟩,⟨Z1564,Z4943,Z1564,Z1564⟩,⟨(R u46 Z2467 46),Z5489,(R u46 Z2467 46),(R u46 Z2467 46)⟩⟩,⟨⟨(R u71 Z324 71),Z3754,(R Z7178 u28 28),(R u71 Z324 71)⟩,⟨Z1050,(R Z4527 u102 102),Z1050,Z1050⟩,⟨(R u106 Z1753 106),(R Z5031 u109 109),(R u106 Z1753 106),(R u106 Z1753 106)⟩,⟨(R u116 Z2697 116),(R Z5606 u102 102),(R u116 Z2697 116),(R u116 Z2697 116)⟩⟩,⟨⟨Z514,Z4002,(R Z7355 u28 28),Z514⟩,⟨Z1186,Z4694,Z1186,Z1186⟩,⟨Z1931,Z5278,Z1931,Z1931⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R Z5728 u102 102) u109 109),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z722 7),Z4228,(R Z7623 u108 108),(R u7 Z722 7)⟩,⟨Z1370,Z4833,Z1370,Z1370⟩,⟨Z2191,Z5384,Z2191,Z2191⟩,⟨Z3321,Z6723,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3594,(R Z6878 u108 108),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z901 84),Z4399,(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u127 Z1597 127),Z4962,(R u127 Z1597 127),(R u127 Z1597 127)⟩,⟨(R u57 Z2521 57),Z5516,(R u57 Z2521 57),(R u57 Z2521 57)⟩⟩,⟨⟨(R u7 Z340 7),Z3805,(R Z7217 u28 28),(R u7 Z340 7)⟩,⟨Z1079,(R Z4548 u102 102),Z1079,Z1079⟩,⟨Z1796,Z5054,Z1796,Z1796⟩,⟨(R (R Z2741 u54 54) u61 61),Z5638,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z553,Z4038,(R (R Z7449 u28 28) u108 108),Z553⟩,⟨(R u84 Z1221 84),(R Z4743 u109 109),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨(R u7 Z1997 7),Z5296,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u57 Z2945 57),(R Z5748 u102 102),(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z761,Z4266,(R Z7701 u108 108),Z761⟩,⟨Z1426,(R Z4854 u102 102),Z1426,Z1426⟩,⟨(R Z2236 u108 108),Z5418,(R Z2236 u108 108),(R Z2236 u108 108)⟩,⟨Z3373,Z6763,Z3373,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3443,(R Z6802 u108 108),(R u1 Z15 1)⟩,⟨Z797,Z4306,(R (R Z7759 u28 28) u108 108),Z797⟩,⟨(R Z1473 u61 61),Z4886,(R Z1473 u61 61),(R Z1473 u61 61)⟩,⟨(R u46 Z2302 46),(R Z5446 u109 109),(R u46 Z2302 46),(R u46 Z2302 46)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3651,(R Z6942 u108 108),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z952 84),Z4456,(R u84 Z952 84),(R u84 Z952 84)⟩,⟨(R Z1657 u128 128),Z4987,(R Z1657 u128 128),(R Z1657 u128 128)⟩,⟨Z2596,Z5552,Z2596,Z2596⟩⟩,⟨⟨(R u74 (R u65 Z415 65) 74),Z3859,Z7266,(R u74 (R u65 Z415 65) 74)⟩,⟨Z1124,(R Z4628 u109 109),Z1124,Z1124⟩,⟨(R Z1839 u52 52),Z5223,(R Z1839 u52 52),(R Z1839 u52 52)⟩,⟨(R u126 Z2816 126),Z5677,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z631,(R Z4092 u109 109),(R Z7524 u28 28),Z631⟩,⟨(R u121 Z1268 121),Z4785,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2049,Z5334,Z2049,Z2049⟩,⟨(R u121 Z3048 121),Z5814,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3505,(R Z6835 u108 108),(R u65 Z31 65)⟩,⟨(R u1 Z817 1),Z4342,Z7824,(R u1 Z817 1)⟩,⟨(R u126 Z1536 126),(R Z4929 u109 109),(R u126 Z1536 126),(R u126 Z1536 126)⟩,⟨(R u127 Z2433 127),Z5474,(R u127 Z2433 127),(R u127 Z2433 127)⟩⟩,⟨⟨(R Z298 u102 102),Z3718,(R Z6994 u28 28),(R Z298 u102 102)⟩,⟨(R u116 (R u84 Z1014 84) 116),Z4494,(R u116 (R u84 Z1014 84) 116),(R u116 (R u84 Z1014 84) 116)⟩,⟨Z1706,(R Z5008 u102 102),Z1706,Z1706⟩,⟨(R u116 Z2646 116),Z5591,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨(R u74 Z483 74),Z3974,Z7308,(R u74 Z483 74)⟩,⟨(R u71 Z1158 71),Z4654,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z1893,Z5253,Z1893,Z1893⟩,⟨(R u127 Z2856 127),Z5703,(R u127 Z2856 127),(R u127 Z2856 127)⟩⟩,⟨⟨(R u74 Z689 74),Z4199,(R Z7588 u28 28),(R u74 Z689 74)⟩,⟨(R u74 Z1326 74),Z4809,(R u74 Z1326 74),(R u74 Z1326 74)⟩,⟨Z2083,Z5360,Z2083,Z2083⟩,⟨(R u127 Z3254 127),Z5838,(R u127 Z3254 127),(R u127 Z3254 127)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3563,Z6858,(R u65 Z67 65)⟩,⟨Z881,Z4374,Z881,Z881⟩,⟨Z1580,Z4947,Z1580,Z1580⟩,⟨Z2489,Z5495,Z2489,Z2489⟩⟩,⟨⟨(R u71 Z328 71),Z3763,Z7189,(R u71 Z328 71)⟩,⟨Z1056,(R Z4531 u102 102),Z1056,Z1056⟩,⟨Z1768,Z5036,Z1768,Z1768⟩,⟨(R u116 (R u84 Z2702 84) 116),Z5620,(R u116 (R u84 Z2702 84) 116),(R u116 (R u84 Z2702 84) 116)⟩⟩,⟨⟨Z522,Z4014,(R Z7379 u108 108),Z522⟩,⟨Z1202,Z4714,Z1202,Z1202⟩,⟨(R u46 Z1942 46),Z5282,(R u46 Z1942 46),(R u46 Z1942 46)⟩,⟨Z2907,(R Z5733 u102 102),Z2907,Z2907⟩⟩,⟨⟨(R u71 Z736 71),Z4236,(R Z7639 u108 108),(R u71 Z736 71)⟩,⟨Z1381,Z4840,Z1381,Z1381⟩,⟨Z2204,(R Z5391 u109 109),Z2204,Z2204⟩,⟨Z3333,Z6749,Z3333,Z3333⟩⟩⟩,⟨⟨⟨Z159,Z3613,Z6905,Z159⟩,⟨(R u84 Z905 84),Z4408,(R u84 Z905 84),(R u84 Z905 84)⟩,⟨Z1614,Z4967,Z1614,Z1614⟩,⟨(R u121 Z2541 121),Z5523,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨(R u7 Z344 7),Z3820,Z7226,(R u7 Z344 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4592 u109 109),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨Z1813,Z5199,Z1813,Z1813⟩,⟨Z2746,Z5643,Z2746,Z2746⟩⟩,⟨⟨(R (R Z570 u10 10) u28 28),Z4044,Z7463,(R (R Z570 u10 10) u28 28)⟩,⟨(R u84 Z1225 84),Z4747,(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R u71 Z2013 71),Z5310,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u121 Z2955 121),(R Z5791 u109 109),(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨Z770,(R Z4271 u102 102),Z7713,Z770⟩,⟨Z1430,(R Z4868 u109 109),Z1430,Z1430⟩,⟨(R Z2240 u108 108),Z5424,(R Z2240 u108 108),(R Z2240 u108 108)⟩,⟨Z3380,(R Z6775 u108 108),Z3380,Z3380⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3469,(R Z6814 u108 108),(R u65 Z19 65)⟩,⟨Z801,Z4315,(R Z7772 u108 108),Z801⟩,⟨Z1484,Z4891,Z1484,Z1484⟩,⟨(R u62 (R u46 Z2351 46) 62),Z5450,(R u62 (R u46 Z2351 46) 62),(R u62 (R u46 Z2351 46) 62)⟩⟩,⟨⟨Z247,Z3661,Z6959,Z247⟩,⟨(R u84 Z998 84),(R Z4472 u102 102),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨(R u1 Z1666 1),Z4993,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2605,(R Z5560 u109 109),Z2605,Z2605⟩⟩,⟨⟨(R u65 Z424 65),Z3863,Z7272,(R u65 Z424 65)⟩,⟨Z1128,(R Z4635 u109 109),Z1128,Z1128⟩,⟨(R u116 Z1847 116),Z5233,(R u116 Z1847 116),(R u116 Z1847 116)⟩,⟨Z2828,(R Z5682 u109 109),Z2828,Z2828⟩⟩,⟨⟨(R Z650 u109 109),Z4098,(R Z7542 u108 108),(R Z650 u109 109)⟩,⟨(R u121 Z1276 121),Z4790,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2061,(R Z5341 u102 102),Z2061,Z2061⟩,⟨(R u121 Z3058 121),(R Z5820 u109 109),(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩,⟨⟨⟨Z35,Z3521,(R Z6842 u28 28),Z35⟩,⟨(R u65 Z840 65),Z4347,(R Z7833 u108 108),(R u65 Z840 65)⟩,⟨(R u126 Z1544 126),Z4933,(R u126 Z1544 126),(R u126 Z1544 126)⟩,⟨(R u127 Z2444 127),Z5478,(R u127 Z2444 127),(R u127 Z2444 127)⟩⟩,⟨⟨(R u7 Z310 7),Z3729,Z7003,(R u7 Z310 7)⟩,⟨Z1023,Z4506,Z1023,Z1023⟩,⟨Z1724,Z5022,Z1724,Z1724⟩,⟨Z2652,Z5596,Z2652,Z2652⟩⟩,⟨⟨(R u74 Z487 74),Z3986,(R Z7322 u28 28),(R u74 Z487 74)⟩,⟨(R u71 Z1169 71),Z4666,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R (R Z1919 u102 102) u109 109),(R (R Z5260 u102 102) u109 109),(R (R Z1919 u102 102) u109 109),(R (R Z1919 u102 102) u109 109)⟩,⟨(R u127 Z2865 127),(R Z5719 u102 102),(R u127 Z2865 127),(R u127 Z2865 127)⟩⟩,⟨⟨Z705,Z4208,(R Z7592 u28 28),Z705⟩,⟨Z1341,(R Z4818 u109 109),Z1341,Z1341⟩,⟨(R u121 (R u106 Z2112 106) 121),(R Z5366 u102 102),(R u121 (R u106 Z2112 106) 121),(R u121 (R u106 Z2112 106) 121)⟩,⟨(R (R u127 (R Z3258 u125 125) 127) u128 128),Z5848,(R (R u127 (R Z3258 u125 125) 127) u128 128),(R (R u127 (R Z3258 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3570,Z6864,(R u65 Z71 65)⟩,⟨(R Z885 u20 20),(R Z4380 u102 102),(R Z885 u20 20),(R Z885 u20 20)⟩,⟨(R u127 Z1586 127),Z4953,(R u127 Z1586 127),(R u127 Z1586 127)⟩,⟨(R (R Z2504 u110 110) u128 128),Z5500,(R (R Z2504 u110 110) u128 128),(R (R Z2504 u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z332 71),Z3780,Z7194,(R u71 Z332 71)⟩,⟨Z1067,(R Z4535 u102 102),Z1067,Z1067⟩,⟨Z1779,Z5040,Z1779,Z1779⟩,⟨(R u116 (R u84 Z2708 84) 116),(R Z5625 u109 109),(R u116 (R u84 Z2708 84) 116),(R u116 (R u84 Z2708 84) 116)⟩⟩,⟨⟨Z538,(R Z4020 u109 109),(R Z7413 u28 28),Z538⟩,⟨(R u84 Z1209 84),Z4734,(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨(R u7 Z1984 7),(R Z5287 u109 109),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u116 Z2916 116),(R Z5738 u102 102),(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩,⟨⟨(R u71 Z745 71),Z4246,Z7660,(R u71 Z745 71)⟩,⟨Z1390,Z4844,Z1390,Z1390⟩,⟨Z2212,(R Z5395 u109 109),Z2212,Z2212⟩,⟨Z3341,(R Z6754 u28 28),Z3341,Z3341⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),Z3617,Z6911,(R Z166 u20 20)⟩,⟨Z910,Z4421,Z910,Z910⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),Z4972,(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2548 121),Z5528,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨(R u71 Z364 71),Z3827,Z7247,(R u71 Z364 71)⟩,⟨Z1104,Z4599,Z1104,Z1104⟩,⟨Z1817,Z5205,Z1817,Z1817⟩,⟨Z2758,(R (R Z5655 u102 102) u109 109),Z2758,Z2758⟩⟩,⟨⟨(R u74 Z574 74),Z4063,(R Z7475 u108 108),(R u74 Z574 74)⟩,⟨Z1232,Z4769,Z1232,Z1232⟩,⟨(R u71 Z2021 71),(R Z5316 u102 102),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u121 Z2962 121),Z5796,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z777,(R Z4281 u109 109),(R Z7734 u28 28),Z777⟩,⟨(R u84 Z1435 84),Z4872,(R u84 Z1435 84),(R u84 Z1435 84)⟩,⟨Z2249,Z5431,Z2249,Z2249⟩,⟨Z3386,(R Z6783 u28 28),Z3386,Z3386⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3425,(R Z6789 u108 108),(R u1 Z5 1)⟩,⟨Z787,Z4288,(R (R Z7744 u28 28) u108 108),Z787⟩,⟨Z1443,(R Z4878 u109 109),Z1443,Z1443⟩,⟨Z2260,Z5437,Z2260,Z2260⟩⟩,⟨⟨(R u84 Z187 84),Z3635,Z6919,(R u84 Z187 84)⟩,⟨(R Z938 u20 20),(R Z4437 u109 109),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨Z1640,Z4979,Z1640,Z1640⟩,⟨Z2570,(R Z5535 u102 102),Z2570,Z2570⟩⟩,⟨⟨(R u71 Z369 71),Z3833,(R Z7252 u28 28),(R u71 Z369 71)⟩,⟨Z1112,Z4612,Z1112,Z1112⟩,⟨Z1823,Z5213,Z1823,Z1823⟩,⟨(R Z2770 u125 125),(R Z5660 u102 102),(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R Z597 u108 108),Z4074,(R Z7502 u28 28),(R Z597 u108 108)⟩,⟨(R u57 Z1245 57),(R Z4776 u109 109),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2035,Z5322,Z2035,Z2035⟩,⟨(R u57 Z3021 57),Z5802,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3488,Z6824,(R u65 Z24 65)⟩,⟨Z806,(R Z4327 u102 102),Z7798,Z806⟩,⟨(R Z1496 u125 125),Z4901,(R Z1496 u125 125),(R Z1496 u125 125)⟩,⟨(R u62 (R u46 Z2368 46) 62),(R Z5457 u102 102),(R u62 (R u46 Z2368 46) 62),(R u62 (R u46 Z2368 46) 62)⟩⟩,⟨⟨Z271,Z3689,Z6976,Z271⟩,⟨(R u116 (R u84 Z1005 84) 116),(R Z4484 u109 109),(R u116 (R u84 Z1005 84) 116),(R u116 (R u84 Z1005 84) 116)⟩,⟨(R u65 Z1694 65),Z4998,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R Z2634 u52 52),Z5572,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨(R u106 (R u74 Z470 74) 106),Z3881,(R Z7283 u108 108),(R u106 (R u74 Z470 74) 106)⟩,⟨(R u7 Z1139 7),(R Z4641 u109 109),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u116 Z1856 116),Z5242,(R u116 Z1856 116),(R u116 Z1856 116)⟩,⟨Z2838,Z5688,Z2838,Z2838⟩⟩,⟨⟨(R u46 Z667 46),Z4114,Z7567,(R u46 Z667 46)⟩,⟨Z1288,Z4796,Z1288,Z1288⟩,⟨Z2076,Z5349,Z2076,Z2076⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z5826 u109 109),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3531,Z6848,(R u1 Z42 1)⟩,⟨(R u65 Z853 65),Z4356,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1554,Z4939,Z1554,Z1554⟩,⟨Z2461,(R Z5485 u109 109),Z2461,Z2461⟩⟩,⟨⟨(R u71 Z320 71),Z3742,(R Z7018 u108 108),(R u71 Z320 71)⟩,⟨Z1046,(R (R Z4523 u102 102) u109 109),Z1046,Z1046⟩,⟨Z1741,Z5027,Z1741,Z1741⟩,⟨(R u116 Z2694 116),(R Z5603 u102 102),(R u116 Z2694 116),(R u116 Z2694 116)⟩⟩,⟨⟨Z500,Z3996,Z7336,Z500⟩,⟨Z1177,Z4683,Z1177,Z1177⟩,⟨(R u46 Z1926 46),(R Z5265 u102 102),(R u46 Z1926 46),(R u46 Z1926 46)⟩,⟨Z2878,(R (R Z5725 u102 102) u109 109),Z2878,Z2878⟩⟩,⟨⟨(R u7 Z716 7),(R Z4223 u109 109),(R Z7608 u108 108),(R u7 Z716 7)⟩,⟨(R Z1364 u28 28),Z4829,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R u106 (R u74 Z2171 74) 106),(R Z5371 u102 102),(R u106 (R u74 Z2171 74) 106),(R u106 (R u74 Z2171 74) 106)⟩,⟨Z3317,Z6717,Z3317,Z3317⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3589,(R Z6874 u108 108),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z894 84),(R Z4392 u109 109),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u127 Z1592 127),Z4959,(R u127 Z1592 127),(R u127 Z1592 127)⟩,⟨(R u57 Z2515 57),(R Z5510 u102 102),(R u57 Z2515 57),(R u57 Z2515 57)⟩⟩,⟨⟨(R u7 Z337 7),Z3789,Z7204,(R u7 Z337 7)⟩,⟨Z1075,(R Z4544 u102 102),Z1075,Z1075⟩,⟨Z1790,Z5047,Z1790,Z1790⟩,⟨Z2719,(R Z5630 u109 109),Z2719,Z2719⟩⟩,⟨⟨Z545,Z4030,(R Z7446 u28 28),Z545⟩,⟨Z1217,Z4739,Z1217,Z1217⟩,⟨(R u7 Z1993 7),Z5293,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z2939 57),(R Z5744 u102 102),(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z754,Z4256,(R Z7692 u28 28),Z754⟩,⟨(R u84 Z1422 84),(R (R Z4851 u102 102) u109 109),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨Z2232,Z5403,Z2232,Z2232⟩,⟨Z3357,Z6759,Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3433,Z6795,(R u1 Z12 1)⟩,⟨Z794,Z4294,(R Z7751 u28 28),Z794⟩,⟨(R (R Z1470 u30 30) u61 61),Z4883,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨(R u46 Z2296 46),Z5441,(R u46 Z2296 46),(R u46 Z2296 46)⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3645,Z6923,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z947 84),Z4441,(R u84 Z947 84),(R u84 Z947 84)⟩,⟨(R Z1654 u128 128),Z4984,(R Z1654 u128 128),(R Z1654 u128 128)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),(R Z5539 u102 102),(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u1 Z398 1),Z3841,Z7258,(R u1 Z398 1)⟩,⟨Z1118,(R Z4624 u109 109),Z1118,Z1118⟩,⟨Z1831,Z5217,Z1831,Z1831⟩,⟨(R u126 Z2807 126),Z5674,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z621,Z4086,(R Z7512 u28 28),Z621⟩,⟨(R u57 Z1253 57),Z4781,(R u57 Z1253 57),(R u57 Z1253 57)⟩,⟨Z2044,(R Z5329 u102 102),Z2044,Z2044⟩,⟨(R u57 Z3034 57),Z5808,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3500,Z6831,(R u65 Z28 65)⟩,⟨Z810,(R Z4338 u109 109),(R Z7814 u108 108),Z810⟩,⟨(R u126 Z1530 126),Z4925,(R u126 Z1530 126),(R u126 Z1530 126)⟩,⟨(R Z2425 u63 63),(R Z5461 u102 102),(R Z2425 u63 63),(R Z2425 u63 63)⟩⟩,⟨⟨(R Z295 u102 102),Z3694,Z6986,(R Z295 u102 102)⟩,⟨(R u116 (R u84 Z1009 84) 116),Z4488,(R u116 (R u84 Z1009 84) 116),(R u116 (R u84 Z1009 84) 116)⟩,⟨(R u65 Z1701 65),(R Z5005 u102 102),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R u116 Z2642 116),(R Z5587 u102 102),(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨(R u106 (R u74 Z479 74) 106),Z3939,(R Z7297 u28 28),(R u106 (R u74 Z479 74) 106)⟩,⟨(R u7 Z1146 7),Z4650,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z1866 u108 108),Z5249,(R Z1866 u108 108),(R Z1866 u108 108)⟩,⟨(R u127 Z2853 127),Z5698,(R u127 Z2853 127),(R u127 Z2853 127)⟩⟩,⟨⟨(R u74 Z683 74),Z4193,(R Z7578 u28 28),(R u74 Z683 74)⟩,⟨(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R Z4805 u109 109),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58),(R (R (R (R Z1314 u10 10) u28 28) u30 30) u58 58)⟩,⟨(R Z2080 u102 102),Z5356,(R Z2080 u102 102),(R Z2080 u102 102)⟩,⟨(R (R (R Z3120 u108 108) u122 122) u128 128),(R Z5832 u109 109),(R (R (R Z3120 u108 108) u122 122) u128 128),(R (R (R Z3120 u108 108) u122 122) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3547,Z6853,(R u65 Z64 65)⟩,⟨Z864,Z4364,Z864,Z864⟩,⟨Z1565,(R Z4944 u109 109),Z1565,Z1565⟩,⟨(R u46 Z2469 46),Z5490,(R u46 Z2469 46),(R u46 Z2469 46)⟩⟩,⟨⟨(R u71 Z325 71),Z3756,Z7182,(R u71 Z325 71)⟩,⟨Z1051,(R Z4528 u102 102),Z1051,Z1051⟩,⟨(R u106 Z1758 106),(R Z5032 u109 109),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨(R u116 (R u84 Z2699 84) 116),(R Z5617 u109 109),(R u116 (R u84 Z2699 84) 116),(R u116 (R u84 Z2699 84) 116)⟩⟩,⟨⟨Z515,Z4004,(R (R Z7358 u28 28) u108 108),Z515⟩,⟨Z1191,Z4698,Z1191,Z1191⟩,⟨(R u46 Z1935 46),Z5279,(R u46 Z1935 46),(R u46 Z1935 46)⟩,⟨(R (R Z2902 u54 54) u64 64),(R (R Z5729 u102 102) u109 109),(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z723 7),Z4231,(R Z7629 u108 108),(R u7 Z723 7)⟩,⟨Z1373,Z4834,Z1373,Z1373⟩,⟨Z2194,Z5385,Z2194,Z2194⟩,⟨Z3323,Z6724,Z3323,Z3323⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3609,(R Z6880 u108 108),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z902 84),Z4402,(R u84 Z902 84),(R u84 Z902 84)⟩,⟨(R u127 Z1598 127),Z4963,(R u127 Z1598 127),(R u127 Z1598 127)⟩,⟨(R u57 Z2524 57),Z5518,(R u57 Z2524 57),(R u57 Z2524 57)⟩⟩,⟨⟨(R u7 Z341 7),Z3806,Z7220,(R u7 Z341 7)⟩,⟨Z1082,(R Z4589 u109 109),Z1082,Z1082⟩,⟨Z1799,Z5193,Z1799,Z1799⟩,⟨(R (R Z2743 u54 54) u61 61),Z5639,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨Z555,Z4039,(R Z7450 u28 28),Z555⟩,⟨Z1222,Z4744,Z1222,Z1222⟩,⟨(R u71 Z2007 71),Z5298,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u57 Z2946 57),(R Z5750 u102 102),(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨Z764,Z4267,Z7705,Z764⟩,⟨Z1427,(R Z4855 u102 102),Z1427,Z1427⟩,⟨(R Z2237 u108 108),Z5419,(R Z2237 u108 108),(R Z2237 u108 108)⟩,⟨Z3375,Z6764,Z3375,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3446,(R Z6808 u28 28),(R u1 Z16 1)⟩,⟨Z798,Z4308,(R (R Z7763 u28 28) u108 108),Z798⟩,⟨Z1475,Z4887,Z1475,Z1475⟩,⟨(R u46 Z2304 46),Z5447,(R u46 Z2304 46),(R u46 Z2304 46)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3653,(R Z6949 u28 28),(R u71 (R u65 Z231 65) 71)⟩,⟨Z958,Z4460,Z958,Z958⟩,⟨(R Z1658 u128 128),Z4988,(R Z1658 u128 128),(R Z1658 u128 128)⟩,⟨(R u116 Z2598 116),Z5553,(R u116 Z2598 116),(R u116 Z2598 116)⟩⟩,⟨⟨(R u74 (R u65 Z418 65) 74),Z3860,Z7267,(R u74 (R u65 Z418 65) 74)⟩,⟨Z1125,(R Z4630 u109 109),Z1125,Z1125⟩,⟨(R Z1841 u52 52),(R Z5224 u102 102),(R Z1841 u52 52),(R Z1841 u52 52)⟩,⟨(R Z2821 u102 102),Z5678,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z646,Z4094,(R (R Z7527 u28 28) u108 108),Z646⟩,⟨(R u121 Z1270 121),Z4786,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2052,Z5335,Z2052,Z2052⟩,⟨(R u127 (R u121 Z3055 121) 127),(R Z5817 u109 109),(R u127 (R u121 Z3055 121) 127),(R u127 (R u121 Z3055 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3506,(R Z6839 u28 28),(R u65 Z32 65)⟩,⟨(R u1 Z819 1),Z4344,Z7826,(R u1 Z819 1)⟩,⟨(R u126 Z1539 126),Z4930,(R u126 Z1539 126),(R u126 Z1539 126)⟩,⟨Z2434,Z5475,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z302 7),Z3722,(R Z6995 u28 28),(R u7 Z302 7)⟩,⟨(R u116 (R u84 Z1015 84) 116),Z4498,(R u116 (R u84 Z1015 84) 116),(R u116 (R u84 Z1015 84) 116)⟩,⟨Z1712,(R Z5009 u102 102),Z1712,Z1712⟩,⟨(R u116 Z2647 116),Z5592,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨(R u106 (R u74 Z484 74) 106),Z3982,Z7309,(R u106 (R u74 Z484 74) 106)⟩,⟨(R u71 Z1163 71),Z4660,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨Z1894,Z5254,Z1894,Z1894⟩,⟨(R u127 Z2859 127),Z5705,(R u127 Z2859 127),(R u127 Z2859 127)⟩⟩,⟨⟨(R u74 Z690 74),Z4204,(R Z7589 u28 28),(R u74 Z690 74)⟩,⟨(R u74 Z1328 74),Z4810,(R u74 Z1328 74),(R u74 Z1328 74)⟩,⟨(R u57 Z2095 57),Z5361,(R u57 Z2095 57),(R u57 Z2095 57)⟩,⟨(R u127 Z3255 127),Z5840,(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3564,(R Z6859 u108 108),(R u65 Z68 65)⟩,⟨Z882,Z4375,Z882,Z882⟩,⟨(R u127 Z1583 127),Z4949,(R u127 Z1583 127),(R u127 Z1583 127)⟩,⟨(R (R (R Z2501 u108 108) u110 110) u128 128),Z5496,(R (R (R Z2501 u108 108) u110 110) u128 128),(R (R (R Z2501 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z329 71),Z3775,Z7191,(R u71 Z329 71)⟩,⟨Z1058,(R Z4532 u102 102),Z1058,Z1058⟩,⟨Z1770,Z5037,Z1770,Z1770⟩,⟨(R u116 Z2704 116),Z5621,(R u116 Z2704 116),(R u116 Z2704 116)⟩⟩,⟨⟨Z525,Z4016,Z7383,Z525⟩,⟨(R Z1203 u20 20),Z4716,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z1947 u54 54),Z5283,(R Z1947 u54 54),(R Z1947 u54 54)⟩,⟨Z2908,(R Z5734 u102 102),Z2908,Z2908⟩⟩,⟨⟨(R u71 Z739 71),Z4238,(R Z7645 u28 28),(R u71 Z739 71)⟩,⟨Z1386,(R Z4841 u109 109),Z1386,Z1386⟩,⟨Z2207,(R Z5392 u109 109),Z2207,Z2207⟩,⟨Z3335,Z6750,Z3335,Z3335⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3614,Z6906,(R Z162 u20 20)⟩,⟨(R u84 Z906 84),Z4411,(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z4968 u102 102),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2542 121),(R Z5524 u109 109),(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨(R u71 Z361 71),Z3823,Z7227,(R u71 Z361 71)⟩,⟨(R (R Z1101 u30 30) u54 54),Z4594,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨Z1814,(R Z5200 u109 109),Z1814,Z1814⟩,⟨Z2748,Z5645,Z2748,Z2748⟩⟩,⟨⟨(R Z571 u28 28),Z4058,(R Z7464 u108 108),(R Z571 u28 28)⟩,⟨(R u84 Z1226 84),Z4748,(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R u71 Z2016 71),Z5313,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u121 Z2956 121),(R Z5792 u109 109),(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z771,(R Z4272 u102 102),(R Z7714 u108 108),Z771⟩,⟨(R u84 Z1431 84),Z4869,(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨Z2241,Z5425,Z2241,Z2241⟩,⟨Z3382,Z6779,Z3382,Z3382⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3470,Z6815,(R u65 Z20 65)⟩,⟨Z802,Z4316,Z7777,Z802⟩,⟨Z1485,Z4894,Z1485,Z1485⟩,⟨(R u62 (R u46 Z2356 46) 62),Z5451,(R u62 (R u46 Z2356 46) 62),(R u62 (R u46 Z2356 46) 62)⟩⟩,⟨⟨Z267,Z3663,(R Z6961 u28 28),Z267⟩,⟨(R u84 Z999 84),Z4478,(R u84 Z999 84),(R u84 Z999 84)⟩,⟨(R u1 Z1668 1),(R Z4994 u109 109),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2611 u122 122),(R Z5562 u109 109),(R Z2611 u122 122),(R Z2611 u122 122)⟩⟩,⟨⟨(R u65 Z427 65),Z3864,Z7273,(R u65 Z427 65)⟩,⟨Z1129,(R Z4636 u109 109),Z1129,Z1129⟩,⟨Z1848,Z5235,Z1848,Z1848⟩,⟨Z2829,(R Z5683 u109 109),Z2829,Z2829⟩⟩,⟨⟨(R Z651 u109 109),Z4099,Z7547,(R Z651 u109 109)⟩,⟨(R u121 Z1277 121),(R Z4791 u109 109),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2062,Z5343,Z2062,Z2062⟩,⟨(R u121 Z3059 121),(R Z5821 u109 109),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3522,(R Z6843 u28 28),(R u1 Z36 1)⟩,⟨(R u65 Z843 65),Z4348,(R Z7843 u108 108),(R u65 Z843 65)⟩,⟨(R u126 Z1545 126),Z4934,(R u126 Z1545 126),(R u126 Z1545 126)⟩,⟨(R u127 Z2446 127),(R Z5481 u109 109),(R u127 Z2446 127),(R u127 Z2446 127)⟩⟩,⟨⟨(R u7 Z315 7),Z3732,Z7009,(R u7 Z315 7)⟩,⟨Z1032,Z4508,Z1032,Z1032⟩,⟨Z1728,Z5023,Z1728,Z1728⟩,⟨Z2657,(R Z5599 u102 102),Z2657,Z2657⟩⟩,⟨⟨Z493,Z3990,Z7326,Z493⟩,⟨(R u71 Z1171 71),Z4668,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R (R Z1921 u102 102) u109 109),(R Z5261 u102 102),(R (R Z1921 u102 102) u109 109),(R (R Z1921 u102 102) u109 109)⟩,⟨(R u127 Z2866 127),(R Z5720 u102 102),(R u127 Z2866 127),(R u127 Z2866 127)⟩⟩,⟨⟨(R u7 Z707 7),(R Z4211 u102 102),(R (R Z7593 u28 28) u108 108),(R u7 Z707 7)⟩,⟨Z1352,Z4821,Z1352,Z1352⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5367 u102 102),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R u127 (R Z3259 u125 125) 127) u128 128),Z5850,(R (R u127 (R Z3259 u125 125) 127) u128 128),(R (R u127 (R Z3259 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨Z88,Z3572,(R Z6865 u108 108),Z88⟩,⟨(R Z887 u20 20),Z4386,(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R u127 Z1588 127),Z4954,(R u127 Z1588 127),(R u127 Z1588 127)⟩,⟨(R (R (R Z2506 u108 108) u110 110) u128 128),Z5501,(R (R (R Z2506 u108 108) u110 110) u128 128),(R (R (R Z2506 u108 108) u110 110) u128 128)⟩⟩,⟨⟨(R u71 Z333 71),Z3782,Z7195,(R u71 Z333 71)⟩,⟨Z1070,(R Z4539 u102 102),Z1070,Z1070⟩,⟨Z1782,Z5042,Z1782,Z1782⟩,⟨(R u116 (R u84 Z2710 84) 116),(R Z5626 u109 109),(R u116 (R u84 Z2710 84) 116),(R u116 (R u84 Z2710 84) 116)⟩⟩,⟨⟨Z540,Z4022,Z7418,Z540⟩,⟨Z1210,Z4735,Z1210,Z1210⟩,⟨(R u7 Z1986 7),(R Z5288 u109 109),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u116 Z2917 116),(R Z5739 u102 102),(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩,⟨⟨(R u71 Z746 71),Z4248,(R Z7663 u108 108),(R u71 Z746 71)⟩,⟨Z1391,Z4845,Z1391,Z1391⟩,⟨Z2213,Z5397,Z2213,Z2213⟩,⟨Z3351,Z6755,Z3351,Z3351⟩⟩⟩,⟨⟨⟨(R u84 Z179 84),Z3619,Z6912,(R u84 Z179 84)⟩,⟨Z915,Z4422,Z915,Z915⟩,⟨Z1633,Z4973,Z1633,Z1633⟩,⟨(R u121 Z2550 121),Z5529,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨(R u71 Z365 71),Z3828,(R Z7248 u28 28),(R u71 Z365 71)⟩,⟨Z1106,Z4602,Z1106,Z1106⟩,⟨Z1818,Z5208,Z1818,Z1818⟩,⟨Z2761,(R Z5656 u102 102),Z2761,Z2761⟩⟩,⟨⟨(R u74 Z575 74),Z4064,(R Z7479 u108 108),(R u74 Z575 74)⟩,⟨Z1235,Z4771,Z1235,Z1235⟩,⟨(R u71 Z2022 71),Z5318,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u121 Z2963 121),Z5797,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨Z779,(R Z4282 u109 109),(R (R Z7737 u28 28) u108 108),Z779⟩,⟨(R u84 Z1437 84),Z4873,(R u84 Z1437 84),(R u84 Z1437 84)⟩,⟨Z2250,(R Z5432 u102 102),Z2250,Z2250⟩,⟨Z3388,Z6784,Z3388,Z3388⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3427,Z6790,(R u1 Z6 1)⟩,⟨Z788,Z4290,(R Z7747 u28 28),Z788⟩,⟨Z1447,(R Z4879 u109 109),Z1447,Z1447⟩,⟨Z2261,Z5438,Z2261,Z2261⟩⟩,⟨⟨Z189,Z3641,Z6920,Z189⟩,⟨(R Z940 u20 20),(R Z4438 u109 109),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨Z1644,(R Z4980 u102 102),Z1644,Z1644⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),(R Z5536 u102 102),(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩⟩,⟨⟨(R u71 Z370 71),Z3835,(R (R Z7253 u28 28) u108 108),(R u71 Z370 71)⟩,⟨Z1113,Z4614,Z1113,Z1113⟩,⟨Z1825,(R Z5214 u109 109),Z1825,Z1825⟩,⟨(R Z2771 u125 125),(R Z5661 u102 102),(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z609,Z4076,Z7503,Z609⟩,⟨(R u57 Z1248 57),Z4777,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2036,Z5324,Z2036,Z2036⟩,⟨(R u57 Z3022 57),Z5803,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3489,(R Z6825 u108 108),(R u65 Z25 65)⟩,⟨Z807,(R Z4328 u102 102),(R Z7799 u108 108),Z807⟩,⟨(R Z1497 u125 125),Z4921,(R Z1497 u125 125),(R Z1497 u125 125)⟩,⟨(R u46 (R Z2370 u42 42) 46),(R Z5458 u102 102),(R u46 (R Z2370 u42 42) 46),(R u46 (R Z2370 u42 42) 46)⟩⟩,⟨⟨Z287,Z3690,(R Z6978 u108 108),Z287⟩,⟨(R u116 (R u84 Z1006 84) 116),Z4485,(R u116 (R u84 Z1006 84) 116),(R u116 (R u84 Z1006 84) 116)⟩,⟨(R u65 Z1695 65),Z5000,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R Z2635 u52 52),Z5575,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨(R u74 Z472 74),Z3895,Z7284,(R u74 Z472 74)⟩,⟨(R u7 Z1141 7),(R Z4642 u109 109),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨Z1857,Z5244,Z1857,Z1857⟩,⟨(R Z2850 u63 63),Z5689,(R Z2850 u63 63),(R Z2850 u63 63)⟩⟩,⟨⟨(R (R Z673 u10 10) u30 30),Z4116,(R Z7568 u28 28),(R (R Z673 u10 10) u30 30)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z4799,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R Z2077 u102 102),(R Z5352 u102 102),(R Z2077 u102 102),(R Z2077 u102 102)⟩,⟨(R (R (R Z3094 u28 28) u58 58) u64 64),(R Z5828 u109 109),(R (R (R Z3094 u28 28) u58 58) u64 64),(R (R (R Z3094 u28 28) u58 58) u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3534,Z6849,(R u1 Z45 1)⟩,⟨(R u65 Z854 65),Z4359,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨Z1558,Z4940,Z1558,Z1558⟩,⟨Z2463,(R Z5486 u109 109),Z2463,Z2463⟩⟩,⟨⟨(R u71 Z321 71),Z3750,(R Z7027 u108 108),(R u71 Z321 71)⟩,⟨Z1047,(R (R Z4524 u102 102) u109 109),Z1047,Z1047⟩,⟨(R u106 Z1746 106),(R Z5029 u109 109),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨(R u116 Z2695 116),(R Z5604 u102 102),(R u116 Z2695 116),(R u116 Z2695 116)⟩⟩,⟨⟨Z503,Z3997,Z7337,Z503⟩,⟨Z1182,Z4686,Z1182,Z1182⟩,⟨Z1928,(R Z5266 u102 102),Z1928,Z1928⟩,⟨Z2888,(R (R Z5726 u102 102) u109 109),Z2888,Z2888⟩⟩,⟨⟨(R u7 Z719 7),(R Z4224 u109 109),Z7613,(R u7 Z719 7)⟩,⟨(R Z1365 u28 28),(R Z4830 u109 109),(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R Z5382 u109 109),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122),(R (R (R (R u106 Z2183 106) u108 108) u110 110) u122 122)⟩,⟨Z3318,Z6719,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3591,Z6875,(R u71 (R u65 Z115 65) 71)⟩,⟨Z897,Z4394,Z897,Z897⟩,⟨(R u127 Z1594 127),Z4960,(R u127 Z1594 127),(R u127 Z1594 127)⟩,⟨(R u57 Z2516 57),Z5512,(R u57 Z2516 57),(R u57 Z2516 57)⟩⟩,⟨⟨(R u7 Z338 7),Z3801,(R Z7211 u108 108),(R u7 Z338 7)⟩,⟨Z1076,(R Z4546 u102 102),Z1076,Z1076⟩,⟨Z1791,Z5048,Z1791,Z1791⟩,⟨Z2735,Z5632,Z2735,Z2735⟩⟩,⟨⟨Z546,Z4034,(R Z7447 u28 28),Z546⟩,⟨(R u84 Z1219 84),(R Z4740 u102 102),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R u7 Z1995 7),Z5294,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u57 Z2940 57),(R Z5745 u102 102),(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩,⟨⟨Z758,Z4260,(R (R Z7693 u28 28) u108 108),Z758⟩,⟨Z1423,(R Z4852 u102 102),Z1423,Z1423⟩,⟨Z2233,Z5405,Z2233,Z2233⟩,⟨Z3359,(R Z6760 u108 108),Z3359,Z3359⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3437,Z6798,(R u1 Z13 1)⟩,⟨Z795,Z4300,(R Z7754 u28 28),Z795⟩,⟨(R (R Z1471 u30 30) u61 61),Z4884,(R (R Z1471 u30 30) u61 61),(R (R Z1471 u30 30) u61 61)⟩,⟨(R u46 Z2297 46),(R Z5443 u102 102),(R u46 Z2297 46),(R u46 Z2297 46)⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3647,Z6926,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z948 84),Z4442,(R u84 Z948 84),(R u84 Z948 84)⟩,⟨(R Z1655 u128 128),Z4985,(R Z1655 u128 128),(R Z1655 u128 128)⟩,⟨(R u116 Z2589 116),(R Z5540 u102 102),(R u116 Z2589 116),(R u116 Z2589 116)⟩⟩,⟨⟨(R u1 Z401 1),Z3854,(R Z7261 u108 108),(R u1 Z401 1)⟩,⟨Z1121,(R Z4626 u109 109),Z1121,Z1121⟩,⟨Z1833,Z5219,Z1833,Z1833⟩,⟨(R u126 Z2809 126),Z5675,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z625,(R Z4090 u109 109),Z7513,Z625⟩,⟨(R u57 Z1254 57),Z4782,(R u57 Z1254 57),(R u57 Z1254 57)⟩,⟨Z2047,Z5331,Z2047,Z2047⟩,⟨(R u127 (R u121 Z3045 121) 127),Z5811,(R u127 (R u121 Z3045 121) 127),(R u127 (R u121 Z3045 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3501,Z6832,(R u65 Z29 65)⟩,⟨Z811,(R Z4339 u109 109),(R Z7819 u108 108),Z811⟩,⟨(R u126 Z1533 126),(R Z4926 u102 102),(R u126 Z1533 126),(R u126 Z1533 126)⟩,⟨(R Z2426 u63 63),(R Z5462 u102 102),(R Z2426 u63 63),(R Z2426 u63 63)⟩⟩,⟨⟨(R Z296 u102 102),Z3696,(R Z6988 u108 108),(R Z296 u102 102)⟩,⟨(R u116 (R u84 Z1011 84) 116),Z4490,(R u116 (R u84 Z1011 84) 116),(R u116 (R u84 Z1011 84) 116)⟩,⟨(R u65 Z1703 65),(R Z5006 u102 102),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R u116 Z2644 116),Z5589,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨(R u106 (R u74 Z481 74) 106),Z3947,Z7300,(R u106 (R u74 Z481 74) 106)⟩,⟨(R u7 Z1148 7),Z4651,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z1871,(R Z5250 u109 109),Z1871,Z1871⟩,⟨Z2854,Z5699,Z2854,Z2854⟩⟩,⟨⟨(R u74 Z684 74),Z4194,Z7579,(R u74 Z684 74)⟩,⟨(R u74 Z1317 74),Z4806,(R u74 Z1317 74),(R u74 Z1317 74)⟩,⟨Z2081,Z5357,Z2081,Z2081⟩,⟨(R u126 Z3208 126),(R Z5833 u109 109),(R u126 Z3208 126),(R u126 Z3208 126)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3548,Z6856,(R u65 Z65 65)⟩,⟨Z871,Z4371,Z871,Z871⟩,⟨Z1574,Z4945,Z1574,Z1574⟩,⟨Z2472,Z5491,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z326 71),Z3760,(R Z7184 u108 108),(R u71 Z326 71)⟩,⟨Z1053,(R Z4529 u102 102),Z1053,Z1053⟩,⟨(R Z1761 u102 102),(R Z5033 u109 109),(R Z1761 u102 102),(R Z1761 u102 102)⟩,⟨(R u116 Z2700 116),Z5618,(R u116 Z2700 116),(R u116 Z2700 116)⟩⟩,⟨⟨Z518,(R Z4006 u102 102),(R Z7373 u108 108),Z518⟩,⟨Z1196,Z4702,Z1196,Z1196⟩,⟨Z1937,Z5280,Z1937,Z1937⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R Z5730 u102 102) u109 109),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u7 Z725 7),Z4232,(R Z7633 u28 28),(R u7 Z725 7)⟩,⟨Z1377,Z4836,Z1377,Z1377⟩,⟨Z2196,Z5387,Z2196,Z2196⟩,⟨Z3326,(R Z6727 u108 108),Z3326,Z3326⟩⟩⟩,⟨⟨⟨Z141,Z3610,Z6901,Z141⟩,⟨(R u84 Z903 84),Z4406,(R u84 Z903 84),(R u84 Z903 84)⟩,⟨Z1600,Z4964,Z1600,Z1600⟩,⟨(R u121 Z2535 121),Z5519,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨(R u7 Z342 7),Z3809,Z7222,(R u7 Z342 7)⟩,⟨Z1088,(R Z4590 u109 109),Z1088,Z1088⟩,⟨Z1802,Z5196,Z1802,Z1802⟩,⟨(R (R Z2744 u54 54) u61 61),Z5640,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z564,Z4040,(R Z7457 u108 108),Z564⟩,⟨Z1223,Z4745,Z1223,Z1223⟩,⟨(R u71 Z2010 71),Z5303,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z2947 57),(R Z5789 u109 109),(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨Z768,Z4268,Z7707,Z768⟩,⟨(R u84 Z1428 84),(R Z4856 u102 102),(R u84 Z1428 84),(R u84 Z1428 84)⟩,⟨(R Z2238 u108 108),(R Z5420 u102 102),(R Z2238 u108 108),(R Z2238 u108 108)⟩,⟨Z3376,(R Z6769 u28 28),Z3376,Z3376⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3449,Z6810,(R u1 Z17 1)⟩,⟨Z799,Z4313,(R (R Z7765 u28 28) u108 108),Z799⟩,⟨Z1476,Z4889,Z1476,Z1476⟩,⟨Z2310,Z5448,Z2310,Z2310⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3656,Z6950,(R u71 (R u65 Z232 65) 71)⟩,⟨Z969,Z4462,Z969,Z969⟩,⟨Z1659,Z4989,Z1659,Z1659⟩,⟨(R u116 Z2599 116),Z5555,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨(R u74 (R u65 Z421 65) 74),Z3861,(R Z7268 u108 108),(R u74 (R u65 Z421 65) 74)⟩,⟨Z1126,(R Z4631 u109 109),Z1126,Z1126⟩,⟨(R Z1844 u52 52),(R Z5227 u109 109),(R Z1844 u52 52),(R Z1844 u52 52)⟩,⟨Z2825,(R Z5680 u109 109),Z2825,Z2825⟩⟩,⟨⟨(R Z647 u109 109),Z4095,(R Z7530 u28 28),(R Z647 u109 109)⟩,⟨(R u121 Z1271 121),Z4787,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2053,Z5337,Z2053,Z2053⟩,⟨(R u127 (R u121 Z3056 121) 127),(R Z5818 u109 109),(R u127 (R u121 Z3056 121) 127),(R u127 (R u121 Z3056 121) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3517,(R Z6840 u28 28),(R u65 Z33 65)⟩,⟨(R u1 Z823 1),Z4345,(R Z7827 u108 108),(R u1 Z823 1)⟩,⟨(R u126 Z1541 126),Z4931,(R u126 Z1541 126),(R u126 Z1541 126)⟩,⟨(R u127 Z2435 127),Z5476,(R u127 Z2435 127),(R u127 Z2435 127)⟩⟩,⟨⟨(R u7 Z308 7),Z3725,(R Z6996 u28 28),(R u7 Z308 7)⟩,⟨(R u116 (R u84 Z1016 84) 116),Z4500,(R u116 (R u84 Z1016 84) 116),(R u116 (R u84 Z1016 84) 116)⟩,⟨Z1715,(R Z5010 u102 102),Z1715,Z1715⟩,⟨(R u116 Z2649 116),Z5593,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨(R u106 (R u74 Z485 74) 106),Z3983,Z7314,(R u106 (R u74 Z485 74) 106)⟩,⟨(R u71 Z1165 71),Z4662,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨Z1895,Z5256,Z1895,Z1895⟩,⟨(R u127 Z2860 127),(R (R Z5717 u102 102) u109 109),(R u127 Z2860 127),(R u127 Z2860 127)⟩⟩,⟨⟨(R u74 Z695 74),Z4206,(R Z7590 u28 28),(R u74 Z695 74)⟩,⟨(R u74 Z1331 74),Z4811,(R u74 Z1331 74),(R u74 Z1331 74)⟩,⟨(R u57 Z2097 57),(R Z5364 u102 102),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨(R u127 Z3256 127),Z5841,(R u127 Z3256 127),(R u127 Z3256 127)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z69 65) 74),Z3566,Z6860,(R u74 (R u65 Z69 65) 74)⟩,⟨Z883,Z4376,Z883,Z883⟩,⟨Z1584,Z4950,Z1584,Z1584⟩,⟨(R (R Z2502 u108 108) u110 110),Z5497,(R (R Z2502 u108 108) u110 110),(R (R Z2502 u108 108) u110 110)⟩⟩,⟨⟨(R u71 Z330 71),Z3776,(R Z7192 u28 28),(R u71 Z330 71)⟩,⟨Z1062,(R Z4533 u102 102),Z1062,Z1062⟩,⟨Z1771,Z5038,Z1771,Z1771⟩,⟨(R u116 (R u84 Z2705 84) 116),Z5622,(R u116 (R u84 Z2705 84) 116),(R u116 (R u84 Z2705 84) 116)⟩⟩,⟨⟨Z529,(R Z4017 u109 109),(R Z7388 u108 108),Z529⟩,⟨(R Z1205 u20 20),Z4722,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨Z1977,(R Z5285 u109 109),Z1977,Z1977⟩,⟨(R u116 Z2910 116),(R Z5735 u102 102),(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩,⟨⟨(R u71 Z740 71),Z4239,(R (R Z7648 u28 28) u108 108),(R u71 Z740 71)⟩,⟨Z1388,Z4842,Z1388,Z1388⟩,⟨Z2209,(R Z5393 u109 109),Z2209,Z2209⟩,⟨Z3337,Z6751,Z3337,Z3337⟩⟩⟩,⟨⟨⟨Z163,Z3615,(R Z6907 u28 28),Z163⟩,⟨Z908,Z4414,Z908,Z908⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),Z4970,(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨(R u121 Z2544 121),Z5525,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨(R u71 Z362 71),Z3824,Z7232,(R u71 Z362 71)⟩,⟨(R (R Z1102 u30 30) u54 54),Z4595,(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨Z1815,Z5202,Z1815,Z1815⟩,⟨Z2749,Z5648,Z2749,Z2749⟩⟩,⟨⟨(R (R Z572 u10 10) u28 28),Z4059,Z7469,(R (R Z572 u10 10) u28 28)⟩,⟨(R u84 Z1227 84),Z4749,(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u71 Z2018 71),Z5314,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u121 Z2957 121),(R Z5793 u109 109),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z774,Z4278,(R Z7723 u108 108),Z774⟩,⟨Z1433,Z4870,Z1433,Z1433⟩,⟨Z2247,Z5427,Z2247,Z2247⟩,⟨Z3384,Z6780,Z3384,Z3384⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3471,Z6818,(R u65 Z21 65)⟩,⟨Z803,Z4318,(R Z7778 u108 108),Z803⟩,⟨Z1487,Z4895,Z1487,Z1487⟩,⟨(R u62 (R u46 Z2358 46) 62),Z5452,(R u62 (R u46 Z2358 46) 62),(R u62 (R u46 Z2358 46) 62)⟩⟩,⟨⟨Z268,Z3665,(R Z6972 u28 28),Z268⟩,⟨(R u116 (R u84 Z1000 84) 116),Z4480,(R u116 (R u84 Z1000 84) 116),(R u116 (R u84 Z1000 84) 116)⟩,⟨(R u1 Z1672 1),Z4995,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2613,(R Z5563 u109 109),Z2613,Z2613⟩⟩,⟨⟨(R u65 Z428 65),Z3866,(R Z7274 u108 108),(R u65 Z428 65)⟩,⟨(R u7 Z1132 7),(R Z4638 u109 109),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R u116 Z1850 116),(R Z5236 u102 102),(R u116 Z1850 116),(R u116 Z1850 116)⟩,⟨Z2831,(R Z5684 u109 109),Z2831,Z2831⟩⟩,⟨⟨Z652,Z4102,(R Z7548 u108 108),Z652⟩,⟨(R u121 Z1279 121),Z4792,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2064,(R Z5344 u109 109),Z2064,Z2064⟩,⟨(R u121 Z3060 121),(R Z5823 u109 109),(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3527,(R (R Z6844 u28 28) u108 108),(R u1 Z38 1)⟩,⟨(R u65 Z845 65),Z4349,(R Z7845 u108 108),(R u65 Z845 65)⟩,⟨(R u126 Z1546 126),Z4935,(R u126 Z1546 126),(R u126 Z1546 126)⟩,⟨(R Z2449 u109 109),(R Z5482 u109 109),(R Z2449 u109 109),(R Z2449 u109 109)⟩⟩,⟨⟨(R u7 Z317 7),Z3735,Z7010,(R u7 Z317 7)⟩,⟨Z1038,(R Z4518 u102 102),Z1038,Z1038⟩,⟨(R Z1734 u42 42),Z5024,(R Z1734 u42 42),(R Z1734 u42 42)⟩,⟨Z2658,(R (R Z5600 u102 102) u109 109),Z2658,Z2658⟩⟩,⟨⟨Z496,Z3991,Z7332,Z496⟩,⟨(R u71 Z1172 71),Z4674,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R (R Z1922 u102 102) u109 109),(R Z5262 u102 102),(R (R Z1922 u102 102) u109 109),(R (R Z1922 u102 102) u109 109)⟩,⟨(R u127 Z2868 127),(R Z5721 u102 102),(R u127 Z2868 127),(R u127 Z2868 127)⟩⟩,⟨⟨(R u7 Z710 7),(R Z4212 u102 102),(R Z7594 u28 28),(R u7 Z710 7)⟩,⟨Z1355,Z4822,Z1355,Z1355⟩,⟨(R u121 (R u106 Z2119 106) 121),(R Z5368 u102 102),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨(R (R u127 (R Z3260 u125 125) 127) u128 128),Z5863,(R (R u127 (R Z3260 u125 125) 127) u128 128),(R (R u127 (R Z3260 u125 125) 127) u128 128)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3574,Z6866,(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z888 u20 20),Z4387,(R Z888 u20 20),(R Z888 u20 20)⟩,⟨(R u127 Z1589 127),(R Z4955 u102 102),(R u127 Z1589 127),(R u127 Z1589 127)⟩,⟨Z2507,Z5504,Z2507,Z2507⟩⟩,⟨⟨Z334,Z3783,(R Z7198 u108 108),Z334⟩,⟨Z1072,(R Z4540 u102 102),Z1072,Z1072⟩,⟨Z1787,Z5043,Z1787,Z1787⟩,⟨(R u116 (R u84 Z2711 84) 116),(R Z5627 u109 109),(R u116 (R u84 Z2711 84) 116),(R u116 (R u84 Z2711 84) 116)⟩⟩,⟨⟨Z541,Z4024,(R Z7419 u108 108),Z541⟩,⟨Z1212,Z4736,Z1212,Z1212⟩,⟨(R u7 Z1987 7),(R Z5289 u109 109),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨Z2920,(R Z5740 u102 102),Z2920,Z2920⟩⟩,⟨⟨(R u71 Z748 71),Z4253,(R Z7669 u108 108),(R u71 Z748 71)⟩,⟨Z1392,Z4846,Z1392,Z1392⟩,⟨Z2214,Z5398,Z2214,Z2214⟩,⟨Z3352,Z6756,Z3352,Z3352⟩⟩⟩,⟨⟨⟨(R u84 Z184 84),Z3620,(R Z6913 u108 108),(R u84 Z184 84)⟩,⟨Z917,(R Z4426 u102 102),Z917,Z917⟩,⟨Z1634,Z4974,Z1634,Z1634⟩,⟨(R u121 Z2551 121),Z5530,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨(R u71 Z366 71),Z3829,(R Z7249 u28 28),(R u71 Z366 71)⟩,⟨Z1107,Z4604,Z1107,Z1107⟩,⟨Z1819,Z5209,Z1819,Z1819⟩,⟨(R Z2766 u125 125),(R Z5657 u102 102),(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨Z578,Z4067,(R Z7485 u108 108),Z578⟩,⟨(R u57 Z1239 57),Z4772,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u71 Z2023 71),(R Z5319 u109 109),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z5798,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z780,(R Z4283 u109 109),(R Z7741 u28 28),Z780⟩,⟨(R u84 Z1438 84),Z4874,(R u84 Z1438 84),(R u84 Z1438 84)⟩,⟨Z2251,Z5434,Z2251,Z2251⟩,⟨Z3390,Z6785,Z3390,Z3390⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p38235 ok38235)
