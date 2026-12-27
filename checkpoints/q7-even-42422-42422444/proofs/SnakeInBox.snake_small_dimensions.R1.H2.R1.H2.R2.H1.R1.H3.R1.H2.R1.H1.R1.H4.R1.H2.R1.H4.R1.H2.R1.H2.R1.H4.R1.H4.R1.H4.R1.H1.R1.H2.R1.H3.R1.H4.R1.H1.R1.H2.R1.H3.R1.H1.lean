import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1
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
private def s43905 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 135805122822326) (lf 8191120065332397817882) (lf 90117)) (node (lf 33537319477275) (lf 98959536488459) (lf 33537319477275) (lf 33537319477275)) (node (lf 450585) (lf 1035927976698888232) (lf 450585) (lf 450585)) (node (lf 122610110881943) (lf 855760902866583564) (lf 122610110881943) (lf 122610110881943))) (node (node (lf 684626317392527492) (lf 3490077) (lf 7453277330577507614758) (lf 684626317392527492)) (node (lf 12013838499) (lf 1008922873824018516) (lf 12013838499) (lf 12013838499)) (node (lf 1597507) (lf 8412670155297269645356) (lf 1597507) (lf 1597507)) (node (lf 123710025162959) (lf 1071953476190060592) (lf 123710025162959) (lf 123710025162959))) (node (node (lf 5435957257) (lf 3293521) (lf 8781587038866296668234) (lf 5435957257)) (node (lf 102816082665643) (lf 7895981166252251250712) (lf 102816082665643) (lf 102816082665643)) (node (lf 14027366537) (lf 8412553067204515938358) (lf 14027366537) (lf 14027366537)) (node (lf 16040911015) (lf 8781325796003048243212) (lf 16040911015) (lf 16040911015))) (node (node (lf 47830836371475) (lf 3391869) (lf 47830836371475) (lf 47830836371475)) (node (lf 7583703085) (lf 810733702887145500) (lf 7583703085) (lf 7583703085)) (node (lf 16040845519) (lf 8634085149367948017748) (lf 16040845519) (lf 16040845519)) (node (lf 1080995317645164718) (lf 8781623037976501747732) (lf 1080995317645164718) (lf 1080995317645164718)))) (node (node (node (lf 1138823) (lf 17248944352) (lf 8191291202118238208026) (lf 1138823)) (node (lf 1302559) (lf 8053391371) (lf 1302559) (lf 1302559)) (node (lf 34638576115755) (lf 1008922871206674472) (lf 34638576115755) (lf 34638576115755)) (node (lf 1777753) (lf 1103486372243030036) (lf 1777753) (lf 1777753))) (node (node (lf 95117487743109) (lf 3195179) (lf 8781541985277836836906) (lf 95117487743109)) (node (lf 99517413499043) (lf 1053959969877868630) (lf 99517413499043) (lf 99517413499043)) (node (lf 1613893) (lf 8264961099116549947444) (lf 1613893) (lf 1613893)) (node (lf 123710025179345) (lf 1103503968992739416) (lf 123710025179345) (lf 123710025179345))) (node (node (lf 1543675923) (lf 3318163) (lf 1543675923) (lf 1543675923)) (node (lf 33538393350187) (lf 8634031073187070640152) (lf 33538393350187) (lf 33538393350187)) (node (lf 129206375243971) (lf 963870383869182006) (lf 129206375243971) (lf 129206375243971)) (node (lf 16108011748) (lf 8781370831999322030092) (lf 16108011748) (lf 16108011748))) (node (node (lf 18143619768341) (lf 116557292929035) (lf 18143619768341) (lf 18143619768341)) (node (lf 3959873587) (lf 837755300651417628) (lf 3959873587) (lf 3959873587)) (node (lf 14027432081) (lf 8634103164865969160278) (lf 14027432081) (lf 14027432081)) (node (lf 132507057660081) (lf 7674611229068567592982) (lf 132507057660081) (lf 132507057660081)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 8781442900588476366880) (lf 1409392645)) (node (lf 12819095707) (lf 954862082686615563) (lf 12819095707) (lf 12819095707)) (node (lf 499771) (lf 125352379449384) (lf 499771) (lf 499771)) (node (lf 119311441764505) (lf 1103475377529241626) (lf 119311441764505) (lf 119311441764505))) (node (node (lf 385041) (lf 3522869) (lf 8781541988576371720240) (lf 385041)) (node (lf 56628540203047) (lf 1053968765702455398) (lf 56628540203047) (lf 56628540203047)) (node (lf 15369543813) (lf 8633995059783214399540) (lf 15369543813) (lf 15369543813)) (node (lf 15504023779) (lf 7453232278088559411208) (lf 15504023779) (lf 15504023779))) (node (node (lf 29139004497941) (lf 3457383) (lf 29139004497941) (lf 29139004497941)) (node (lf 130303739076749) (lf 774704900767809564) (lf 130303739076749) (lf 130303739076749)) (node (lf 12249052438445024641036) (lf 8486511182484352008250) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 1071986469458493610) (lf 7674737324360576057356) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 5972959257) (lf 963853892201398296) (lf 5972959257) (lf 5972959257)) (node (lf 93091568025196665124454420) (lf 8486529180390187106332) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 14430134467) (lf 1053967665184194660) (lf 14430134467) (lf 14430134467)) (node (lf 2007267) (lf 7305793441184017317910) (lf 2007267) (lf 2007267)))) (node (node (node (lf 73735) (lf 3277077) (lf 8191327234213792120864) (lf 73735)) (node (lf 123705863938201) (lf 1008906381418037302) (lf 123705863938201) (lf 123705863938201)) (node (lf 105015911309487) (lf 8855247897879028072492) (lf 105015911309487) (lf 105015911309487)) (node (lf 14094516378) (lf 1103489671851704356) (lf 14094516378) (lf 14094516378))) (node (node (lf 1433739) (lf 3227975) (lf 8781541999571487998020) (lf 1433739)) (node (lf 22542605918217) (lf 8633778871607937433624) (lf 22542605918217) (lf 22542605918217)) (node (lf 14430101703) (lf 8634085131775761973300) (lf 14430101703) (lf 14430101703)) (node (lf 125909316706469) (lf 6272559594774731063308) (lf 125909316706469) (lf 125909316706469))) (node (node (lf 99516339658901) (lf 3359091) (lf 99516339658901) (lf 99516339658901)) (node (lf 7449600047) (lf 7822194192156302082076) (lf 7449600047) (lf 7449600047)) (node (lf 7449747535) (lf 8634085144969901506636) (lf 7449747535) (lf 7449747535)) (node (lf 7584211051) (lf 7674566191972782178324) (lf 7584211051) (lf 7584211051))) (node (node (lf 972865490711117960) (lf 918820095219302428) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 100617327796375) (lf 837768490630152232) (lf 100617327796375) (lf 100617327796375)) (node (lf 1098995421161226388) (lf 1103492968507588616) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 2007253) (lf 6493974574551758274586) (lf 2007253) (lf 2007253))))) (node (node (node (node (lf 155659) (lf 761917) (lf 7969786158045244817434) (lf 155659)) (node (lf 85837127663781805736280084) (lf 100064886702120) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 434217) (lf 954865381221548072) (lf 434217) (lf 434217)) (node (lf 122609976631447) (lf 1103492968776024076) (lf 122609976631447) (lf 122609976631447))) (node (node (lf 614411) (lf 3277089) (lf 7453340380972290916390) (lf 614411)) (node (lf 15235080355) (lf 1026937269984591883) (lf 15235080355) (lf 15235080355)) (node (lf 5570617411) (lf 8486466138791496826924) (lf 5570617411) (lf 5570617411)) (node (lf 1008928926440472734) (lf 1103492972534120516) (lf 1008928926440472734) (lf 1008928926440472734))) (node (node (lf 9731940489) (lf 3424597) (lf 8781650092559614853200) (lf 9731940489)) (node (lf 129205167038635) (lf 7822230218754297856024) (lf 129205167038635) (lf 129205167038635)) (node (lf 1777873) (lf 8265060179407863906358) (lf 1777873) (lf 1777873)) (node (lf 131407143526599) (lf 7305604284502109274124) (lf 131407143526599) (lf 131407143526599))) (node (node (lf 84023517546408279848181766) (lf 3506557) (lf 84023517546408279848181766) (lf 84023517546408279848181766)) (node (lf 132503030849709) (lf 7896026204447548293148) (lf 132503030849709) (lf 132503030849709)) (node (lf 62127843418129) (lf 8634103163766457532500) (lf 62127843418129) (lf 62127843418129)) (node (lf 202317723713616) (lf 7010456384819777716246) (lf 202317723713616) (lf 202317723713616)))) (node (node (node (lf 1204363) (lf 3227907) (lf 6272631663363885400096) (lf 1204363)) (node (lf 6375612447) (lf 837764092583575563) (lf 6375612447) (lf 6375612447)) (node (lf 11584834534455804051482) (lf 1080980466318344232) (lf 11584834534455804051482) (lf 11584834534455804051482)) (node (lf 66526963769431) (lf 1103496267847827476) (lf 66526963769431) (lf 66526963769431))) (node (node (lf 112711552868493) (lf 3375405) (lf 7969930282029413957674) (lf 112711552868493)) (node (lf 125906229502117) (lf 1026943867054456843) (lf 125906229502117) (lf 125906229502117)) (node (lf 11953940565911115702276) (lf 8855256909476329340980) (lf 11953940565911115702276) (lf 11953940565911115702276)) (node (lf 123710025113761) (lf 5534689829625983565832) (lf 123710025113761) (lf 123710025113761))) (node (node (lf 10134659219) (lf 3473761) (lf 10134659219) (lf 10134659219)) (node (lf 11068316686594672508940) (lf 8486466127796380549144) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 15772246211) (lf 1026920778652483638) (lf 15772246211) (lf 15772246211)) (node (lf 1630363545429098570) (lf 7453232280287582666764) (lf 1630363545429098570) (lf 1630363545429098570))) (node (node (lf 2214797335) (lf 128651921014795) (lf 2214797335) (lf 2214797335)) (node (lf 12148170899) (lf 8855355975473992138780) (lf 12148170899) (lf 12148170899)) (node (lf 16175079633) (lf 8855473100950141190230) (lf 16175079633) (lf 16175079633)) (node (lf 141303419117745) (lf 7305703369191469744150) (lf 141303419117745) (lf 141303419117745)))) (node (node (node (lf 4630814725) (lf 3244301) (lf 7453367399271520305184) (lf 4630814725)) (node (lf 14966841503) (lf 1026919680147488820) (lf 14966841503) (lf 14966841503)) (node (lf 499765) (lf 1080992560946429992) (lf 499765) (lf 499765)) (node (lf 15101272277) (lf 1103473178908606496) (lf 15101272277) (lf 15101272277))) (node (node (lf 647179) (lf 3522875) (lf 8191327243009885143088) (lf 647179)) (node (lf 88859811120685952419553286) (lf 1080992562489983082) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (node (lf 125908377182341) (lf 8412670159695316156468) (lf 125908377182341) (lf 125908377182341)) (node (lf 15772475619) (lf 6494019600652427411464) (lf 15772475619) (lf 15772475619))) (node (node (lf 46732801187861) (lf 3457387) (lf 46732801187861) (lf 46732801187861)) (node (lf 1062944631225090188) (lf 918820090991149084) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 112713566560397) (lf 1026922977675739194) (lf 112713566560397) (lf 112713566560397)) (node (lf 15906726117) (lf 7969930265536739541004) (lf 15906726117) (lf 15906726117))) (node (node (lf 119307280507029) (lf 1026904287253135384) (lf 119307280507029) (lf 119307280507029)) (node (lf 1098977826827436180) (lf 1035913684256079900) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 48933972369477) (lf 1080992561483350122) (lf 48933972369477) (lf 48933972369477)) (node (lf 2023635) (lf 7453376400973216923670) (lf 2023635) (lf 2023635)))) (node (node (node (lf 1122439) (lf 3277079) (lf 7674593222366639472676) (lf 1122439)) (node (lf 1008894837821505688) (lf 1026922976333217803) (lf 1008894837821505688) (lf 1008894837821505688)) (node (lf 105015844192414) (lf 8264961094718503436332) (lf 105015844192414) (lf 105015844192414)) (node (lf 6510321693) (lf 1103500666968145956) (lf 6510321693) (lf 6510321693))) (node (node (lf 1695879) (lf 3162443) (lf 8781587035567761784900) (lf 1695879)) (node (lf 3288670245) (lf 819738698689347608) (lf 3288670245) (lf 3288670245)) (node (lf 8486466157489704943750) (lf 8634103146174271488052) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 1892455) (lf 7305577262904345001996) (lf 1892455) (lf 1892455))) (node (node (lf 117110136316053) (lf 3506547) (lf 117110136316053) (lf 117110136316053)) (node (lf 16040468655) (lf 8855211860285916020764) (lf 16040468655) (lf 16040468655)) (node (lf 6375989319) (lf 8634112166567665778764) (lf 6375989319) (lf 6375989319)) (node (lf 7449960527) (lf 7453250299084138692628) (lf 7449960527) (lf 7449960527))) (node (node (lf 10404224882845061103626) (lf 1008892087498440732) (lf 10404224882845061103626) (lf 10404224882845061103626)) (node (lf 135801968320663) (lf 1008905279020367912) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232775720983) (lf 1103512759717183496) (lf 52232775720983) (lf 52232775720983)) (node (lf 8121147495) (lf 7969714100451206758426) (lf 8121147495) (lf 8121147495))))) (node (node (node (node (lf 548883) (lf 2007277) (lf 7674728324857902694426) (lf 548883)) (node (lf 88521223397525) (lf 117657073008680) (lf 88521223397525) (lf 88521223397525)) (node (lf 8120606761) (lf 102262634922024) (lf 8120606761) (lf 8120606761)) (node (lf 135804653068439) (lf 1103512759985618956) (lf 135804653068439) (lf 135804653068439))) (node (node (lf 1663115) (lf 3211559) (lf 7305703380186586021930) (lf 1663115)) (node (lf 1351717) (lf 1080980467862077524) (lf 1351717) (lf 1351717)) (node (lf 14161584323) (lf 1008900882584829996) (lf 14161584323) (lf 14161584323)) (node (lf 53332690018337) (lf 1103500669249847366) (lf 53332690018337) (lf 53332690018337))) (node (node (lf 10805715081) (lf 3359063) (lf 10805715081) (lf 10805715081)) (node (lf 129205167022243) (lf 7822239225953552613400) (lf 129205167022243) (lf 129205167022243)) (node (lf 972891882010476680) (lf 8265096208204882935862) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 135805726941351) (lf 6051252709085342334988) (lf 135805726941351) (lf 135805726941351))) (node (node (lf 118208171548823) (lf 3408255) (lf 118208171548823) (lf 118208171548823)) (node (lf 1080961229026328720) (lf 819740902141902876) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 14027448525) (lf 1035944470581657684) (lf 14027448525) (lf 14027448525)) (node (lf 16175194349) (lf 6493974572352735019030) (lf 16175194349) (lf 16175194349)))) (node (node (node (lf 1597587) (lf 3350935) (lf 8191102054232423186464) (lf 1597587)) (node (lf 4228112407) (lf 1026915279751708683) (lf 4228112407) (lf 4228112407)) (node (lf 105015911276699) (lf 1035945568885194792) (lf 105015911276699) (lf 105015911276699)) (node (lf 53332287332377) (lf 1103469879702585366) (lf 53332287332377) (lf 53332287332377))) (node (node (lf 112711552966797) (lf 3522861) (lf 7674701315354766327856) (lf 112711552966797)) (node (lf 1026919682631049378) (lf 123154362990688) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 117111747289283) (lf 8412553066105004310580) (lf 117111747289283) (lf 117111747289283)) (node (lf 1013431976446263456) (lf 7305586267904576503816) (lf 1013431976446263456) (lf 1013431976446263456))) (node (node (lf 10403111059) (lf 3391845) (lf 10403111059) (lf 10403111059)) (node (lf 97318390292621) (lf 8486511163792654336024) (lf 97318390292621) (lf 97318390292621)) (node (lf 44535388921869) (lf 918836586618650682) (lf 44535388921869) (lf 44535388921869)) (node (lf 13355938164155175485482) (lf 7674611223571009454092) (lf 13355938164155175485482) (lf 13355938164155175485482))) (node (node (lf 5972893719) (lf 83565568262155) (lf 5972893719) (lf 5972893719)) (node (lf 12550824099) (lf 8486457122796149047324) (lf 12550824099) (lf 12550824099)) (node (lf 8855446076609906966672) (lf 8486529217773582450784) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 958515) (lf 8191147084731138834454) (lf 958515) (lf 958515)))) (node (node (node (lf 10000375941) (lf 3211535) (lf 8781532972581023940640) (lf 10000375941)) (node (lf 53328528777241) (lf 1053941275965161483) (lf 53328528777241) (lf 53328528777241)) (node (lf 4094074909) (lf 6862999537914772619308) (lf 4094074909) (lf 4094074909)) (node (lf 1008925627905638552) (lf 1103496268653133856) (lf 1008925627905638552) (lf 1008925627905638552))) (node (node (lf 647215) (lf 3522881) (lf 7969885257028256448574) (lf 647215)) (node (lf 127005875364007) (lf 128652189565034) (lf 127005875364007) (lf 127005875364007)) (node (lf 12027664488512300269574) (lf 954862085102796852) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15772442787) (lf 7969786148149640167432) (lf 15772442787) (lf 15772442787))) (node (node (lf 83418980840614172431630340) (lf 3309935) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 3288719399) (lf 1026906483658653724) (lf 3288719399) (lf 3288719399)) (node (lf 936861435992506508) (lf 1053944575440011322) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 16175177933) (lf 5903633724897170210836) (lf 16175177933) (lf 16175177933))) (node (node (lf 88520954912905) (lf 83572212826136) (lf 88520954912905) (lf 88520954912905)) (node (lf 3691405351) (lf 819749693805658152) (lf 3691405351) (lf 3691405351)) (node (lf 102762974726248130400632900) (lf 1103466580228128776) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 1728691) (lf 7674755344256643710998) (lf 1728691) (lf 1728691)))) (node (node (node (lf 1122313) (lf 3195163) (lf 8191120070829955956772) (lf 1122313)) (node (lf 1335331) (lf 954875280517398604) (lf 1335331) (lf 1335331)) (node (lf 516157) (lf 8264979109117012951084) (lf 516157) (lf 516157)) (node (lf 1826911) (lf 1103496269055787046) (lf 1826911) (lf 1826911))) (node (node (lf 7600842271574581133446) (lf 3375437) (lf 8781560015069509140550) (lf 7600842271574581133446)) (node (lf 10920688686960707141640) (lf 963853888912687128) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 14564335815) (lf 8855473082258443518004) (lf 14564335815) (lf 14564335815)) (node (lf 65427854647335) (lf 8191020978444014092300) (lf 65427854647335) (lf 65427854647335))) (node (node (lf 117110136283269) (lf 3408249) (lf 117110136283269) (lf 117110136283269)) (node (lf 12819226791) (lf 7527082315773431414812) (lf 12819226791) (lf 12819226791)) (node (lf 14027448519) (lf 8265105231896812109908) (lf 14027448519) (lf 14027448519)) (node (lf 132507192090831) (lf 7674701299961603538964) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 10537361555) (lf 1035913685262712860) (lf 10537361555) (lf 10537361555)) (node (lf 1107986125593821334) (lf 1080962874132037672) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 52232641372183) (lf 1103466580496564236) (lf 52232641372183) (lf 52232641372183)) (node (lf 974935) (lf 7453223280784909303834) (lf 974935) (lf 974935))))) (node (node (node (node (lf 1138821) (lf 210014640652350) (lf 8191246166121964421146) (lf 1138821)) (node (lf 87971467575444) (lf 126453166161960) (lf 87971467575444) (lf 87971467575444)) (node (lf 991257) (lf 1035940071326973992) (lf 991257) (lf 991257)) (node (lf 9076798002144061571222) (lf 1103472078591655956) (lf 9076798002144061571222) (lf 9076798002144061571222))) (node (node (lf 81000833945388945089052676) (lf 3326247) (lf 8191237167718802685994) (lf 81000833945388945089052676)) (node (lf 55528894341157) (lf 116557561659476) (lf 55528894341157) (lf 55528894341157)) (node (lf 15235342531) (lf 1053936878858616876) (lf 15235342531) (lf 15235342531)) (node (lf 12986944728738600517712) (lf 1103512764146368586) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 14027071633) (lf 3277145) (lf 14027071633) (lf 14027071633)) (node (lf 8633913990596238000266) (lf 918817894920978456) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 12175328513094792527882) (lf 954863184614424630) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 16175128805) (lf 7231844329804901122060) (lf 16175128805) (lf 16175128805))) (node (node (lf 7895918115861830975622) (lf 3539327) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 1466419) (lf 8264979100320919928860) (lf 1466419) (lf 1466419)) (node (lf 16174948559) (lf 8634085150467459645526) (lf 16174948559) (lf 16174948559)) (node (lf 141303419363537) (lf 7969714098252183502870) (lf 141303419363537) (lf 141303419363537)))) (node (node (node (lf 872488965) (lf 3178761) (lf 7305703374689027883040) (lf 872488965)) (node (lf 10805829783) (lf 94567329103916) (lf 10805829783) (lf 10805829783)) (node (lf 104466155454618) (lf 1026943867054456872) (lf 104466155454618) (lf 104466155454618)) (node (lf 12691900407449987498008) (lf 1103496267982045206) (lf 12691900407449987498008) (lf 12691900407449987498008))) (node (node (lf 7527046286980976582794) (lf 3326257) (lf 8781532981377116962864) (lf 7527046286980976582794)) (node (lf 1026919682631049348) (lf 1080989263955099748) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 15369609413) (lf 7822338320538517733428) (lf 15369609413) (lf 15369609413)) (node (lf 1859683) (lf 7453223270889304653832) (lf 1859683) (lf 1859683))) (node (node (lf 14161240211) (lf 3539301) (lf 14161240211) (lf 14161240211)) (node (lf 130303739125901) (lf 1026904285978066968) (lf 130303739125901) (lf 130303739125901)) (node (lf 51132727140365) (lf 8634031091878768312378) (lf 51132727140365) (lf 51132727140365)) (node (lf 131407411765419) (lf 7453277316283856453644) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 1677893641) (lf 819738704125280280) (lf 1677893641) (lf 1677893641)) (node (lf 3557187605) (lf 8634040082585348653084) (lf 3557187605) (lf 3557187605)) (node (lf 1745107) (lf 1035951067651424352) (lf 1745107) (lf 1745107)) (node (lf 811091) (lf 7674701301061115166742) (lf 811091) (lf 811091)))) (node (node (node (lf 13221666949) (lf 3326223) (lf 8781559994178788212768) (lf 13221666949)) (node (lf 88521357631641) (lf 98964099989515) (lf 88521357631641) (lf 88521357631641)) (node (lf 516155) (lf 8264952087519248678956) (lf 516155) (lf 516155)) (node (lf 14161633435) (lf 1103473179177041956) (lf 14161633435) (lf 14161633435))) (node (node (lf 1302673) (lf 3227973) (lf 8781587032269226901566) (lf 1302673)) (node (lf 1035927981531652230) (lf 6346382606463792283672) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 98531217821735768159698950) (lf 8634040095779488186420) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 1603345245797105700) (lf 5682263784414951669772) (lf 1603345245797105700) (lf 1603345245797105700))) (node (node (lf 99516339626131) (lf 3441009) (lf 99516339626131) (lf 99516339626131)) (node (lf 4228243499) (lf 6641602571436743295004) (lf 4228243499) (lf 4228243499)) (node (lf 1695823) (lf 8486457149184428113996) (lf 1695823) (lf 1695823)) (node (lf 15906480301) (lf 8781325800401094754324) (lf 15906480301) (lf 15906480301))) (node (node (lf 7969714099905612644488) (lf 819740903148535836) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 3691307031) (lf 1008900880973791272) (lf 3691307031) (lf 3691307031)) (node (lf 119311307415701) (lf 1103475376321282056) (lf 119311307415701) (lf 119311307415701)) (node (lf 958565) (lf 8781587010278994346006) (lf 958565) (lf 958565)))) (node (node (node (lf 9740061028098481635332) (lf 3326235) (lf 7969786163542802956324) (lf 9740061028098481635332)) (node (lf 6644080675) (lf 1053954470104891403) (lf 6644080675) (lf 6644080675)) (node (lf 499761) (lf 8633995055385167888428) (lf 499761) (lf 499761)) (node (lf 12913153249393488019486) (lf 1103496269324222506) (lf 12913153249393488019486) (lf 12913153249393488019486))) (node (node (lf 3288473613) (lf 3178833) (lf 8191327255104513048646) (lf 3288473613)) (node (lf 90067113590792198824411146) (lf 1053925882802274328) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 14564253833) (lf 1080962874669400116) (lf 14564253833) (lf 14564253833)) (node (lf 15504007367) (lf 7231799293808627335180) (lf 15504007367) (lf 15504007367))) (node (node (lf 7822230220957683957892) (lf 3506553) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 1450033) (lf 8412526031313100505116) (lf 1450033) (lf 1450033)) (node (lf 14966972619) (lf 8855401042256591503444) (lf 14966972619) (lf 14966972619)) (node (lf 1080995317913796814) (lf 7969930269934786052116) (lf 1080995317913796814) (lf 1080995317913796814))) (node (node (lf 6862900449933387776138) (lf 1080949679992307723) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 3691421737) (lf 954863182198259752) (lf 3691421737) (lf 3691421737)) (node (lf 119311441748167) (lf 1103473177566429196) (lf 119311441748167) (lf 119311441748167)) (node (lf 7986667575) (lf 7305676349792728727578) (lf 7986667575) (lf 7986667575)))))) (node (node (node (node (node (lf 155653) (lf 8121147481) (lf 8781415875692177211418) (lf 155653)) (node (lf 15944730714125) (lf 98965375057960) (lf 15944730714125) (lf 15944730714125)) (node (lf 991287) (lf 1053942375476805672) (lf 991287) (lf 991287)) (node (lf 135804250415303) (lf 1103486371706159116) (lf 135804250415303) (lf 135804250415303))) (node (node (lf 106507) (lf 3522845) (lf 7969786164642314584102) (lf 106507)) (node (lf 15235063971) (lf 1008922871206674443) (lf 15235063971) (lf 15235063971)) (node (lf 4765294659) (lf 8486457131592242069548) (lf 4765294659) (lf 4765294659)) (node (lf 123710025162911) (lf 1103496270666399806) (lf 123710025162911) (lf 123710025162911))) (node (node (lf 3288604689) (lf 3342673) (lf 8781623067663315697738) (lf 3288604689)) (node (lf 129204361732267) (lf 774702706844860440) (lf 129204361732267) (lf 129204361732267)) (node (lf 1777861) (lf 837769594302578742) (lf 1777861) (lf 1777861)) (node (lf 16577781959) (lf 6125012663782550487052) (lf 16577781959) (lf 16577781959))) (node (node (lf 84022336846697872777953286) (lf 3416479) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 7583703081) (lf 6863008536317934354460) (lf 7583703081) (lf 7583703081)) (node (lf 8781650092566125297862) (lf 8855446078252865290324) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1076488969238724782) (lf 8781650059574266019860) (lf 1076488969238724782) (lf 1076488969238724782)))) (node (node (node (lf 1204359) (lf 3162371) (lf 8781587012478017601562) (lf 1204359)) (node (lf 2214846491) (lf 9329115176) (lf 2214846491) (lf 2214846491)) (node (lf 34638576050203) (lf 1026937269984591912) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332287348821) (lf 1103489670777962516) (lf 53332287348821) (lf 53332287348821))) (node (node (lf 112709673787525) (lf 3244331) (lf 7674755355251759988778) (lf 112709673787525)) (node (lf 125905692565667) (lf 1080981567373705302) (lf 125905692565667) (lf 125905692565667)) (node (lf 55531042086981) (lf 8412535051706494795828) (lf 55531042086981) (lf 55531042086981)) (node (lf 141302345490649) (lf 1103512765085892696) (lf 141302345490649) (lf 141302345490649))) (node (node (lf 1812111379) (lf 3342687) (lf 1812111379) (lf 1812111379)) (node (lf 26941055131661) (lf 8855392002071987912728) (lf 26941055131661) (lf 26941055131661)) (node (lf 15772262603) (lf 8412724203990356328502) (lf 15772262603) (lf 15772262603)) (node (lf 1925227) (lf 6272631652368769122316) (lf 1925227) (lf 1925227))) (node (node (lf 13745439023113) (lf 117656804573195) (lf 13745439023113) (lf 13745439023113)) (node (lf 12282405043) (lf 7822338307344378200092) (lf 12282405043) (lf 12282405043)) (node (lf 132506252353741) (lf 8855464093750886432854) (lf 132506252353741) (lf 132506252353741)) (node (lf 17248952529) (lf 8781415873493153955862) (lf 17248952529) (lf 17248952529)))) (node (node (node (lf 4630618117) (lf 3326217) (lf 7674701306558673305632) (lf 4630618117)) (node (lf 14966579355) (lf 963869285364187188) (lf 14966579355) (lf 14966579355)) (node (lf 4094124085) (lf 1053968763756265512) (lf 4094124085) (lf 4094124085)) (node (lf 15101272279) (lf 1103496268250480666) (lf 15101272279) (lf 15101272279))) (node (node (lf 647185) (lf 3359035) (lf 7969930285327948841008) (lf 647185)) (node (lf 88858040197222780681601030) (lf 1080990363466727526) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 125908377247941) (lf 918833288083767348) (lf 125908377247941) (lf 125908377247941)) (node (lf 15772459235) (lf 7674593206973476683784) (lf 15772459235) (lf 15772459235))) (node (node (lf 46731190542357) (lf 3359083) (lf 46731190542357) (lf 46731190542357)) (node (lf 792728653582860428) (lf 810733698323644444) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 114912724082885) (lf 8634085135074296856634) (lf 114912724082885) (lf 114912724082885)) (node (lf 1062978719843958954) (lf 8781541968785162420236) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 5972893705) (lf 1008889888475185176) (lf 5972893705) (lf 5972893705)) (node (lf 99517816152213) (lf 8634103132980131954716) (lf 99517816152213) (lf 99517816152213)) (node (lf 14430134419) (lf 1080989262948466788) (lf 14430134419) (lf 14430134419)) (node (lf 2007251) (lf 7453367393773962166294) (lf 2007251) (lf 2007251)))) (node (node (node (lf 188423) (lf 3162391) (lf 8781623044573571514400) (lf 188423)) (node (lf 123705863938193) (lf 100064618807350) (lf 123705863938193) (lf 123705863938193)) (node (lf 105015911309471) (lf 810742498980167724) (lf 105015911309471) (lf 105015911309471)) (node (lf 122059885199514) (lf 1103490771363348516) (lf 122059885199514) (lf 122059885199514))) (node (node (lf 1695883) (lf 3260743) (lf 7969903274725300846660) (lf 1695883)) (node (lf 3288670247) (lf 702645112806801432) (lf 3288670247) (lf 3288670247)) (node (lf 15503843527) (lf 8855446060660679245876) (lf 15503843527) (lf 15503843527)) (node (lf 15906676901) (lf 6493920523659648335884) (lf 15906676901) (lf 15906676901))) (node (node (lf 117108525703317) (lf 3391859) (lf 117108525703317) (lf 117108525703317)) (node (lf 11879702699) (lf 7895981168451274506268) (lf 11879702699) (lf 11879702699)) (node (lf 5302214727) (lf 1008918474770874444) (lf 5302214727) (lf 5302214727)) (node (lf 7584211047) (lf 7969714097152671875092) (lf 7584211047) (lf 7584211047))) (node (node (lf 1269787) (lf 954848891969896476) (lf 1269787) (lf 1269787)) (node (lf 105015642742935) (lf 918833285130780712) (lf 105015642742935) (lf 105015642742935)) (node (lf 1098997070629994644) (lf 1103496267042521096) (lf 1098997070629994644) (lf 1098997070629994644)) (node (lf 2007221) (lf 7010483408616565243930) (lf 2007221) (lf 2007221))))) (node (node (node (node (lf 286731) (lf 208914994659388) (lf 7231979445490303877146) (lf 286731)) (node (lf 85837127663781805736280076) (lf 112159514787880) (lf 85837127663781805736280076) (lf 85837127663781805736280076)) (node (lf 434201) (lf 963872580610506792) (lf 434201) (lf 434201)) (node (lf 118211661586583) (lf 1103496267310956556) (lf 118211661586583) (lf 118211661586583))) (node (node (lf 1155211) (lf 3195173) (lf 8191210143922015158310) (lf 1155211)) (node (lf 12013887651) (lf 1053958870097805396) (lf 12013887651) (lf 12013887651)) (node (lf 6644359235) (lf 8634040091381441675308) (lf 6644359235) (lf 6644359235)) (node (lf 1843297) (lf 1103496271069052996) (lf 1843297) (lf 1843297))) (node (node (lf 10805715085) (lf 3473749) (lf 10805715085) (lf 10805715085)) (node (lf 102816082649251) (lf 7896017195049270280216) (lf 102816082649251) (lf 102816082649251)) (node (lf 14564335753) (lf 8412634131997808754742) (lf 14564335753) (lf 14564335753)) (node (lf 131407143526567) (lf 7453178237092054122508) (lf 131407143526567) (lf 131407143526567))) (node (node (lf 84023517546408279781031942) (lf 3539325) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 132503030833297) (lf 8264961085922410414108) (lf 132503030833297) (lf 132503030833297)) (node (lf 12396644407632502292496) (lf 8855464092651374805076) (lf 12396644407632502292496) (lf 12396644407632502292496)) (node (lf 202317723713584) (lf 7674539171474529533974) (lf 202317723713584) (lf 202317723713584)))) (node (node (node (lf 1335435) (lf 3252619) (lf 6493992592248802672672) (lf 1335435)) (node (lf 2080595991) (lf 918828887084204043) (lf 2080595991) (lf 2080595991)) (node (lf 11584834534455803985946) (lf 116556286296104) (lf 11584834534455803985946) (lf 11584834534455803985946)) (node (lf 53332287348761) (lf 1103500665894404116) (lf 53332287348761) (lf 53332287348761))) (node (node (lf 95118293049477) (lf 3391789) (lf 8191291210914331230250) (lf 95118293049477)) (node (lf 125905692565637) (lf 1053965467167572064) (lf 125905692565637) (lf 125905692565637)) (node (lf 13758931139) (lf 819754096281436212) (lf 13758931139) (lf 13758931139)) (node (lf 141302345490593) (lf 5903624711100845686792) (lf 141302345490593) (lf 141302345490593))) (node (node (lf 10403094675) (lf 3490145) (lf 10403094675) (lf 10403094675)) (node (lf 11068316684945203691532) (lf 8855401009271242670104) (lf 11068316684945203691532) (lf 11068316684945203691532)) (node (lf 8634004080183119200394) (lf 1035927977907241014) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1630363545429098538) (lf 7231889365801174908940) (lf 1630363545429098538) (lf 1630363545429098538))) (node (node (lf 48930482233367) (lf 9060679691) (lf 48930482233367) (lf 48930482233367)) (node (lf 12550856883) (lf 918820093944234012) (lf 12550856883) (lf 12550856883)) (node (lf 15101206673) (lf 1035945570093285462) (lf 15101206673) (lf 15101206673)) (node (lf 9445818464107209818288) (lf 7453277321781414592534) (lf 9445818464107209818288) (lf 9445818464107209818288)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 7674728328156437577760) (lf 9463472261)) (node (lf 1318945) (lf 1026919677798285323) (lf 1318945) (lf 1318945)) (node (lf 499757) (lf 128650914381864) (lf 499757) (lf 499757)) (node (lf 123709622493337) (lf 1103475377931894816) (lf 123709622493337) (lf 123709622493337))) (node (node (lf 385031) (lf 3350935) (lf 8781623053369664536624) (lf 385031)) (node (lf 88859811120685952352403462) (lf 1080992560946429963) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 8412670172895966150788) (lf 8486457135990288580660) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15504007363) (lf 7453250292487068925960) (lf 15504007363) (lf 15504007363))) (node (node (lf 46732801122309) (lf 3506539) (lf 46732801122309) (lf 46732801122309)) (node (lf 1062946280693858444) (lf 954848888546983964) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 130305886871693) (lf 8855473085556978401338) (lf 130305886871693) (lf 130305886871693)) (node (lf 15906726093) (lf 8191291194421656813580) (lf 15906726093) (lf 15906726093))) (node (node (lf 88520954929289) (lf 1053925882802143243) (lf 88520954929289) (lf 88520954929289)) (node (lf 134152566636692) (lf 1053928082765594652) (lf 134152566636692) (lf 134152566636692)) (node (lf 51133264076869) (lf 1103458883646619656) (lf 51133264076869) (lf 51133264076869)) (node (lf 2023603) (lf 7674737329858134196246) (lf 2023603) (lf 2023603)))) (node (node (node (lf 1237127) (lf 3293463) (lf 7231889378995314442276) (lf 1237127)) (node (lf 1008894837821505680) (lf 1053944574500093963) (lf 1008894837821505680) (lf 1008894837821505680)) (node (lf 105015844126878) (lf 8633895976193365557292) (lf 105015844126878) (lf 105015844126878)) (node (lf 6241820749) (lf 1103503965503078436) (lf 6241820749) (lf 6241820749))) (node (node (lf 1433759) (lf 3195211) (lf 8191327254005001420868) (lf 1433759)) (node (lf 26940786647049) (lf 837753097467265048) (lf 26940786647049) (lf 26940786647049)) (node (lf 14564253893) (lf 8855464075059188760628) (lf 14564253893) (lf 14564253893)) (node (lf 61029808365639) (lf 7453151215494289850380) (lf 61029808365639) (lf 61029808365639))) (node (node (lf 99516339626117) (lf 3539315) (lf 99516339626117) (lf 99516339626117)) (node (lf 11745452199) (lf 774704905868115996) (lf 11745452199) (lf 11745452199)) (node (lf 7449731143) (lf 1035940072535146572) (lf 7449731143) (lf 7449731143)) (node (lf 7449960495) (lf 7010555462912068419604) (lf 7449960495) (lf 7449960495))) (node (node (lf 102815008792731) (lf 1008892087766876188) (lf 102815008792731) (lf 102815008792731)) (node (lf 855784546461073558) (lf 1026919677798285352) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 48934106488855) (lf 666609718516678668) (lf 48934106488855) (lf 48934106488855)) (node (lf 8121147479) (lf 8191075029336124031002) (lf 8121147479) (lf 8121147479))))) (node (node (node (node (lf 548899) (lf 17181868268) (lf 8781532969282489057306) (lf 548899)) (node (lf 88521223397517) (lf 125351036780555) (lf 88521223397517) (lf 88521223397517)) (node (lf 8120606745) (lf 954875276826345512) (lf 8120606745) (lf 8120606745)) (node (lf 135804116066455) (lf 1103464382010146836) (lf 135804116066455) (lf 135804116066455))) (node (node (lf 1155085) (lf 3227943) (lf 7453277332776530870314) (lf 1155085)) (node (lf 29140078370853) (lf 1080980466318344203) (lf 29140078370853) (lf 29140078370853)) (node (lf 15235326147) (lf 8634103141776224976940) (lf 15235326147) (lf 15235326147)) (node (lf 53332689952801) (lf 1103496271471706186) (lf 53332689952801) (lf 53332689952801))) (node (node (lf 11879456905) (lf 3408215) (lf 11879456905) (lf 11879456905)) (node (lf 6862972516324592599178) (lf 7896026202248525037592) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 1663051) (lf 8412670160794827784246) (lf 1663051) (lf 1663051)) (node (lf 131407143297191) (lf 6272613637970259607564) (lf 131407143297191) (lf 131407143297191))) (node (node (lf 118209782161559) (lf 3441023) (lf 118209782161559) (lf 118209782161559)) (node (lf 1080961229026328720) (lf 7527109337371195686940) (lf 1080961229026328720) (lf 1080961229026328720)) (node (lf 123709085573325) (lf 1053958869091172436) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248952559) (lf 7010483406417541988374) (lf 17248952559) (lf 17248952559)))) (node (node (node (lf 1597603) (lf 3449251) (lf 7453250305681208459296) (lf 1597603)) (node (lf 6375596055) (lf 1053936877918584843) (lf 6375596055) (lf 6375596055)) (node (lf 105015911211163) (lf 1053959967663112232) (lf 105015911211163) (lf 105015911211163)) (node (lf 66526426865689) (lf 1103472078725873686) (lf 66526426865689) (lf 66526426865689))) (node (node (lf 6346382602072256233604) (lf 3178801) (lf 7969849220534656024624) (lf 6346382602072256233604)) (node (lf 1026915284114751620) (lf 123153356161035) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 125907840311491) (lf 8633913994989921583156) (lf 125907840311491) (lf 125907840311491)) (node (lf 1153045214564909216) (lf 6272586614173472079880) (lf 1153045214564909216) (lf 1153045214564909216))) (node (node (lf 12013723795) (lf 3424613) (lf 12013723795) (lf 12013723795)) (node (lf 130304007577771) (lf 8634085116382599184408) (lf 130304007577771) (lf 130304007577771)) (node (lf 42336231399437) (lf 8265096210403906191418) (lf 42336231399437) (lf 42336231399437)) (node (lf 131407546245347) (lf 8191120057635816423436) (lf 131407546245347) (lf 131407546245347))) (node (node (lf 18143619751945) (lf 774702701744422923) (lf 18143619751945) (lf 18143619751945)) (node (lf 12550824083) (lf 8634031075386093895708) (lf 12550824083) (lf 12550824083)) (node (lf 1728595) (lf 8634103170363527299168) (lf 1728595) (lf 1728595)) (node (lf 974947) (lf 8781442895090918227990) (lf 974947) (lf 974947)))) (node (node (node (lf 11074117765) (lf 3244303) (lf 7674737335355692335136) (lf 11074117765)) (node (lf 6509830173) (lf 1080962875676033076) (lf 6509830173) (lf 6509830173)) (node (lf 4094009373) (lf 7527082324569524437036) (lf 4094009373) (lf 4094009373)) (node (lf 14967005387) (lf 1103500666699710496) (lf 14967005387) (lf 14967005387))) (node (node (lf 81605370723245044590002182) (lf 3547567) (lf 8191246185913173721150) (lf 81605370723245044590002182)) (node (lf 819750800901554310) (lf 131950456012912) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12027736546106338197510) (lf 8265105214304626065460) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 8634112179769926238370) (lf 8781442887394336833544) (lf 8634112179769926238370) (lf 8634112179769926238370))) (node (node (lf 86321931657363) (lf 3342703) (lf 86321931657363) (lf 86321931657363)) (node (lf 4228259887) (lf 1035913683047612444) (lf 4228259887) (lf 4228259887)) (node (lf 1062963875027697804) (lf 1080966173204283450) (lf 1062963875027697804) (lf 1062963875027697804)) (node (lf 16175177901) (lf 6493929535256949604372) (lf 16175177901) (lf 16175177901))) (node (node (lf 119307817394325) (lf 774704900767711243) (lf 119307817394325) (lf 119307817394325)) (node (lf 3691405335) (lf 918828887084204072) (lf 3691405335) (lf 3691405335)) (node (lf 102762974726248130400632852) (lf 1103469878763061256) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 1108019663920054450) (lf 7969903249436533407766) (lf 1108019663920054450) (lf 1108019663920054450)))) (node (node (node (lf 79790579942186610048679940) (lf 3244315) (lf 7010555471708161441828) (lf 79790579942186610048679940)) (node (lf 2617548835) (lf 1008918473160097803) (lf 2617548835) (lf 2617548835)) (node (lf 516145) (lf 837764096744439852) (lf 516145) (lf 516145)) (node (lf 6510338135) (lf 1103500667102363686) (lf 6510338135) (lf 6510338135))) (node (node (lf 1187857) (lf 3457357) (lf 7969930297422576746566) (lf 1187857)) (node (lf 1400875) (lf 1008889885857480728) (lf 1400875) (lf 1400875)) (node (lf 1712327) (lf 1035926878395613236) (lf 1712327) (lf 1712327)) (node (lf 13208400242012121219142) (lf 8781316788803793485836) (lf 13208400242012121219142) (lf 13208400242012121219142))) (node (node (lf 6641530511650192507012) (lf 3424633) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 16040452263) (lf 7822230220953321111580) (lf 16040452263) (lf 16040452263)) (node (lf 14966989007) (lf 8412679184486756958292) (lf 14966989007) (lf 14966989007)) (node (lf 132507192090799) (lf 8781505944386189901844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 12550643867) (lf 1053928083772227612) (lf 12550643867) (lf 12550643867)) (node (lf 1107989974220062870) (lf 98964099989544) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 103367511432038939215151174) (lf 720652914045222924) (lf 103367511432038939215151174) (lf 103367511432038939215151174)) (node (lf 974903) (lf 7453232287984164061210) (lf 974903) (lf 974903))))) (node (node (node (node (lf 1204357) (lf 210014640521278) (lf 8781541976481743814682) (lf 1204357)) (node (lf 87971467575436) (lf 128652189450280) (lf 87971467575436) (lf 87971467575436)) (node (lf 8120508441) (lf 1053954470104891432) (lf 8120508441) (lf 8120508441)) (node (lf 9076770979996205891734) (lf 1103473178103300116) (lf 9076770979996205891734) (lf 9076770979996205891734))) (node (node (lf 81000834017446539126980612) (lf 3375401) (lf 8781532978078582079530) (lf 81000834017446539126980612)) (node (lf 55528894275589) (lf 1008923973335646294) (lf 55528894275589) (lf 55528894275589)) (node (lf 14161633475) (lf 1080958476622889004) (lf 14161633475) (lf 14161633475)) (node (lf 12986944728738600517664) (lf 1103500669920936016) (lf 12986944728738600517664) (lf 12986944728738600517664))) (node (node (lf 14027202705) (lf 3342681) (lf 14027202705) (lf 14027202705)) (node (lf 8633913991695749628042) (lf 7896161310237346398232) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893214411) (lf 8265105215404137693238) (lf 13893214411) (lf 13893214411)) (node (lf 1892581) (lf 7453205258689818394636) (lf 1892581) (lf 1892581))) (node (node (lf 7896026205551489900678) (lf 85770966892555) (lf 7896026205551489900678) (lf 7896026205551489900678)) (node (lf 3691421747) (lf 8412553052910864777244) (lf 3691421747) (lf 3691421747)) (node (lf 132506252353743) (lf 8855446079352376918102) (lf 132506252353743) (lf 132506252353743)) (node (lf 132507191877809) (lf 8191075027137100775446) (lf 132507191877809) (lf 132507191877809)))) (node (node (node (lf 1409359877) (lf 3211529) (lf 7674638256163890004000) (lf 1409359877)) (node (lf 12819112095) (lf 819754097288069172) (lf 12819112095) (lf 12819112095)) (node (lf 104466155389082) (lf 1053965465221333032) (lf 104466155389082) (lf 104466155389082)) (node (lf 12691900407449987481624) (lf 1103500666028621846) (lf 12691900407449987481624) (lf 12691900407449987481624))) (node (node (lf 7527046286980775231620) (lf 3375413) (lf 7674737344151785357360) (lf 7527046286980775231620)) (node (lf 1368103) (lf 1080989262411497483) (lf 1368103) (lf 1368103)) (node (lf 13758931077) (lf 8265060178308352278580) (lf 13758931077) (lf 13758931077)) (node (lf 6913040483) (lf 7674584199774221926408) (lf 6913040483) (lf 6913040483))) (node (node (lf 7748434236364146507923) (lf 3359079) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 97318390243469) (lf 1035911485232824344) (lf 97318390243469) (lf 97318390243469)) (node (lf 51132458639373) (lf 8855392020763685584954) (lf 51132458639373) (lf 51132458639373)) (node (lf 129207851638955) (lf 7231979437793722482700) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 48929945329673) (lf 918817896196046872) (lf 48929945329673) (lf 48929945329673)) (node (lf 4094074917) (lf 963856090218020892) (lf 4094074917) (lf 4094074917)) (node (lf 14295916739) (lf 1053965466160939104) (lf 14295916739) (lf 14295916739)) (node (lf 811059) (lf 7969849206241004863510) (lf 811059) (lf 811059)))) (node (node (node (lf 13221798021) (lf 3178773) (lf 7969930276531855818784) (lf 13221798021)) (node (lf 123705863954589) (lf 98965375615028) (lf 123705863954589) (lf 123705863954589)) (node (lf 516151) (lf 8412526040109193527340) (lf 516151) (lf 516151)) (node (lf 14899888330) (lf 1103475378200330276) (lf 14899888330) (lf 14899888330))) (node (node (lf 1433745) (lf 3260741) (lf 8191327250706466537534) (lf 1433745)) (node (lf 8486322024707295297670) (lf 6641530511643681980440) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 13893165251) (lf 963869284357554228) (lf 13893165251) (lf 13893165251)) (node (lf 13134604253569890156580) (lf 5903624713299868942348) (lf 13134604253569890156580) (lf 13134604253569890156580))) (node (node (lf 117108525670547) (lf 3457393) (lf 117108525670547) (lf 117108525670547)) (node (lf 7449468971) (lf 6715389547731715719196) (lf 7449468971) (lf 7449468971)) (node (lf 5436465227) (lf 8634031101774372962380) (lf 5436465227) (lf 5436465227)) (node (lf 8855504637150434525356) (lf 7010456383720266088468) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 972865490711134356) (lf 819740903416971292) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 7986405399) (lf 1026915279751708712) (lf 7986405399) (lf 7986405399)) (node (lf 1098997070630109380) (lf 1103486371437723656) (lf 1098997070630109380) (lf 1098997070630109380)) (node (lf 958549) (lf 8191327228716233981974) (lf 958549) (lf 958549)))) (node (node (node (lf 9740061028098951421958) (lf 3375389) (lf 7453340379872779288612) (lf 9740061028098951421958)) (node (lf 2886000675) (lf 1053954472319729740) (lf 2886000675) (lf 2886000675)) (node (lf 499745) (lf 918828890037256236) (lf 499745) (lf 499745)) (node (lf 15101321431) (lf 1103500667370799146) (lf 15101321431) (lf 15101321431))) (node (node (lf 5435957261) (lf 3211601) (lf 8781623065464292442182) (lf 5435957261)) (node (lf 90068884478223274941366282) (lf 1080947480969150488) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1630345) (lf 7527109351664846848054) (lf 1630345) (lf 1630345)) (node (lf 15504007335) (lf 7305586270103599759372) (lf 15504007335) (lf 15504007335))) (node (node (lf 1237015) (lf 3187075) (lf 1237015) (lf 1237015)) (node (lf 3288703017) (lf 8486313007608072929308) (lf 3288703017) (lf 3288703017)) (node (lf 16040714443) (lf 963886876543598676) (lf 16040714443) (lf 16040714443)) (node (lf 1080995317913796782) (lf 8191291198819703324692) (lf 1080995317913796782) (lf 1080995317913796782))) (node (node (lf 1286173) (lf 85770967646236) (lf 1286173) (lf 1286173)) (node (lf 3691421721) (lf 963870381587218472) (lf 3691421721) (lf 3691421721)) (node (lf 119311441748119) (lf 1103475376589717516) (lf 119311441748119) (lf 119311441748119)) (node (lf 16577781975) (lf 7453250302382673575962) (lf 16577781975) (lf 16577781975)))))) (node (node (node (node (node (lf 286725) (lf 1693419988264583256) (lf 7305703371390492999706) (lf 286725)) (node (lf 18143888187405) (lf 100064618266664) (lf 18143888187405) (lf 18143888187405)) (node (lf 3691323417) (lf 1080963973643681832) (lf 3691323417) (lf 3691323417)) (node (lf 119311441649815) (lf 1103489670241091596) (lf 119311441649815) (lf 119311441649815))) (node (node (lf 221195) (lf 3211553) (lf 8781442903887011250214) (lf 221195)) (node (lf 11476983971) (lf 1008922874092453972) (lf 11476983971) (lf 11476983971)) (node (lf 5033730115) (lf 8634031084182186917932) (lf 5033730115) (lf 5033730115)) (node (lf 14967038159) (lf 1103500668712976446) (lf 14967038159) (lf 14967038159))) (node (node (lf 5436088337) (lf 3375445) (lf 8191327260602071187536) (lf 5436088337)) (node (lf 102815948431523) (lf 6715425574329711493144) (lf 102815948431523) (lf 102815948431523)) (node (lf 14564237449) (lf 7822338321638029361206) (lf 14564237449) (lf 14564237449)) (node (lf 16577781927) (lf 6272586616372495335436) (lf 16577781927) (lf 16577781927))) (node (node (lf 84023517438318590189256710) (lf 3441021) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 7583703057) (lf 7527091322972686172188) (lf 7583703057) (lf 7583703057)) (node (lf 1712209) (lf 1008922872817385556) (lf 1712209) (lf 1712209)) (node (lf 1974385) (lf 5903651740395191353366) (lf 1974385) (lf 1974385)))) (node (node (node (lf 1335431) (lf 3187075) (lf 8191327230915257237530) (lf 1335431)) (node (lf 2214846487) (lf 810742494416699399) (lf 2214846487) (lf 2214846487)) (node (lf 32439015923739) (lf 1035944469373550632) (lf 32439015923739) (lf 32439015923739)) (node (lf 66526426882133) (lf 1103490770289606676) (lf 66526426882133) (lf 66526426882133))) (node (node (lf 95118293082253) (lf 3260715) (lf 7969903260431649685546) (lf 95118293082253)) (node (lf 125906229436579) (lf 117656804851798) (lf 125906229436579) (lf 125906229436579)) (node (lf 11953940561512599404548) (lf 8486322028001467220020) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 123710025179297) (lf 5460866824533992112136) (lf 123710025179297) (lf 123710025179297))) (node (node (lf 1812127763) (lf 3408225) (lf 1812127763) (lf 1812127763)) (node (lf 24741897609229) (lf 954846691940007960) (lf 24741897609229) (lf 24741897609229)) (node (lf 13893198019) (lf 1008906380142968886) (lf 13893198019) (lf 13893198019)) (node (lf 61030076604459) (lf 7010501415318493364236) (lf 61030076604459) (lf 61030076604459))) (node (node (lf 1677910037) (lf 123154362793995) (lf 1677910037) (lf 1677910037)) (node (lf 12550840499) (lf 8265060165114212745244) (lf 12550840499) (lf 12550840499)) (node (lf 123709085556881) (lf 1026938370838528086) (lf 123709085556881) (lf 123709085556881)) (node (lf 17248952497) (lf 7010555464011580047382) (lf 17248952497) (lf 17248952497)))) (node (node (node (lf 2483200005) (lf 3178765) (lf 7969849211738563002400) (lf 2483200005)) (node (lf 12819095703) (lf 1008905281637974068) (lf 12819095703) (lf 12819095703)) (node (lf 4094124077) (lf 1080990361923141672) (lf 4094124077) (lf 4094124077)) (node (lf 123709622509721) (lf 1103500666297057306) (lf 123709622509721) (lf 123709622509721))) (node (node (lf 253963) (lf 3391803) (lf 8191291214212866113584) (lf 253963)) (node (lf 88859811084653856798556166) (lf 126452897874022) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 117111747289221) (lf 7896161325630509187124) (lf 117111747289221) (lf 117111747289221)) (node (lf 15369789635) (lf 7969741112153366380552) (lf 15369789635) (lf 15369789635))) (node (node (lf 46732801155093) (lf 3391851) (lf 46732801155093) (lf 46732801155093)) (node (lf 1062946280693907620) (lf 819740897712603164) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 130306155323595) (lf 1008908579166224442) (lf 130306155323595) (lf 130306155323595)) (node (lf 1071985919098699946) (lf 7969903243938975268876) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 88520954929301) (lf 1008889885857349643) (lf 88520954929301) (lf 88520954929301)) (node (lf 134152566751396) (lf 8855464061865049227292) (lf 134152566751396) (lf 134152566751396)) (node (lf 1728707) (lf 1053968764695822438) (lf 1728707) (lf 1728707)) (node (lf 2007219) (lf 7674728322658879438870) (lf 2007219) (lf 2007219)))) (node (node (node (lf 319495) (lf 3211543) (lf 8781650066171335786528) (lf 319495)) (node (lf 123705863905425) (lf 100064887242806) (lf 123705863905425) (lf 123705863905425)) (node (lf 860289795624386718) (lf 6863008545114027376684) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6510321749) (lf 1103492970386636836) (lf 6510321749) (lf 6510321749))) (node (node (lf 1302663) (lf 3293511) (lf 7969930296323065118788) (lf 1302663)) (node (lf 26940786663433) (lf 774702701744554008) (lf 26940786663433) (lf 26940786663433)) (node (lf 15503909063) (lf 1008905280631341108) (lf 15503909063) (lf 15503909063)) (node (lf 15369543845) (lf 7010429357724455305228) (lf 15369543845) (lf 15369543845))) (node (node (lf 99516071190661) (lf 3424627) (lf 99516071190661) (lf 99516071190661)) (node (lf 11879702695) (lf 8412490002516081475612) (lf 11879702695) (lf 11879702695)) (node (lf 6375989323) (lf 8634103159368411021388) (lf 6375989323) (lf 6375989323)) (node (lf 7449960551) (lf 8191075026037589147668) (lf 7449960551) (lf 7449960551))) (node (node (lf 85231410240267290920763402) (lf 954848892238331932) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 135802505322663) (lf 954862082686615592) (lf 135802505322663) (lf 135802505322663)) (node (lf 1761367) (lf 1103500665089097736) (lf 1761367) (lf 1761367)) (node (lf 2023543) (lf 7305631313796454940698) (lf 2023543) (lf 2023543))))) (node (node (node (node (lf 548875) (lf 2105589) (lf 7674701303260138422298) (lf 548875)) (node (lf 85837127663780156267462668) (lf 116557292929064) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 991285) (lf 1008908577555300392) (lf 991285) (lf 991285)) (node (lf 135804653068487) (lf 1103500665357533196) (lf 135804653068487) (lf 135804653068487))) (node (node (lf 1269899) (lf 3260709) (lf 8191327237512327004198) (lf 1269899)) (node (lf 15235113123) (lf 1053958868151468043) (lf 15235113123) (lf 15235113123)) (node (lf 13356277955) (lf 8855401020266358947884) (lf 13356277955) (lf 13356277955)) (node (lf 53332690051153) (lf 1103500669115629636) (lf 53332690051153) (lf 53332690051153))) (node (node (lf 11879456909) (lf 3490133) (lf 11879456909) (lf 11879456909)) (node (lf 129204361715875) (lf 8633886957998994522136) (lf 129204361715875) (lf 129204361715875)) (node (lf 1712265) (lf 918834387595395126) (lf 1712265) (lf 1712265)) (node (lf 127008828350631) (lf 7674539165976971395084) (lf 127008828350631) (lf 127008828350631))) (node (node (lf 100615582834835) (lf 3359103) (lf 100615582834835) (lf 100615582834835)) (node (lf 97318457409680) (lf 8412535038512355262492) (lf 97318457409680) (lf 97318457409680)) (node (lf 12396716465226540220432) (lf 1026937271326900308) (lf 12396716465226540220432) (lf 12396716465226540220432)) (node (lf 1657386792661942320) (lf 8781343815899115896854) (lf 1657386792661942320) (lf 1657386792661942320)))) (node (node (node (lf 1597579) (lf 3260675) (lf 7453223284083444187168) (lf 1597579)) (node (lf 4228112411) (lf 954857684640038923) (lf 4228112411) (lf 4228112411)) (node (lf 11584825526706189451290) (lf 1008923970718318632) (lf 11584825526706189451290) (lf 11584825526706189451290)) (node (lf 66526426882073) (lf 1103503964429336596) (lf 66526426882073) (lf 66526426882073))) (node (node (lf 112710479093893) (lf 3457325) (lf 8781623050071129653290) (lf 112710479093893)) (node (lf 125906229436549) (lf 1053965465221333003) (lf 125906229436549) (lf 125906229436549)) (node (lf 14295802051) (lf 7822257255745224917044) (lf 14295802051) (lf 14295802051)) (node (lf 141302345375905) (lf 5903633718300100444168) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 12013707411) (lf 3514795) (lf 12013707411) (lf 12013707411)) (node (lf 11068316686594672459788) (lf 963853891194765336) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 1679437) (lf 1053942376416755766) (lf 1679437) (lf 1679437)) (node (lf 1630363545428901930) (lf 7305676342096147333132) (lf 1630363545428901930) (lf 1630363545428901930))) (node (node (lf 1677910025) (lf 702645113813434392) (lf 1677910025) (lf 1677910025)) (node (lf 12282388643) (lf 8265096193911231774748) (lf 12282388643) (lf 12282388643)) (node (lf 16174948497) (lf 1053959968602800214) (lf 16174948497) (lf 16174948497)) (node (lf 974965) (lf 7674638250666331865110) (lf 974965) (lf 974965)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 7969876233336327274528) (lf 10000343173)) (node (lf 6509830175) (lf 1035926879402246196) (lf 6509830175) (lf 6509830175)) (node (lf 499741) (lf 131949449314344) (lf 499741) (lf 499741)) (node (lf 14564368537) (lf 1103486373048336416) (lf 14564368537) (lf 14564368537))) (node (node (lf 385055) (lf 3408193) (lf 8781532989073698357310) (lf 385055)) (node (lf 100617059360931) (lf 128651921129578) (lf 100617059360931) (lf 100617059360931)) (node (lf 1630279) (lf 8634031088580233429044) (lf 1630279) (lf 1630279)) (node (lf 15504007331) (lf 7010555456314998652936) (lf 15504007331) (lf 15504007331))) (node (node (lf 83417800140907063963435012) (lf 3539307) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 1433647) (lf 963856087935942684) (lf 1433647) (lf 1433647)) (node (lf 130305886822541) (lf 1035930176930496570) (lf 130305886822541) (lf 130305886822541)) (node (lf 15906726061) (lf 8781587004781436207116) (lf 15906726061) (lf 15906726061))) (node (node (lf 119307817394327) (lf 1080947480969019403) (lf 119307817394327) (lf 119307817394327)) (node (lf 1499191) (lf 1080949680529866780) (lf 1499191) (lf 1499191)) (node (lf 51133264076821) (lf 1103463281693196296) (lf 51133264076821) (lf 51133264076821)) (node (lf 1859795) (lf 7969885235038023893014) (lf 1859795) (lf 1859795)))) (node (node (node (lf 1368199) (lf 3326231) (lf 7453250307880231714852) (lf 1368199)) (node (lf 1008894837821472912) (lf 1080966172666970123) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 105015575691422) (lf 819749698234925100) (lf 105015575691422) (lf 105015575691422)) (node (lf 6241820701) (lf 1103512761596231716) (lf 6241820701) (lf 6241820701))) (node (node (lf 1695903) (lf 3244363) (lf 8781623064364780814404) (lf 1695903)) (node (lf 2751766537) (lf 918817891967893528) (lf 2751766537) (lf 2751766537)) (node (lf 1630405) (lf 1026919679140855860) (lf 1630405) (lf 1630405)) (node (lf 56631493189671) (lf 7674512144379207122956) (lf 56631493189671) (lf 56631493189671))) (node (node (lf 117108525670533) (lf 3252619) (lf 117108525670533) (lf 117108525670533)) (node (lf 12819226795) (lf 6715425576528734748700) (lf 12819226795) (lf 12819226795)) (node (lf 7449862223) (lf 1053954471044661324) (lf 7449862223) (lf 7449862223)) (node (lf 110620845065368920025317422) (lf 7969786154746709934100) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 10671595675) (lf 1026906486007955484) (lf 10671595675) (lf 10671595675)) (node (lf 1107989974220161190) (lf 1035926877187244072) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 52232641470535) (lf 1103463281961631756) (lf 52232641470535) (lf 52232641470535)) (node (lf 8121147447) (lf 8781370839695903424538) (lf 8121147447) (lf 8121147447))))) (node (node (node (node (lf 77978150488493595035746308) (lf 7449862207) (lf 7453376403172240179226) (lf 77978150488493595035746308)) (node (lf 86322065875085) (lf 125353654517800) (lf 86322065875085) (lf 86322065875085)) (node (lf 335897) (lf 963882476215304232) (lf 335897) (lf 335897)) (node (lf 9076798002144061571270) (lf 1103466581033435156) (lf 9076798002144061571270) (lf 9076798002144061571270))) (node (node (lf 42334217805837) (lf 3260711) (lf 7969786166841337839658) (lf 42334217805837)) (node (lf 55528357437477) (lf 116556286296071) (lf 55528357437477) (lf 55528357437477)) (node (lf 13624729795) (lf 1026915281094344748) (lf 13624729795) (lf 13624729795)) (node (lf 53332555735073) (lf 1103500669518282826) (lf 53332555735073) (lf 53332555735073))) (node (node (lf 14026940553) (lf 3424599) (lf 14026940553) (lf 14026940553)) (node (lf 8633859947400709554314) (lf 819738703118647320) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12175202411205714526218) (lf 8634031089679745056822) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 135805189808295) (lf 6493974566855176880140) (lf 135805189808295) (lf 135805189808295))) (node (node (lf 118209782145171) (lf 3473791) (lf 118209782145171) (lf 118209782145171)) (node (lf 131953275027600) (lf 7822257242551085383708) (lf 131953275027600) (lf 131953275027600)) (node (lf 132505178595533) (lf 1080980466855444564) (lf 132505178595533) (lf 132505178595533)) (node (lf 16175194321) (lf 7305631311597431685142) (lf 16175194321) (lf 16175194321)))) (node (node (node (lf 7158066364012550996100) (lf 3482023) (lf 8191120068630932701216) (lf 7158066364012550996100)) (node (lf 6375858207) (lf 1080958476085461003) (lf 6375858207) (lf 6375858207)) (node (lf 102816351084699) (lf 1080981565829988392) (lf 102816351084699) (lf 102816351084699)) (node (lf 66526963769369) (lf 1103475377260806166) (lf 66526963769369) (lf 66526963769369))) (node (node (lf 7526974222789667537028) (lf 3244337) (lf 8191210149419573297200) (lf 7526974222789667537028)) (node (lf 1026919682161262724) (lf 123154631426144) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 125908377182403) (lf 8855274923874838855732) (lf 125908377182403) (lf 125908377182403)) (node (lf 1153045214564843680) (lf 6125057697579801018376) (lf 1153045214564843680) (lf 1153045214564843680))) (node (node (lf 14161207443) (lf 3457381) (lf 14161207443) (lf 14161207443)) (node (lf 95119232770189) (lf 1008889887468552216) (lf 95119232770189) (lf 95119232770189)) (node (lf 51132727140421) (lf 8412670162993851039802) (lf 51132727140421) (lf 51132727140421)) (node (lf 131407411962059) (lf 7010555458514021908492) (lf 131407411962059) (lf 131407411962059))) (node (node (lf 2214797333) (lf 810731504870522904) (lf 2214797333) (lf 2214797333)) (node (lf 1482805) (lf 954848890963263516) (lf 1482805) (lf 1482805)) (node (lf 5839167571) (lf 8855464099248444571744) (lf 5839167571) (lf 5839167571)) (node (lf 974931) (lf 7231979443291280621590) (lf 974931) (lf 974931)))) (node (node (node (lf 13221601413) (lf 3260687) (lf 8781541979780278698016) (lf 13221601413)) (node (lf 6509830169) (lf 1080962874132037643) (lf 6509830169) (lf 6509830169)) (node (lf 1564735) (lf 7822230229749414133804) (lf 1564735) (lf 1564735)) (node (lf 14967005339) (lf 1103503965234642976) (lf 14967005339) (lf 14967005339))) (node (node (lf 1187979) (lf 3178821) (lf 8781541996272953114686) (lf 1187979)) (node (lf 1035923583015338118) (lf 131949449314315) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12027736550504384708614) (lf 8412679166894570913844) (lf 12027736550504384708614) (lf 12027736550504384708614)) (node (lf 1876069) (lf 7231979435594699227144) (lf 1876069) (lf 1876069))) (node (node (lf 99516071190675) (lf 3375473) (lf 99516071190675) (lf 99516071190675)) (node (lf 7449485359) (lf 1053928081825529884) (lf 7449485359) (lf 7449485359)) (node (lf 1062962225558880396) (lf 8265096220299510841420) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 15906676941) (lf 7010438369321756573716) (lf 15906676941) (lf 15906676941))) (node (node (lf 119307280490633) (lf 810733703893778460) (lf 119307280490633) (lf 119307280490633)) (node (lf 4228309031) (lf 954857684640038952) (lf 4228309031) (lf 4228309031)) (node (lf 102762974726246480931749908) (lf 1103472077786349576) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2007157) (lf 7969930271034297679894) (lf 2007157) (lf 2007157)))) (node (node (node (lf 9739988966106397196292) (lf 3277083) (lf 7231916400593078714404) (lf 9739988966106397196292)) (node (lf 2885984291) (lf 1026932871938015243) (lf 2885984291) (lf 2885984291)) (node (lf 516129) (lf 7822338316140471222316) (lf 516129) (lf 516129)) (node (lf 53332690001951) (lf 1103489672254357546) (lf 53332690001951) (lf 53332690001951))) (node (node (lf 1140957193) (lf 3490125) (lf 8191291226307494019142) (lf 1140957193)) (node (lf 58827026571307) (lf 1026904284635398168) (lf 58827026571307) (lf 58827026571307)) (node (lf 14027382921) (lf 8855491096656953032756) (lf 14027382921) (lf 14027382921)) (node (lf 13208400242012121219110) (lf 5903633720499123699724) (lf 13208400242012121219110) (lf 13208400242012121219110))) (node (node (lf 7822122132367603810436) (lf 3449251) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 16040583343) (lf 7896017197248293535772) (lf 16040583343) (lf 16040583343)) (node (lf 16040730831) (lf 8486466160781729382484) (lf 16040730831) (lf 16040730831)) (node (lf 131407411994831) (lf 8781541973183208931348) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 12550660251) (lf 1053928081825431563) (lf 12550660251) (lf 12550660251)) (node (lf 9076653868811560468630) (lf 837769590141796392) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 103367511432038939215151126) (lf 1103469879031496716) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (node (lf 7986798679) (lf 6494019610548032061466) (lf 7986798679) (lf 7986798679))))) (node (node (node (node (lf 1335429) (lf 210014103650366) (lf 7674755346455666966554) (lf 1335429)) (node (lf 86321998758028) (lf 131948911853579) (lf 86321998758028) (lf 86321998758028)) (node (lf 1531963) (lf 112158239719464) (lf 1531963) (lf 1531963)) (node (lf 9076798002144061472918) (lf 1103475377126588436) (lf 9076798002144061472918) (lf 9076798002144061472918))) (node (node (lf 81000834017453136196747268) (lf 3408169) (lf 7674737340853250474026) (lf 81000834017453136196747268)) (node (lf 88253503491431971867082756) (lf 1008923970718318603) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 15235375299) (lf 7527091336166825705524) (lf 15235375299) (lf 15235375299)) (node (lf 12986944728738600452128) (lf 1103503968455868496) (lf 12986944728738600452128) (lf 12986944728738600452128))) (node (node (lf 7674638256168252833928) (lf 3162463) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1417261) (lf 8265096191712208519192) (lf 1417261) (lf 1417261)) (node (lf 129206509478091) (lf 8412679167994082541622) (lf 129206509478091) (lf 129206509478091)) (node (lf 1974503) (lf 7674566187574735667212) (lf 1974503) (lf 1974503))) (node (node (lf 7896026205551422750854) (lf 9060024331) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 3959857203) (lf 8633913981795782049820) (lf 3959857203) (lf 3959857203)) (node (lf 15101206733) (lf 1008923972329013334) (lf 15101206733) (lf 15101206733)) (node (lf 16175177937) (lf 8781370837496880168982) (lf 16175177937) (lf 16175177937)))) (node (node (node (lf 2483101701) (lf 3227913) (lf 7969786161343779700768) (lf 2483101701)) (node (lf 14966595743) (lf 918833289090400308) (lf 14966595743) (lf 14966595743)) (node (lf 102816283967642) (lf 123153356161064) (lf 102816283967642) (lf 102816283967642)) (node (lf 123709622509781) (lf 1103469879971020826) (lf 123709622509781) (lf 123709622509781))) (node (node (lf 139275) (lf 3424565) (lf 7969885249331675054128) (lf 139275)) (node (lf 56628003282983) (lf 125353386246244) (lf 56628003282983) (lf 56628003282983)) (node (lf 15369674949) (lf 8412634130898297126964) (lf 15369674949) (lf 15369674949)) (node (lf 7181475939) (lf 6272640657369000624136) (lf 7181475939) (lf 7181475939))) (node (node (lf 1220629) (lf 3408231) (lf 1220629) (lf 1220629)) (node (lf 130304007577765) (lf 1053925883742339096) (lf 130304007577765) (lf 130304007577765)) (node (lf 12249052440094493458500) (lf 954865383637680186) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 1071986469458690250) (lf 7674701295563557027852) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 2214797321) (lf 954846692946640920) (lf 2214797321) (lf 2214797321)) (node (lf 4094074901) (lf 8634085118581622439964) (lf 4094074901) (lf 4094074901)) (node (lf 14295916691) (lf 1080987063925211232) (lf 14295916691) (lf 14295916691)) (node (lf 13651122103079349665842) (lf 8191210135125922136086) (lf 13651122103079349665842) (lf 13651122103079349665842)))) (node (node (node (lf 7231862348606289805445) (lf 3195157) (lf 8191291205416773091360) (lf 7231862348606289805445)) (node (lf 123705863954585) (lf 954863185621057590) (lf 123705863954585) (lf 123705863954585)) (node (lf 516127) (lf 8486313016404165951532) (lf 516127) (lf 516127)) (node (lf 14899888282) (lf 1103478676735262756) (lf 14899888282) (lf 14899888282))) (node (node (lf 1695889) (lf 3162439) (lf 8781623061066245931070) (lf 1695889)) (node (lf 26940786663461) (lf 7895909108658213191704) (lf 26940786663461) (lf 26940786663461)) (node (lf 14430036163) (lf 8412724202890844700724) (lf 14430036163) (lf 14430036163)) (node (lf 1603345245796859940) (lf 6051198665889813790732) (lf 1603345245796859940) (lf 1603345245796859940))) (node (node (lf 117110136283283) (lf 3482023) (lf 117110136283283) (lf 117110136283283)) (node (lf 4228243495) (lf 6862963500321660567580) (lf 4228243495) (lf 4228243495)) (node (lf 5436465223) (lf 954875279242330188) (lf 5436465223) (lf 5436465223)) (node (lf 1957999) (lf 6493974571253223391252) (lf 1957999) (lf 1957999))) (node (node (lf 972861642219094152) (lf 837755296490422283) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 34638307581975) (lf 94566053412904) (lf 34638307581975) (lf 34638307581975)) (node (lf 1098997070630109332) (lf 1103489669972656136) (lf 1098997070630109332) (lf 1098997070630109332)) (node (lf 958517) (lf 8781623039076013375510) (lf 958517) (lf 958517)))) (node (node (node (lf 10268778629) (lf 3440925) (lf 6494019617145101828134) (lf 10268778629)) (node (lf 11208532131) (lf 1080976068271767563) (lf 11208532131) (lf 11208532131)) (node (lf 401441) (lf 7896161321232462676012) (lf 401441) (lf 401441)) (node (lf 15101321423) (lf 855780694075883568) (lf 15101321423) (lf 15101321423))) (node (node (lf 2214731785) (lf 3244369) (lf 8781650087062056714310) (lf 2214731785)) (node (lf 90068884532267569981440010) (lf 83570937102360) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 14564335813) (lf 7822257256844736544822) (lf 14564335813) (lf 14564335813)) (node (lf 16577847527) (lf 7453160222693544607756) (lf 16577847527) (lf 16577847527))) (node (node (lf 30238650343447) (lf 3219847) (lf 30238650343447) (lf 30238650343447)) (node (lf 62125695672361) (lf 8633886960198017777692) (lf 62125695672361) (lf 62125695672361)) (node (lf 14966972615) (lf 8412724220483030745172) (lf 14966972615) (lf 14966972615)) (node (lf 8855513644349823500462) (lf 8781587009179482718228) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 18143888236565) (lf 94560953106443) (lf 18143888236565) (lf 18143888236565)) (node (lf 8120623157) (lf 1008906378532012072) (lf 8120623157) (lf 8120623157)) (node (lf 122610110881991) (lf 792710508083281932) (lf 122610110881991) (lf 122610110881991)) (node (lf 16577781943) (lf 7674611231267590848538) (lf 16577781943) (lf 16577781943)))))) (node (node (node (node (node (lf 548869) (lf 958557) (lf 7674638252865355120666) (lf 548869)) (node (lf 33537050976269) (lf 100059182333963) (lf 33537050976269) (lf 33537050976269)) (node (lf 8120623145) (lf 100063611633704) (lf 8120623145) (lf 8120623145)) (node (lf 122609976631495) (lf 1103490769752735756) (lf 122609976631495) (lf 122609976631495))) (node (node (lf 352267) (lf 3244321) (lf 7231979452087373643814) (lf 352267)) (node (lf 12013854883) (lf 1026937272333533268) (lf 12013854883) (lf 12013854883)) (node (lf 5033746499) (lf 954857687056285740) (lf 5033746499) (lf 5033746499)) (node (lf 14967038111) (lf 1103503967247908926) (lf 14967038111) (lf 14967038111))) (node (node (lf 5436219409) (lf 3391829) (lf 8781623070961850581072) (lf 5436219409)) (node (lf 129204227498147) (lf 7527082313574408159256) (lf 129204227498147) (lf 129204227498147)) (node (lf 1613961) (lf 7896125297933001785398) (lf 1613961) (lf 1613961)) (node (lf 15503777959) (lf 7010456379322219577356) (lf 15503777959) (lf 15503777959))) (node (node (lf 84023517546404981246148614) (lf 3473789) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (node (lf 91882494582086001678942224) (lf 7822239228152575868956) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62128917192781) (lf 8486529211176512684116) (lf 62128917192781) (lf 62128917192781)) (node (lf 62129856716849) (lf 6493947550754970746902) (lf 62129856716849) (lf 62129856716849)))) (node (node (node (lf 1597575) (lf 3195139) (lf 8781623041275036631066) (lf 1597575)) (node (lf 4228128799) (lf 810742499986800684) (lf 4228128799) (lf 4228128799)) (node (lf 11584834534455804051498) (lf 1053958868151468072) (lf 11584834534455804051498) (lf 11584834534455804051498)) (node (lf 48934106603545) (lf 1103492969312894996) (lf 48934106603545) (lf 48934106603545))) (node (node (lf 112710479126669) (lf 3309867) (lf 8191264189316566958122) (lf 112710479126669)) (node (lf 99517413499013) (lf 1026943869403299936) (lf 99517413499013) (lf 99517413499013)) (node (lf 11953940565910645915652) (lf 8633895980591412068404) (lf 11953940565910645915652) (lf 11953940565910645915652)) (node (lf 141302345490641) (lf 7453115184498247565320) (lf 141302345490641) (lf 141302345490641))) (node (node (lf 5570224147) (lf 3440993) (lf 5570224147) (lf 5570224147)) (node (lf 11068316686594672508964) (lf 8265105198911463276568) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 15772278987) (lf 8855464076158700388406) (lf 15772278987) (lf 15772278987)) (node (lf 58830516477995) (lf 7453223273088327909388) (lf 58830516477995) (lf 58830516477995))) (node (node (lf 18143619768329) (lf 125353386082315) (lf 18143619768329) (lf 18143619768329)) (node (lf 12148170915) (lf 8633995046589074866204) (lf 12148170915) (lf 12148170915)) (node (lf 132505178579089) (lf 8634112172065223917654) (lf 132505178579089) (lf 132505178579089)) (node (lf 16174948529) (lf 7231916392896497319958) (lf 16174948529) (lf 16174948529)))) (node (node (node (lf 4630683653) (lf 3195149) (lf 8191210140623480274976) (lf 4630683653)) (node (lf 14966579351) (lf 1008905279020367883) (lf 14966579351) (lf 14966579351)) (node (lf 4094124061) (lf 126451891093544) (lf 4094124061) (lf 4094124061)) (node (lf 14564384921) (lf 1103472079396962336) (lf 14564384921) (lf 14564384921))) (node (node (lf 385035) (lf 3473723) (lf 8781587024572645507120) (lf 385035)) (node (lf 88859811120682653817520134) (lf 126451891093515) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 125907840311429) (lf 8265096207105371308084) (lf 125907840311429) (lf 125907840311429)) (node (lf 15369789603) (lf 8781397851398063046664) (lf 15369789603) (lf 15369789603))) (node (node (lf 46731190509573) (lf 3441003) (lf 46731190509573) (lf 46731190509573)) (node (lf 1062946280693907596) (lf 837755296490520604) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 114912724082829) (lf 8855464078357723643962) (lf 114912724082829) (lf 114912724082829)) (node (lf 16175177963) (lf 8191264172823892541452) (lf 16175177963) (lf 16175177963))) (node (node (lf 84122774184073) (lf 1008889888743620632) (lf 84122774184073) (lf 84122774184073)) (node (lf 134152566751380) (lf 1026906485001322524) (lf 134152566751380) (lf 134152566751380)) (node (lf 1728659) (lf 1080990362460094566) (lf 1728659) (lf 1728659)) (node (lf 2023651) (lf 8781532967083465801750) (lf 2023651) (lf 2023651)))) (node (node (node (lf 581639) (lf 3227927) (lf 6494001601647080685604) (lf 581639)) (node (lf 725166411895472272) (lf 954865381221548043) (lf 725166411895472272) (lf 725166411895472272)) (node (lf 105015844192430) (lf 7822239236948668891180) (lf 105015844192430) (lf 105015844192430)) (node (lf 6510321741) (lf 1103496268921569316) (lf 6510321741) (lf 6510321741))) (node (node (lf 1433735) (lf 3342663) (lf 8191291225207982391364) (lf 1433735)) (node (lf 2751782921) (lf 810731499300388888) (lf 2751782921) (lf 2751782921)) (node (lf 127008023044291) (lf 8486529193584326639668) (lf 127008023044291) (lf 127008023044291)) (node (lf 9003074083391570215076) (lf 7231790286609372577804) (lf 9003074083391570215076) (lf 9003074083391570215076))) (node (node (lf 117108257235077) (lf 3473779) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819243183) (lf 8633850931400998748188) (lf 12819243183) (lf 12819243183)) (node (lf 7449731147) (lf 1026932873280389196) (lf 7449731147) (lf 7449731147)) (node (lf 61030076833839) (lf 6493992585651732906004) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 10404098780955983101962) (lf 963856091224653852) (lf 10404098780955983101962) (lf 10404098780955983101962)) (node (lf 135802505322647) (lf 963869282075574312) (lf 135802505322647) (lf 135802505322647)) (node (lf 52232775721031) (lf 1103503963624030216) (lf 52232775721031) (lf 52232775721031)) (node (lf 991351) (lf 7674566195271317061658) (lf 991351) (lf 991351))))) (node (node (node (node (lf 286739) (lf 2105581) (lf 7305793443383040573466) (lf 286739)) (node (lf 85837127663781805736230924) (lf 116557561364520) (lf 85837127663781805736230924) (lf 85837127663781805736230924)) (node (lf 3557105689) (lf 1053944574500093992) (lf 3557105689) (lf 3557105689)) (node (lf 122609976533143) (lf 1103503963892465676) (lf 122609976533143) (lf 122609976533143))) (node (node (lf 1400971) (lf 3162407) (lf 7010555475006696325162) (lf 1400971)) (node (lf 8338730055520019054755) (lf 1053958870366240852) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 13624713411) (lf 963864886311043116) (lf 13624713411) (lf 13624713411)) (node (lf 53332690018385) (lf 1103512763743715396) (lf 53332690018385) (lf 53332690018385))) (node (node (lf 14026940557) (lf 3539285) (lf 14026940557) (lf 14026940557)) (node (lf 129205167055019) (lf 810731503863889944) (lf 129205167055019) (lf 129205167055019)) (node (lf 1777801) (lf 7896161326730020814902) (lf 1777801) (lf 1777801)) (node (lf 135805726941383) (lf 8781343810401557757964) (lf 135805726941383) (lf 135805726941383))) (node (node (lf 100615985504407) (lf 3383707) (lf 100615985504407) (lf 100615985504407)) (node (lf 131953275027628) (lf 8855256896282189807644) (lf 131953275027628) (lf 131953275027628)) (node (lf 12396716473473078771728) (lf 8634112170965712289876) (lf 12396716473473078771728) (lf 12396716473473078771728)) (node (lf 202317723467824) (lf 6272613643467817746454) (lf 202317723467824) (lf 202317723467824)))) (node (node (node (lf 1335443) (lf 3318163) (lf 7453232291282698944544) (lf 1335443)) (node (lf 6375596059) (lf 1008900880973791243) (lf 6375596059) (lf 6375596059)) (node (lf 105015911276715) (lf 1026938369496236072) (lf 105015911276715) (lf 105015911276715)) (node (lf 66526963769429) (lf 1103512760522489876) (lf 66526963769429) (lf 66526963769429))) (node (node (lf 112711552835717) (lf 3506477) (lf 7231979457584931782704) (lf 112711552835717)) (node (lf 810742502000967812) (lf 1080987064931844192) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 15369543875) (lf 8264979113515059462196) (lf 15369543875) (lf 15369543875)) (node (lf 1153045214564909264) (lf 6124994647185017716744) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 14161191059) (lf 3375461) (lf 14161191059) (lf 14161191059)) (node (lf 97318390292645) (lf 8412724187497681911832) (lf 97318390292645) (lf 97318390292645)) (node (lf 44535388921925) (lf 1080963974181027894) (lf 44535388921925) (lf 44535388921925)) (node (lf 1630361895557480490) (lf 7453250294686092181516) (lf 1630361895557480490) (lf 1630361895557480490))) (node (node (lf 48929945346057) (lf 83571943735320) (lf 48929945346057) (lf 48929945346057)) (node (lf 12282388627) (lf 8412670146501176623132) (lf 12282388627) (lf 12282388627)) (node (lf 132506252353681) (lf 1080981566367072342) (lf 132506252353681) (lf 132506252353681)) (node (lf 958563) (lf 7969786155846221561878) (lf 958563) (lf 958563)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 8191237162221244547104) (lf 11074084997)) (node (lf 2214830105) (lf 1053941277911760948) (lf 2214830105) (lf 2214830105)) (node (lf 4094074925) (lf 6715425585324827770924) (lf 4094074925) (lf 4094074925)) (node (lf 15101272217) (lf 1103489671583268896) (lf 15101272217) (lf 15101272217))) (node (node (lf 647199) (lf 3440961) (lf 7674737351848366751806) (lf 647199)) (node (lf 127005875298467) (lf 128650914381835) (lf 127005875298467) (lf 127005875298467)) (node (lf 56630687883331) (lf 8855392017465150701620) (lf 56630687883331) (lf 56630687883331)) (node (lf 15772442819) (lf 7453277314084833198088) (lf 15772442819) (lf 15772442819))) (node (node (lf 83418980732527781374738436) (lf 3285391) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 3288719403) (lf 1008892084880736284) (lf 3288719403) (lf 3288719403)) (node (lf 1062963875027697860) (lf 8855491099955487916090) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 16175177957) (lf 8781623033578455236620) (lf 16175177957) (lf 16175177957))) (node (node (lf 119307280507017) (lf 83571944390680) (lf 119307280507017) (lf 119307280507017)) (node (lf 4228309043) (lf 810742494416699432) (lf 4228309043) (lf 4228309043)) (node (lf 48933972254741) (lf 1103464381204840456) (lf 48933972254741) (lf 48933972254741)) (node (lf 1859763) (lf 8781541974282720559126) (lf 1859763) (lf 1859763)))) (node (node (node (lf 1630343) (lf 3162395) (lf 7674611236765148987428) (lf 1630343)) (node (lf 1008894837687255184) (lf 102263910498362) (lf 1008894837687255184) (lf 1008894837687255184)) (node (lf 860289795624386718) (lf 7822257251347178405932) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 6241755165) (lf 1103489671985922086) (lf 6241755165) (lf 6241755165))) (node (node (lf 1695919) (lf 3342667) (lf 7674755370644922777670) (lf 1695919)) (node (lf 3288670217) (lf 954846689523728408) (lf 3288670217) (lf 3288670217)) (node (lf 13356277897) (lf 8634112153373526245428) (lf 13356277897) (lf 13356277897)) (node (lf 61029808136231) (lf 7969660049559096819724) (lf 61029808136231) (lf 61029808136231))) (node (node (lf 117110136348821) (lf 3375481) (lf 117110136348821) (lf 117110136348821)) (node (lf 16040452267) (lf 6862999529118679597084) (lf 16040452267) (lf 16040452267)) (node (lf 14027448523) (lf 1080976068808933452) (lf 14027448523) (lf 14027448523)) (node (lf 132507192090855) (lf 7231979442191768993812) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 102814874558611) (lf 1026906483658555403) (lf 102814874558611) (lf 102814874558611)) (node (lf 1107989974220161174) (lf 1053941275965161512) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 65427317907527) (lf 1103464381473275916) (lf 65427317907527) (lf 65427317907527)) (node (lf 974951) (lf 6272631660065350516762) (lf 974951) (lf 974951))))) (node (node (node (node (lf 1106053) (lf 210014640652382) (lf 7674737332057157451802) (lf 1106053)) (node (lf 88521223348365) (lf 126450682626059) (lf 88521223348365) (lf 88521223348365)) (node (lf 991273) (lf 1008918473160097832) (lf 991273) (lf 991273)) (node (lf 8191327264458147414166) (lf 1103469879568367636) (lf 8191327264458147414166) (lf 8191327264458147414166))) (node (node (lf 80999653353768227677749252) (lf 3309863) (lf 7305793452179133595690) (lf 80999653353768227677749252)) (node (lf 55528894308389) (lf 116557293224020) (lf 55528894308389) (lf 55528894308389)) (node (lf 14161600707) (lf 1035922480349102124) (lf 14161600707) (lf 14161600707)) (node (lf 53332287299617) (lf 1103503968053215306) (lf 53332287299617) (lf 53332287299617))) (node (node (lf 11879587985) (lf 3490135) (lf 11879587985) (lf 11879587985)) (node (lf 8633913991695816810634) (lf 837753101628162072) (lf 8633913991695816810634) (lf 8633913991695816810634)) (node (lf 99740291179273090748661770) (lf 8855392018564662329398) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 9076870067985174806694) (lf 7010483400919983849484) (lf 9076870067985174806694) (lf 9076870067985174806694))) (node (node (lf 6715326495144419672198) (lf 3506559) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 131953275011216) (lf 7896044218846057807900) (lf 131953275011216) (lf 131953275011216)) (node (lf 15101206735) (lf 8412724221582542372950) (lf 15101206735) (lf 15101206735)) (node (lf 16175194289) (lf 7674566193072293806102) (lf 16175194289) (lf 16175194289)))) (node (node (node (lf 1089541) (lf 3383707) (lf 7231916398394055458848) (lf 1089541)) (node (lf 10805829787) (lf 94566053412875) (lf 10805829787) (lf 10805829787)) (node (lf 104466155454634) (lf 117655797940264) (lf 104466155454634) (lf 104466155454634)) (node (lf 12691792317210438565912) (lf 1103486372377247766) (lf 12691792317210438565912) (lf 12691792317210438565912))) (node (node (lf 7527046280383705464964) (lf 3309873) (lf 7969876242132420296752) (lf 7527046280383705464964)) (node (lf 8412526040113556504708) (lf 1053967664244621323) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 14295867589) (lf 837768494790950964) (lf 14295867589) (lf 14295867589)) (node (lf 1153045214162190496) (lf 6493992579054663139336) (lf 1153045214162190496) (lf 1153045214162190496))) (node (node (lf 12013756563) (lf 3506533) (lf 12013756563) (lf 12013756563)) (node (lf 130303739125925) (lf 8486529178191163850776) (lf 130303739125925) (lf 130303739125925)) (node (lf 44535388872717) (lf 8486457139288823463994) (lf 44535388872717) (lf 44535388872717)) (node (lf 131407411962027) (lf 7305703363693911605260) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 48930482233365) (lf 810731505138958360) (lf 48930482233365) (lf 48930482233365)) (node (lf 3557187621) (lf 8265105201110486532124) (lf 3557187621) (lf 3557187621)) (node (lf 14430150867) (lf 1026943868396666976) (lf 14430150867) (lf 14430150867)) (node (lf 974899) (lf 7305766419586253045782) (lf 974899) (lf 974899)))) (node (node (node (lf 11074183301) (lf 3293455) (lf 7674755349754201849888) (lf 11074183301)) (node (lf 87046200935750735069642768) (lf 98965107179572) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (node (lf 4228341815) (lf 7896017206044386557996) (lf 4228341815) (lf 4228341815)) (node (lf 14966939803) (lf 1103512761327796256) (lf 14966939803) (lf 14966939803))) (node (node (lf 1187975) (lf 3195205) (lf 7969930293024530235454) (lf 1187975)) (node (lf 1035927981061849222) (lf 702645107438092312) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 12027736550504854511622) (lf 8486466143189543338036) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 1603345245797105732) (lf 5534689831825006821388) (lf 1603345245797105732) (lf 1603345245797105732))) (node (node (lf 117108257235091) (lf 3408241) (lf 117108257235091) (lf 117108257235091)) (node (lf 3154468903) (lf 85769960357916) (lf 3154468903) (lf 3154468903)) (node (lf 1062963875027648652) (lf 8412670172889455689804) (lf 1062963875027648652) (lf 1062963875027648652)) (node (lf 15906676909) (lf 7674521155976508391444) (lf 15906676909) (lf 15906676909))) (node (node (lf 720660063086346376) (lf 810733698323546123) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 4228309015) (lf 963864884028997672) (lf 4228309015) (lf 4228309015)) (node (lf 102762974726248130400518164) (lf 1103473177297993736) (lf 102762974726248130400518164) (lf 102762974726248130400518164)) (node (lf 991349) (lf 8191291199919214952470) (lf 991349) (lf 991349)))) (node (node (node (lf 9740061023700435124228) (lf 3293467) (lf 7453277329477995986980) (lf 9740061023700435124228)) (node (lf 3422855203) (lf 1026932874555457612) (lf 3422855203) (lf 3422855203)) (node (lf 4228259873) (lf 8265060173910305767468) (lf 4228259873) (lf 4228259873)) (node (lf 6510338079) (lf 1103492970789290026) (lf 6510338079) (lf 6510338079))) (node (node (lf 2214731789) (lf 3539277) (lf 8781587036667273412678) (lf 2214731789)) (node (lf 58827831877675) (lf 1035911484024356888) (lf 58827831877675) (lf 58827831877675)) (node (lf 1777863) (lf 1053941276905127988) (lf 1777863) (lf 1777863)) (node (lf 16040911075) (lf 6493929530858903093260) (lf 16040911075) (lf 16040911075))) (node (node (lf 7822230218758660702340) (lf 3473785) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 8781505959783715651750) (lf 8264952078723155656732) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 13893198023) (lf 8634040113371674230868) (lf 13893198023) (lf 13893198023)) (node (lf 131407411994799) (lf 7674755343157132083220) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 12550627475) (lf 1080949681536499740) (lf 12550627475) (lf 12550627475)) (node (lf 450613) (lf 918834384642424872) (lf 450613) (lf 450613)) (node (lf 122610110882003) (lf 1103472078054785036) (lf 122610110882003) (lf 122610110882003)) (node (lf 7986798647) (lf 7231889373497756303386) (lf 7986798647) (lf 7986798647))))) (node (node (node (node (lf 1597573) (lf 17248952545) (lf 7969930273233320935450) (lf 1597573)) (node (lf 87971467526284) (lf 9060679720) (lf 87971467526284) (lf 87971467526284)) (node (lf 33539064422427) (lf 963886874261880872) (lf 33539064422427) (lf 33539064422427)) (node (lf 9076798001593970114710) (lf 1103478675661520916) (lf 9076798001593970114710) (lf 9076798001593970114710))) (node (node (lf 86321394720901) (lf 3162411) (lf 7969885246033140170794) (lf 86321394720901)) (node (lf 88255274378863047984037892) (lf 1053959969609433174) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8338874188302428700867) (lf 7822239241346715402292) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 12986944727638820388896) (lf 1103512764549021776) (lf 12986944727638820388896) (lf 12986944727638820388896))) (node (node (lf 1204243) (lf 3277151) (lf 1204243) (lf 1204243)) (node (lf 26941055131685) (lf 8486457120597125791768) (lf 26941055131685) (lf 26941055131685)) (node (lf 13758980291) (lf 8634040096878999814198) (lf 13758980291) (lf 13758980291)) (node (lf 1974501) (lf 8191075021639542636556) (lf 1974501) (lf 1974501))) (node (node (lf 1253401) (lf 98965106622475) (lf 1253401) (lf 1253401)) (node (lf 3557187619) (lf 8855274910680699322396) (lf 3557187619) (lf 3557187619)) (node (lf 16174948557) (lf 8486529212276024311894) (lf 16174948557) (lf 16174948557)) (node (lf 16175177905) (lf 6494019608349008805910) (lf 16175177905) (lf 16175177905)))) (node (node (node (lf 4630585349) (lf 3260681) (lf 8191147090228696973344) (lf 4630585349)) (node (lf 10671579287) (lf 954862086109429812) (lf 10671579287) (lf 10671579287)) (node (lf 855786745484361882) (lf 1053967664244621352) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 14564384981) (lf 1103472078994309146) (lf 14564384981) (lf 14564384981))) (node (node (lf 253969) (lf 3506485) (lf 8191246178216592326704) (lf 253969)) (node (lf 56628540153895) (lf 125353654681700) (lf 56628540153895) (lf 56628540153895)) (node (lf 14295801989) (lf 8486421107193269551156) (lf 14295801989) (lf 14295801989)) (node (lf 7181492323) (lf 6494001586253917896712) (lf 7181492323) (lf 7181492323))) (node (node (lf 46732801122323) (lf 3424615) (lf 46732801122323) (lf 46732801122323)) (node (lf 130304007577741) (lf 1080947481506611224) (lf 130304007577741) (lf 130304007577741)) (node (lf 12249052440094493458444) (lf 963872582892437562) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 1071986469458690218) (lf 7969849200743446724620) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 48930482233353) (lf 954846693215076376) (lf 48930482233353) (lf 48930482233353)) (node (lf 3557072917) (lf 1008892086491807772) (lf 3557072917) (lf 3557072917)) (node (lf 1761491) (lf 1035953266674679908) (lf 1761491) (lf 1761491)) (node (lf 2023669) (lf 8781505945485701529622) (lf 2023669) (lf 2023669)))) (node (node (node (lf 1105927) (lf 3227925) (lf 8781587015776552484896) (lf 1105927)) (node (lf 88521223381137) (lf 1008906381149601846) (lf 88521223381137) (lf 88521223381137)) (node (lf 4228341815) (lf 8633886968994110799916) (lf 4228341815) (lf 4228341815)) (node (lf 14899822746) (lf 1103486373316771876) (lf 14899822746) (lf 14899822746))) (node (node (lf 1302667) (lf 3211591) (lf 7674737355146901635140) (lf 1302667)) (node (lf 2751782949) (lf 8412417942723020161048) (lf 2751782949) (lf 2751782949)) (node (lf 15503777987) (lf 8486511179185817124916) (lf 15503777987) (lf 15503777987)) (node (lf 15369789605) (lf 6124985642184786214924) (lf 15369789605) (lf 15369789605))) (node (node (lf 86321931657349) (lf 3506545) (lf 86321931657349) (lf 86321931657349)) (node (lf 7449468967) (lf 7527046286976412385308) (lf 7449468967) (lf 7449468967)) (node (lf 6376005711) (lf 963882478497087564) (lf 6376005711) (lf 6376005711)) (node (lf 62129856929895) (lf 7010483405318030360596) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 972865490711134344) (lf 918820094950866972) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 105015642841255) (lf 819754091852234792) (lf 105015642841255) (lf 105015642841255)) (node (lf 9002984002601856041108) (lf 1103490769484300296) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2007269) (lf 8781650060673777647638) (lf 2007269) (lf 2007269)))) (node (node (node (lf 10268844169) (lf 3473693) (lf 7010555472807673069606) (lf 10268844169)) (node (lf 11476967587) (lf 963886877550231636) (lf 11476967587) (lf 11476967587)) (node (lf 1441185969645944864) (lf 8265096202707324796972) (lf 1441185969645944864) (lf 1441185969645944864)) (node (lf 15101321375) (lf 1103500667773452336) (lf 15101321375) (lf 15101321375))) (node (node (lf 3288473609) (lf 3260753) (lf 7969930299621600002122) (lf 3288473609)) (node (lf 96218878664867) (lf 7822194189957278826520) (lf 96218878664867) (lf 96218878664867)) (node (lf 1712325) (lf 8264979114614571089974) (lf 1712325) (lf 1712325)) (node (lf 16040911047) (lf 7674521151578461880332) (lf 16040911047) (lf 16040911047))) (node (node (lf 47832447000599) (lf 3375485) (lf 47832447000599) (lf 47832447000599)) (node (lf 3288702993) (lf 8855247889082935050268) (lf 3288702993) (lf 3288702993)) (node (lf 16040714439) (lf 8486511196778003169364) (lf 16040714439) (lf 16040714439)) (node (lf 1080995317913600174) (lf 8191327227616722354196) (lf 1080995317913600174) (lf 1080995317913600174))) (node (node (lf 18143888236557) (lf 98965106622504) (lf 18143888236557) (lf 18143888236557)) (node (lf 450601) (lf 1026920777309929512) (lf 450601) (lf 450601)) (node (lf 135804653084887) (lf 1103478675124649996) (lf 135804653084887) (lf 135804653084887)) (node (lf 16577650871) (lf 7969759136447480545306) (lf 16577650871) (lf 16577650871)))))))
set_option maxRecDepth 524288 in
private def p43905 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x467e1ab919ea4db19bc896526b8236499a934c8df11d725f44755267811e0d8c07851cd87aa0b2a89dc2e7109f0184069884f12f620e403b8005247923861c580f090a7034c8e6818480eb034c427885312f625b441c88e100ea001c2684c49a276163a622cc450eca3122932c06d06ca03c292fc22d010a497a931c68b0b1d49861ee8896a4bf049492ec3dd23ed496e2d080f0a4b30f3423752578072026a8f0c55b00c2478292ac06109a5494e069884f12f623e42c652518e3a1e0a8d3d1a701a5493e2788618a49b0184003807490b32164069524b80c2069c0c252498e3a0e52923c7250a3144e63499138a48b20f447e482b80c220aa921c82f09ad490642780d280f7018403d523f81a6213c4bd883900ed48f615c82c4a47706b444b49639306258c3de523988b22fd291bc7a7072948d603082e1007a01ca919d19d00f548c60d380fd05ca0d4444b522f80c201d2916c061007e01d28ecc6930b1d46c63c28394912f01848ec8921112e0b0c007800523614766030884110d647628e5d1cb059148ae3d38390a4530c741c65227a39e21ca453c921114d489603582470c02066246cc96d11b1488e13f834691cf232c47352218f2e0e52422c84501a5214642880d2a273034c2c79139109d487e02b827d055d487603080f5012e01d490dc83d10910be621182f8a32b01b48ca5219810e0be290bc991118b260c4625215a39e221a909c6210d65212e453892110954846086833b071947b6045810d067647b2907c36505a548364058971130626028eac0d901ca47528cac365232925ce4ba897290af215c069520b922e24b44cb49079306241a904c443073a10a2903c40d1aa148163f886731035480e120846ea4030dd423551ff8742117c214519b8216466a4c6c98f131a460a8fec111039602028fdc57501e120c60848830a36b1e0c38e877e9143034c8da88a0913f25ec44f51f984f61bbc165489392da224a41ec96d107947de03180d3239a062a461c98f118547d6076846e908f25f442348b391660e1a896c7bd101644b44b051f3a2fa206a8f8c7d722fa460a8f7cd9b125d47b602980b2a3c725f445051cba396224a8e3c06523c5223e11181ff01a60264422c84f12f62112418c08b009602ca417c8e701a620c442c4825911e225c412882f107223948e351eb90a6034a415c0d3109e214c412882b107223848e3d1c700ed47a606984d310a6479e4b688e0a3cb225c49088e4a3c709ec16251e1890e134a8efc4870be213628eec1ad2381476e09291c890cf018c07f82ef035a034c4278853104a20ac41c886723b301cc0018182a3af08ec23551d5809a02028e9c0910ade03c28e8d1cd01a547268e480d2a39f25b443351cd90ce472e4b68852a39321548a68182916f20bc45b51c7800e134a8e2c76518b9466e04582172335218e4bd8862a387018c01e80fd034e4706039919d81a6467441c4875929e21d28dfc24108d546f61b6846aa35b46b444751bb8456060a8dcc97b111d46de034808090e325f4438518f81b2463a46ec97b11b946d64be8850a34f469c42b51b386e211aa434c869129e22528d8c18300e646be43191ad92f620e2442c88510bb25f442e51ab84ea46a61df80450539469e16191a5905e225a8d1c37107e146864c889459306251215cc89701a620bc42b42b18562007415c519f84f60b0a459c0d3116646764bd884ea3370144059519981b2036c237519780da0dc48cac27d05a5464e036837104fa0b528c8c99512b71e2c41ac83512b5463e06d846aa31b1f9c40c911ba23620128c5c01f00660aba234c5850a9d119e23480eb08cd46263f084b70bb5461e14382890fa5094633482510d3546160c983f0a3071f9c40d518182c2249e3f191809223249c419c833230520de488883712de20128c1c973100946061d183c6a2e7202c34e9173130145fe0ee84fb0c3545f64c6883712ff25fc4054909921220cc4c2c985101545ee1c1878aa2f3450c01a517780a60aca8bac7f3103545ce4c18924a2e31f842db864102c617728b7c7e1074a05a41e3496592ca1ef28b6c87d22d725d44845169931e24428b3c43908760ec418a48bd92ea22f28b2c0a704c6086a8b1c28d06de0c528b0c36d0625457e1b58314a2bb1d2c291854ea2b7205c3c49159931a263c4aa5157850209fc21e5155887210f4047827f06da0c528a9c60f0c0e04ea8a8c069022602028a7c8e3229b253c43447038df21c0c3e9514b874a0f128a4c0e301d200d28a3c7d90dba4516405893312ea26128a1c28105061f4a8a0c58101e124764bd891ca27f04a40ba426f81ae0394135426984de0364134513d872a03ac135513b91ba44e64bd88f8a26f055415080348c3b0da43c046178c3a1f2430b46ad8d5a204a89ac6a7102544ce2e085c30fa21f0c1e29131855a0a9401a45f78c1217dc0ed512f8f86204a896c98f12fd44ae1428312a25325c4498c9831261449e1939125901622b44ae8986a2471f0c890c7591025447e3899110a23b04bc09c82188b2f165c2d580f0a23725bc6cdc98f1319360e88d8d830c4a366a88dc6290c5e35e25b4c44b16d144662dd85bd0069445e1c0878ea22b0e8422b91138882109a888c28506d60b6a887c6670a794436201841717fa18a45fd4c058806105c602510b87020c9a402c7d71009) (q (ReplayFast.packedGroup 6 0x1772991c5bf0cf6196a990c197033a18040f0531f825608dc10881f8a63b0ac415983a7078d4aae07d80430a6e026a8f2c74923c9469e0fc81390cb5217e042806506ba08b48d3470f90be467a384c6d125551b4e384870f0fa5126636987d2892f126424b87d2a637239c2685319878a05da450c08706b2108c45051ada35a0b1298bc2e7233d142e28581daa62b012c8fe523584e648d48d682c2a6270e8c1e2531182464b8291bc11b246d49c61ab9270a61f15f4274530d80d60914078530b85ce01ea04cc0390a6e48bc90d8098a613210c481858ea60f091c0cb53058e961d0a981c50f03b54a4e1ea919e8f5301ac94947a18f521e8440953018d761b6a97fc039245d1aa6354826aa5fb1d4440952fb884608b40f252f988d611b497bc3ab08794bd63a98348a5e70f1c15a52f186ce092493f514184924502977c7810efe4bb63648742a5d718fc2db9188a5d31a5c2c552e789061342972c77101e14b8e094819ca5c301141df814ca14b143c85252df8cd6202a96ec01309a54b6e2c092c0a2830dd48a051e58d861d0a42fd1e509ad025e04b814d10be212296cc7470e854b5e922858aa5ab15cc34452d387b246ea968c39d084d4b3e29b8098a59b1a5c12b4015a29a00523cec7a30f3a204a965c34110254b26461897ea58b23a442c883911ce4b12963d14305654b1603b800709a1485634885e904ae48540c252c38be2062a3dec8c90f794b061ba8780829f173c0a752bf891a13a2425c84b012d49c613d91b9113e0b0c93882fca57b179437484e8a577450c15b52b9a34a210403d52b78906134a95ac8d110154ace44988fca5631d2c40952afa28a1b6a940c863237549c61e6926f883a1192249c74d068d124624984910fa5497e03991af2375495e1ba846ca4ab04440e8804d236d492e4c0924792561a62920c8f5130148f60d391baa4630b0c8d2884100ed48760cf807a87e706643ff83ec87d70fac3e583f2a3f3479426951df907a01da422c08310894766032923ca39701948e5488f81ee223a8e1c56324e120960338824a27b08948e1513782ca44da17cc08705f1443e080858aa217157c8ec4b698112491a4c7c08924dd262e1ae925e9313019c8fc49878aca477a4c1c083243925f608b913c834308940d0497b80de4a024bac225249525b6112923092d7157492a49658106495a03bc06100ed01ce030807280f3018403c46db8fb21b6a0f2c08503c90b0e03282c28137020c04d409d8106027217dc08705f5079e04281e683d302140f444d580ce1352269c06709a5025e04180968a2f022428b44d180ce134226cc06709b1135e03384d6858f019416342cb80ca0b2a162c06505890b2603282c88317018c0c5418580c606120c3c063030d062603181888307018c0c145158112145204cc083013125762c3910e87831f741e045d78fb6175a2eac7db0ba9174e3ed85d285fb021c17e4519811214622e8c7db0ba1254e2268b6892a3112c88546dd8fb21b7236bc7d90dad1b663ec86d8810301ac040494f92ea259249fc975127d24564ba8914926725d4499492d930625aa455c983115520a64b6882890bf25b442f48e992f64902411c97b1045234e4bd88e891a3234c46848c991a62322460c8d3118122c646988b09107234c441492b925a24aa48bc92d122d2436496890c91eb24b447a4881925a22024a4c95d129125064ae894091e72574479493592ba24d2416c98f1059250e4c789429277263c49d48cb9196254a491c8cb1245246e465891a9207232c48149219242254248fc94f123d24664a789189113253c444482792fa209a46bc97d11ad222e4be888a9017262c40549819312202a4b5c981101525a64c3880a8f7b25ac3de496792d21ef24b0c9670f7920b64b087bc802b20b400a482990520052413c8270029208e4118014a33f01948cf51bb824a018c8dd52ad8212012c8db520f80da483a8fec06923f9458e0479162a2bf023c8af5161811e458205dc08b017502de04580b687931f8c1e4511f80da447a169c06d05a514ae048852a85b701b416d42d780da0b5a16ac06d05a90b6603682d88637023c18d4313811e0c4a18ac08f06290c5e0478316a257023c8954319811e0c622eec7e10bb9065e0358196833701ac0cd419d80d6067205ac08b016902ce04580b28173022c05c419980d60662373c7df0dcd178e3f085e28bbf1f842ef45db8fc2176a2f0c7e10bc10f1e3f183c687971f8c1e543c58fc60f120fcc08d03f1452e3f1914aa22301b488852ab8d9e00d2954c821102522b64ae88aca54f01ac11c81cb032d40be23b902ea54b1d642a752a38d4a09a2274c06f09d148ee172923aa5431a2494fc5bf0cc148ee07f923aa5370b8c94d529d87b2225a94dc2e71d9d23be46588eea2a3013c8a84081809a020294cc59f0a9d21be4bd886e834304840d08182a52f0234121927ea52b04ac01a5293847203c2948c03309954a3e0c6813aa51b09f4159528b89ca186a944c113250f0d941ca48a191420bf2942d26304d947362be871690ab01948e640d390aa034a941c64f0d6d4a0608d857101e149fe08d927d8ae603c2422c845013549ee22d8b82a4f316a435b4081838e020293bc369244121864a78860a4eb1e1c2c6527391ba20e2938c061011220bc8f0526f890e491a8e5d1cb01a5) (ReplayFast.packedGroup 6 0x540e3ff87d2aa031af436b54ff847650daa03c665280d53f610d821900a202daa7dc5230aa953e647a8936a9ef1b0c181873ea9eb1ffc30a54f3901e14742a954f18ec21af49f7d3ef0e5153be1d4815d079149063b0944d0d7a24bc4a1872892bb199c920895ca9db1d7c35f8728a9d71d640588346a9d312bc2608034a9cf083c8b685d4a9cb192c9f052ed8122023c97654e386f21e2aa70c2910db1537e4998958a9bb00e442254db8116023c3ab82a9069146b68d68076a9b31c9484254d7852a1b72a6ac4a3228d534e35d87d922595346048808d0cbd3be6a688eff0a5e3be2a68c5310a663f12a67c58724955336a1c869aa9972424a084015802a0682a64c7b9079604f42ea496792ce531e48685d0a98b1d3c40954c38ce247c2a60c7430e8a1d1c3c054bf8c9a1772a5ec75d103152be3a894aea97704f410e54b98ff64a2aa5bc1491c3152d631e93b8a967202c441820ca9630c9418f8f349e4b3c941919072a95f024404585a30aa552b635e86d8a957024404694a4a95316d431385d2a94f022c046821aa94b16e433054a3932e24ac34e54a18052037c90d819ca93f1bdc3e9549d92d220d43c4549b8ea60d1aa4cc949118d525e4ad8968a92b25a449a86d6a92725243955491a7121caaa47d17d103151d62229474a90725a441a878c9eb73d6ca418f5f04063c5a7adcf5b1fc5486e048808d253d259601c922f24362592a46c7e31025522e4a78992a91320d44b45487a7222612a42c9090ba148363eb920c9eb73d6c1028f06a90707f40ff8ee4a9034a8432f547f86d60a1416a547da35e060aa3dc36528d551e602a80b6a8ef064c2db85db09da186aa3ac2f728e725fc4618426a8e30a2c14687d2a8df1f4c146843ca8db021c1a78856a8d709f416a54698d1203642d852698ac6121c26c92690a31519e3528688a8cb1bbc26b54638112159447450eb86ba08d48f5504f82ca0f2a0d7c1af03114136826868f0d2e413a826d0eb0d264132a30c241086607e2a2fc7ef1031517608b823b01e1516e08b823d01e151661b1832f28af09fc1895455806250b488c8174a8a7044402791b6931b26344b7545189ba00d2a20c06b2881513e2df9394a89b1af436d544ba86e03c4046843ca89314c42978ee6a88f1e2ca22c83512ed412682484d0a8873bbc0d78ed6a88301bc30b543f8232042c776543d8e260b6aa1dc7250a2d50e64958980829f011c0a75437811e0db407854358e961cfaa19c121024a3b62429c06310a550c602d8034a85f09d41929218a85b1b2ca15c7fd0fa550a606e80db0efd509e0548346a84b0d3c13a831f05f5508e11f81310339474611291d1031150862199160a83f1caca0ec45505e610da218c46b08624be21cbc33f021a02da1c7c39701b60e3aa0dc0b1043d50661b3846ea81b11eca064905901250443398905282f366c40b515b8ec6456aa0ac44d1729504e35d86d8a82316d431185d2a81f1bd449d892ea80f16d4a03540d9012188c339920528171a6ca04c92b132d501e31192050ba645ac4c9540588b645d2a01c161078d50062df865ca7ff04ac0fc4ac78ec2206250bca17158d4ff62dc9188a7f725249d153f986da11b29fbc67d0a554fd62dc85daa7e71d1c40953f1821e16c29f7c6d727db24cc4a353eb92d220d43c753e99156255a9f3c10f016d4f963e786e6a7c718849f0c5b90bb94f7e2919322a7bb19cc90284750d354f6e25b85e0a7b307cc9ebc3a508794f5648389310dae1ee42e853d38b7217829e8c2a907914f3e1d283c6a79b02c49e5c1f304394f264bf89430e594f1e3ff861ea78b0e8c9d453c38ffe0fba9e0c4bd0bc549e640f9278a77f19c440b53bda2d617429ddc96912921cba9dcc5b70bb94ede1d183c8942f105c50b53b5928622a29d9c971271d4ec62ce915ca75f25c440253ad8c92176a9d5c4c30dcd4ea63ff819307dd4e9e154914aa74b0c2421e53a38ec21cb29d0c5d3121a25e4402539f903e204a9cec6c30e794e6e22c842aa733148c32d53978ffe064c3238618a72b07cc32e53939106202a9c8d16b0ba54e3e3f38804a71b05b42f0538b8d8e1b1401a53558cd24d529c4c94312fd4e1e2c28698a70b18bc2e985d1027a128410f85570496161434f53838b72196a9c0c083010e4dda470c38911c14dfe3df8812a427092c909537d84c6096c078537b82de0f229bcc1630bb94dde1c08328a6eb0524106537391620caa9b8c6490d5d4dbe216936d918621ea9b5c3090e7d4da63ef8812a6cf25fc1ce88c3085948369068804a6cb0c2421b5363873a10b29b0c27f06294d5e044808326ad4d7e044808726a14d762258968a6b705bc1e5535992e6251a9abc5870a7d4d560428083089a4d4e129820aa6a31af4397520386da10cc901534f80ca23948f391a523d6002c162534d8112159c474534b8116042c07853498dea25044b0534780aa02d2354c1190d514d1642388dea4e7134c9398076a68708f408c927c930f018c2f88987229e062a9a0c7e30fbe0ad299fc6c90e79026e07c85330086026a99ec0f90a66010c422533b807e134c824d273245d3c6e78d853720914ce602580b4a66f04c495353358d0a4cce2df865aa66308fc09881f8a65f1d642aa532d87ae060a995c64f0d614ca609b83a503f14c9e11883dd03054c9637284cb0a06))) (q (ReplayFast.packedGroup 6 0xadc56a8f051fde3fe405b839702123fd475982eb00ee20e446e84d326af1afc9dd4ad5810a020c8af8319062a036c1b6836f016e10e47878f091e061f2c567c6ef0e2e285a559c7dd1366273451a8a9392d228de0418087115a0cac1498a1c939b1d5c3a98abb27124d7a4d9c451089e28cc20989f90ea6274a209ca2b0112020c4e68a350e9e28c49af894b11ea150425084a3145a16e42f081631366104c51b49cd9456022404187570ea62aec9af894b11ea150425084a3152616e42f08163139a104c56a4a3395961d4c51949c5938a2802556c80b1106082a4e2d609089228ac3ee808901062acc3a68aad12d223cc9ab8541138a12842518acf27ea2a32559d609089228ac3ee8089010658649c08ab312d223cc9ab8541138a12842518a591459586622496158fba4492567d609159d28a6221844f145129a6041808714d25854514561788a2113c4e9561585320caa567c64f13952ace5568a310e9228ca4e5cacf0826272a556c7570e9a2ada4e2ca2b0112020c0438aad0e9a1d245178aa9089e0a6419588af11ea150425084a3150616e42ed864d1566104c4e2560988925822b09c1f32b8d5826044808727464dde3ee938894fb25a4479853e94571f7404180872c121d5c3a7875514fa4ddc5155609ac121f74041808714ea1d643a88a3115764dde227912526ed58469af8299089e58369b9894c94f35834041808714fa28ac3a38299089e29e49dac32b276a4d7ab06c7530eb229f2b04c7dd2c2258343a687592c1229e2b08c7dd0106021c14c844f2c1f4494195560d8fba28ac3a58a332c134d7c35e8947129224ccb0454a9828a52a2b05c2970db158264b483bb0db1581e31f85da94b319249fa4a0194022962b02c7610f15280620b8a00ac07191c30b560186ca0b62affc931113957f6017801b056901d603a8001001a4122afdc27d05ad0b1e93982c6abf303fcaa355e9890600fc17383d92bd220e446e91b909a6034416455f7a35e48baafac61b2be71f441f855f1874a10e2af7c48309a94b8e0cd92e303c157b608780b8abd715ec1b787390ef9551e9399546abd306b403c55e784e60b7c161552184f65482af2c05702f150562209414abc7128ca2655e188a2114c63155df8236045c35855dd82260e526d8c43d065e45526cfcbc11b3e361c6d88ce72bb70524a0355d99b22128c6b555d78dba5756a6f878aaba71a5c2c755d184e60d74161533982124ce2ae7cb5f16ca128c5b055cd865e572e37295c984fe0acaae3c5b90cb9571612193feab871b3401a511b8fce446c40b55c18cca56fe317920cab7b12142978514a2bf0a148af55bb86ba0f548e555b9a8e21f4c39d831aab6f06f407e8072ab6b1d2c36785210e7956ce08b826d071a0e54ad8c81f2af956be048806b07d20f848c387d3093a00d2a9ec01f091e54a41d1953cab5b0914236477b84fa0b6a3bcc77901de1deaad5c3090689503e35d94130ec6503aad4c7c70f821f348c395a786ca0b52913d22703d1569602a80b2ab47189c315862d1b0920be04280670bce08bc41792e6ab435684540862914fd568631786251535567e2d88510aa7f1bbca9f559d920e249434f554984e65522a1cd4390d3d566e112810310a551b690c88a728d956661e692029e53020c0448f28ab2f192c13355958466564e2f88184a68301bc00b80252682398aac8c08704f6209aa20d4411549563e3e685e0ab1b008c00b81790c9605caac5c3dd12d9562617b9114ab0f01bc03587cd0f8e187aac2c76308b6517aac1c6ef2a81560613d91d8a38f0d5c8e3523585c248d2a3bc7ff28ed55fe00884d8aafb1d4c409554985ba5522abdc1f32a8555e647191e7229a47ac0048184aaef1f343e3861a911f0d54042888eaaeb23ac44855738d761b5aab8c35d24c155be01c91c0aadb003426c556b90c6060aab4c7e7102d559e291873caacb1d640588556aac711648c1556181ca035c0cf826d1d55557e48389252abb199434d527380260014939555b827a556612581d6aaaf14b42654eab80d601a4755533b8b6a17428adc4832675422e22d908a9d5b1fbc8ad4eab9ea23aac0da8ea983523aa2755c06b1ea201a40d2cead034a3aaa7a8c1bd037206b47a85555859621a40c553e587e20eac23549ad83e60862207d50b135910163ab82a927ca0f121fcc40f080a26bc1fc89b4880b0fec20289fe881f26e4502840f1475554e036806b07460fc2aa8d551082a102c4ff5551936a10244d7554f85ce3b4aaa6d3410691552e41f88e3249a1342aa4c35123b14a760d6929caa8f209416255458636550e1d58438aa8309cca9fc35f058954f62ed8176aa77162c8efd1df11f954e63648744aa6f1c1ca354adb95c6103456d553586d60a14199915f0e8e0e42a99c0dd01b61e0aa98c11704d6099c35281dcaa5f461c169552d845604940c5552b8216084c05955298b82549e24e87d2aa4b035c06a848f00b200d2a91c1c5033154861ab82caaa3f04d4305819ca66b146c99a551d882a102c5f9551b8c861abca208596aa3315ec39a849d0a55545e2df95158f6e1ecc32e865b03c6144c21494990e51544e0f195118a26197aa87c96912921ca2a86c2cf07d926b64d689bd029226d2a85d50b13aa05144f1550b8286050451f550980da0b5401580f0aa0f1fa440255058b6e) (q (ReplayFast.packedGroup 6 0x5192536c0fb259d29a61b3945c946b08f4a334a33823648aa517c2312659026607d809885f30d6417c4a2d820a442a515c56716d1263e2b1898e93130d6c4c449838072260a500c05b2b9927f62ad95bc93a71d34a7b49cb8472548a4e2c373287926ce124925691ef1994a0846a9847a1aa20d0c063034122e622189ca915f0e9421b46958e924e72346c6fb2b5114d639b916288270dac8954397816a01544d941b38366020c0438a8d145a4ed454441b3945a0a64544409f813e2024500880f010a020c04387530e8e1d443a783970cde104c34681b31e0a14d4295856f0562195c5178f228a6b06cc3a987470ea2280404f88090e9e0e5c33784130d1a20440418087091e3cac29a879d1e6106ce3a987470ea2280404f88090e9e0e5c33784130d1a021404381b30af214ac32b801f091e3fdc9f385351ff91a3650b80c914da15e429586570066127424a8ad48827020c04389f513a627f44f743978e9e1d443c28a7914e906ce3a987470ea203243a7809f1402203c042808714d206cc06e856f28f202e405b805313663fbc838906f04261a3435a84128367203c500809f0ea61d1c3a8874f14d20324043852b0b8a00cc00f848f072e19740d993e72a5641ac83786b50a6a1a34539441394e619ac5414397810e0214800801f091e4f9ca95909921561ad481a85350d2a29ca199c7530e8e1d44064833301ba2adc05c43338ea61d1c3a880c90a562adc00f80ba819322bc50b80b6813f027c3a389c50e922aec500874d146a0a6406441b380a60ada064c083010e28d422796150655027e4e28a010fba022404183970826027c47b8f47146606cc041808701123cbc51580bd00020324063831d0eae0cdc1998abb1e4e3ce49af8297070e252c45a88b911ea20f4481853f00ee163c753868f0a1e3d12519c09f11ee020c044874f0ea6280451982b11e4d28ce3a7875314d123de50089c50fba28cc47b81b2946314ac2dc8a29891e178247bc74f140227141cb8a33013e28ac296880f0106021c47b8a6d146215bc5148a2f8106021c79880851e0a3ccc1df8ee104223c4c35a8693145e0a645544a31813e021c0418a01145614b41cb89c5146623dc536874f0a5600cc00f8a3094db0214041915f146e03bc2bd8577062a0c5c14681f30cba3c0c7878f090f922b3a51bc52b0066126c9ca831891ef28044e28a332c2e23da518c2b714d23c8a514c2b11e45285e00e801f13f30c54077852a91ef28044e284130112021c38e8a1726ee231e35f872e867f1bbcaa3409f940227141cb84130fba23dc19f809f036728d42278a92813f06cc087880f02161ad4084810d01b6104c19f8a2b0a5a022404180870e9e231c04f89f9214e428c8198693145e584455449fda6be0a64b0649f981b6104c8af8315062e09fc22489fc918f02f40008089010e02ec00e8053062a429c8368ecb214640cc51891df221506ce209833f145614b405c81b3146a113c51b88c71396273453641b3945614b405c874f0366273451441b38a5a02dc0288053009602e40fd87dd017a000406280850112020c04389f9214e3fec8368ecb1ed2084c5189033036601cc41f888904ae1a4c53e49f98a5a02dc00e831506da0d8c29680b9016e014c534808501123fc483b907b042611dc81649cd83e6197a19fca2b1022203c05e80010192031c0448083010e0c743ab875325960cfc19c8abb214e41b4849935f052e252c1c388f5116a22e429f883d120601dc2c78ecb0d1e429247bca01138a0e5c2098a2b0a5a02140438eb301ba043c2958033003e123c24d865d139a22bc05d8ab7042a28a42f08acb140228ac29680bb156e28a43a782b711ed27363ee8753014a27e422889cc9d6728ac2968085010e28cca3c80b9016e007400f8053136614ac077856f062a2adc51488f7159728d45368a37073a231c2164ab783e62ace32e87d1087923de515880f010a021c3a788f714d23fbc838906f04261ad481486931552128c5414a699d9e28c614b8293146123de04280890106021c2a08ff711e223dc0f988c31162272c5344a3388261f7422489cc882728ac0448083010e2b2c519874f089e104a509c9b32c2602ea4e5c085010e4d8a4d9c05127a522be06d80dd062a00cc2954397938a280451580890106021c4d98397159628cc3a78413956e0a6419588af11ea150425084a3151a16e42ed864d13950e5e50089c5136628ac29687dd0112020c04389cd072e284c7978ab30522014c05d880b26e6104a559c087011241b40418f2f0fba28ac4e6852d1d6602ec0288ab29d67022404380851ff6020c797821515670efc7b44a13872e28044e28ab30fba26cc4e6915f1d66036c18a8317003a09fc3cf89fd8e9e022404189fd1e523fcc79349fd8e9e28ac29680850112042405d8a13086627f2759ca010fba27144d989cd22be0e5c559874f1d661e7c158808301123c9c794874f1fe73ce416e8ece9d7316041b780f09d67457c3a78a2b0a5a021404480b9016e00740258053062a0db41b189fd14273fcc7f88eb91d9d27f60448083010e084c7598eb9142627f49da8ecf94260a644fe4eb99d9e3ae417290769d9f0b741708ece9d6742248179080872f28044e28ab30e9e1f7451589b3139a14b405e800d0002032404280890106021c2bc852b0066007c24e84950cae) (ReplayFast.packedGroup 6 0xc6a70fd24f0c3d37fe7ae84731ebd372e0a482531ec5350e3ed862f0c4641dc69f4d418e2e1c82699c01d00360c6c07581f8994f036c06c831b005e07e204ec7310aae12e404e4b9f825605e25ccc403194d027628d87310aae068c28f852d01392c6e3148b1a96df1f745cf894ba6ce2e72487c1d70ca121ee2eb890f110604fe1298208813b024485184a12662078c1798513063a204c3e287bf16de02745ca90eb1ff60d8c18d8025005e0a14078817907ea088411b887b129601046998205176a0ff45c3409da1464cc418e8b9906c60c6c012802f050a03c40bc823710f6252c0208145029204fc4c1809d1092473c6a18dcb1d412e668519331063a0d2c7fd827f20520c6c07380eb069a0dac01a93ff023e2e640a58145029235044c1809d1092473c6a18dcb04d63a826e5c4eb0a0a377c6f395951b9d350e7388e83264e38e26a0ce031c16383c6ff8def1e4e37e25ccce2d1c5238846f68e2f1c3e384c2af80fb046a1e1c031925296df02444098513063a2dbc1b1834b1ff62e641488cc9199a49046674b6f8f7e1f14851933106360094017828501e205e41fa8221046e252c43d80411a6608145b78b6d08be3a0c3498e869a67394472a8e4d1c62392407d855f00c60d744224b9985e6144c7fd90291e61068e39886590a36147c1798091063a07dc21a8433060a204c0d190a5006a2b0e2d089d98976155a4a5ce2d1c521a4c70b487b9c16383c3498df483471f7c3df85130a5a005c035806d00de05e41fa861f034616142a1887b1a6601bc036806900be252c561814913f60ff44ec4ac39c5a38847118e1b1c4a373411a804306ba15a407a8844929701b40358e031bda37bc6fc814907ba276243dca3f14923fcc5278a430d7a1cbc33992471295068e037806d00d601a402f852d0aae128443d81a31586542c5cc81491a672a5c1fe8a5c973301b40358069130627646ed8dd707ba373a561ce2d1c52388470d8dcd0abe03ec11a835d29b9068e7018dcb1bda381c7058e0f1bde37e411a81a3020215a409085f106ba214a43dc7df147e29247f98a4f14861af439785b5277a251a398c65903c6146c28f82f30122144c0498335066215242a380af0152428c5619033101a395c852933121121b9c35c87cf0f8e1b04adc836b07ea429c3ee8d4310f611443988d3290f71f745cc473188a24dd443f887b1292230c39893630eca35026a1cd431b01429e6578b7719c2337c65084470eca47fca4c8730a11341ac3ee90a70fba40b45ccd077173141ae6578cdd16ee422467050338122078c179851310261f543ef8e57214a41ac81990a7972a34ce9b38d32a067078c72b87d505e61124819814926ce2e62819d0a3214e03ac9ff826b2065429e851831b01e200bc11b81792067385c71084771c3d350e5de8d4308a240ca835ccaf19ba2ddc8358ce0a14b0c040fa80f09caf29144f4902d15012b0e04890a3066a024c32c81e305e6144c72b8ac3266242943ef86e70f9e1f1c36095b906d60fd48858b95214e1c7c69d512b881a2ed2885cb73195a33346658c9f088e1fbc3b2845f23fe485c40c50a583c60bcc28990930fba2e548539071172a2ebc8528d34a1d734ec84c4b95888611445ca4d3b8fba25fc9b38943274634ea750cea10d1e1a5c72a50a7889234e45d990a5873a4dbc9a950a386da5184120802301e142663ee90771a71424e6648b73195a3334844c7d920d71af422393ba958702440fb830503ea05e401a826b1585395e72b87df10261c7c4104f839ec63de43498f7e958701ac03481d72aa12a8e4fb8ac3154605243b286731f052c1658784031609395e049906b1cad41ee5d083fd17052e7e9b3897f173e250c9d1507788864d9a835c7db03c60bcc289906b089240b49b38b9d173641c635e93baa0d71f6c0f182f30122144c18081f501e241ac81689ed20df1af4836c449277541ae81689f2a09b10345e35035881a2f2a819c149073a4dbc106502f881a2af2816c7db08a20524a59502986de1dfa7fdc7ab06de494272bc65903c60bcc2898e5703ee3fd2794c6211e521a3c34b904d0b9e3d92794cf2921ce1a448254ff58fb63dec7a2c97f1186250c7fb872f0f761af42168cb09e631f6c3d58f309e4f0194083823507ba157c8e44e578662024c0bc8f451cae20343ed81e305e602442898ff5006a51c417f83050fca03c499882371e4e3dec4bf892d1186250c4b88ff7100a1cbc35e8cec9fef4e6c6594f278c423c9c7f981d909f6580a7fac9d504a611345564ff38c5e188c66d4ff194ae3da62018a3a9caf204c3d58f470fb60bcc04885131cae00d41828f319ed23dec7988fef925a4eca7bdc44d08822dba750ce530d263a827b4c7db0c5e3cc67988f2e9caf27545278a5304a61d8472b4f47846e09aa7a2c36f23693ce620b8bee9e6732cc2238b7c9e632e042238cb69e5f33e467b8f2ba7124e8a794c5cf1ef61a447b04f278c5e18c45874f258cda539a791c1012a753c4e02d93249e07091c9904ecf84524852450c22d11413b2e08095d2905f15a4417481190225532759c1012a953a9e173929c96d352c47924ad58b7e4e5a567c06521d524163f88904959715cca3449878466261a55dc35124752aa608091c295271d34ad54a8380ca564253ec22f03d129e620c951c94eb1f84a824a738ad6)))) (q (q (ReplayFast.packedGroup 6 0x3cac5518aae93db1f748388db513da532c0a48f2b178927b68388f2b1b45252e22a89ed006a485405787dd08aa3cbc0a4894b08c62b0ca254f6180b6155a797cbb91c9319cc555c7f123e5252ea03894a9517112428d80910a3e2b2498687dd08aa144c5458035289633d42318aab20e239248da840d1a2b2f1caed8da495572aac6c984031a292aae90a840d153f2f2caed8dac951701b407289f387e211b24f6caab151627ccaed8a9e87eb19743e8843908aa0c142e387cd2802147c179851307ea27b470f8ceb27461d844a4899510321f9c3f88cda99d711345bf49eda4a2024428989ed006a33d47388f2f12fe24b44a1897119d63c9e66c87e70c4a201278fc995240933ae838872d0ec233aa755d20519b1372e4a48995103126d60bc803500d23aac4da43f58cba1f0c40987d108720c1418085c70f9a500428d851f05e6024440f8ac907ea3c7c5b780f108c611346e54f1fa4a2024428f8ac90a36144c8388ae1002e03c42318cf51c6f33b468fc403194533d62638caf85561b9a570c09102f200d4137903287eb11545278ce116fa333466c803529fe094ca038673015e3fac1018f1e813b0bcc28981e3013a0fd440f8a5315c21f742248ca71e56078c22482f3081a1f749b38d52994f103422487dd05e63d82570cf7b24a2144c1798e3719ea3cac9154a878fb63caa529ca8708922a1c18281f70a360fd440f851f0122144c52987dd05e62ae4566cf2b081a2b4a55cc40d15992a1e18281f707ea207c28d851f05e602442898a871d0e387c5b790a5006a169405485570942016c1a595df0c423c9c2268971271e2e02543c30503ee146c28f82f30122144c4f68a53a14a00d42d280a913b127b65278a5714a61f5c79543f5a4ae27b46998b9f0a260bcc0f193311c72146c6578091194e428c81483f51025252e1fb8d1e87eb1f143df83f51296110c228907a92971f7c3ee894b20e22b8454381491a75252e3ee894b150e05249b38d38950f38b471088151c5d27b692b851b0a3e0bcc0488513102627b48148a8707a70c140fb83d2950f1f7c00b8b6f150e2e7c55c49ed90260c140fb92570a36147c04885a30d5e1ad44f68ac981ae02a491d803493db1f7c0fa84330fba0bcc0488513214a099c02f806900d601b40378b6f2b1a2a1c0cf89ed029238b47108e131c3638946e68e29046a0d742b485f1020201d2560c94f128d2ae603687c10f7e01bc38b87df0fba2ae44f68ac9158205243b18e2ea4af078c1798513079e4da471b52518fae1f6c668522b99f23fee20b8bf099eb32cc7fb8cf508b223244cc8f450e3633ba7a2c76328bd38de7bd8e710fb63d12657cca70b461ad411b81f9005e008c18d926706de1eaa398c23701e10f3e32c851b0a3e0bcc048851303ee10d4219830510260f3c1e9d0a5006a169405486b50aae045c91543cf8fbe1efc3ea806b00da01bc5248a4f14ae28fc1fa861f0d7a1f9c51d8a430e5e16d44a3894f07a60f3c71b409d83c6146c0488731013a2a9c9988ca71c72428c7fd8caea49f10346c24ffb881a0fdc1f58d24995f144c1798caf16ee331c67084470fb6202c9dd88c90f7610b2553c51b0a3e02445538ffb248f2914920c40d15613fee18281f71ff600d48b1c4c70aad2a9e18281f70a36147c17980910a26458c3ee8aa7214a00d491d9215089236d291dc5a70716155c915c05b069536d6838896927f636d28b1c2f30a26458a90ac40d1b75458e66e8b7719c21f6435e844d27752a9e5558a45154e2dbc8b151d189721b9a8e1c71919bd46d62068db6a2c71f748384adf80c6474204ec731013a2b7c2cf8820a2171d8c88d50eba0e23e0a853c40d1b252e762218451173942669c9813ea11341c44b493fb19d540ce03580692ac226d60eb89b49ff70c140fb90a5006a046c155834a87f307d42198adf0a3602442d090a5002e2e7c1fc4ff5a6b2541a1fcc06d00d601a41f583f904d6075a7c1cc23082236326c5d07112d24fec6c54f65a7da1b62726c38327d52ae6838896927f62ae269ac6210c5e188ca204adf8a26155c7268adf097234d27b1c75f220d34d60f182f321261f745ca909920e24d9c69a4adf9c9a155c25c8ade9ebf1e94372834a9e4f241c4a285d10f721cba56fcd33173e329c99881e30a263d1c56f8f6295c34d9c5cd4adf88921f6c25082f315c241c47938f5f10f629e456f4ae1889212847938f5f10f629e45704f638a26078c1798ff49ec34d9c6a84f5f83b614140eb4f278fb61884317863103b62ce48388b3c9c9b155c28f82f303ee0c14726855709723c9a798c44d16f13c9e3ed830503ee155c25081e30a3e0bcc048851309762e7c01a80d71e8e2dbc0d189ed029221ec1298f650d1e3d824f6c9ed20e227ca743c449089a2dca738ccc9199a39563ec90709c9b024428984b9097600d4543ca3f1516278c54387dd08a241c2207c06b00d207642078f829c3f11345be487b829221ea5b7c449089a27520d1ca4920e2293a04ec1a3194e34cc04e8b6f1c3d392668984031b19387e28d86590b3e40a49bf8ca72662078c17985131c3e50547a390eb199e2dcc6668cc50ec219cc129906496df068c6538d33013a2e7c5b74dcb9702350e2018b6c96df329c32c859f1e8e4dfc9b493311c3e078c17985131fea11246a185091b962dba71cc28506d6) (q (ReplayFast.packedGroup 6 0x152405786e7006a561c4cf89a51342266c4d1814908a208348b688f687f30fe41fa49a787ea07dc28f8305013a0bcc0488513134e00d405783f987f22a9a4d3c9a713522dbc72a45438a864fd2a34c5092ac9519619a86e69453024401a817314514f6e2058b38a51f055c947538d81da11b2488c9110d354a5604885db0bba123c94a4e1f8892387a6d1c40d1b8134ce262938c95731f5c3ec8cec8b4316e432e8ab90a36147c0488d3303e207b455184b72aca17842d0816d01e20bfc6d14d338b72197455c8d33205f519409593da9573146c28f85b9012207cc0fb8a91002e51920d1d46703462ae4838902ea8cb12dca3254678fae1f7452b5465a31217843268172952307dc18285b9214a00d405484c50aae178408d8a90a8bb10246265441882e2f92a1ec01f0569504625c9564a7f7170401a53ed8326580a9b3c6210c62188c59e93671b594ef62c29564a76b1fcc22d8818993f100c64f539d84b203c29cdc4a12a014e5e12f8176a70b25c44bc890712564e12799c4491ef52e765ce8f32a7231fec30a538185be1bd29bbc90d126d4dce2268b7aa6df112499253698b8600d29b3c1930c2d4d8e3e687c70c294d7e3b1918c994b100c652532d88063282654c40319514c962268b80a5c74eec9718984a6431884312861519b14b8e3dc9390a59f1f74838904c9feb3fd4a7652cb84a6083a95ad393041d4a7648685d4a4af1aeca4a523b92121752915c94512ae1e22903c7ef0ec6205a8e8c11b072943ae23183eea1470d747534cf18ec21d94678509388123102844c45b280d41be2e187d2a053366c9024ff782520fc27f8cbe9082e3392795c5c3032a4f1a726c79d0aad362e6cd94049297207c607881329fe252a6a7c10724a53526204840d1895351e20b8bea996b105c5a14cb1882e2fa2653ce871ce1303e40f86b492971f1421c409d813a1ec665880910a3e146c05887b11b1607c40f1894b05e6144c653834b04fe368c155805b2aca16143ee8c0f20ee32d2607cc0f19671f7483b4c0f8fba353c60784491c99329e65880910a3e146c05887b11b1607b455192670236155c6598ca6996b11243ee90711e56351a659c7dd03c60bcc28984b920ee10343ee906f1a91329e0f18ca69963024428f851b01621ec46c581ed03e2078c4a582f3196a3fc413f8da300ae016ca0d95650d5a1f546588cb29fe32a8c058809106960d8c933831b26fa169400e941b265605da6c5c21d043619742e38d8b069609fc02b8da29b172a8c1b181170636499c00e825902ed32d64a587b10a36147c0f181f103da32d26a0cf3919ed32d605882f3012232cc65a834b04fe32c46d187d90fb60aac6644cb5a0522a8c71c80b106c6499c18d811b051a155c41088130f7e1f7c2768d4099630bcc0488513052209fc6d182ab2112110465a8cb127461af47b24d77a5c6077a659cccd19661f6c22092c91fed34e6221936295470094073831a8f6302c428d851f01220c040f98305279a513c10d865d025e272c3e487d1087208ec3d88aa2995b3fc42068b9587ee298a570c449159b4ad423f4aa3806a29a4548c0570695252e28d851f01222a443de80b1043a086c32e812f2246207c4a5801d2476057c18d80eb04d9252e6d1817704b2252a548c0910a3e146c3de80b103e207b44a5831b1b460d8c1a5805b0b3e55924a5c02504fe23841a547bd81620c040f98305279a513c10d865d025e272c3e487d1159210e4a7f823b0f6301b44f9409d85e6144c04e865d28021f0c3e685c707ea1ef454887b1172a2a8c3ee851f05e60244289894b1b152a8e3ee8aa31a711ec66568b73199a333c22393a31e5625343d888c908b2109a548c51f05e60244289941515222b344098ae119ea428c6d14ae18fba43aa566c2f31a7235dc22c92d111922664902939f1b012a4617980910a26252c84947bd813a0fd432e85c70f9a1f0c2d994010a3e02442898a9115c21ef44a582f3159946d63b0911aa25f1d7c9e447bd8a3e02443de8cf51b4609fc37385491ebe204a3dec4490fb60bcc2898813103e41c48da912f0fb60bcc8e881490e3a1ef28e8c40d280e11646a4512f881a36923decb9b08b21ef2570c7db0a3e0bcc048851315c23dec4a59088a0d709fc3734ae18a3e204c7bd881f05e6144c8358cf515c2428e13f86e70a923d7a835c7db20e241ac6588b7919aa41ee339862308b2094c5e0d205281255723decb9b17820e7496886bf0fea1ef2819d12f0cb92a4604e83f528020bcc5488b9d0fb6481c551c45915453cbe4868979271d252e67a894b1b453c9e27685569b6b188c0a482532b3a23da6d1c31b01ce00d25e2c17b0be92abe98681da95470e74a394a919e661f6c49689711e4e33da4a5c27f23a10fd632e85c70fa21f343e487c30b66500428f82f30122144c182843910260fd43ee894b103e2a8c7438a91214d2a8e28f80910a262a8c557803519ea2b362248acc97731d848c64acd8fba10348388f2b1b852abe3ee8b6f15992a8e55c803508921f740578aa302922ee44f68bca95471f744c0890d0baa1284545c59d0aad27b63128fee92970c14180851b05e62a2c814844915161f7422a851f0122144c4a589ed1523362c67a80351e562a424f6cd811c9235da4a5ca8b0fba146c28f80910a26252c4f68cf502f200d4036806f0e2e) (ReplayFast.packedGroup 6 0x2442268d3b103e4e7c55987df03c607d44f78149101640b4441809304120d1c4d2824b259d27be40f87db0a263dec7f7862113dd4b3e35a856f11c13fc67f8840d13ad48ee3b28db8a42b1a2c69d516d81b603bc1c4852b068e007c05a51458fa2196421e50778f622e0269dc71f1a75395e44188d104a6113421e843703c611549a9847f01260de41a34d3b8346027420785131cae34ec79ccdbb081a338269dc7db1e7236dc5df8d63089a34ea79ccf391f0710345bb4f39889a10343ed8cdd1a7632ea72bc7db013a294c20785131cae387c79c8dc119ee35b45e58149094626044bf88f5121a366c29e85d726ce1a3ca028d2c9e73387c7944e578fb6068c04e840f0a263ce472b8b81178e2eac2518449130225a447a89351ac1395e3ed844d04a63dec405814911a2220c09f820f03c6024c21d834708aa395a7bdc7db19da330c69dc98112d2128c47a89350a8234eca264f39813a103c3178ca7081a368e5bc8b710d7a128c6d14f298c5e1f6c7f74e5786f211fa6d1c6d71b3f44a49c74d99921a175a6b0d5e30a8234ee1488093069134d633991f09a2b4f549d94ca78c5e1f6c2268fee97df32f465f876507f12ef62068b98973f0fdc6864b9da14e33320d1c71f03452ab62048c1c954f10345d54a9f83c65002546c41717c52a262b7857b0f552a1e38c8cbe949f171c0fb865c948f15bc295490999d24d5c67341a385e602742078513149e291c5278449034616fc52787dd06020bcc04e8a53081e144c5438e551212188430a861729ea1f2c3df95ad0872078c409881f1512128c4058981110623d429e8a8d179618bc5de4a8d8292082434b9214951335b43178d60950f068c2df8a4f05e60274529840f0a262a1c31086150f7e1fec409881f151237043178db295131f749ab840d1b7d2a1e6d187dd277626043dc890d0ba6052496741a3949e0bcc04e840f0a26068c523ce87148e3e0a0d1ca4f0892068a535c6732abe23da0d1ca4f0fba0bcc04e840f0a26068c72a890914d62f2c6b68dad0292128c2da923a94d718845208a3f903e27be2d486ae921339543ee9035029210346b6887b894624242eb41a3949e0c1418082f3013a103c048851310f6207c4f78a3f0c421acc35781190ade068c8524a3f947e05248264a3f8fba10346d285b5290d21ee6d187dd05e621ec5208db70c46369243dc2f3259e21ec0f1840d147e115422d95451a5127be4f78a4a90f710346b38db71b4a36d443d85372059293e04e840f0a260bcc65389f50fb6293a533c3ab2859295633994cc94a712542bb852a949f3ce45278a51889a32d2527d0711a8d292e32e87d1087127be18282f3013a103c289845508661974a0087c30b8e126c409852b103e15bc2bb914913de103451fc449147e3634523ce55214d290631786251b3241c46cb4a3f947e2a7c6dd4a3f8fba41c468a8db693df207c22a82f30f4a28fc1a58055009627ba51fc455009e016c4f7c51113ea4944310871d147e541c4f7896e947f4dcc6cf907119dd27be6cd841713dd27d667693251caa33da4f7cbed17de1d94a2f440f83e6197455987c30b8e126c18288130a56207c06e80ed229202ac10e821b02be09b204ec09d156e103a4eec3f71a31275e2048c3c936b0fdc5c849a997e60ffc65549a78756118c21b48b9889a350a3d8c40916ad103e38f840e8c3f238441982a30689103e04e8ab303ea078c28d809110fa1ec43ee840f1d0e187c5408d81117235f24d1c3450522268230fce870fba429c30f89e3134a094c0498aac8c3f1f7404888e1068a0a444d08f82881f024404e851b156607d443e865903c6268c00b806b00de039c1378b9f134a024c2a485471cae3ca430f843708da4f1c20749a5802e009415a8348881f34d4207490f852e268230fcab3002e2e7c037806b0cb21f143e5861f081e151c3d08346881f09bc0358069121e103a4d1c091013a146c55981f510fa1ec40f188e1068a0d1c14880931a9240b422487dd209a268635e899fa28a1b6243ec5a3103e204c3e287bf086e21f4035806d01ce27ca43ec8e107ea0dd43d547b1a4a2027455981f503c6146c04887b11d0e331c5b98a3f11c2202c1a3888301264d4a3d8c091013a147c28d8ab30f6207d40fb887d16de23844198345050210dc22a899f089a2dda4cfd3250c5e46343b2871d26e521f6048809d0a362acc3d8925103ea21f44cdccdd148a22e635e88e112d20d1449a94e090fb027455981f70a3e024443e8025002e01ac13789b490fb0274048851b156607dc0fa925103c623841fa8345068e036caf280930a92151c7a38f2927264d4c7f78b809067238401a80af068d1ec66708cf7199a387c5be87e70c5e33dc52781e303ea23841a3809326a620cc43e43f98d7a543a1fac8e1284e03c204ec7b107f202741fa88b9010a0bcc289899b1342268c224899e9347290452a8f7b150d26863ef939e93370bcc4cd499f9342267c69d499b810a266c3ee89a1133e41dc53349a18fba021483b89dc933f0214041902c933729044eb899b0fb611349c9499b93ae4d5452343f9813a0fd445c808501060bcc28983f90fba11248388a89205a27ba45cc08501062e7452889f5151a29ac9ba936d11710fe65258f7b1ca90fd61fc8a5307e90fe6182809d010a020c048851f07ea07dc4d383f9066a))) (q (q (ReplayFast.packedGroup 6 0x103c4a58b730fba2ecc5b0844f0a2625a44a48a4b176231ac38c8bae98d72ecc5cec7dd1513113c5d1494b881e2e742078909013a144c63583d30a561c646ab87dd08a235ac4058969110625245258d59012a2a2440f8ab3129635fa6b5cc9f1905355e62a8ccb24a235562298c9e98d7103c04e8c6a9917014c05d4c6b8a2631ac66887dd08a2321c63ccba31b1931ae20687d718aa33242298f7a881f242455b809d081e31ac81a809d12122adc2078c6b0fb6144c63c8719081a2dac5e4844f193d31e604e8909156e103c635840d18d631e42278513175621f45e34c798fb62d94ae78449148131ae3ed851316b22df4635871916f6292c4a4935c98d72df42898b7116f22536225887d89461f6c4c0898520e223d44998541064a578a207c71f013a253443e840d08a2144c64c8d6d012a37043ed84a3081d175e24d952687fb052422887db18f2324c251898107fa243463585d70baa188431285b329ea322a43ec51318be114c38f887c929b1c7c4a64cc19496325a653cd6b193f25a4627c949149525364a68909013a103462787db08a2260448688f51016220c0a48513193e329c04a89f3205a14fc10781e30b0a092c32e86b50b66174c34b8db6994f1f6c5d18d66993f1f6c228880b1106052440f8ab303c640b404a813f1ac5313e2288c7b13e632525d6c6250c5e365a5d1c2991341253638f894c87a700cc00f83d2951303bc06e838d15112b262018c4e94971afc3b2872894831af4a4a494d929a0274af08ced0d7a1f6c4c28933198627b625186d6929b02744a689ed089a27ce25186bd0fb652524f6c5130fb6314c229871d17dd25360fd87db0a2632f462d8f31012a202c4c0888311ea14fc2c2894d03c650044f68cd4929b4d4c1058cdd0496303a4a5c1e326a5242604e851305e61c7c48489f314822eb4145894d17650a2e4a58a170192457c048828a929b20245b08ba3175e0a649a88947129a24cc458944d0a760caa520c1fb0cde3a1c63a8cb91aae1af49a882991ec927ce484866b0cca19b44f98bab1ac607cc40f903293e7027448480c9142e252c33586650cda1034520428b946e07cca27821b01de03b429291490cba08748b3828b0f92272c4f94a4196e22b2465d4909813a1c7c4848a41175a429c20687dd22be0bcc5298513190e112c5254bad813a252c38f8a170192294c5b98a3703e6086c292856f043a132c0bb81d103a61442520c909013a1c7c1798bad0fba114452087dd05e6144c64f4bad8a260274179871f12122eb2520cc851ab629046c44c9f88a239549ab871d1b0d2eb662a84531ce127e649995e293df317c229887c9213027438f80c922be0bcc529851313de27e43ed89090892292c5e58d6d1b8207cc10e84a30cba04f44c085b32539292e83893bb27922f1c35c86bf0eba07cc5258dbe9213242467b4ac983e6087410d8ac184c205da4fcc9ef013a1c7c064915f05e610343ed8a530a26242462f8b7d089607cc10e89810cba27e409e890d0b66174a484c7db1212112c62d8c5316b2128c9a881f3043a251c32e813d22d616cc2ea4909a7924eec838875d0d722de448481f314971c5c3e4865c93df02744f795e10fb61c7c179851314962b0464c8d6d14823702560cac90292113417985130fb641c46db8ac1103e484c9714ac98a260bcc22687db20e205241298ac1992a359c40580951106083a525c1fb13e9290614c80952c1d27be04e871f081a27ba4fcc6210fb6144c32e940109362904295881f1ac127be226851314a60bcc65387db22be27bc43ec7db10f927be83893c927763374484875d0d72207c9bf8716929700bc01889f890fb317c6748cc109461ef604a840f930223d42a043d3893a123c1e7c2af0dcd0276207851b013a02441e78ab303ea07cc43e83d30f7a19a448747bda49e331a1e9c6650cda024443e89ee879f103c28d851f013a293c0488301060a1ef456483d3079e19a45da89e301e24294525846308062e1a1e7c3d3081e0244527851f060a2b2428d83cf152e361485285a312950f3e1e9840f01220274527851f060a2b2440383cf060a0c04179851b0a3e293c04885131502331c6c087e701e200d48528a4b0cba118c2d987cd1a2233d41cd8d7d0d7a2b049a843d3881e024404e851f0a3619943368bad149e0c1456487bd177e27ec2d1881f07a6252a5d6c09d0cda199420780910a3e146c3de8f83079f207c891865d081a0f3a5d2cba5193e2e8c3338bac993f19a43378d54974b19ac332866d1749277602980b4881f103c04e89dd193e3ce65da866f1ab93a1e6ad866f1765327e64f840d16e5327e337840d19712776335866d154e2dc24d2d16d08d9068e0d189dd19a1068e2068c9e813b26945ce809d081e26940d1890fa2562dca0d1c09d081e26940d18e870a263ce43ee840d101645146c2939f0fbe36344878c2aa28b395c1d589dc9e733344928880b1e72331c9cf87df19923dee1fc87650e3a332a79cce570756327a6d1c40d136934ee1fb8d24934b068c04e9215134a34ea6b0c56f0d5d34ee2078e1f228a294c79c939f0f7e35243ed8cf726423fba4d2d215013a103c0d1914514a6144c4d287db13de4e7c3df87df1a7611244c0896911ea24d42068bc71756128c6b04d3b9702368c31086250c2a2dd24f7cf83177d269604e81a30fb6) (ReplayFast.packedGroup 6 0x19bc38e8d5685370bcc9a8409f813a1d44529874f0ea6144c3b4809f05362f0c5be8b67174e0a64227866b29a90a6e3a8874f0ea619b43ed829b05ea0524228833305320ff64b48985126a22f41e087bb0db10cce33683fd19310bd633689ee853719b43ed8d6519d2324c04a814908a240b44b4898103c623cc440890d280214fc1078da10b0a092c47b8c0f1b65027e28982f50536113c3b5866b10fa02743a787530ea21da404f904d05e9027e3b582f5053602743a987510ed20ccc04f8095029219ac22787db149e144c4b48981205a22b4479888103c614fc107865d1566088c082849b05e6457c50b852b26ae0ca419581790ab2552476f476b85ea02743a987510ed21dac3a88aa68ed70bd414d809d0ea21d3c425876a929b16d4416484b853219b42278b0c8ed710346b3429b85ea25345d789f3053514f66cc89368537144c20e8449094619ac3ed83f912d241c43b5893511e6578c2a0853d053650bc07d884a93e725345d782f508a227ca5d7c09d0ea61d4417a840d18f5253604e875305ea1d3c2068c9485eb02743a987510ed2144c17a871d17de25345d74bef8fb61d443a78b710cda114c5f74baf8fb61d443a78cbd19ce2de43358d54929b19ac4a64a9588c650da17ac2f50139243e33988168ed30a2c55b440f8cd625a21bfc66b10f90bd63a8874f0ea6144c62d8c5309461c743a9874f18b61af48e293ee836719945c54147881a2e4204ec40f013a051c0d982f519de243a17ac1b3028e103c04e82f50b46207c3578ac90c422d845d98b73175e0a64a56893512ee4e3c5da42f58a26051c0d9837f214e144c0a381b306fe10341fb8bb51b1a361468c81f3289e2adc35e83ab1af60bcc17a872e86ff33345b98cc9198e07cca278ab70cba331417987d126a20bd621c894908aa3c7a0d9c71f028e103c04e81b3103e168c357862105ea10342048c2a85eb31546668cc919a24e3c4b88931295a0a545f241b38a26027420781471ad60bd4853844d0fba06cc1bf840d18f10dfe3108c81190a321c63f83f90c521d9463e8d59190506ce296878503660bd6334924e8367429c2268d870fba06cc4c0892b081a363454a8d8520e20fe4129869b05ea1da4a1c8677102a494c1bf8ae09b0f10346434d6b889a33346648cc719a2494433483f90eca332c7f786210c5233146acc5bf1761051e38f81469a6b19cc8f94cef949e146c0f98ab70cba1f343e8915508721b9c1b68549098e0c5410d8845004a53fa66fc3ab17831ff41f84ba38ce62f0254fc5bf29e9289e32c87d2828f051c5138a9f103e2b2483b4ad58fb652124b9c7db12e6260254fca27028e1f6c04e8ad5179607cca27865d1b5a326467b8dbb0fa21fc4339844f0cca2a7a56aca27028e103c527851b013a144c56a8ba303e6513c55b865d05e61f449a88439129211541b68995062a00740128845286e118c66f84491caa199469d4cdf99ca481466d4ba397022dac5d18cd98cca2efa5d1c29908922c363ed89a095ab1f6c5e381f3289e19746d28db719da1f443f886730cca112454fc43908aa47ca513c40d028e02745138b7d18be07cca27865d19b21f0c3e888130872207c22a844b19c2199469a4a27828e103c28d809d0a26289c68f8a9f103e350c564c1f320652a7e35e8ac908962a7c332932c953f1f6c9dd82f3156e350a513ca9f144e112c56a85a3103e1abc3108d9f295a0a549c78971128a4d441798b0c95ab2b545134b998e3a2dea56ac3ab149e2e643328b77148a2b540f98ab708720db4231831528960074053817704be086a5ccc6bd0fb64eec4d082f3052a2c3655b8b4295ab2ddc52281f3156e086421c821d021653fa513c3ab144e2d640f9944f156e10e462b82f306da11542319351289625248b28995240a316254fc3ab149e2de452481f3156e10e41b68463062a512c00e8845814e086c9cb821c828f103c04e8147108a103454f85a3103e1abc205864f16792a7e0a484510cda1f6c6dd8253130a202c8b5888311ee082454f8dac944b1ffc0c9861892e72434a544845813a103c0a388450a26424c22887db0cda25a44a48ba30e3a3302422c09d081e10340a3c14718be21145cc8cf6908b19b43ed8453130a25cc67b871d19de541c312863319b22b5458641478a26051c4228a249943168c3574a25944a38da422c81f089a19b43ed85131c6e41c41fc880b13020bcc468888312562acc0f18ca11956318c672845b1089328666f8d5908b632826acc62f04a62054aae4cdf959219b4422932c97631fec2728614828f051c2898bb1144b2894226866d0fb60fe438e8ac38eca33ca512c44d0cda1f6c1fc871d0fb619b42268ac3144a31ae3b28cde958711343368f28944b168c35789a78c423fba0a3c44d103e0eac33687db149e146c28f80910a262ec483883f910160bcc4688883156610dc0f1865908aa051c672884518c5051e1d582f3086e118422a89a706b6113440f880d0cda14b40a38845148a1d94a258cdf0ffa1f4c366803501462b0a422c25326a60c8c23f414788aa19b45138a2518b2512c3b491f126a604fc0798677028e21125d8cd4719d927ce33589f292971504a7c86da921324d4a80440f92122adc207894b121e103c484894b0cde32e42068d5c92972adc335866d16e22adc336866b154d103e4848ab7013a)) (q (ReplayFast.packedGroup 6 0x4e4c1fa48338fba144c2248719194e26044bf888112862a1c6608b79012a4d4a30fc20d04161d3c04e85b90cba078c52796130122144c28f851b0986178438c813d118e295c9928b8119e6187c41985a119ca04fc43fcc4f10fd231e04e85b90cba146c28f820d0416293c04888c70c3e266e2048a1e918f231c3ee87192c26144c224899b193e2f224cdc74f098616e42f088330fba04f432e81e30a2642643ee871912174e2454348c78b72584c32e851b0a3e1d3c52787e10122231c9cf861f248219a44fd48c7ac26231c3a784c30b72178441989d6841b0274106890b013a16e432e81f5149e584c20689a28c3f1d3c0fa8a910c3d252e485809c841b0274106890b8b72584c4cd865c9067168c607919b0aad0836105820d081a02742dc9613149e19740fa802716ee294c289871916f62ecc5e1867308b62dd463c8b6c841b103404e85b92c26293c32e81f5004e1f5c10581e3013f1b54289844d130225fc44088f5128620cc1069353013e1c6404a8a4b18b920ce3a787e10a26204c1fa8a4b23850fd6226874f26a604fc049813d1ebe1782105c09d0b7219740fa8a4f2c2620cc105899b064b009c5df420b813a584c2dc865d13360274b0983f50b72293c32e81f51066082c3ee890b013a16e4b098a4f0cba07d401383250d7a0fd4419820b0a26269c6488d63053202544a584a11426176c2f0864d04d22cd40b9824f19063c424d3c5b90cba078c6404325813a584c1fa85b9149e19740fa8833041611243ee8c95064a269c40f85a30d5e192c9ed49a7ac262f1c3ee85b90cba078c6db898104a6220409f813d02821774528862114a90c965e381e3004e359c5148db68417078c2898ab918c62c3467689b5064a168410543258ea21af440f85a3181e269c357420b970233b455c8ce5130a26044fa825312662204104820b027a0c942f084a1289926d65c081e3004e26d46618ce5145302544c0888126a520ce419840d14512e663fd87d2945302742dc865d03ea293cb09899b1345269e3258267022e042c3d585570eba12849f749a3804e31aa419c40d07ea20cc04e96130a262c345cc87d7193d20ce1fa809d2c2616e432e81f5149e20cc4cdc751096e40bc2cf85e100a2155a419cb0d0fae078c28980271302220447a89a70419009e419852b0066009c00f8a290c964a52419c81f01ba15bc60795970d5d083662c8cbb012a150410683f9894204f42f043f5813a584c3f08753273e0fd41fc85a11066231e33487b090671f843a9939f13ad1686672866917010fe61fa83f90a36147c3a9809d0fc24e7c2dc865d03ea293cb0980910b4220cc3ee80910892268c4638bc713f6266a4d1c091156236dc4cdc8e11345231e22487dd0ea60244849880b1cae268c1d583f714c62382419c7531572295c6729325118e2e021fac3f9013a16e432e8a4f2c26266c206851b0a3e1d4c0fa8091190a19a44ea8a9110660fd41d8843708c2350a642c7530fc24e7c658499b87f21d4c04e85b90cba07d40f196130b4210344cd49a38ea6268a4d2c3ab08c210da4cdccb50ea61f843eb851b273e0244226899b089a22e63eb898111023fbc09f86211171231e41983b11cae202a1fcc753013a1f849cf85b90cba078c527961307f226944638bbf936a2eac3338bbe936b19bc3348d62918f16e44638d3b136a32063ee8449130224ac44089851266094c09f813d028217742f0862109421a6c3398a51077e5132528cb390c823692463c7e108921f744bf8943101616e428983ab118e0bcc5288a871cae2de65258bc8950f292c6dc4a51875616e43f087fd14ce1f4c29586cd01ba2de48a448c78fba25fc4a19071118e4eec6df86b92855269620683f8917304f49f043f994a61d4c04e87e1273e584c2898ab918d622e44fa8ced19ca4c945c082f310160fe48b68e570eba2b0c3e587cf07620eac54348b9813a584c55c85b90cba29443f08753273e31ac0fa8d1f1172294c3a9851307f239543ae876505e645b44d284370f961f3c1d88a871949294604e96130fc21d4c9cf8c6b15722942635cc6b197619bc5bb4c6b8cce19a45b84a5187561d4c04e87e1273e293cb0985b90122144c5288a4519ba2ddc22683f91caa31ac17987fd14ce1f4c29586cd01ba00d45bcc39719060d22528ca530ea602742dc865d03c6584c2898b7914a23202641c5b900b6015c2f04c818756584c2dc897f101639546cd82f31cae10dc22a920516ea31e631f94f496f33cc45bc89811102269e09f813d134e17725f7c74f07a52f0e3b28a4b2342517a50bca1706292ece52591a110f92ebea63893696b3092c23f4b0d889a112c5ac4aa7889e0a648a34a8785a61c5a50bc6c720d527ce6a48d4093df128c56a490b96d62a245e348cf9266233a484c449193d21f63b287ef102d212e25193d48ed7128c484890b0ba11da61dc912c86ff11241bf433381260bcc1a442f58ffe54a204fccbd14962a1a04ec09f013a1d443a787530a261da417a83331ab63a1c5d98c85012a362414c844f0fba25a44c088ad11e62204195853f05e6161455981e30416092c60793531b010cce17a809d0ea61d443b4809f22561dac17a84510fba027404f874f1b1a212c14c83330ea23572425c753190d1dae20682f4866719bc4d042f5813a1d4c3a88769013e144c6668b731972) (ReplayFast.packedGroup 6 0xbcc8af828d108a50dc28d8661139a1f2433891410afa4d4c38b87651b2133766438b9d1b252cbe597840d19b92cbe1d28393280610645974ca3880610346515215a42a254269dcd3b19c92e7e5cf8cc2a7df0d3ca3653db8c5e1994225920c93f31f644fc53bb85e60c9a894c805225252b2593c6330c4a2c9a9d9d3772bc54e5e069891f0cf14e361c195d5295933260178cc8906711244195389932224c4a565375815a087a9b3c1f30a3e484c660535d84da424a9abc5b9249d4d56a05881aa6a74a748d0881ca64b0a441e453218b0e50e2971c44b0fb224b44ab83812c0940b61c0847f205a42944a852cf8ec24a728b3c7f323e5329610c8ca501d608ec8b34dcb9b964a7635e872aa42b4854a565295838a186a92dd46f07f10a2e0f9828b0cbd493e0f993950cc236846cc52419c9235ca90ac8b11271484e0af80ad0439476ea038c56a38707cc6738bef04b22dd48e151c583e60e94af88ce717de2dd411d91c38cbe152c10d516d92d21af4a49516383e6338a8a2c2bf0de944ae25b8c0e918f231c1fc45918b22496a853c1f3294927e64fc8984a14b0a448a55099892e13a24d0c7d9134132ee00e802f1975424e10c821b00a205da835d3e72686086a826c0dd0d110e4e1c98d4183e6350281ac40314bd40ce2e09130a05f105c5fb502d88aa0bcc45744698a2611a27f7c3810896525a599d40316653e0e1d294029ef70df43c54f5f8b821f4a78fc5130942153a6abc7e7089622e4a664d41874a338e8aa914a997705dc7884c7980aa0872630c76127692fbe21e93f90871231e00e802f17dd0f3e25c854e8727355c46383cf18c63394928844b072526d6333866519710f3e63c8d5703e60f3c38f88c7136a19c49288ce3049632ec4048c5f18a631842c394a3190132ee65d86650c5e5332671cda1043653f404580db01ba459c97c80c9254132ee65c8ccd199e199c78f4c799aae0f3c4638cc7197619ac9288833125a26446ab871f118e338c6708f5f136928a64968991102d231e206844914521f741c9c3cf1aae1c7c4da8d571ef619940f98da10ce20e4c4638c790b0e45cc12594fd01aa036c4854c799a1a116c7f748c7918e34ba1c9cd571ef619940f98da10ce235043ef83ab087a10e41fc845506da0074788813d1f063fbc2c3902d0c4631e46d68acb0d12323c3b080dd0b020e041c990c698f316fc3ff8c78a05b19949254fef9ada1d84496899110393e0e332940723e636bc3f285bf0fa53dee6c98c871aba36541c086670b0e1d84a414a29881a11241e787dd1aae36146b1866b125a26446ab871f1b7a36ec0f989b50ce21d84a02881d145234927b2c5790a5526d60f989b50cbd3d7e3388c8096fb2df4a2295069e63161433886989e53161c88b4f1f8ec225fc6cd95689d0f161c7434f118432087408580b69d0f1d843c44e718f6a2b5272ac7df0d8250aa726c4b30dcd38de224844b18c52f7e201841717bd37ce3aa80ad22c536ce1be8326879f2ae441084b9079d35063e786c707f12fbe0bb8d40960b102457e4a17994e2c121e7c7550fbe07cc726879d011602b42a78bef142e10f43e783b1079d368606f8b749b3f15cc28d854e9b3315e43444d9787024faa6c4c06900d6077a010c08d0042347a6c3ccc1086d3606012828f061603c26b5c2192846076a6b2c06b00d20772673c08d00560fe250bca1701ce0c2c6734d57897a355a629c44b18a5356e35f875f0e55356658784011955355e2dc94ab2c2607cc2ed866116ea15e431f86889aab0e946a4c16f078d317e2258c5e9a87112c5e74c61889631826a0cca5087208ec10c4d1f887210ec0478cc099df0234047843a99d3035406f826d294d339e6608035199307bc1fc4cc187620ecc01a4cbd811a022c10e4cb18d8e0a3a653c40d07ee102c58a4ca584320874085826c993f1034649c3f7190b10246034535886e14d43e9474f8cce533a1e7c74f079d32063b0956898f31f7c1d886c70fa531762db960698b3018c8ed4c4f8d7e1d94a0f945e981f058c32685e2976716cc2ed4b7d8ec61e225bcc40d1a752dd6075824922cd2ae63ef875510252a46339862922350fee1fd8b34950f1d8439487b3103129ae10e82190192146c9a54a51812652ea525c13d04960862514c4552a8514fe2c380950a7d284e3118a6a93eb1d8c3c549d78b0e4faa4dacab705161d5467749a787021e2a128c67304a1252e4bf87ef0ec619cca0b48b988ea47ca0a0c0510165009e04e87e10282207c2dc865d03ea293cb0992fd004d05064a5809d0b7219740f19613013e387c0a08cf716fa338463588b882831f7404f809d2c26387c4a585b90cba078c2068bcb1b762efc4c08881027e04f40a093e10c9a2cf209fc669027d231e3f988c693471ff436687d2921711b48b343258f9a1f241924909882e2f9a463c45b23e521fe2258c5c9067112c62c461f842a17821fcc43d08720db418a43f581de4e321e9c7d71fdd0e5e8948804864b0b3c38b420d8f9e10da105c8bd12660f041fc86da813f02742dc865d03ea078c52796130fc2144c105874f041a187c013832510662e04672809f072e204c38c83f510fe33ca1cbcb8119ca094c661874f07a6318c295809501ba0e5c7a38df29067144c3ee88330e32231c4848bc8918f1c643ee851308a2242c3a787e11026))))) (q (q (q (ReplayFast.packedGroup 6 0x115421e8a3707f20c2c0128cc919ce4e3c4b78d9b230619c44e6828b0a36151c9be932b212533862518d14964310645904cd587022dd63b09447271d16962d28ac116e932ee32792789583027c3e2881f25fa2b025bac5a50f8a2dd43adc75b1026027c1d587d103e64e54330867f0cfa1aac048852b0436242c00f80db016d2dd604f868516e9329e1d283b30fa207cc330936721252dd61d583a507322dd4651c3ab0fa2027c0f993950cc219fc048890b01ce4d9c6534b758fb2334467b8cf919b632ac35e87610b6a1fc45ba4ac187560e941d987d1013e07cc9ca86610cfe19f4048890b0a56036c00f94fd15823c425bad48b27691a1633d944e8b4b1a142d24a379992027c1fc821b043a0074560476b972a295a2d2cb75013e07cc8aa843d146e2fbc2d2881f078a027c0f983f9003a3c4421c843d06da457c019802519ce32ec14582610cfa41ac35b852b039219843e483f08b4b328c3b58c991b5a35b42da866b0b491dae0f9843d05e60fe4019843908aa328c04f828b0ce219f429586610b664d4c3b08d6f0cd61daa51bc09f01da19fc51b89cc9947364c6bd87f1152e339c04f81f308720fe421e8455003a0bcc8af836d1e22372c3b287611b22365440f8ce319763344145826107ee41ac35b8d1903922f024c9c9931035316e0f58da0975b1fc4665881696eb332404f81f322aa10e41fc843d003a0db44f7867f04b6273410c821b0a8e4cac98c4b2f8fe21fcc6904ac983e62b2421c843d22ca19f433f9436956b07cc4da843908c2118c4f74a8988b645f47a24a6b932220624f7cce7013e07cc1fc9165004a03c428d867d139926d6664809f03e647148e18bef04b6424a2d2cd931ada112c4f7454b8b3a4a0a1c9c5a50b2603c204fc09f0726152c5978db6922b09fc8bb454b9512027c1c98b75136a152c342c1f30b7e2ad434283f9087a1ffc3f194708a972a242a58a6b136a199404f8393175a35cc0f9924f0fce19cc21c843d0b661f2422a915f1036264c48a85f502f60fc2535ca89013e0e4c535840d18b618a466a4a6b9a9207cc1fc80250a9610e4231846108aa493c2d9843d0726027c5448bad0fae458c62d84491302490448685d3027a0864535824b1b7e273262dc7d718b633543398d56975b2eb43148d7296eb0eac1d28ca295132dd43e88a89249d32960b194be813f027c6708a89874a2a248b88ce907560ecc1d887d12c2607cc3308687194a242c0b680e701b600d4136851f016e086a670c09f0fa2493a62bc7fb0fa61b2e36595c2908b1d4425b9298813f26d404f840d136a2112599c9a3006926d63f085b903e64d5c92d87ff1569211642289b519c2315c20c8b329b0307cc21c49b5908a458c6638c57136a189466986858d0a2ad24dacc5703e610e421e845505e626d49c74bb389422eca666c4b10bc1315e4228c5719c9332e90585f498af352404f4a4b827a35024dac97112de25146cd93512306144c338865e908b26d4422854b0b6e1ffc3f08d80908b26d42a591630d0b33240f985bf289e10e41fc86610d0e1a14230801d004a00cc2958845289526d64da840d16e926d69ab854b16ea458c0f9924f08721f243e6845508c2118c4da8c5718aa18a45d18a4b23b526d60f9843d22be0bcc1fc8025003a10e422a8cc908963aac33289b5199a3314422867328964d4c28d875d0eca197c8e68cca9d571f64496896923e226444a486711d5654449a8454b956a4d5c2a54ab583e62ad4a27454ba2c607cc9278439087a2fbc3e18da10476197c145821b013a152c9544d59994e35626dfc6712999350625085e296eb027c3f08b751a8216dc3ff8d8183e6496a6a0d357013d2dd60f9809f17de3684b094ab58d0e2fba54cc63f2771231e2508c0e87f7455410883c686ff100c5fc409f813e0e94544409f8726027c6db8d8d0fb6370464a8665089624b44bf89911286313c6df8cc9157a07cc21c843d07f2115400e8033240a3694a2785bf0ff63684342866124b650dc29587e31089027e54c8d41118e36ec6488ce5013e0eac69287d1156a2ac40f986610a260dfc6b1936707f525364a6892e813f231c6648dbb1a82339455a8a9903e60fdc21c843d22aa0fe4692845508c60bcc8af801d051a027c3358d63108a360428d8661139a19c42be858126a60c9491d409f918e32446a08ce50532113c6dd8a99013e27e46b1494f87361fcc4a748c7953219946a087d903e62a2421c843d118e11541798c6319321124838892d0a26264433092050b7e323a544c1f30fa21f2c1d583b3249e4e54330921b0d0a1a1c48580e701b64d749b3852b14a6007c78880b70436074c94a48c78fb22a643328d41089624b44c881f3118e10e421e845522be2a2467b83f7240a34b46d68ac38ffe4612544c1f3087a0fe400e843908aa1f6454c86651a82112c4c2916b013e0a2c7888671027a2a2425191f30f6a1752544c7d91512330a04fcd4119ce33240f98439087a0bcc1fc801d004a0a348af845522aa231c3ec8845013e118c6c0851b266a19844e68671228215f49a983250eca2b0c6d5844f1555027e67381f317de470c5ba865f1592027c41054058b3e4fe63a885568a7b128c29e95e299bb1704a164a999b0a35046688d93152e2a640f98cdd0cce35741fb8d19075633244638439087a0fe4909845508c6) (q (ReplayFast.packedGroup 6 0x2c362248b0c99eb1d6467a53ab8eaa4eaaa7dc74b29f5272e09489caa8ab00cca2a553d893654f2a98c23b2a61472603191c8aaf3018cabc55db8b9e129aae7c6ef23f254fa824c1a71d6645344ba801100064122ae6c04f22f1570e34c9409103556f63ec892cab7305a4ad455ad823247eaad5c2910db956a632585dcab3b0da4a2d559784a619a434d498d931a4e3aac8c73f08261c5aac6c08b01221552ac3c08d01221982ab4d29926ad4cb60c683f0a5f3064c51287d12785444e3e487cb02750086046808f01be038497c8020a08b27442058a5a936f106420689b68213042405b4cada60e32b2755d113216611f48224b7996f24cb26acceab1ab15586466847eaabf1ffc30d555d8f9e1f1c1f7555190e220eaaa6c3ed031e11aa68ac7e71a29552e38887d2a49f132492755458b82127a7afc3ab15852c163ff8f5e95cf2b9c582524b8ce6492a573c40d15cd4d76156935caa8708ec5f74aad955a330aa9dc2af2a5709f45615529874650b2a93c399078d548e17b832698a31104628551d8cf65002a88c16329c9543e17981e30855542e25a85bb0bc154163b7873ea0df1fec837550387fe31b2a45c2f3291553fea7f8d850cce3572a7fc6650cd6358a5b4cb69211d529e04894a6a9f3092421c54f783de056410e54e788b210a2a70d29929955376332869ea99f0354070838c959307c456454cb8b7e540aa59c0ef2965531e1b183690e7d52fe17b8426a0c3095483054bb847e0662a59c0dd071929b60218a6ca96309fc18c54a9847e04c40cb54a7891e00d2968c44325a1529639282faa9471f441e3549387e20fb412281988d4f1b0c35350338fbe511c3ef93572065522e3ae873ea90b311c2048cf2a4a31f749284d158fe23452a41c19315864f0ca39c37105a951be6cc8660a8db0dd43c1544fa3020e8c1f954478746540aa22c44523fd510628f854ea873108c575542f8eca2be21f9c3f307d550ae2e381f128563d94330542b8cb6197429581f12291509e0f6865ca6bb44c498c935ca83f1ff494c87d2a82f123498c523988b648e2a05ccdb27ef102461b539d881a51029b3d29907d94d760ac83c6a6af1ffc8375353881a2f3a9a8c15900694c661d383a90069493e25a924ea36709248d95299875a4a62983c06d01ce2c0297ec18d03b11a9e353873ea5330ebc01a529586e60b52941c213042a0782484c40d1211493e0b7923aa483103420b8be0a47753bc1e483a70069482e0f682590431476e3ff85c3075e1f4a8e6c0b10aa547160c983eaa38705841e551778fa20fb28b1c62f19f9457e13086b09ae74ed46b98818a22711cc23a903ca16b11648894b0f961e11cc23e9046961f42d423a903e80eb019c03a4b05961e29e45824ae794f2105c5734401a2be0ffc2008afca2bf2c5420a8c0695d31064201841715d1424e615840919a1368622d8d7388b2340a6a4c4411a9135560f686609a93116421392171039339e096812f0fa52cbe3f38b2e994f0374076826c992708f43444bdf84be4e72353c71b0d861d343a1857b0d4e1c7c3c046a78d4e1dcc3a68bde98fb2f8c20b8cc297bf1f7c9544b2384f62282353c74d0d861d0c2bd87df1026207c353871b0f012c0603580e508d60faa57fc0a504352b262e3865c8d4f1d3436187430af61f7c409881f15921b9415582a301ce036c3bb80910a5200d40f885c70cba1a8c33d86ab0d4e13a410c851102a646da564c349068a02941b483949353164c4d44ab38d861d34184873f03e62acc21d837504924be24d4cc9313512a5667c838317e5164e2068bde87f70fec1e24545851618842c98544936b24bc6cd8ac68b270eac04f81f3136a459421e83f90872164c0128a9493df18b459149b583e610f41fc8da1061627ba485cd95167e189c6d74545851615144858d55013e18846b98eaa9217339c2a2828b013e26d413086210b3a242c2a549b5813e1a144da4a17942e18943198b00942f31f43168afe936b285c4da840d1989285e3198a16936b18b42068b088a8b0a2c673862127fa188404f8545101e203448591350d5a26d455ac7d1272915166a4876b156a1f443e28dbf0a8a204a55ac09f156a2b22485c09f03e636845f787d1272a36fc35580911216039c6534da1813e368412d86b09a93188404f8d490d6d355ea1181d8936b027c0f989b5043644d42a389cc99cf0a2c310809f0b3a0e9404f8ce70d62316c5de4ce7874a027c12d8bbd83e62fba2d2cc87191e189c581428b85162ef46ab87d10756339c2ee81630b4941c630d93070c2941ae92a85109ae745c40b182611ae6508c10c4d578516355c67b45a58b4a3aae20c8a1699c70bcc6714dbf83e619825decbbd07560a2c6df8cf7813e16e40f983f9006633da6dfc28b177a0eac6abc09f03e6584c21c83f9087a459462d867d004a50da5dec28b0b4a339c5de91711ab12ef66ab8bbd284635646b9c16303b52ef65de82189aaf027c6a4c2611ab1317e2248c5e9a2b1fbc6d54b0f94f22c3a67bd61327ee1982673c28b0c92027a671c5130e5d332606d80d908d932a614c829717b9328e13086b6977b058c6ac4ac18b3616bca25475b8d7a1ca22d2cd550517169414583a507562ef41458ac105161f142d2875b0fa20eac9ca8671074a328c8da8ca8946f0d9c236428b813e16948b181f30872) (ReplayFast.packedGroup 6 0x546c07856858c423a8472886910d2e3a72b41c54909955a0635d86d7125e366c903567f8fc659faa25d6810f7e1f143e19675144a46143408371289611aab40c80d04ba0924359567f99b61f846bd8149177559f65ef80f104860862b3dc7bf0f8608f411c8618aa371a04a8d56799afe18d458f4b318c5e18cc5985677832e00bc16d56758f7e1f0c035806f0c3533b62048cec94871f843f18a7f13ce052452156738fe6117c223948ea7134e2456356718e9a1b2439f566f86120c4415951458fee4512845c379211559ae38b966b07be1f4a90ac2f7242959b61b8919722961192b35c3712a5d59a66738034accf1984b32d5c50cb5548e2229522a7ab4f549d75663860a10f205dc051017559861d383c4acbf130c2ed5569aad200d2acec5812b39597629189cca9f3090ca7c565b8456088c1178f9aa51f16e41d581f7251d59662db96578ffe064c30d56558fc2204a665c7f11996206a084c5b50fe2481433986231995012e0258108aca752d431e965180b2176ab27c45f0742109ab26c7610e55289e513843caa0b1b24a82564b8f2e57aab24c12b025e1972b23c5a30a9d59163b7933eac87023c1b795acac8336ac59d86271b2145de3e49176ac7f09f41f1837105a50cfe2b5833e8f5f0dbc18d4729ac7e25243948a870f5e45f2b1fc99512d21eb440c563d85e6078c211843b1a7958ee3ed866d125958e67738edf1dd215ac13984832b9d58be01e962eac6f00f491756358eee0c3439f5633848210cc8d356318e020b527c4c2271f1158be1758072ac5b121c2b184d2ac5719242ee5629874210a2b13c24303f13aa6123819a836b06d41258f511d513c1604380851e0958962b0856b1e814b3608292cca54f4a9c00d91fcac470a141b582d2ac43297c02780db236d52ee09894baac3f01340bb561d8aee1254274561ba69e134cb0cc00d0026476256ec25504a62b72b0ac68d28f61b9ab03c48f1ec957e62b685610d3117ce3a485f2abab148c3304d618cfa358432d4c9d8806103464e55a18326077aaadc169079555462ad858caa57016c15b54cd8cd25332a94d319006a05541e353718b52207c9b854678b6a189479785d2a7e30e8ca959482a62f1f6490687b3133d4b0e0b4864d0bbd49f60b78926a4eb0a44989449d8f9a1974330849d1ec9285e0b793e08b4b285c2d2523f8fc654a2915c7632baa504a4a0c941132947be294865aa2db139430b50f99e8a47bca09508d8c9e457a845c6bd126a2524b0a86d8a0c348ac394503180b6529a7b4c54727e136263ec916c995b0d44afc430f861e0c0404f4bad846e07e2580c10724e92a6e030923e952f0abc9e7916094bf09f41694a5d8076048c0fe80fd03ce55449174a3b87b24c5a4fdc56925cd27062ae89bd8bd64b9a4dcc11500d2092493e49ab811e0dac07843178ac6121c268428d862e0c4c146873c8ed708cc96145f38d861cfa267c0ff00ed0e7e41f922e828b051400a806d00d610341cf840307e228ea1cfc0e700da100c51d83ab160105ce364936a828b0054036806b0ed632b41d583f0824f238c8a68184802b051413789c3002a049c31a862f0c42008c00b8d8902e64f844de4145802a049c3e481450297270c31a86290c4256849bc89c0828b270c00a81270c6a18bc3ff840314ba45c44dc412794ae270c00a862100d601a4093826f2c362a9431581df139d049e00a87c92c3a18844e196070c564de44e74015ac3e3da4b0c8a570892519c4e187e5002a297c54b86650b6a17cc4968912802b3da4b0c961f13f603a42f280e50d12270c06b806d002a049c32689cf04da09548184127ac3e58647b480e90bca03943448015024e01b40358a57138601a454b8145029611541f5414b9746556ca03412781ce03940368a6308da422a00ad61f2c323da452b94671386297c54b8b950b6a19944d587e500be0f343fe8ac5099e1bbc3768817175a26444cb890712c624ac47b8127073e1a6c0a5801494bf3da4b0c961f13f619347b48a570816273a4fdc0e90bca039434489c30f92035c037806d00d6297c87c908d1fb62a5c54d89971256565c4fd9379139e09b4830561f9ed25872b0ccf692c32587652b8aa52c371ffc5ca56198ce6270a7b4c40d2c32270c7b487ff0ce6290ab0cc06d00d610342018a3b07d6585e22a898caaa7199c49652478ad609ccae7503585ee1cba093c1270242174a7bfc64d27c12ac62da85f294bf16d4332806f00da01ac034908d1fb643e454d8991132e241c49585d10d3212842c28510828b270c52f80e901ca1a245529607152e008c00b89cf02ee19440a28f7e95371f9440d881707ba1bbc53187fd1589297e3398aa493d305e40ee49c393862a6c4f48a5f0ffe554c9234a818c9a5822522c39d105927a62018ab093872ac44e18ab1148a585c55889e903a6586481a49e9ac2e188455887eb00d601a40eb813d02c205a44f48a810b6a19b42e9890d12f22014558561980d601a40eb918104dd585e5589617138710644e1561780d601a40ef81dd248e05841374a45881a2912b0ad29d05220bcc1a25613920e4ceab08c7fd2aa558369b5830904194dae3a6936aac1312f49fa56078bca568454b8623156158163899294ac07249c15a413f889a04faa07c7ef281d3ace2ae8eb295770f6455d55058e8e5412aefc0b1265d))) (q (ReplayFast.packedGroup 6 0x4a449a385030e3a084c10b8e6905aa38fc70c81bb1cb200ec091922f150620eab41c0550fbe1f84b414e5f86760cc472d8e6d0ea61f0439f8ecb1cc615742c28a5d011621bc1c487851cc2120caab8e651cbe01b472c86ef2daa456a72fce5f0af2516aaabc52f2aa21c94908c8fb11d6145a72fce6d0fc639ac40a8e5f14d2475c01385829d970cec733c3792d2d297619d837902025a5a437c38910de03f407a8e47242237d2437c86f0f4e1f7c3f08389063a29747338e8b24220cbc02d96d51c162044aab896494bb21bcb4a87e10fc60c7476596ef14ba393c70296d5130607ec10295e51c45297619788110fbe1f843f1831d00b6132c2968a5d1bea4c2e53c896494bb1f7c3f1805b056a09f401287e1065e2044265852d2d2a0c743c296d5261657944b28ded007648bc42189030b1a5bd40678a5d1be14c2e3ef87e11022132c296831d03f6086c4c18df92dea23f441e930aadef0f344c456f58f0a28b42c68e0f0ab2090cb7556ef8fc21f8c7238e611bee06f44c181fb040a3864b76c05902f13b2e43787df0fc20cec73080551d965a0e24796829d9721bc19d8e6100aa391c0de96950fc21f8c3e187851cca3b2c917803b1c3205e410a86609d97156c42189031d96140c734486f8f4e0e2418e8785007e5bb4b77833b1cce06f4917883d108623f443795511cc921be19d81bd1cce5a543c28903145a21bc73556f38f2e1cfa437c6571c7e088c3f087e3245e297441c883f1c3221bc444805102f205dc0fd92cd03ce39a409281c91c655bbe18e83890f4e5bb401f96950fc21f8c3c296ef1c1637dcb6a922f1086240c5168e0f2aa2382432b8df10436088c52e95e51bd955462979550ade31f04708873f0ac23d942c6852f1c115bbeb4a831d007e5bbc73392ab109220f40de922eaddf00fc3f087e32daa48bc4c1883b03f6081442395e5255638a2b76c03f0fc6391c72892111bea4aac424883d14f248ba948c7df0fc2007494856eb8fbe1f8c1c5875311c2499cb74c08b2d760d22b73d14d107e01e2b70c18d03b94916080858f248a48bab4ac7e3005e0e24b43871d05aa5b9cb6b4d7d8fc21f8cb4a8d7d0c4618a46684d7dad2a1f8cb708d7cad2b1f7cb4a8d7d0c4a36dc14b8c3cad2b1f7c3f086230c525a52b6bc7bf0f8a1f8cb6b56859d425a147f84ea18fc63a6c7508ff0adcf06344d456e594d20fbab71c3ef13515b863128ce4adbf06e491756dda8fe51ec1a4513d8ada44f2408c033003e2042b6dc3cd13515b660e796d787e226a2b6ac7e314f15b4e0fa95f0ada3214cabc801109a15b3e21e8241086d5b2612e86b0849f093cb6456cd88b2116c67f56cb8cca19a45a5424f84aa093c5a756c995e6094c56b4f51a90203c20dac13703f106967a881b503495b1e2db8b98ad8b098465d56c182de32f24f2c9e52643058465e4a858cce4c82501c40d140529c62da86250ba527ae3aa96c093cb2794336866f0cd229c4a578a8493cb2794335866513c252bc4f556c38c9249e2b60c4c32b195afe25e8c5cad7b19249e052f58116023c97a56bb803200ac15a4acd88822b32b5cc19907dd5ade045808f0925520607180df01220234a4056b586b24722b59c74d25d954e6048808f2a715ac64619114a937022c047949aa5df4bbc3a04f5d9eba5abe78a82031fc14bde047808d25ed5306511840914b53b1e07180e10122023ca604ebd9d7a1c9476356ad83fe095ab55d1e709a54f5e047808d27ad563e261958f27552a8e1a4834b1546499ab54c0310b8a589e33096270cb50e5e1cb9500ad4f0cc41b3843d048203c2b52c7610fce20145ba908b12ed336666c8bb4ad475a841828d86ad4300d40fb8d1ead3f146c33e865aad3b0c241d981f708795a46047809123c932be3ab84c9195d5a361848a932cff0d2408680b4acf71f5ca4b566fa2964f3c02b966ea897114c334892c9cff18a4b464be797ce10345f383bf2d0e052c2048e7f2cfe39a273fce7f28962f9c204967d027a05245ab821f0fbe1f8cb3d4e7f97ce1024b43944b029639fcb3fc647186d4496892832c97cf5a1ca2587e317ce59fc66d4e7f9cfe11f4729567f827a1f8c4d481932cfd5a3e2519500acff191c0ed567b86760ac2b3ac3750e7d512eb3a9687027a512cb43813d04be0994323967aacfb1f843f19092aceb2f9c3f1940aa2ff59d46684be7881a5a1c09e87e3082e26a45f381930c8e1efc3e1917e97c7128c5f153f7881a4fdab3ac4a31985512e32391858f7e1f8c57387c51352461403693a9289659f20a5c13d0c425a1cb46967f029659d4b3ed67d2cf759ec3f189a904d6064c08881dcacfb1efc3e287e30f8632f412f89a903264ea48c28a250c360dc42be967caceb59fc521c7e32d1e5a447f8862f27ed052eb3f86210f8659d4521814b15495a463f087e32d223312b4dc4e10c355a660908186ad2f399c3d38e5cacff5a34b4382650c421f143f1967f1352512c9d456959b1a0a5c615567fad1a5a1c13087e3121259fab49c7e313515a36b438621027a5a340f056919fe6334ab46d6870c4204f43f181db2d1a5a3c0c989a8ad1f1f843f18c1f1af61044662568d8b9e1434b478621101a1adc3f1968cad1f141c727568d8a0e3a2cb45c6971fe15a2634b8e669afb1f7c3f087e31afa308414b8cc6ad0f1f8c573551b901a) (q (ReplayFast.packedGroup 6 0x15642cc80791076210c42e888b120607fc080858d0a5a4d1c1298e1702a2393a0dcc7e313520f34573819f00720bb401d8331007a01c418e81fb016206e4310820703ae04f410a827704ea09e471e8e312dce46ea13cc2ed007a1f843ea95b71076222c14f829d0776103460e94ff10f630aa13bce411c6a392c07e925e840f067c176803d039201e441c883b2372217444582071c3a46a400792e0840f0f341768275233e46a470d8e1707c611d471041ff9cf246ac71441b98fc62b9c01c89a900760cc403887c507124a0c0ef843d031e064c04e8e5308ea11ac742409d9afa290a01dc039007a0a4440687e307161d4c1a4803b0b0a0404b6a922f1072218c04e968703720bb41038e0d042207fc6fa86b72d1507feb43826103fd08463f18b43081a2d5a0ffc7e313520f34b438ff11afa1a3c5f38e0f1bda08f40e2826b1bde08440ff4207820200f49178843120620ec42e87e30c9e05141038df503a607346f68def02424b82103c1010f0a28b423a8e0f1c060924a1b85590af2140c2c68e090a5e38120ffd1bb1be106e60fd809d2d0e00ec0808039007a5b549178843120620ec445885d0b0a1d4c03896950f7e1f143f087e3063a1e144d482ed03721284aa885571c1205446f68179003a1c74b6e94832c3a0fc40e4851082a31f7c3f191a9077e003c5f58be302a106e60fd87e10faa1f8c70296ed1bda46a41df8be7001e09e413b815117e619b42da87eb0c4a259a04ec03b020200e401e96d5245e20ec445885d108e20e48dc87d50fc60c744b28983255614b4298853903f60bb40dc809d040e46a41df8be7001e09e413b815117e616d43f5912c83731f8c4d483cd0ea60a441a496950fc21f0c0bc801f00b23a2452e87391d1e1c74b6e8e6f06be579a04ed6d5063a260c0fd803b02022594298852d007200f4917883b108e4aac41c91b90ea60a441a496950fc21f8c3e18e231c4e123c52e87391c5e13b438e8e252dba386c170958280771f8c53c87e315ce1d4c01c829106925a543f087e307160c7401d809d0f3605e400f8059037203d44b2898325fe20e435494610f4e39440ff8e428d5314b407a808300c21f843f187c30f4e3a0c7288e3f044e07fc52e8e430e72195c74f8e9d06c215b4474409d83a60714354809d0f3707ec4c181b8813b1f843f18179002e016404e46a98f7e1f143f196e2813b203411d943704d6166c70586af01ea25942bc8e3e80771d4c01c829106920184b4a87c507160e2418e803b1c5237b43cd808301ea260c97f8e2f03f620e404e8e170d5238b42b688111c2a08bc474836106be388470d823b23ae01b4560826a902316a47a3409d83f6020c0ff8e1528c23884113836111d24d342b68e270cae38b201dc75300720a441a4838b063a027401d41bb8bd6052a04ec08f00e21efc3e287e313520efc176859913fe499c0c796e503ad00ee3f087e31c16260c0fd8205040639447218f47077e2f9c1768bf317ca193c3128e9a807300e4080803b03760cbc40887df0fc65aec43783890ea61e1404e9687033e37dc6fc8e05245a210c481858d0ab2157c2ae8e0f2682516a6fcc753007606ec197881100720274b438df7033e04043ef87e30f0a016c15a827d1bf21e5c708856109da163470388fd0dde479c41e924d12d537de3ef87e10a5a37dc6fdc05b099537de296819f020201843c28e050a5e48b470488391086240c3cb88dd1bf6021c3e0873f1c225bc4529856106b6383c703858f11d2120c33a84d0813b00e42c2803b03760cbc40887e32d2a1f043f087c30ea60c7404e85571bee14c429b8e892d0e067c4c181fb2de629726fbc1010fc64c2a04ec1010fbe1f843f1805b099614b49854039807606ec19788110fbe1f8418e96d50072016c265852d0b3e382c07a896480731f7c3f181bb2d7600ec437838900720274705879b1c2215b42b58e0f26824d0a04ec03901865a5443781bb2daa00ec1978811063a37dc4b289830a5a07ec04e8e3f0f361aa472c8e990ada3a5a72cc5670a663a3a71fce8b0a663a4a01cc03b03725b5418e80f512ca00ec01c81b98f4e382a01cc52d007606ec197881110de5a543f1838b063a37dc04e81b90a663a2c73a879b1d1e29e4392835b007248bc41c889f11a60bec0098a2a837300e404180611d2639dc3cd8e9906b65a1c0cf922f130620e40fd88e9044216a4135409d8fc21f8c3e18f65148e297404e865d03f64c7c4c181b91c5137de19787c10ea65bca52ec52b1eca03b404e81f90cb906ee733803b1bee00e407a9687033e48bc4218903063a260c0fd89650a5a21bc3ef87e107161e1429885371cca398424784ed0996398c02c855d1c32163c101868b1e8e38fa01dc1bb1d96297419d83310ea61e1401d80b10f2e13b47368e60807706ec0378ecb14ba0cec1988e5b010e022c43780612d2a1f843f183890ea61e1472f8e1900765a0c00e80af00aa3984736857f2b3a58149a58e6b1cb25b7c110855f06ae4672736ce5b0f821cfc7368a530ac239942429556ad0706ec0378ecb0b0a297419d83311cb6021c437806107160e243a98785016a14b43cb84ed1cda153c2b0835b0aee494c110934a83771e5c0dd4e5f80a205e20ddcecb0676398c2ae8a5d0662396c437838b07121e147368e5f2d0639943928487037614b4908858c8377) (ReplayFast.packedGroup 6 0x3b74752870f88ba19de2868eec88bb0b8c3c3810705220d7c377856b1bd6586c43d88b511fa0e1c580858f0896117433b8667101647cc45887f10fe61c3c195487b8dde15ac8f3889309a6004ca9f486f820e0d7c172833e90c3158c2ae8eeb1dda02444dc485d86a201948ec8857116609c413d8921063a3b843b6942122c21c8c21783f890b7000400591ac90772aec76b483780f63a92411c19d2a3e04cc369472f9dae510c930448b8442195c76c822d04563b9476b837107c611b2190c4871dd6120c7738007001a12041aa8787020e1574033885910ae494c48188cb114e14b42c783210eda1ba43778edf09163bc43298f131dba5094282d47f1dc1122e08387870b1e0d5434788151dde3b9428283711d4a51ac54d82eb1db90c8633384870906122c00981070aba019c6f5854111e223cc4a189690e5e0c8422093ee902311dc77247d588fa3b6a3cdc8f9020a45440e78eef03fe1e14aee46fd8a0e3b9c27d850d1dd25894377848323f20ffc4c446b38dde120c2b584d88d53158408082ef0f0e4c2403d46078dfa527a301c0a5043d17e61e289270b37015c0ba453988322cda0dcc1b908161064661433188b2302213cc45b08b2340210bc6030bf21f4a109c6070c1a461a108cf970d1e3e6a0eacda103a71164b66845b22c5074694c93c283771ffc30c41b996321034583414d82963ddc2998eec829714dc2978eea82130d4c54d409d8202477caa84045834e062201cc03902965a4c1e681091ba61efc3e28045013a0fc46eb806b04725bac2ac85990f2e37a41af814d0afa15e46ef8de10dde121c26988e5234a579ca908dd5065e37620a6cde31bca20343f186af1bce1a3c7f8409d808a042401c814b1ba65a541c583890ea61c746f29687101a1f843f187c32dba51ec04581b91baa07748c2809d1ac21ea2022c14b00725a1c0cf81091ba65a4c3df87c50712074c0e68dcd07e20fbc036823b2dd62f9c27b8ddf008a375438e947a808b37341df80451b9e048403185f11bce54c42bc81fb1bc21c740a68089090e0b5442d82711045052e3f189a903a204243f18ae70a1e06ec0e582171c2e052c72941bb8a1e13ec3f18ae703a21efc3e287c303b60fc41f7861b0b3606ec034823b2dd60f340e8838b0ea61664283871d2dba075410841bb9cd238cc73181bb1c3107563f18ae704c2027471581d51c750846406933904d632842bc854e83ab04841df80450fc62b9c0cf81fb042609840a6809d10b64a0472241d180d20424b4a87bf0f8a1f843f187c32c3e07440e381d51976394c4d483f107de166c723809d0c32186c27082492dd504263f196db04960844354968703ae00e43549687033e08446e787a71bc65a4c13c810900da5a543df87c507160e243a983ef0a721c1cb6e82d5066200cc2ac864709d114e63df87c5042200e435496932d0e0fbc0cf8dcf0f4e378c084806d2d2a0e2c6ef855d066214e40844331844a04143f087e301160cc472f82151bb207ec6e88087024a46ec8e491cf06b6221c6f4825722821a4c6f346a98a1e09e22cdc04f053d084613c810900720844b4983e308ea376a13cd6870f4e203412586b704f20424036859b0d525a4c1f186b28d531f8c03e829f1352064c35446b3901a092c35b82790f0a5a4c7428e9b1d42063c11381052dd615642be85810af23a442838ea31d2a019c7468361011214bc929459b849609e408496950f7e1f143f087e307160e243a981db009a05e414f92f50a720cc405896e30496076c026829f101a1adc3e087bf0f861e1438e82d500664a443cb873f09f6186c2cd82491eca49942ac86a91d363a4473d8e8d1d463a5408284832aad1aa63f18ff1013a5a222cdc80d04961adc3f196848a731d4c38e96dc84f3092cb43827903bd09362bf824c853f1f7c3f1827d05690936b028713006613a2084c24b021200e46eb824d1ce61efc3e287e3071626a41f88081042e386c0a5c14b1fe109363df87c50fc65b645734109849600e43df87c507165b5c03581092d0e5a4c0c796eb04f20fb465d855901c601943f187851fe216646f181050d26379c2bc91410a0637846f48ddd011214bc1af824d24a509e603580392d0e5a4c0c796eb04961f8c6f282170b325a2c6f14109adae01ac12587e3071602041089687042e042471589a91fe2063c34b96eb0b3238a2084c24b2dae084410b817b0f7e1f143f189a91fe20fb422a8be70fc21f8c13c810927390a7641b85f484f30424b3e414b8fc21f8c0a58e7f04ef188c849421780d6203435b86b30b36091cb7542118fc6073c5734207844a17ac0c441ff8aba574a0a8c121239100ee04396b480735a1c3f187e12d2a00ec0a881b90662022c01c838b07120c740cf89a905da081c0e687a90472064c0ff81fb0426098404e8e7b1c56391413a91a92622218444641ff8ab20bb401e880d04d61a2c2cd86af0afa08449a3852d00f23c8c41d888b03fd08460388510840f1f8c4d487e10372022c03887bf0f8a1f0c1f783f104764994103953104d6196c293969f0a4a2972103c7e313520f34176819f007a084c38e82d500f209c441c883b10c6222c8d48e13237638520dcc2171cbd05460a88cbb2d0d054601d8331007200f403896950fc21f8c1c5831d0f0a2b9c4d482ed1fe2067c0dc8e5f0422075c035818f2dd6)))) (q (q (ReplayFast.packedGroup 6 0x67c0d381971dad260e1a78982937317942f889b89bcb08cc11782291dae3b6476d933702123a926f1c3711bda00bc09b8de30fa64d5c3fd82da9bc700bc1b8870b05a937862878ea49bbf23744318ddd079a0f8c76b81ad0311377688f91111dd2376e37484d69bb3183c7784dd78abe44e26eac7390cc1374e7538ede9ba31c8c18d4d6181223bac2868eed17d713ec3b38ee8976f1ba43cb878089fb01a408980f088f311d477242579de211e42f38eef039a3b6c11491b90d420f340cf806101e611d477283e31dbe0b9c03d883f10862224481825711d2002c1614257845203cc06e80d901ae37ac1a88d7d06be3bb43498a2d04ae162c23d866f292d11e677881930d42237423c8edb00e2078448e84d109063b9c5db84fd1dd92ede11486930cf111e60cf824b287e097c08b8265039a3b8c777868f0bce2edc75992e709a2246423c84891e4a18da5f3c08706b247aa350c18f00d6067c1e6855909ea3a943508d6117d63ba42b1856b17ce3bac7798edf01220dcc0784beb83262fac6e7c4f31dd91a8627a8ea5018603440c9819f079a1a84776855d0ab615847748eeb1de613acb0e8ee70dd21c4c9168edf10720b9c8dc82c88d4315640c9818f09e23ba42b486a11de137362798ee89afb0d441ab8ee324d63b8259bc5750d431a8434444f583962cdc7768be31dca13d4774856b10c20dd47794b37832601ac2ae855b0ac23ba47758ef301221254b0e8b370ffa1c4c03e93669ac3064c6b0807f03c13586a1f8beb8aba156c2b08ee91dd63bcc37f961c97cf030c06885590ac615ac7758ef3012203c41b783691dc23b8c13d82e525720b0a5f1c4751db52cde048855f0ac23bc4779807f22812c1e0e6922495831244a184a5d80da37b4b1780731dba00dc13e803f006a124477349ff833e070c9128eee8ecf041424380670ab6022403487671dc6232c4ff88ed11fa47ac1138229044a088c7728ef11dae3b640988a5d03fe29e677781cf24492976046855b0f0a1e1c7799141285222ce39185188ecf0414243855b00d2044c283944911663bc452e8767044e08941118ee51dae3b640e7808d1dde45049748ef311fa479c18b84d30bca1bbca1183e31dbd1d9e2838ee70226041424380670ab602243b384d323ce23f48f59551069a46c23b3c5072892044c33a8105090e019c2ad808925d223ec47c88eb11d2145c1a6876724423bca52ec8b31de2141ca248ee7022604142ad850f236e3bbc00d92e911fa479c18b89c10bca3b5c12381989167141ca2481050ab61a4c2c588fd23ce22cc18b49ff8ab604140338089119627fc52e8ef093ff156c24391e709a60c5c2f2889300d227fc113822504463b9476b8ed9011a508c1e683e31dbe1bbc171919f1de63b848a08433231d27fe46580670112156c08288e911f2143c082855b1dde27fc97448cb869a0d3c1a883551dc23b7c77982852c610b7616e827306a2157403381070b0215ec7788eeb0112232c76d8a5d84521a4c47488f90aba162c4ffc5072891232e044855d00ce232c47291e7234a47ac1618233045e0f3476b93371db104260338ee3020e0bac01e8077107223748dc81091dbe0d44139886f05863bcc1e685810af63bc47759463062e08cc11785e51dae508c76c41099dc6041c175803d00ee210c4818841116e20e446e855913fe1ba45218ef30b0215ec7788eeb01120c5c2f285f10bce3b5c77781cd2cee52ec1f18ed91dca08b40844a439dc60bac08383550f0e51fc1c3831f1dc127fe2ac810723c23bac2bd8ef30f0e0c86190858e9373067476b49679db611f477148618ad2218477848f188e63b9244ac6b31dbe143c2838eef1dce0d440d882e307b2143477689c111c623948a691a5030e003c16146b386f2052c779811100d213341b9870128fe0b5416c946b0a1e3b8400e802b075a3b741a18eef236e47f418f8ed705d217ac5eb861722824ea20a5c8b50eba23c476b89671dc61acc0cf88951dbe0d542b581110a0e3b9c97388df11c6479c8f1914d11fa052c1e683d72c463b94770823b06e2465c1698edd04e2260e18f926f2431052e0348187031250cc1108231046602347728ef106e226e40788eed0af2052c580489586aa15ac44586ef07b20b2444a8899229a239cabf818692cf22d42b585071dce4b9c47188e523ce45348d288fd12ce067c4c18edf06be1bbc1ec82cb001e061a4c1c5071dce260c1e683d71dca08ecb3689a893070444a9681891db2088405f8233011a499477885790ae64a247758eed0f0a55424b3c507022245448db8edd003a259c1b2924905a9259e2668edf05be58e2359c111236e04442838ee7116a15ac034801f009e3b743598edf0a1e3bbc28692e71dda237c8f38787020e478c47e858d0b1e14b40a6868f1de208f42bc8f651356259639194251dc11ace16e86b30dde23948d2954091e319dc77981110396141c11c84cd1bda23c4771915123fa3b7400c896501de56ca4b2c06924ca499c76f96390dfa3b82478cef30ad622d408881cb0a0e3b9c24184d123ce23f411c8787020e4a12465c317116b17944658ed7047222d2465c5eb0ce922d608881cb0332006c8db48b38bce19d62878eee8917040403b43218ad625ac8f084d706423bac33a848b1de113be24384851dd213bc773488d810e5602445c2dd05ca) (q (ReplayFast.packedGroup 6 0x9046054e27a8e20c6a605c72f1dc92abe1ee8ee48bef040c07f84799db6044475241c18442091412082491dae50ccac98ef0835f08e411b8ed723763b620c8c23b048a090476d8aaf1dad009671a81c11dae17dc7798191004a06ba0c8ced702223b6c7258191079a390c76b443f8e0e0b520d7ced7038208847528e2d087e03f423c8eef181606bc702d14d107e01ea2fbced70bee38ec7028e21835a3a92702ced702222d1e0d48eda8bef3b5c06c801d0bee39140c845f79dae3a942fb8ea51dae092c0d384791dde076470245f7835a10fe76d823b1dca08f4778843f1c7638a221fcedb04763b9411b8ed9038203b407580e501be37ac14382851dc210fc2118aeb04ba2f7c6068b470cd2113495a44799d4a070407e81a70bee3bcc71d827d1dba00f4039883910c611e411082411c4e50cc0c245f79d4a069c07e81c1044238840128e310002000c01e91c91dba0d541ad84791dc617dc7704e31834e070401280fd044238c4039800928f938c671680610382088407e802524be470476c836104823b92605ceef0bd238f256fc03d1db906460e080d901d60b4cb11801d050e13ec8db8ee90322044498141919dc2091411f82470322073c7728ed9087e3bc477784230bce302a0e0cadf1dae09141238ee51de207047198e311c53205477941c195be3b5c11c8edb1c523a940e086749c5338a456fce4715be3a940d68e329c9f21b447384d69c8f036407582d3003a391c0cf91b71c5a3a92723ce3309f603ac16c87011dd238ccb118ee1010e0884779856b06b6044476d850f0a1a3bbc77685eb020a5b4256fce470dd2044476d87010e0e3bcc7748adf1c9706ac33a4adf8a0e3b9c1e681111db619dc2b58483020a2b7c2698ee511c60904124914d28661dac7784e4781b203ac16a82d9003a39161e691b7033e390e0888edb0a1e141c27d850d1dde3b9c7748eed040e453c4e04e3381d63a94719946b1c2538ce3808ef31c663b5c12282471dca390640a8ef09c671c0477987071dd215ac7208e331c79390675280eb05a609f47094e339dd217c43748221079a38ca71dc0eb05aa581477482d3079a1ba41108e3b1de215a471a8ed70be238ca71fd14f031138d612282391c6938f67788e3b849208f471ac4791db53816752822104fa3b7401e8e051c6a3b9411d82450482092476d8ed728663bc407e85e900e646bc0c24e359d4a09f470282851dc20a1c22a8e351db608dc76c843f287138d622a84789c0b3b741758e051dc538ce0c4886d11ce209a718c0eb1c62063c38082d89c63036407591b7003a58c2717ceef288606fc11c8eda9c5b06f476d82391c5706b476b4e299dae08e40de8eda9c4315ac2b084f11dd1209e2f884d68a17209c76d40258eba0f3406c80eb05a6588c16c827d1dc23b74043835b1c42142c0128ea49c430f5c7724e0581b203ac9104adf84420d842b58adf0be23bc41218ed9286602148e44adfaaf22b7c043800d1dc21364374947e955f48f476c4aa9865e0e42413c4771dc517de8ca846328b1142e11d82491db644f4778402586e200ac00e8111236e009477484f909c62aba012c01d02223b6c8db82851dc23bcc1ad8087059e09f41b8802f0dd237b42b5802509ae142c76b8e210e0a14348c38eed0bee041477882291c09142e0cf81111db605ec1129579020a142c7764025805e17947108ed7004a17c41248ef083033b5c2f88ef1059e0dc4124846c804b3b7476b85eb1dde17c477882710056009407885730af23bb47758de1090e019c01e91e11552237c0c088269c4f1c041428ee104fa3b742f28033005600947128ee90be217ac7788eef0b0245041248de9146a2cdc08e4e258afe13a2711c35b1de60d3c77187011bd13886122819c9c3b240c4364e1b8222386676d8e1787c611e270ad47b1c270bb476e4e11822e1ea2707ceeb090e146245ac3e311e101260248483020a157403388fd1206479c4e092e709a63b5c2f285e70dd23bc4a3f82471dc2021c13a835b1052216408f8e030339225608887d4871b141c7738483079a0dc4430811302223b6c6b081a9044a01a43b38eeb09a6238c8a68189030617c4a199289071a3bc4121857911c11ace24384d283970f5c76b414b89f23ba2088c11109f63ba40a58ef3039649dc77141cb8396157433b41cb8a0e3b9c3598edf119622d4973889511ca3b5c8d292a703960f34a2995e71db913c62788eec836317ac0d881889c1b13e47774e0b88ee3b6a704c42303d1003e118806307ba381c8f591f71126003c1654e078012002caaa4e058bca1ba42728ee900ce490a6a7c7871a9d380e11282271bf33b5c6fbc3e31dc937c613a835705c20b12411c1131d4a00f408d8eed01e603646f680d10ab615742af85611dd63ba47788ef30c1e58744118713079a0bb49188ede9bd3044c75281171db6046c77680f301b637a476f8df11bde0b526f8c0f302263a9408b8edb1bd23b7c06d8df71dd237c416a4df7822e3b6c0898ea5034e0894043806102363bb407980dd01b241242f896370bca3bc441c8843107a23a44818be706b63b9477992db0f0a37d693186889be303cc0898ea5022e3b6c01981a7044a018406e84e90bca58dc41c883d10c62f9c0c48ee5079a33226f7cded0ab615742af8eeb1dd23bc4109961c9bd308941ab8ea69bcf) (ReplayFast.packedGroup 6 0x2400888271de60934774855d12d62f9c374850491430404917485f8462018c0808001000e000c01e81831dba21b48e7947b11ce1ba44b58ee90e263bcc413c56106c247aa37bc06504f6021c08082e707aa217c8cf8ed911262b3c5f38ef104623b5c09889ff00f518e67708ee5107246e417392928c6f0d8c51944cf85ca133a024cee90c6e1ba43778edf0a1e51ec7778edd00921d8c51646378d2608a477484830aba134c471891f0a1e3bbc2f3867888f33b9c77484830aba019c0488101004a15e423c8ef30c6e3b6c31c8069022613f4932926706ce3b7c7708ee50dde089cb558be68c7302442bc84791de618dc76d8ee91dce00946f68ea50c721ba43778edf28f60d949328edd00ba51fcb0082d51dc200bc6f486532b5e3b5a31cc55d020206f48ad46379dd2157408080250222045c75292651dbe1bbc1af898a88f315e47748ee70b0a00941b484fd1d4a14443cb84791db6045c708926504023b5caf48ede88f31e5c012857906d213f4752855d020237b423c86e922b6067c0d38ed700d618049128ea9003600c409a86f7283d11e601f84830aba019c08095eb25b63b847728087044e0d6454d91eb10a220f4916819f034e3b5c70a92251dbe047c541439182021614775814d0ab6162a17dc36923f503f607e81bf245d0af62b582bd046a08cc1148ee51dae3b6c1b382fb0dd20e4217dc3670ad60bec1c8c117020200946f695b3072a07343c28eef0bce1a3c62484d685f71bbc76f83e32c010af6080856b00ce0d6c04388e910720af417d86ef1dbe51ec76e803d1c2a01da17dc08706b615ac15e80670202215c8d2885911ce23a441c8025105625ac41384d7000e3b5c2f2922f1c2a067c76f96f703350af6033810110b2239c4748839004a1ba4415896b104e135c0038ed70bca48bc0cf819903360ebc09a82ed1caa3b7449395fc846f0d941c8857904023bac8f088df11d608dc4c78ee0846f15e477591e111ce210c080832f1dba00f411b422186b65292100c101004a1ba41008ea504423b7c1b2947b28fe542416a83911dba3b842c0857904e20c7401e8ef31dd60d6c39282fb114620f411bc2ed00ed08861008ea50dd215740808067004a1bbc779858106d21df496d87231dca088493380f11dc2023413d88a11db108861ae806b1dae08c47534201804a044476d8d610ece3bac2bc926509fa3b7c1b486ef1de506be39c9532832355e4268414b8bd65b4207fd22d1dcd009607f8eed004a157c71e402581fe3bb408080251dbe08840c882371db60af4752847917c63b94122824104923b5c76c94331de21a4c0d4814b1dde17a47678853030a08041af886d123618e431b963b0fce29aa0a5c2bd1d4a06bc0a54be3846e2f8a557c1ab1ddd11e607f8eed020206bc77480251dbe02140638ed9047e09041218ed71dca3bc400785e91c190af611b8edb01fe3bb408080251dbe0af4042800100123b6411f82411dae3b940d395f7264d0b0603d883910c64b4a15ec2371db603fc7768101035e3ba40128edf057a3bcc37f84ed1dce0b041ae835706a23b947708ee3049238c4b258ef1245a053434992d6858303fc77681010322009476f822122750af607f8eed020206bc77480251dbe01941108e2d06be47ac41e8239a45a0afa11bc0ff1dda04040128edf0442044411c823b1d4a3b5c8518ee4820304040828478832306bc7748191038313ec75241918382009476f835d05820af47728e311c0a06420e0c1af1dd2070411b82bf89da3b9a11bce2f004a3b7c0328221007e48b46058839057e218c474808500123b640c1823f1dad07060d784f71dd106be07f8eed004a3b7c032822101da03ac2ae81af1dae091411f824704723b9476c8ef11db60d74042810523d6479c6eb87850382179c77782371de62abc3748780955f134c24185031dcd08de07f8eed046e3a940128edf00ca06bc76b82391db604142ae823f1db2021411082451dca0d748f5883d23ce38b4377922f000e134a4c5c2e72a8d07060128edf035e3b5c1228ee506ba088411f8ed9010a03fc77682391db604141238ef100ca375c3c2855d23d6479c07680eb038108de07f8eed0aba06bc76b823f1db2021411080251dbe019411c8edb020a0914772835d23d6479c1238ef101da03ac6eb87850a1e3bbc2f381c189ae29cc37487811de506be07f8eed0aba009476f8221035e3bbc0e08edb020a08dc2f88ef10492090c7728ed928660d741ee80852392069c6f0423781fe3bb40e08edb0aba04148248ea5035e19d20e0c0ff1dda15740128edf022208dc11e823b1d4a3b647788ee5020217c44c541af81fe3bb42ae80251dbe17ac0d78edb022208dc11d8ea51db23b94080898a835f17ac07f8eed0aba009476f80650442041434b81ab035e21b48e788e71206246c44384d114e6162c0ff86370c724b34006866b089a47ac1a8967a835f06ac0128edf040e070455740ff81fe143475240ff81fe3b941248ef11c62091476b8241286608ec76d80fd09fe13cc7738ee9007e57dcaca40ff81fe3b5c11c8be281ff38b40128edf07ba0d7411080ff035e3b6c07e8ea681ff009476f886b234a0b9c0128edf07ba088407595712ba2467c07f8edd1dc23b8c519c32f146538c611d82451db6069c76b4c0b9c5e009476f8065044247040428ed9047e))) (q (q (ReplayFast.packedGroup 6 0x32c77987830aee15e477486ef10aa004ca9f888b1dc60c5439191b10ed90c56017831b062a0cbc1e48027072921562ac84d28f0704c476c8085018e156415b8edf00ca034c43a885911de032c77991eb23ce047c0178eeb10aa0c6c20e8a7d0f0521567758559010a031c032885911de1c8c38647839de215f477486ef0d651c362ac8519090e121415f8ee88197156408f802f0afe16042bd8ee91de23bac53e848701950bf615b8edf00ca04c476c80850266031c08f802f08aa08b417e870b124621d438685590afe16042bd88591dd23bc477588ef14fa121c21188550a311c3617e8135026637b4303802900460094078892310ea0bf438581311db208b422a82b71dbe04d4099811f006200bc2d787831dd627f43868e091dc11e0e01882fd13fe2714774870b02623b6404280c7045a0adc76f8065026604d40148023004a03c42d7885911de121c459878293ff04c409a865c93fb0194391873916463b822d7c5af1de215a477494011c4916be0128ded138a3ba42ae8eed0b5e158c77545af8f02169c2d795190fa6184434449c58c1e3892491c2fd0e1604c476c822d056e3b7c0328085026a04cc0638ded01a6247c77889230aba156c7748eeb0c1e1b4cb0e492385fa04c476c822d010a031c15b8edf00ca1c2c0698029004600942ac80f1123e3bc4776943f24fe142a48fc55f0ad222966e78ee88e17008c014802501e6040407885751dd90bf60118029004a3bcc17e80f302021c2c07848558e461c3477042fd9de604c476c822d056e3b7c0328085018e0bf438a885723d646948f388a50bca247c77486ef09b2004c42a491f8c1e3902452ce41056e3b7c03281311db20214063822d0e2a47ac8f38857234a00c49878ee90dde0f54165d2dd05951c5609981310ada15ac2b38ef11dd23bac8a9961c85fb3bcc15b8edf00ca04c40118029004a0bf43fd87150ab215b42b08ef11dda165c34447159db208b404280c701a621d4116811f08b207a217ecef302623b641168455056e3b7c0328085026a04cc063811f005e37b43e986c90e1a3b8413d8423114a0bf43928eeb123e1c54069491f8062008c01480250ab2158429585911dd9229608f88a50e2b21d40f4470d88720c6a15bc0251bda0adc0c683e31dca11cc23a8ee32b663b6a385ceed0ae63902346c70d0e2a1f4a15bc02f05a5032e28c841d1ba1031e1a682b71de600bc06380cb0e020b6a065c2b71de6031c6f683af0d1a171c065468d818e0d3401782d4871b225475242b7818e0d3401782d306b63b841aa8ee306c23b9415b8ee9018e034406680c1069a047c01783cd07c63b5c16a86e90d1a3a94286838d1dd91a360d6915b03063b9c8a68a01107e58dc76e42b78e16031c6f682b71dd6247c77983610d1a3b9248fc031005e27143898735075e248a346c34d018e00bc43c82b71dd61c2c1ad8ee10e76031c6f683af07ca171c3e942b78e16031c0178513123e0ebc4fe8ee507c60adc4ff8ef306b60d547708ee322c21d34346873c93ff00c43898e250b86378c09d49fd875e1c2c06380311bda0d841ac8ef31dc21c4c39b8923a6ae389215bc1c11b9e033448f80c707c63b5c1e6811f035a060c8a6883f279e144c01782b72c0a3bca15bc70b003600bc3ae835b0d2a3b8418488a1056e2b7a48fc0c7069a00bc43cc70705b51c2e063834d005e0b4c063870b1de60d6c7708e3906c23b9421980310052008c00d8cc107c620a62e3813a8e17031c1a6802f2c61032e385954a818f0d340118029005e009476f835f06a20d5c7798ee31dc2031c065831511c21dfa065cedf06ae3b841ae8ee5019610cc1af8ef30b8e3752065cedf004a0d747728357237a3b82063cedf06ba3b941a6802508d60d7c779857b1dd615fc77484870b023bc4011891f1dda0d5c77083511dc60d7477280d10196031c08f8031003600a420e8cc108663b6453e887310f223bc28c89fd0e463b9c6d88edd04e620a401e85071d49247e1af8ef3004a15d46be46798d1e157c49184ed1dce23ec33c491d9d4a1a3c2af810109da3b9c91688fb1072247433c48fb80de1a3c0808233045e08a411a8ed71db23b6c772808d0262070c916884312060e4424a857714d23b8c47d84e50aee00fc347855f248a1e143c392c11de523ee01284e903321bfc0cf86a91de50a1e030806f0d1e18842af8101004a37b48f588e9107a23e49168391033e510c04884950aee4e5c2f284e9050e066c37c801b0b8e507a144cee70c4204042c28ee90a22019c2f3811125ce3b6c8f3822923d50a1e030868f020200948f59397107a17a49168ed7033e066210bc8fb1bda084c77882870512085c77982851dc20d6c0438561020213b427d8ee71d4a01842df91870c263b5ca218233233a48b248dc5610b0a3bac0a683910e4a121490848fb806613a4b0e8e250ab215f47758ef31de223ec76f82851dc21c9427b84fb09da3bbc7528ee728921a3c2429211221d23ee2be8ef10ab213dc27d84ed1dde3a9477394490d1e121401f910f1e4623ec17088eb1dba145c13f88a38e4a3b82192c3ad064a268a413c5610ad6159c7768ee91dd602444bd424d846220f4031810117ce3b8441c800911d20d741268ede8a0b11d408b8eda849b1c04a3f40458462018c08081a710be228441c883d11ba218c02281830bca) (ReplayFast.packedGroup 6 0x17940328ed7018e047c212818505fa214a212c0651c550e7e2198ee083cf03fc1e680651dae00bc07782db07b23b7a07fc0651dae031c08f80ff0ab215f42bb85711de23bac7768233011204048fb85e9030f13dc77740ff80ca061c8a6883f09f63a9407f8edf03ce3b8c1cf82bf8bee08e20f3c02f004a079c1b28827057d03fe27d8ea5030e453441f886b234a031c18a80ff1dc6030c0f340ff80ca13dc276944301fd0be617c8076862b0b9426782f9800a0b0a0c3c0651dae10947728315017e033c11982250456079c7788edb1db23b8c088813702723a9417c8edf05ca061c2778dce830f019476b811f0bca17f4a21818689df079c77180c7006200946f684e90dd21b4c1648ef311321e1c4818df485f30dc417c431580ca3b5c08f8183062a3882212c0651dae047c1188183062a3a941cfc4f728850c5608884f9155e3b6a0f3c0651dae018c063811f00620e7c1b2836706c63b7c7728ee10462021c0f3831523d50f9e4349520873f019476b80c7023e008c014802501e213f407981171d4a3b6c0d382250306472417ed14d00020e7a17cc0651dae00bc6f6823304563bc476c8655026e1a3416a42bf9de61c4c16a41cb80ca072a0f3d1cf1126062c95e952082631bfc77940cb90ee229c439889304f60f7417c837b0585019606580651de60da477183731dbe0b8c1ba8ee506de3b8494980cb00ca3bcc0988ed906ea3b941b78ee10846079c08f80d3857e2242032c0cb01a63b8c1b3836306ca3b947708edf05fa224403286e907aa5482032c2fd1122032c0698ee306ca3b7c1b38ee506c63b840328ee907aa2622032c0cb01a63b8c1b28edf00ca079c0988ed9010a031c17e871510a20c560808dce85fb04c476c80cb01a63b8c1b38ee506c63b8421181e7023e0afe43881e881a7032c0698edf026b0dc447840d381a60b9444582b71d49034e2fb81e702623b6404280d31de215b409a8ea503360ade27d8ee8833717dc37795490e1e3b7209ac1e700ca04c476c8085018e47ac8f38857234a009409a8ee90dde54fc8e58013000a0f3426c91c10bca067c0cd413583ce04c476c8085018e2a6c01f82be81a7034c2b0856b1149034e03285f703ce032c0988ed9010a04d409980c70062215c8d280d31dca0adc75281111c150ade0f381311db2021406380cb01de00c415b8ee90dde56ea15bc60f09d21ba442740d381de0db4770827b2a7e034c77441e7819603bc06d81311db204d409980c70062008c01480bf045e088c1168ef11db63b948a0811114d20dc47798ea51dc63b7c17280d3067e3ba2069cded03cd032e0988ed9026a04cc0188ded0196109477480d3045e3bc40f3c60f0e0613a2069c0290046009406580f101a63b6ca1f81e71de6384477187870ac20c5407982fd1dca0adc76f81311db202141f3885c81a7109477481e71de6034c2b08dce87cf109477483e71dd604c476c80850266031c374961d0c0a454c27684f309f63bbc7788ee71dda0a1c75240d382623b641118085018e00a40118025019603c407982b71dbe019442c8903084a3ba41f38eeb03ce3bcc09980d30dd21d8cb0e915309e63bc45168eec81a70adc76f806502623b6404280c70052008c01280cb01e203cc0698875062a0bf4772811f23960f34237841d03d110960f38ef3062a00a40118025019603c407982b71dbe04c476c80c70dde15ac2128edb0446586a212c0f3083f044419f8ea487cf144c09881350cc1079e18a80290046009406580f105fa3b9415b8edf026204d409980311bda10942778eeb083e079c2d787d30e6e11b477083cd032a467c44888eb07cd079e01282fd03ce3b9220fcded004a04cc09a82fd1dca10942778eeb0dd21b4c20f8ee889df1cd40f387d2884b0c540148023004a032c07880f305fa3b9415b8edf026a04cc09880c7006237b4a36877f0dd21b4c3c28ee9083e3bac32e852b0a5a169c4d98eed079a15742c692b30591107e18a80290046009406580f101e60adc76f81311db2031c2b1961b04463b6c08895471d490f9e39186c90a3238942438ee8862b0adc76f83151dd213ec3c143158052009406582b71dbe0c54779888b1dc613f43c14315826604d40658ded056e3b7c30387810f2e0b8c77141e787ce11b2065c2b71dbe01940988ed9010a031c08f8deb0ab20c540658ee10e1a13bc77486fd1de616042bd8ef11dd608bc24380d323d6216443a91e711de29f40f38855062e145420f84250dda1bc445946fd9dc21bf43c144ef8e1a0adc76f831501963b842ac806502623b6404280c70afa15dc2bf8ef11dd63bcc117885911de28ac277878385ce3a92386c2b71dbe0c540658ee10ab201940988ed9010a031c3c18ee90afa15dc2bf8ef11dd63bcc117872510b223bc3864783856e3b7c18a80cb1dc209ec2ac806502623b6404280c7023e37ac3c18ef30b0215ec7788eeb045e121c06991eb10b2476443a91e711de1bb43788a7d03ce0c5c28a841f084a22ce2f6926c8f0709ec2ac81311db2031ca9f86ef11322234473822f10aa3bc424385791dd50c56098813502023bb42b9856f0cc5032e2ac82b71dbe04c476c80c7019608bc1118ef11db616042be81111de63ba475286ef1315032e2ac80dd056e3b7c03281311db2021409980c701a6215c8f5885910ea469449091e711de)) (q (ReplayFast.packedGroup 6 0x34c1128edb02224d0c752886f1dd9003e0e581391dbe04dc77880cb1db2019476b80c7023e195c7758089017e003c77983751dca08c492e400f817e032c76c81371de2195c77581cb02723b7c07f8ee900ca3b5c06386ef001e49a4772872506da3b8205fc0ef039604dc77880651dae047c05f81010bee3bb477181e706d20d8c0c58ef31dc221944758514839704e476f81371de203fc77481cb020217dc0cd8eed1dc603bc0f3836906c63bcc77086ef2a4255d428a41cb81fe3ba40328ed70bd63bbc2f281391dbe04dc77880c70396089476d811108ca3a9477982e7067d072e0328ed702723b7c1ec80ff1dd2019476b85eb1dde179409b8ef1018e047c0e582b91de607042328b4723910b2e17c8de0857304e476f80ff1dd2019476b8063018e1bbc18d91eb23ce224c16541cb826e3bc40658ed903960ae477180db02723b7c0328ed700c6031c08f801b23d64724449819f06d63bcc1b78ee1233e0b948db8ea486d703fc77480c70dde222c16442b982723b7c07f8ee900ca3b5c03180c706d20d8c7798ee10dde021c15c9520827304e41b58ee1010e031c1b28ee30bee019476b806306e23b94118885911de0dcc77981371de214560658ed901fe3ba432b898f1dd513e60cf8607288513660d6807a8273032c76c81390062006c0118029005e37b416982d50df6507a232c58114690c6e09b8ef101963b640e5c08905f9066e0118029004a03cc08080f10ae63bb209bc02f03363b7c0e58371026e0f34169413783363b7c0e5837100ca3b5c11980ff1dd217c40658ed9027204dc063811f005e37b43b5886d11ce0c6c8fb8087011200347708eeb09b210cc3748e3905b61cec1f287d2863700bc23241cb83363b7c0178ee503960c6c2fb8ee306ca119635283e78dd20b5218dcee501fe3ba408f80651dae072c3b591cf03363b7c11985f100c6031c8fb8be71dc20dac0e08e2883cb1ba4ab6419b8a2a066c77180ff1dd2079477986ef0636019476b82330be2031c08f86a51c0e47da18dc0ff1dd2019476b811f06c60d9c7708ee507ba0f9c3b541e583363b8c0328ed7046603fc77485f101963b64063811f004a0da438581c110a647dc0f2819f079a0f7476d8ee5022e11940f782668383032c76c802f010e022477081c11dd507960cd8ee306d21c2c0328ed7046603fc77485f1018e047c0d4419b80ca3b5c11980ff1dd217c4063811f0bee066c75281111db60c6c77981e5035306a442941e5805e021c0448ee11dd6079439c87ae863717dc0328ed7046603fc77485f1018e1bbc44580d283cb032c76c84331021066e2fb819a83831ce40fb831a8337019476b80c704663a9a069d34f2c321362065c0cb01a63bcc2d78edf00ca3b5c11580c7005200941b4870b033613f47538ea48337034c77980651dae08ac04280ff1dd2018c06385590af6160442c8eeb1de2239c24385f109a1032e0328ed70b5e3b7c1ec8ee3019616bc76f80ff1dd2019476b8023005200940cd8ee5038215642ae886101e250fc752896d1db50706771819b1dca17dc0698ef300ca3b5c115808501fe3ba4063811f004600a401291f70bca17c42f58ef11dde16048a08b37146a143c08e419b819617dc0698ef30b5e3b7c0328ed70456021407f8ee900c6031c017819b10a207040f288eb1dc2107418d87230e72383a0cdc0ff1dd2019476b8023005200942ac855d01e23bb408a943f1d4a562c76d40cb81a63bcc2d78edf00ca3b5c11580c7023e0dd41b78ee51dc2108c06581e881a716bc76f80651dae08ac04280ff1dd2031c377856b0dfa034c77185f703361b4c75283dd09f23b92069c6fd01fe3ba42d78edf00ca3b5c115811f06c60d9c7708ee508460f7406989888dfb03fc77485af1dbe1bbc0328ed70dfa0f6435246fd80ca3b5c2d78edf07b21b4e07f8ee90ad6019476b822b018e0214031885911ce215c8d285af1dbe1bbc16546a581fe3ba40328ed7023e008c014802501e604040788eed0ae615bc77889871dd516be01785af0d4a17dcad38ee28d4b1b4c0328ed70d4a0dac1b883651dc23b9477183d703811a9603281e30b5e00bc35282da8da703fc7748023005200942b585690aba3bcc7788eed06e656b493f89668b5f078c032802f0b5e0dc416986a5875e20a2303c6a504d916be03281e3222600bc2d785f70c0d16be03281e3222600bc2d786079dc6483c1d783ee8b5f3b943808ef3039603fc774856b08b2079607f8ee900ca3b5c042822b023e031c8fb85eb1dde17c477891c9033e018c428887108ee079476d81fb2545070607f8ee900ca3b5c042822b023e031c8fb85eb1dde17c477891c9033e018c428887125f607ec23b92a31db503fe0e080ff0e0e3b7a2b8c5711dd9145603283d91dad13e61b3836d1dc63b842fb82e5111903fe0328ed707b203fa11cc2e71dbd079e0328ed7004600a401281e6838307046e741e7a5e2046c772926507ba3b7a0e0c03103ce13a40328ed7004600a42c2810103823bc42fe84fb1d4a510c11c80cf044a08c41158edb1dca3b645348ee309da3b9c9168843120613bc2c68657029913be3c2878725b63bca212c03f013a0bf632b8eea847300c40f384e903823bc42fe806509f63a94a2181010bca3b5c08f8185229a20fc11c41c18202019476b82330abe070401881e709d2) (ReplayFast.packedGroup 6 0xbe61b280491d4a085c2b842dda30e0b5215bcdd91dad073e18f838682230d548f54049856e012477188cb039e3b5c2868eed02223b6c08086750513157411281ab0bd60a2400696d0851306ac16e404982223b6c6b0828900923bca144c50d1dda044476d802509f60a2477487671dd501262838ee70a1a3bb40888edb09f63ba402487671de211e477541cf8cee073c44a8ee30a0e0d6417c8ef10c1e11e21acc1111db62fac77542f9912a3b8c0888edb1ac200941448ef309f6225477185071dce04440248eda851315ec1b484fc839f044476d800f004a06740cc84f5039e3bbc27d850d1dd23bb417c88951dc6141c70d8ee71dbe120c1ac8ef10d62179c54e8c2d09a20b7c46e82891dba0d343cd43598a1a3bb408884fb1dd23b6c3b38eeb112a3b8c283847885f3044476d800f0d261a5c53c8ef085bb0894165c5eb0321047e2ae92b682133ba476f811f1dba0424779886f0719047e1a8806702021564007802508ba3bcc2bd85811dd63bc40448487023e215c47491eb234a20e48f384d11372179c1e682cb1ddd047e0078025045208cc76d8ed70222047c752831711ca239c8d2884300f60be40cf81a882130d441bc857b1dd61604778808902021564077802505ba3a9401e8109153608a476d431b86f23bcc2bd8eeb0b023bc4243808904e2019c0808559001e00946f582bb04fa0a1476e8ee1069e0c7c18d885723d64fbc45391e7284a13442698727137217bc2f685f126923b5c2108df6863703bc0128de5057f08cc11a8df8842f0afc2bf8217087d0afe15c80252a11084e012857d04260d9415c9508842713dc2be8ded1dc60c6c27485e50c1e084c76b9443057e20e443182d705aa0f341b8818904623b9218dc1010066120424684951dce3bac2ad947f252a3b8477987872aad0bf61768edd0e0251ea15cc1171db606f415c960085f73c0c77842b9a8f63b7401e81171db6046c776806101e6036c70182ed00e620f416a947f1bde3b845f38de91bf1079e13889831dc106be76e80dd01b63b8c0d7877d2bd625920d7cee31dba03cc06e87850b1a14b429581af12c903f601e80f301fa01dc76d82eb022e3b8a0e5c00f004a17942f58ed707c606720e0c2e506a217dc0078025107a224c03d8315033e510c0d4c3cd032d066e17283510bee0184374885b11d21584098418b9dce00fc17284ef013a3bac0bec8430c420b941a885f72c3a13b42f28ee70cf23bc43078ed702723b942778abb0456109476c41399dae08c439740c78d861b9a05fc03d06aa17dc19f80771dbe20e4036889f004a0d54a12833f1dc226ac76f407980f23b8c2fb87950aea009428684f30a1213fc7528ee91dde3b9c17781c300f6120c09c8839113e23748dc817d0232062c76f80c71dc2023cb2187a9017e3b5c06789bc818f04642ba800f004a467c51d83cd1dae06743d485e5018e13420c5c02500da1c044d5946b0efa3b8476e8723284905f603c8966827317dc1ba836f06e63b947708edf07aa0b8c8cf91b9107214347528137838601ea05fc06900d620ec7524079826e1bfc77487011dbe143475286e90a1213fc7778ee7007e120c01281c305ce57a403c8ed7107201ac46e80bf018e134a09bc5750f2a187208fc00f004a17942f38199039a3bba08ac06122221dec7708edd010e0d6401e91c081970d9416983e31dae06b40658ee905aa1ba401287011de6209c8ad8101022748dc77640cb86ca10fa061c89f0eba00941b880cb1dc21c940618ee90e0e54dc76e94251dc60b54015821712f63bb2065c567019651fa07fc74d0695032e46e86e90e0e1acc77440c391a6263a05fc11b05f5019675280c3019e034405f80c7004a01941b4927e818f024477585631b9902fe0368dd280cb3b6c77188111db63a940638edf0ab2009403280f1019602fc32b8eeb0ac63ba438985ad258102fe01285590d12179403281a70186003ca198ed9017e10744ba846f229a0f7c1f2883f05de2972065c0250b2d031e06180cf01a23a9a05fc0cf0ab21a242f2922712e901961b983751dbe562c772400f81fe3ba40658ed9001e15a42b182fd1de1003e0658ed900ca3b5c063811f004600a401281371de2072c00780bf1de607042c080f102263bb4a1f9297022a3b6c7718ea5034e566a089c00f026e3bc405f8ef30382066c0e580651dae031c08f81131db608940d441138226003c05f8ef3038204dc778819b039604e476f80ff1dd2019476b8063018e008c01481112b3a3a9477192c50316239447391a510860c540be807a831703fc77481371de2072c0658ed9062e0bf2089c0bf1de604e476f81371de2008c01481131db60444ace8ea505ca3b8a089c00f017e3bcc0e081371de2066c0e580ff1dd2019476b80c7023e089482488531c963a9205fc1371de2003c0cd81cb01963b6407f8ee900ca3b5c063811f0036008c0148025017e3b8c94b8eed03163b6c11290491d4a13f40898579236e3bac0cf808910a5062e0c5800f026e3bc401180bf1dc6072c09c8edf018e03fc77486ef00520444a2d81171d4a15e4a59839514e60b84775878511ca3b74490832f11461db20c5c00f026e3bc407f8ee902723b7c377819b0396019476b80c701a6089420f8eda817f03fc77481391dbe1bbc09b8ef1001e066c0e580651dae031c01180291116)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x124752809d017e3b7c17285f703363b5c1198ef10bfa3bbca21807b09da062a0cdc5e502723bb40618ee900923a94302860f1dde3bc40e1891c807f002c0618ee9046208d415b400b82723bb409a80c31dd201bc04e80bf1dbe0d440248ea505ca17dc012819b1dc2073c773803f030e2a6c41c8089001646e477582c30aee50dc1ea8ee4839f030c2768ee8833704d404e80bf1dbe0d440248ea50bee018404391eb00923a9404e80bf1dbe0b9409c8eed107a061c77380c31dd213ac0e04187807e122a0bfc2251db504e60618dcc826b030c7748dcf030e3bc404e80bf1dbe0d442fb80491d4a0b9409a817f02723b940618ee900de15842ad8ef31dd602448a04187813a02fc76f83510bee012475282e5026a05fc09c8ee501863ba403780250abe15b42b28eed1de63bac1ba91d282ff030c774817f1de2157c278417f81863ba427585fd1dce13c40248ea5007e033c0618ee9013a02fc76f82e50ab6122c77588390336587209ac0c31dd2003c012817f026a06620bfc0c31dd2003c01286a1033a04d6307891f1de104260e6819882031bbc03c40c381863bb404e80bf1dbe0d440248ea505ca17dc19f807980f23bca061c4cd013a02fc76f835100923a9417285f7004a21bc084855d1de6551c37480c31dc2023c1b780f100d63b5c080899d00c223a48f58a9b258a20e4449800500f605fc1614101846204d477240c3817e3b7c0248ea5013a0b941a8855d0bee551c374886f1de61334084800f01863b941ba8101026a3b5c986808d01223b64775822f0446121c7788edb160e51b40e0872311da146209acded04663bc496d87930f22204a080c0bf1dbe09ec043855d00923a9404e835105ca17dc030800f004a23a48f592c51072224c2f2807b0586067c0bf8100818702fc76f827b010e15740248ea5013a0d4417285f700c2003c01280c311d247ac96288391126179403d82c3033e0f74080c1991dad030e2ae80491d4a027405f8edf06a20b942fb800f004a08c476b80c3058622648dc8839099e01ec003819f0332179498d40c3817e0f5476f40bf817e04d404e40bf80da02740248ea5004a040477691d31dd6030c77482ef017d030e0808dce817f0404776806d013a0124752802501863bc42b989ab01e23b8403c8ef30e4a02fc76e946b2a72286a061c56301120404776809d0bee012475280791de60d54061882b15361ba401e946b1db9030e0248ea5001e009415f823504663b9476b80c3032e20e490e4101813a012475281011dd2061c37487011de60d543c381cf05de17dc0248ea5091600dc003803f007a25ac7738edd11ca1b9413e88b705660c741c341cf8f0e15740248ea50bee20e442188dd12060c820c3c1011dd202741bc80491d4a0094a358edd007a0bac2458841116e290c16a831b2a11044e1a781ce820302742fb80491d4a1c1ca9b82131dba3bc401e82eb0abe04047798787050e061a080c707004a15fca84409d80923a947718101046e3bb404e8edf06ca1c1c10b409d80923a9417382371dda3b8c080806f02260124752802505c23b7404e8ee1238e22448dc91e31072088418f8eeb012203c41b483671de63b942b086f6863f0b8476e809d1dc23b8c08991c71122478c8dc8839044208dc776810100de012475280250a26156c37b8ee506ce03c450c86f90dfe1d1477987251435088613d8ee3020203bc2bb857f1dd63bcc9148220813b08dc7768ee3020201bc0248ea5004a499c1ac8a010aee1e147738eeb007e0272170c2371dda3b8c080806f02260124752802505c220e48dc8df12a823b84779857f24cd0b860248ea5007a122a11bcee309e6040608087a7046e4a1c76f42379dd2040427f8ee7090601e477982bd0ad6573c923827b1dba18dc7704101846e3ba408980491d4a009477681010aba0cf477591e123ce23f41b98ee1011e499476f838d0f0a1e5c2c68ef328920d7c18f8a0105c23b721b9c33d1dd63ba47768237004a0dcc76f8365249254221b9c11300923a948f088e5234a0b9c8e3433d9dd23bb42ae80491d4a040411b8113004a02449328edf067a0e341b98ee0871b0d8c1ca437386ae262a1b5c8932a410d661b18aa8867b08dc012809124ca3b7c7768ee900923a943cb8ef306be0b9c18fc0491d4a040419f42bd80921e0a11bc2372966012475282bd067a384a15ec0ef1bda0d6211bd2770ab23ba40248ea502260c7c7768101104a49cc0778ded1de654fc76f82371dd615e477882bd1dc254d41acc8130f4a0e5211bc5591dd2044c0248ea5063e3bb40809273104a3bcca9f8edf1bda144c2c182370f4a1e7c409431f81de48da100c74d102505362c2814d013a1214245875f1072234c28b411382263b7c93b8ef30dde080477442f99bce3b6a143c68f2612122a100c1131dbe49dc779835f004a01bc27984f709da3bb4773828724ce0be47708ef1010e080217cc02500de499c77080491d4a00fc77681011dde044c76f86e905f20244b0e80f10c1e0d9ca218639245d0be677685610202012475280251dd6053448d84850e4a1a2c34b85171db623b4136883d033e48b2143c57d0aee3bc47758089040313b477384f71dde012475288fb050d044e1b281130dd251fc7708025063e3bcc1b2950905f23ba40248ea5057a3bc4100879f2dba52ca18fc3652441) (q (ReplayFast.packedGroup 6 0x27613e800501b60b4a03ac0071dae3b9411880491d4a018400280f323ba00fe0058ee5000e3b5c00280d700923a940078087011200040048ee11dd600fc76e827f20623b9c03d80751072218c0d68a2e80f7001406d80491d4a0b941698ede80eb001407980491d4a003c012818700e650fc17c403f9dca012475280071dae06b40248ea50012001c76b8231000a03cc1eb809c80173b940058edf007e01d4773800f010e3b8414280891dd6001406b90311dba021476c800900020f340038ed7046203cc0248ea500f63b8c04e9443017e20e443184eb1dd21dac32b8ef0817f012475282eb00ef00140798076813b060c8d7962e80f7001c76b800500923a9408b8edb034e075c17689b080eb00fc0048001079a001c76b8231000a03cc0248ea500ea3b8c08b8edb034e51f49174075807e00240038ed70462001403a943f1c1501d61e680071dae0124752807510c606b40c1407580923a9441c82ef030d00fe01f80051dda50fc08d850a807f001c76b823100923a941e6803f10ce3b8a022c27d158100fe00280491d4a001c76b83cd022e011476d4013802623a48e48839000648ba009c005000e3b5c07980491d4a021c0048ee1030628048a68ee7107e48b2005c00705760faa003c00500923a9400381171db606f403a8edf00923a94173803f0026002c0c993cf15cd004e03a8edf002646e401f83cd233e3b84002800728b23b74ae8918f1dc901d601f8005000e045c70c403f800e002c00280491d4a00fc76f82b90ff601ea01fc025001e065c0028007022e002c024803f002623740028007022e3b6c08d8eed0016179407980491d4a003c2ae8a73062e135c7798eeb0dd2592c770835700ea08a417d407b8026237400280070016179406d80491d4a37b415c91950dd23b74a97920f0c1609c4774882309ad00fe0f086051dd1004e0028007001601247528ded00263b7c15c87fb007e3bbc2fd9187241e001400381171db6004c70b8ede807f002c00280491d4a001c0098edf05721fec41c81171db603cc06b80d5001e37b40df80fd245a3b74773919504fa0f8456040139072012475282e7000a001c08b8edb01e6012475281bd00f5001e00580071dd2183c77886051dde01247528ee3007e3b7c172800501e6070447e80131dda157c347858b0b1e13b4a2487871dce3bac77981870dfe05f2009cee3000a04643ea40079dc600fc76f835100923a94172800b0bca027441c88dd2372001c08082c500261352003c0bf1dde002c2f2809d1072237418b8eeb1dc600fc76f835100923a9400280f305ca0cfc7798843120646e444f80db01ae003c0128deb1dda15749738cad09a23b9c37486f10dda1204003801309120b0c0d783cd206209fc77083d107aa25847728949136649c477894ed050d02fe04e883923722374771803f1dbe0d440248ea505ca002c2f28005001e00943008ef10ad202fc26881010026047416181cd035102760248ea51dc600fc76f82e5000a03cc0078025013a48740cb409d80923a94771803f1dbe0b9400585e5000a03cc1e6809d1de2180409b409d86a2012475282e5000a15a404e82291db650fc2458315000e4c6c44c409d800a03cc0248ea500c2034c0808eed258a0004245403f9dc60094007803f116a065a01fc00b000a036c6f68193007e3ba43058613230e21e201fc00b0326067c771800501e6036c0248ea5007e20e4b178a5f1db900fe46e800b0326067c77185e5007e3bc42b4809d06aa0d3c7798ddd1dc102760248ea51dc60bbc44f800501b6009404e8ee5017e1ba4a35911105b6079c76e40bf8ad2237426b409d8ad2237400280f301b601247528061046a23a40f28114807f002c2f2800501b601240078ded0c1218447819187287e0b6c2ae8dda8017003c012819d007e3b8c00588b51dbd002e01f8ee300163ba40078025033a06640cf800501e603740248ea505ca0274080811d04ca01ec41c868904ad027601f8ee306a2012475282e500163ba40078025033a0664350800501e6551a01fc00b1dd2003c012819d03321a840cf83cd000a03cc0248ea5007e3b941f18edf05ce01ec41c91b9058e001406e80db0dde2edc779403f8a0a0012005c4f7001e00940cc80050092002ca1f81e08017003c0128199000a0124005809d1dc5002e01f8ef300923a947778585001e00940cc819f000a03cc06e8379023a0994177807b1086240c00584ed1dce1bfcb0e8390807f3bbc05f803f1dc502fe024800f004a0664002809d822e078201fc0491d4a161400780250332067c00280dd06f2047413286a900171a3c3448ef0800b0124752800f004a02740618ee902723bb400580050afa15fc7788ef3045208cc76d8ed7017e00fc0848eef0d1e1aa205fc00b01863ba4002857d1de208cc76b80491d4a003c012819f038606643028eee800b002c0248ea5004a001476b8233044a3bc476d84f901863ba40248ea5017e3b7c00580051dae08c4772802500de50dc770818b107246e451d4005807e04e4776813501863ba4037809d017e3b7c1a880491d4a0b940078025033a06641e6819f031620e48dc919f05860b2477080050dd2023cb0e92bf01e23bac773836f029a3bca0c5c0491d4a027405f8edf05ca17dc03d4137826e3bba01fc0c31dd2139401f8ee5001604e477680c31dd2) (ReplayFast.packedGroup 6 0x599494f4221a7160aa40624217a0ae14cc78e40b580a202d2109c5c70b8a44c20f3c81f27e507963f193190fa5073e323928a839b2de469d41cb8e96559a0e1c03306260c641b795b483831b4403a41bf805e006c15941bd8e9a0c241a441af8b0e1e220d6c751273d04e60b581388353063c1d590ea834f1dbc0b9419b8ee64b920cbd3190791062e26285e0830f0e8c1e293c3054e065401a41818f6a19b4a43417fabfe52b20a6c1930c8a050c1679313029a1704273861a829b05340bec057009e07720a6c03502aa580a0a1c3a3158504e61538002826f099499541358cda050ca434131993632442c38c7a8233568c08c86330c6a35c208dcb312cf10466ad18d9d2b4618c46bd4115822a2cd459286231659045608a8b27163904563178b1a82271f243e883ee822303ac16a41098d761e24a6f86d6808b01b4022410189420e5a07fc513178503f632093b881e70ea40ac93d081a7114c3de40cf88a60254337960e80f70eac03d40cb896e178a062c7570dcd030e25095aa817f1d34b3883450eba538a04ec5b5094619ac2e8407ba72a36fca7c8d9880f3092434440778e9a0c243a140758a464c12039c2a702e20f22032ccd90cda19a46c24049806a4464666403f901e00f62a78555021e02ca01bc759239900963e787c707d9004e0818110801f151c9f3801f148d002e242943a80131de43c0857b0e85001e3a5933e800b1524a3c400180120f340058edf000e3b5c0008005001e465476e8e232c463b82007c049002600040078004801301240098001000a0024007cee3023a0d5403c400980163b7c00080071dae001406b80d500923a940078ded0572019477280091dc2388c1ad8edd1de6465413e871107be00fa004c0651dca002c76f8009000e3b5c0248ea500263b6c0d3800501e6003c14280251db2497c01b803d1dba0cbc54b4065800a046c776800b1dbe00240038ed700923a940098edb034e000406880cd01e60d8442f8ef300e620e4126956a804b518430194208017000400280db004a0d741ab8ee51dc2002c76c843308d5002e0038ed7000a00240248ea500263b6c0d380f3058100260248ea5047200040248ea500123b941a983611dc60bf47794009800203440248ea50012002c70940138002034400280491d4a045c771835106a63b7c772801300120bac0058edc8027000400281171dc60d4c772834f1dc20d5477983511dbe034406680071dae012475280131dd2019441c8ddf0bca072c2f88eef08ca3bc2032c00500923a940038ed701e61362009c00106a63b941a78ee106aa3bcc1a88edf01a203340038ed7000a03cc06e80d500923a940078ded0e26447c1ef83e5213206b42f28a5d1bbe20e2000c0071dae001407980491d4a0004067801300ca50fa009c001009201d4002811d0026373203ac001019e001c76b800501e60124752811b1dda01966e980131dd20124752855f0ac23bc477987130425004e0038ed7000a01242ae856b0ad23bb4a1f8ef300ca3bc2005c00501b609f416a87fd01ae03540248ea5001e37b41ef8ac105de3b9c0658ee28003001406b80d500923a940078ded0016004c76f800100120f7c1f282ef05da3b8c76e827d007f01140658ee68013001c76b800501e6036c0248ea505a60b648cb8edd05d63b8c08d81170e0e3bb476d8ee903024122000c0071dae012475281ad0001000e1d283c88003001c76b800302fe000c05f8841116e20e446e889f000e3b5c1158ed90016004c76f8001007e3b8c002943f00120f7c1f280751dd201dc76e807b1dc20a14219942101fe38e203dc00501e6509408987230f0a1e1ca148ef280ef0014a1f80db01ae03540078ded04fa011477383e7023d01d6002943f000e3b5c1198ef104563b640248ea51bda084c32a868c8013001400180bf1072227c0038ed704563b6400580131dbe000401f8ee301b600949018ee10012465c76e400984ea260a001c00b00263b7c00080071dae001407980491d4a01848e08003007a472476e83cd013900060038ed7000a03cc06d80491d4a00940438085018a00040048ee11db201cc219883910c649640c14013800e3b5c15e80131dba09cc03a883923720f64161407580263b740248ea5007a0af403b401380923a940038ed7035a01d477182bd0016001c76b800501b60124752802500f6004c1158233044a3b647788edb287e02fc41c91b901863ba44378ef313660f34235919f073d030e00280071dae089476d943f04663bc41158ed9057a002c06e80d701aa0124752800f1bda19540618ee7084a1e1c09884ee8187016c246803504e2450c162860d0dd24afa05fc00501e6012441b4013857a004c002407b800e3b5c00280f300923a940438085018a3b8476c9599112d01d60038ed7000a03cc0248ea5022e3b6c1128ea6807f001c76b8005022e3b6c112801381e6012475280612465002e0038ed7000a03cc0248ea500c23b94118803f1dc6045c76d81a700163b7c1ee923500263b72005c03f1dc6002c77280491d4a465476e803d000a001c76b81171db6069c08d8eed046203cc03096231dc22f9c41e88a0807f002c0248ea5007e0bac172807b1dba09f476f403f800a03cc0248ea500c2001c76b8ee5046200fc8f5889311d220e403a8edf07ba0c5203ac00b00923a9403a803d1dba))) (q (ReplayFast.packedGroup 6 0x3d6c23a8f5c8c03013c14f827d2c4246dc06a80db28d61ff430083e10e361bec448886f19ba20ea451c49b247d09ee77c827b114e3bf2300d621009e46dc06d946b0ffa035414f827d00d2180427d871b0df61c0415a83a311460fbc095966b114b171401a4601ac42013c8db80db28d64ab4a29829f04fa01a438d82b50746249c452821b0c01229e29b8fd0909b212442691e71206134c2c58fcd0d2e3e52452d621009e46dc06d946b0ffa035414f827d0df620ea451c71b112122863ac8a8a913f05ec112965b04663faa44cc47d20a921ce439818289df42f481c90051e6e1a5c27748978c4a18bc6164895809e4954448455b8aba15842ad90f09127081c860489184fa4bca446cfad08e63ee2445c41715ad2216626838117b921e63c386a290ef15843c3858e90eb15ac727403b846200ea439c5eb1c9d21be0e3812923aa0662435c6b7047a1aba434c73b06a5219e93c85a920d5218eaf296ed0dcd218603b857b26d5217e65a936e90bb099408e46a39b0636f46d786231b2917fe35180dd01b217fc344485b8e9a1b44183873e90af081c804422d845a08ac11282311fc508b642b8223045a3e4a42bcf891f09215642a8f9d04463e3242ac22b044a3fb2101c2030e29214e184849290a3115423996af1bfd213e31289ee904708ac41191e725cd19d633a884ba68a4aaa421c08f1d71210636786d10ac920fe8ae8f31273120f6a8393591ab520ee034804d2cd118662df861890733ce4336866b175520de41b8839162a189458948398c4e18cc69048379622343c3168d18905715846a7482988ce33045f74323808203e419180978246080c04b4827836a03943469318904b12aca204823810e0d3c8f5481197fa301c3178bf88fab203c651413f827e19a49c947bd8bce17a47db47af8aa656942a7428f860e0a3a3d4c523000d1e9eb2f87cd27551e6e32680ca8f2b19349fe47838c42076a3bfc7d914811d9e2c3878e8b87191c0c981db0ece00bc2e1812d039e520a3bed299006a1b4453a477b8972031a3b6c4e50c1d1dae18187408e7300c400f817880471ffc39c4017802e008c03489e88ecf064c0ed95a1009a05e239dc777267d1ce630d872f82260dc428b471381c24a643894727a0121e1c8134147828e2db238ac45924f51c4e3ff91a303a11c462db85da8e1f1064584470d88b225fc8f988c30f6e165a385c25307211c1e3328b768e07366ca2f46ff84a6533237ec40d1a8d1be6a2e8cf88def2b6c37b841917011bde2058ada8deb33b462046f1881a2a32377c67b0a151bb664e8b9e8da74d1c1a146c188b24822359c7cb0f8a1f4471346a9ab8a2eb4358456582ae059c01a44ef844615921c8c45107210d7e3f7835e85134ac427741cf8ff6073a103c105051106ae0d5820683ff04140ff46a58fe2243a350c7e12d8d1a3628f96a88cf3158458045d1805e17422a2c6d50a890a2e36a828a8cef19249fe44cf8c9a133a09bc5ab026d19d62ae92e68c731d64a464637866a2452309c7512c8d184636696348c1f1904b2c456f8ade3da2306c5e713f5182e03689aa804300b401046098e8e5912303c0831e0918162db96528c0300b4a2a45fd8ffe54f22fdc0692b9917de225902c8bdf1f74570453f8cd214fa2f6c66d1b69174600d942a87f70e941fd453d8cd614f22d7c7dd129d008600c80208b2f1104a7345838fc6511a2bfc9b7208915f657484008ae70eb44d1457182164d1a2b4c05722f1159607b96ac8aab0b5c16a83cd069a472228cc6b7101e153a11fc06b011a08fc2cb45178f9257ca28ac7550b3a0f3a285c81f1941142628685072ac90f6635d862507b1141633384a30c5e4f5227ec16901f913e63328e712b7d13de0b1864d278113d61bc85850f1d13c633995c289df448404f44eb92fe230cb1444e98fbe531226cc7e924190f661ec933a814b01fc052811c89ab16cc5e2811289a316e465244cf82ce12fc2ef44cd859e0a3a246c7db290d122e35c86d68913192ca3b4487895a176a23cc16303c111be325937888cb193c8af858527d51176239895a884b19ac42541358fb604d2210c5852655107e229898487cf11344c243dd8c8a185a1ecd3770dad0f56797933a87a330ec20b8dba873f16e464192c687230524336820886e70dcc6e387651b910dce3b087631b8903d63aa851f09661552030c08300c203d4ab74369aa520594493435f8d7e1d9437a435d8d0e509a1abc453012a19bc89243538e861cf41b7878086a31b045cc433f8c3604a4838433d86220a3a190c39d08860f0216ec3ef07e20dc416e4241848211b218fc3a320650c6e1d593a8863310245ee40c78e92031a18bc193231605f494c953a862b0ba4a5642fd8b9244b217dc44d2c750be6493931302ca4a32175c62317450b9635c87b3297a1cfa170c0750f9a575216dc62922510b6617b8d388593188c04e42c788b24812162c2b1056a1d4c91142c38e124b62160d19110390afe33591f2857b16e429196670bc106ee0dd94f5032a514215cc44b08822d7215bc453088e31ca143c06f282d002e2b3800a84f73be47e14275803a00bc0ba41b782d6056436540b9821602e20a7c1b7259a22140a742738436014410c427180ae014c10e425785ee356a126c6d50e4108e609793fa846f1caca4c8426846b0e8c91f8b328453) (q (ReplayFast.packedGroup 6 0x5a640c482311ee51296241886510da235c47381b513823df21f4c27d00e257ec02782d501c200040bd829f07c301a427d83db8ffe186cabb87d102310e1613e8071252a51fcafd804f05aa036c8db96030be61b540cf83cd2b4e0004283850d09f61c7c1f08373070a0f6a1f0d29528e651fc88390cb21ba3e0485690fb0aba041c1188121010e15521c2d47328fe0f841f4856b046212947bc90c32152048404383850aa912962b5947f0f0e42547b690b7010e048402384830aaa060c2c4886511ae12921f4d0d70f0e42ca1f0d0f30f0e42f21edc417188906c68a781b087af0dec1c18c9a86471f643ed8d8c84f719242f14211a2321782033c48300cd04665829568822b046408a417f91264102038c27d009e1c6c15a889100e20e8cb104071809e1c6c44887d104fa0ad49468701000205ec28382910576143c38e96032c4659c40e792c300e1053e0a785f10bd243420a7d0d30bd6436a038c17b03b6092c1cc93cf00e2025c0bf814f026704cc20183ff186d053e108814f1a06301c6968d2f08820e0ca5688cf08fd08463ec83db08060ffc6258c2b0d7a2534a56417f87ae04cc239814f180e34b40bf82f0829f1fac09184170c4a44a4601413397f6105c6904123882e2fe207dc5eb0ce9019e033856b23d1010e3fe8210800309f4286850f000257ec16a80eb01de03ec345812304f61f2c3ff868902661c7c44a80431f363f5c34b8fda826709f400082d501de03ec34580eb2bf609ec3ff868902464a54a3995a70a1e143428393f502660c8c239814e86473eb43478fae84f709f402780012bf651cc0918211056a1c7c157875701f61a2c14f92a884230e8c1f7412384fa000416a80e12bf61804027829f00d2071c1f483e1031a580c9c5840681f709f400082d501c257ec027829f00d203ecb0186df02460fa41f084068247180400095fb009e09f407d96030e3e4a54a3f85f30daa51cc16a95a70a1e13ec286819f0a0e1cbc2ef888d02463ea47d78f531f4e3ecc02384830b9e129c46a88db11ba246408f863b082e30a43af8c268247041c09188d911fa21dc2398fbe824711cc09141b58b9e011c25341239eaa3edc7dd8fb5008e120caed40fb84fa0004a3995a70c0249540e380fb08ea11f47d240fb9f2211cc7c940438ce2010c3488210808706d47ea40018246000413e804f0e360ad430087052c0605a492a82d1251a1c0437d871d0a1e13ec2868507053e01a402180fb01160cec19a8369044659c4451827a85b71fac16d427b84f60c8c7d68f911f5e1a5c1e8432388fa3e5c7cc88791f3909ee13d83230a3211f47ce45198e4a3f4c43c8fd0864711f47c7427b9f3e3ecc3928faa81f709f4027829f0a0e180428684fb0a1e1c1438e871b0df61c0494682b50002048c168960324aa05a40219181052201a407d874d0eb22e94135827b0646278453b8a7b070f11344d043238746101a135c09111460da207dc123013709f4027871b056a1c141d182d1251a1bec38e829f00d257741a3808f080d010e1d183ef00fe4cac12487d30caa577418e8043011e022c1a3880f0d6d010e34591810dd2067c034836901e2120445185590a324ce413d809b1f2e3f647d68fcb1f8a3e2c77f80670086223a04dc09b01f6041477a409b909a162c47e88ff23ce222426984ef1f823bec04d8fc88247013c38d827d056a1bec382829f00d20b4c070812304070f0c20341b58d263e62091c069009e09f428386010e360ad416980e104060004111834d01d64a343809623232e465438e86e909f6048c44888af063a01fc287850d009e01a498c848103b606d4130814f03aa11cc7d741b584d606d43458323070e3ee2191c3231f4a20547d94387902a3f62191c107070e3f3c7ee8f8d105e3f1a091c069009e09f428386010e360ad416980e10246080e88c92c282471c54345827d05a60d3407580e1232e013c38d82b52c4622bc8ca8001076a4a3418e87010df61c1437484fb0a1a18040cf829f00d2048c1a087d303ca06d4240868d26720c8c77b8fa51f0e080c7a9432390a20e1c77f8f8b1f420c8c7ab48519eb23c047c683231f450e1e08385610f0e21dc47e890123ce22dc26983871f6e105c6d0471584fa180400082d301d601fc287812304d6076a203c7d30683171c4524223839e17049b4419d84c20862099cfdb1fae3ec443c8fde824709f416980e1232e013c38d82b52c46465400087010df6180438e850f09f61434283806903b6225413095290fa2127c0e781230cae04cc0a7cfb91f4a3eec43c8fbe826711cc7d78f871ea63e7c7d3910d0b9e58f2091cfbd08e63ec2000c27d009e1c6c15a83b5251a1c0437d86010e3a1c1428784fb0a1a067c2838291057601c403491fd2c7e071cb0193cf1122588c8ca82d329421f4409993192ce203ac0ce95450c2a144c00081230cae0862091c34128824ce204bc0971a52105c5ff409788060ffc620404180820ffc20b8b9080832d142018b56800303ac18e821f068e06d43ac80410002101c5a440419eb611cc45340018e2a000404b8041215e3cd429b90b0812f402c7838537201900060008f710a6e3dba020c12300823cec79f8f3d1e2e088c0a7404181f2010404b44079136101c7ad847710a1101e5c284071755226e178889d113625146cd88a70e2a2ea45438ba6914f) (ReplayFast.packedGroup 6 0x4e2af823300c6021480d85191fca3fe43c380871bad00460cf81ab0aaa004423e9052802315b411985f1001a062405e810310da473c82d88e70b11002e27d850d007618040cf850f24aa0004283827d001614b400980112b4e57eca3f82d528e6011c0388555020611cc821406780ce08540b082af056a1d5c1a3407180e2022409080f708fa430a090c475219d03de2b585eb001b5b4400681908113416c82590530ad6120c1654071844a08c4821404782f61cbc0709255009e011c1128231045a0fa432b9046808f0f3492a8047020e041481e9039206e06c44e040478ac249540bd802301de03ac07083cd0eba067c027808500e205840b182af056a274c3ab871f068e085428c804708fa3fa2038c19f0ac20f340428063009e01a499c80670c0e1464474878711f2163c34586891fd640940ff901880cf04ac9ff803527ea22bc39c40118076013c14f827d00d21c1438d86fb056a0f0c093800b0a5a004c027829f0a0e000401d92550a1e18040cf850d09f61ba438286fb04fa1c6c15a816107864ce4033856100e2089407b810500d200441e681e88023018c042808910b24724473801109a640542988f088113020c0448f0a810b021462c40f7807609f4027871b056a0f0c37d8705053e026a038c0711e36026e04887d3093620ea038c5310a5e3c62033c067209641743e98653042d019e11280671e8258947a58f490bd606143e981250caa3c32033c225010603dc03390e521be15ac0a54067810614cc03390f521de194c3e94013801614b427d850d0c02143c01d92550002141c027829f04fa004c382871b0df61c0415a816107864ce4038910921d23d343e985330ca64402038c0710136081c87685371e9d026e87085371e8501c682885371e41004e27d850d007618042879255000205ec283804f04fa569cafd947f05aa51cc94a80e10e5e026c0d5400b89f6143401d86010a1e4954000850704fa013c034800b00260484038817f28e64a540d5d0d908ea417a0bfc19f04fa1c6c38082b5220e43dc82f90c721d209ac2f582250206120c88085630321048601d804f053e09f403482d32bf60384382812080e3002c00984fb007618042879255000205ec283804f04fa01a4038947f05aa51cc94a80e10e5e026e04d817f21ba11dc831417f879a067c1f4817f0cae419410390fc82ff041c0bd822d02fe06ac2ae88988357018c8e491eb024a473c80d81ab1fd905fe0438085200501c61e6819f02f60a7c13e86e90e0a1c6c37d8701056a0f0c13581270ab6215404d810700e2440c878820720b1026e0bf90ca80e3022403188592392239c092962d2035004ea3d83650e3a5772005c4fb0076180428792550002141c027827d00d2004c382871b0e3a1bec15a800b01364a241e1829f04fa01c40f4c2d301c2101a038c5610dd2067c1e6826b024e01c40f484d72c5a047c2f590e283d307a480a900f090a158428c8ff9202a403c3c381072aad07a62b08063010a08ac092882b2392060e08290388137013c38d928d2c460cdc31b809a80e3238c8f3914d11fa46ec33c8518801700ec13e804f00261c6c15a83c30c0205840aa928d063a1bec38e87050dd21d7427d850d00fe067c2879255000205ec283829f00d2002c04783592c460cdc31b883b079a010c135873d0902518471c84630c16156403884d311c645348dd901f03563f9a038c07121bd002e374827d0016049e04684068017049c0c1822b0015060e80f8ffd202e40442f5856b0fa6135c32988df03d24072005c063010a0494252909d21be414c3e9865321de159c00588ed11de473c42c818302060f348ca90ba894b15ac0c285eb21ca42a43e984830ca6134c87f88df03d323ac00541859c9e0612093d0f5220a439c810889f0bd657bc092812680271d7427d850d007618042879255000205ec031850704fa013cad395fb28fe0b54a3980eb01de008c009871f251a0ad43a9815502c222bc3d581f9103e08b434481e9094a43d4862910520ba439c85590210ad617ac0818822894b018c41584a483d3021c04290008027143c01d86012bf600040bd84fb04fa0b54011872f01de03ac07083cd28e651fcad3875d0a1a067c92a8507009e1c842f9837307d2129c3588657045a12a42aa8013203e405c8088fe70bd615ac24181030321004e0318085024a46ec432886d239e21c447381e90b1615ac2c4801320b5162e84e8423219d1626031856b0bd64b9c009904a8aab40ec23a90b0895351cc0bd822d00c615842548519010a04948dd855510da0414473903d2072270481b4519a00a215c7f044a990561e1c20b8a1c894f1a2458744a5a17e4324103903e87d305ecaae8069093e00d40958660870b239c306420381be4f5c23541b58ec21ca2090c71b0df6080c15a407180c642ec7a090ef20a60d542b38225267900ee287803b07d20e1403895fb009e09f4b01800102f6141c38f892704fa4a54a3f95fb2c0617cca3981130bbe011e1b989f3273a1d943b086251b5100ee1c2827d00e24a54a3f95fb009e0b5406d91b72c0617cc36a819f069a03bc1e694732b4e0004283850d09f6129487b90c11eea435485090e1020e04842e78047046200ec0c1855b10ca235c0da84a9090214b429544a58bd6129c25290cd2172426c8748231020e021c2ae96d0894f)))) (q (q (ReplayFast.packedGroup 6 0x88e00a82228ab700544204559802a1df22aac0150ad114ce00a85648a630054389452f802a20a218bc015062d0da600a8368829b00540a64197802a065a109c0150425088600a8220830f00540c34239802a08e228cc0150d95143e00a8c56836f00540db41bb802a06ea0f2c01503c908d600a8234833700540cd4505802a474a277c0151581135e00a90308093005402441d1802a0742269c0152d4d12a600a951a894f0054b5144a5802a507a24dc0152d41121600a938a890700547a84481802a361a23fc0152a5111de00a8bde87d30054a5343df802a53821e7c01526b90c7e00a831e8727005498c438d802a493a1c2c01507250d6e00a923a86b3005494c4355802a16421a7c01519810d3600a8d1e866f0054a7442d3802a50da165c01511c10b0e00a937c855f00548a0429f802a44da137c015226109ae00a913281e300540784035802a00d2119c015223108c63f181ac845f115423f422d81f24daa115c291134108960f1865e842f0a44a56420da34e197a104c80919c1081e0b0821883ff0584a0d41e98cd6128c28287b30f6a2ebc36b41b1884a4eba0d5c6c92b2106463a581908017002ca564191915a24d44a886d905e61ae439f41898eb202c41a44185906a422c3c5400b801624e20c1c445297d05fe36187df03961e4c95840a3802a57540fb93990a461d1c21982c30e8245042d380a30aa5053e184820d00ed052e00a81f3214e14a468f4127824e10ccaea41458b024a82093c74b0a4601d43a086c925b5047e9cc965d0f9a0492031c01503e6047c9ca816b00c5049629180752c66197a090c015068247bc01a411f80060e940f9965d04e24e9478841038fa603e600a870881d304e4073c015156e4e54182834081cb1eec39540d7802a05ac9a8400d802a02c400b83890716506c10e800d0b2a146c01b40cd822e0e32060c129033102f62da848c80d301a41e4408582de01a49bd40838eaa0f3a037c3c90fa21772036c81f09d101ae3af89a680d31f442f04061829e3ef202fc7b90db5005e05887590695005600a8403082e281400a8417023e01b403583eb0a2e115405e80170c42193432789c3028a460498393cf027a017c4f3940713c5017e3f3844d019a501c506401780d601b41f580e701ca4f9408f8d65027a01a403581df00da145c05e83eb08aa005420b8403033e1efc3f287fd002e46040b4826f00be2834335866d13be279c4f881ad0c4a4d7c4fb405f8496017c4f3946713c5017e3eb806f00da01ac034805f089a47c44c0897f125a22046cd88cd041e082440c847f010603e4117856d06aa01848f580851d5e21ec75840178ffa01a408f806b03be01b428b8015081a1f5c0a28a4d002e09848c493ad16de275451e84a1097a19bc92b8a48802b005409040bd80de01ac323955e802b005456980e901ce035c036806b00d2287c1ca83ff0706298c1f59611158a4b040604015802a040c5524015823e01bc036806b0c8e02f40928a57002e0fdc00a95f514c5049608f806d02860492081c1030e3a2b12092ca6307fe287a090c99b14ad040e08181210e3e2af2090c7f5023e04844978d9b240a206c4e186710c9e28fa090ca1f07fe10245318a5728264294983411f823e106420a8a1e823f273c20b89ae820f11048ff40bd8c9a35940b48a57017a2e52081c06d00d611541f5845b14c5005e0358069002e077a07dc3a51b0103de40f808881a305bca5185e0802f098400b40cd94fe19b490640c18ec6553c84240bd80da3d7c983409b85c63ada044c7532919021e3af878880e3072c3e6939880cf053c7dd40638fa20d04027c3110879011e02c8c7880871f6492b403b888a111c5b5401386da1aca008c6452d9100360468730801722c4a914001809e0a7c13e80690a0e000401d850f0c02067c03f850d09f6002c1a680cd01a251ac52f86e90e0a1c6c38e86fb0e020f3494682b502c20f0c0088127001a022c19d8335267244dc29684811146004c02185eb1c7e134a021c04321820d6c8484043869e0d54850401381a203040098043217a0d3c84f401391c6479c8a688fd23761c9c2c6400d80d2013c13e829f0076180427d800b069a51ac52f87050df61c0438d82b507860004093850f033e01fc286871d00224a3418e83cd0dd2034406692550a0e0034009804721f643b47a7884b0085011e0238125237621cc43290e11e86211c9554047a036404c07d8f0e80270344066835b06aa011c03180670bd6004a033d00506b23fe2031c125237621cc43291cf108e221c27783591e5a4aac84b4047808e46ec43691cf11ce221c02184ef06b2427a023d00906b23ffa021c11f2c5a438a009c875031100461e686e901a2033414f827d024e010c1ad835500260d6485d90c30022401a021d023220e004487b4013a1523ff484e8011824a21ca006c60100160d34a358a5f04fa013c38d82b500d209aa005c03b04fa013c00694730df6465c1ef83e5001619c414f80690136049c32f400d800205ec13e804f001a51fcb11871b00860ad2006c03b000205ec027829f04fa01a400687050e361bec15a83c3008607a2006c60109f6000400582330a1a00ec0cf850f24aa141c13e804f00d2569cafd82d5252a0f3407080eb00ce00442af80130be200340c48107020a21b481e8385206d004e00981070305) (q (ReplayFast.packedGroup 6 0x312519c18b078d02161378084945f256c3bf4a2d889a112c56c4a2b889a11245bb4a018eaa12cca2049f9940227e2061c0c326b5287e8a588af05224eea4fbc1b3103e27da50ec59f282128661c983c4941b0a941e24a05802e03340c44a0181a25b0425a83ce93ff12d41c949fd82da056c24249fbaaca0fa401b49f9a6b605bc10880d089eb13d400b49f78c72225a4f8c44d08922db24f7c897125927a6226844b16c1279e22684411705278e226844b16b522469d589eb1122563a4f0d4ef044203143e7807283171f440c54987930e2c3223cc7dd14890e36325847881cf53440734063a9a2018a074d4d101d107a631781e8810b0e34b6080848e5352ac39446838b464fe2008c6830021174601885d086471f5c1914013885e004a4efc5bb1999276e332938489f318bc27c414d8ff605323d6c6691cad17f601885fc81a719bc06941818f5a060211ac7e3046917e61d185f889a7022c269439f8fc20e7a114c5bf0451126e677849a93ab1d34b46485990b259024e9c3a329051a9e3a686a6939f19ac4fc4221a9b60882253ccef094d12066778480879f0f3c47f49c59a0e199c68d49c38312338caef48238882208a4e0c16f277126f6225844118dd1fb63da87ed0ba62e1a1c6d6c1071926e6225844d16bd26de225844d16cd26c62268441172521062558a8a907720ec29580ed27fe21024d7c49100b2132a4d5c9932759268e3f185b7296a18140ae850e8187030c068420381c2080a4ced21b0b7e143a4cdcd0b0cce348a0c5c3a70e56062c1c94915ad8224524c9c4bf095a1cac119962a931f276c3348a60931711246a149898892112c62a4987813e23b24c1c441089a2e6a4bdc7610d4920ae4158c210cce304a4bac80f068902160b7808511bf178415688de909f35dc12281de8c67213c6bc8633165525b65f4862f17c925ae5c386251711259e4b38b730cd62dc24b3c66d0cde32e24b2c62f0c4a334a4b0cd230cd22e324adc4a127e9254668986251a39253e2249372929b078409481de92731cac1e345dd897e015c2f144878c9a177432684870a65248e0fa89230cbe1f44a7c492383ea1982490c2a702ca000a14fc3a5053e4f3a48fc40317e92476226844b1681246e2df94010cb64cc4529861692334ffc1e3491582de03441e3890f897e12b41c94903880624064808d090cd63442480c6670cca34120d1c1a30cca073247fc3c5079605ac1c948fd81ae0f2247dc40311dd23e612482450c2d23c61c980d7078d23be225844118c923b6224844b18a1239e47386690cde3422475c403112d06ce0d98d110cd22e1a120d14b11d609048aa48eb874a452c9b0843691d305a47bf459b878a0f1c0df859a91cf2e143338b8a91cb19349fa4897912e34143378b86912f19b43358b84912b225c336889491af235cb658c2091c72d4c3378c1891c3100c600487590ea0d1246fc2a5046516f62de826e91bb20ec9f048db8eb259522b4c7e10ad103f629980fc91b31f9c40c48d78cda19945a741b38cda06ca46ac40d18d5234e025821e911f51fc44748cf99ce05d2465c0a90aa522de0298057043d1c1e3838b730cd2331a45ac7cf05b90f760c983dc9167199c8be86a4914f0bdc16c95130e5922961d58c4e913f4c8c529873091372b1c6228818913330a43128c34912f304c3378b4a912b19ac5a44893838e145a448c6c50d8e1caa447c2d506ca0d12446c0db01de16c23dfc8970f7d1c3e206870e91131f7c36191da910f51fc94a873e90ff065416e487b8c8e5a6a43cc2d5252a274a231c18f08c60faa43bc15325f921d64ee834690e719ccacb48719b3e1a22436c5a70b2a03c2432c44b089a2d9242cc8591aea18b458f48598c6618945944857889221fa394c64d27c21ca49fa48558b6a19cc3328ccb280e4d5409e817b2ab121462068cd6909b4f84ae3964926622eb40ef484b83923aaa423c033003e0aca421d4bb07d52106ae3857910750d762df835c851b0a343a0483b8b72599a417c7cd0cb520ae332866b182d20a606c904c904711345cb45ad8fc216e43e945998b3216b40784815ac262642052c47701e20b2c05247bf983e18a4610446188c2118c0784787889631c2395c1710e55131626285dd0bb612c429944c58b7608cc29984c50bc51df634482430cc116261a28589068d0ae622682b88eeb59442ee47398e722c243168cc48e7318943198b0a8dff113437f404982c6012238ac5b90e291c1e336870688f3098423c47318cf62a7a395c15d006904d62da81348e5312b42994727875e4cb238ac7e119064aea389c291027a0c82388c4590e1319cc9aa46e98746249c14fc29f07891b2e2e0850e8d2f04ac0ba469388aa0b92348c52900ed19e60f983a501f603a41248bee8ceb18f4388463b8cf6186231bc81f0b461ada30dc4452b791836294873c8c1702c410d46078ce2264a300c16929c917c617b92ce8bd72084a4645e985e60b920c2c7610309164636494348b1f0bcc3a2458b8eea1ddc078458980a60ad22b6c7d9292915ae4978943253915a62db850e8acf178403485bd0b760a9c15080348acb556c1e382a705421f44666847e89eb13d4ab240499a6601222b1c3450692157e08683948423016c98e4015802a08422aec01510850f6e00a83da880f00542034341802a0d0208cc0150231) (ReplayFast.packedGroup 6 0xec15b8ba085df12c4177481190220bb4173906890233aec16f8ec2850f016c14346cb8d9241bc36580348fdb1b24350437fad820dfc0684783852a0d5a379c39312710026004873e86df0dbc18945478e7e1d0404880f880b301644674505866a10f2258c2e305ce151a177c4b105de1412377c6ef05c60b9c76846ef9d8a0bbc841463b8062007c0ba45e78fc64f5c1d284068bb30bbc17682e720cd151e94d8ed30e4a3b22282d07d29b24202258cebd1d81016e02c805b07950dfe2ec84b114650dde17b8c8686bb03bc8fa433b878a0f1c02b913e85fb1ffc32281930c7509e6321889e844312141ac8a7483f31afc3b2887d0bce1bca0ecd3fd113d06061618272824724c44a295011e3e1d6a042d42d0a321292007c403001e105c601400f824606043aa80850afa076432284b90b3a2a2c008800f0cf654743588137044202cc8cd801b00a607e4001859284431d5425c8a8b0b2629340578155044106062018279001e26a40c081230fae301420289e313de255c4c882fc801f15f40ec8085024626a4520800e85fb1f9c3b08ac704f711cc3c542138b3a50420ecc18102460214201857d1352084c0ec8897147a295c44b42798e3e048a0ecc9a9024602140ec857c834705a4b5e418ba2e228ea091c085080615f40d189a90c02062c32281231a2619ac336867b2646342c5c6915f04c205842a3821e824702144d481a30afa062c32284030c0209e444b86ef2646144c13d81230cda2e3c5ad838129e2172c5ba427b912e4c8c28f921b2a3a0a7c48c859d002109e6007826102c2087c32281ff2d8a180c342867b264616fc1ae84670d62294c5238505272200cc8e182d70ef20cd419d8376831715f42018085034626a4300818b04f2344c3368b8c84f309e42be8403010a068c4d486010316225c3f181ad024619b44b58b5b19aa2e3a091c4030afa02144d48601024509e62be8403010a068c4d486010316105c44b875913ee09ec336896b04f109ee4d4857d080602143008bf884f35a945c7418b8afa100c04281a3135218043f1826102c2062c68e8d1312a21fac33589ad100a342c0d6896f1a4e366c13c8ac6831726a4042857d0fce062a0d1c097010a15f410989a90302100c35e81a30efe2684148827b06fe29243c183c507321f9c3eb82fd24191e0e63392e31a2d0dfe4d082912296470c3bf84a10eb20f2c1e2958d02ca209ca8e427b834626a42be89a10522470c04282130c8a246a0d1c1a31351084e4d487e70302068c906841706fe189409941a384f615f20c5c26102c2470c10c829128461e0c8944181810a15f430089a8810b100c2be80850302062c3aa87ed0366068c0b091c3280632f415682130f9e0e4c259851f288213cc24f47ed898626a23dacc670cca31a20c5c085080615f43f6818b14d620420c5c1810806062c47086650f69062e3f68181010a100c2be81690fce277c51f8961131e44a40c593248fdb060404284030afa068c0e686692256051a0c0c40311ce060431787b4830315f44d4818108061fb420b920d0fd21c6c60048e78afa02144d481810986238620181228303100c0c087b5882e2ff20c0c57d080626a40c0827b024618bc04b89a1241a0a443da83cb027a123213dc44d0882105c020816114f106064d48a73010b100c2be818104f6240447394ab02c61744a858085039a199c64e427b880609ec4708811882e2042470c18111de483420b87e90e362382477c181080615f44d487ed8fda278c9d389e68fdb2904477427b8afa26a40b493e304f60f4a23eca8508fa4faa13dc181080615f427b89e304f627c20c0c4030afa060448088e722e2058c4e287eb27c24f4c31084a1072e266a0c0c0971352100c53f84170afa29ec53e89a105220f2c09e88110fae26044868403241a1fb40c08bf894ff100c2be89a914f629f404b89a10522556a53eca7d22de279a53ec44d17162e145c681e9170d29ee4d484030afa29ec20b91c3052226845ff4a7b8afa26a40b08441082e29e69e7891e91df027c4774a7799fa33fc68081e919f527ae25088e4898727ac0b484c294e715f4535c1690f3529a604580d501c2298e1ca83468acb05a42b245df8c9a12f437387cd0bbd298636b87b90ba9297e31281b094bb16d44ed4a57a9b60aa4526816502aa08842598a18949b0aa43ac83c9149a1f3c7264a4d8552536c1e481970f9e33d248cd3291231097e12f860294931914377400f84c2058410f8645264619ec007915e948b1afc3b2914494871d4c04796e8923719ec8a5891a937b113402047878ce216148464599937a18bc2208786814b166405247a599921e9443a4a418552470a02ec07d00b9076613081610432508c0ec41ff84c207fa1adc44d089627a43128b62809709840b0821f0096086213dc16904f5012e0258d5680d3542c03484c906b528feb60816913be062ca014a3d8eaa193c38d84b90a2a1674545961d1062144251ac66b18ed25964b28cc50c52331a4f0c4a127a5101615494db080a0f1425784c107252246b0e8510905b0a840cb45bd8d7a1b5c5d9882c8987130c44889df0b7a178213dd4db055227849e8950b09920e4a0ecc16104c2086410f864f146a076402585150b3a195c995406f84f6264c150806e947709840b1864b1ad528d6a6d82a901e64f443e783a7066e))) (q (q (ReplayFast.packedGroup 6 0x4be41d582bb0ce20d7c640918308b2352a56bd39d07aa2b3e33586f095834b6c329873c94e3105c3df49fda73a189448443d5a73a0f5448445df8f9a27f42f04497882e20aa0e3c64d0e3e12f43ef85df0dce059c0ab87cf0f8e1b1c36288b5090a452424b81c701aa567a45ac7cd1169298e28386e6875b0eb419b44c98dce223c01244b58a060312110c4c9096a0882247c8dd27c24fd4247883a94171d84b3d49678cc2581c32e4895912a10444b344cd875a13324fbc7d70fce523a123c2472b8d002616680088d6f140c35b494d8a0e140c0f0894d2dd9083629181cb00ee0d4c2c080ed0419247e4ea80550379243e29181cb06a603742ba87ae91fb034c4d44563a8fe0b342b148eb8b161832069c40501a523a619e833681a74c4c06980c7001d163e3e786c50d8e23f2069d31301a6163c25783ce84af106457c8ae515ee2bec12b8aea8b1f4c4c8a580d300761dec00740d3ad22003a01dc03b082e010404b8ae92ab6225415c87d712d224d440588c924721f9ca47875d11c2003c48f840317ee2f4425186d701a61ae43dd85130b1e42d201dc03b15b2105c00782b90fce1f5c44a92390e3e3014405948f0ec623243ae85f30e360bccb278c00807700ec27e8ae880770f14475890f11d200ea214c4a313ed00ee6d0832310722cbc01d83990fa2202c8f988c90ce22b3c21481e30cb918ae6908b151a4a0946315825091d323ac474840093ef144c069490f91d6243c41c8b2f078a0e640998ac10b6a1c7c56087db00823684233803b071e0f5cb1d912d101641cc4c888c913ee540c17682df1d9a41fc418962316d127de01d8c111416109c3a485e8921f23ac1e287d113ee2b5c2f048eb921e0ae409988eb11c2272631283d2921f2ba41e287d1121d271e5778a7115e126fe20b889493770dec84748a382b20e8c3f182a101ae13bc45195de910b271c4df89bb03d22722248c41715e90a763f5829c87af0f5c442404585521f8c2488dfb008a1d645314b339446284450786250a792cc61a0823496570d542ab4a75890a101a467c6fb119d0ade3a682b68e570e8c53a86d10e552ca606a83952d6d2c9e92a96c294c7022c06a8a62964719bc4a84b1f911a474258ed4030af92c6e3168afd186e18ac61e4b1380a653ea588c15502ca00d2587c44d12a12c2eb0e8b0a8ad715aca564b0b9c4a1d0224cd143093128366a28d3d0c4634fa416c2711e21159e1d38a0c82df5b040b78567097e12b441680349613199c3328c74960f2f6c5e98bd514be2f5a50bcadb1a990dfe1bf8a16960b167c3d54b0187fe34aa54bc40317ed242ea5593f512164f82505c00f17ba30ac5ab866d152d1fe614a895087b3309c61f8c1b188630cc25183d885af0b5cafd966080df19240378a0b00660e9c3fc4ae18f9a1cf256fc3550aa12b6e251925695a72b4c578490f921e4b0a56cc417123d1fe603983c505421bca3fbc7f71a421fd469547f78fee1fe46d54ad782d2100231ac3370dcd18b631686350c522bc2316cc2d0c5a2bca569c62515dd2b3e60883ff1a052b163df8c3d186e188c6154a97989630ac6038c1105ee1f6c54b4ac19a320ffc6154abd9b0a128c6b14abb8d7a40d255bc3850aa52abe1a0851f0cc2196c6aa821525aa154a263c7550f9e0e4c26386e695532084b2a4aa5acce14ac7b280ed27fe197254fc2c71b592a763ec92ae912f225c6b7495392a600d254dcdab1b22188c6dc4a97950e5ac44bf4a8d860e26b2543c44d08822e82028c9d500a206f204ec80512e2241c49891292826369c6b4809d1b1d14e690687b30fd2254429c49b98b464572421c843087110964f484251371254e1a08952838703e40e180348c1b151c04780f90c1a00d2541d0f908e648aa53fc6bb14f329e436c4a7d82d2249a53cc93512ee29e44024a7b94f24832523d4ab148d29e63f487eb08322ca2234c6b906dd021e04384691fe929de2c083528f131e242c28122912322442a74a73820e292488a4a6b880629da52bc5b902de599a526c75d2b69292617981e305c128c65e58a31027e36ea133c81f0b5219241334a4781f216b2520c7510b3e12dc2ab4a3f95c619a459a4a3ba66a148c1a94a33a15e173c7b54983886e5b3c236490b895a1caa319c6331215018e338806292c350544b08982946311345e549df8896277a35bc4ff0d6d099e43582670d6d286e32194b8941705c44cf49ff8da21cca4fbc4c913fd27c6364873b28ae1d0a399c0f90e66023c2a34497892e452484c49ef88822c5a4f3c1f313c71714294866093bf110463943779b260ddc69e48efa64233a239bc6cf0387070c47340dd81b603743c047338ef203e439b873301c223ba4e2c26503bd26c6225844d16d5254e294849e89b7254c8a38dc2892b125426d8352935b59fc1a2436f8e964c141b7873c927328e417b8a6e90cb277c49c96270a4a28c2104c865137208244f449ab86f22d624cfc2331355266e35d8950931f36e43398daa92d719bc8a34961841226c24a8c7d9133d24e601885292c4d246e1b9878a92330c4c00449018aee1d1247fcb2f23e523c6763811891df1b3c2a391490f01239e2909304913f51bc32e4631967636443188db8912f128c6ca48278946034a29eca0b142a286c29e8a0e8d9723fc15082a711e112c622292c928890ade97686ca8077) (ReplayFast.packedGroup 6 0x19063a587990ed621b2313c3091305185ea57881f08d1042e40f810a8537144c14d460f815e0d2a234c7590a464ac43e187c10cb619840e582430ee6066c43688ca814716e429182bd2c4e128401784690dad01de2918077029e1f3405145a38a461d2c2dc92eb096e4e0caea824310e1042e2d1874b0a46154c8ae87af02161ada2f2c75d05e650d22eac30902e61ddc4c145abacde54122c1c74d074a4d9418486928ae716b462e880089e313c4280c403205d13c62c9803b05222ba4020866f137a4c5c8a386210942128c47081690bc5134e4a891470d76128c6124491a8261c0c49742bb8832124201dc2bb0075099e2db85830da21b3c1d187ed296a1814269815d0e660354133422993324ed201dc03b00121bf2042c74d00a219042db93e127ea08a43ba8157151a0fa201dc03b262602141f2c449089a217a1eec7eb14bd0e5e14f8ae6810b021415dd3130075088620c841715d9021604286f083f31d8c4fb84732cf5021604281f90cce19bc20b8b4e83f300ec989808503f208841e941f9882e10340fc808500760f4c1d6896d053f1db406341f980764c4c57341978832222a042c03b262602120b3c4a30ba902163f3803b032e0f743f0829f0cde52ac2dc81d90dee56a4325815702ce123c9fa83ab094202144f98909072e54044978d9b127607e415d840911c50a7e1ee819707a6188451789f2832f00ec0cb83ab07ba13c433785b90dee56a49478167148e1ca4188829f07ca10da278c3dd0076065c1d584f10ffa1b242d644f1882e10341e9862107ba1f5c5f6895b24ad0f7601d8197075622541e98ae7075a27f49d4845523e2170c338826514560f720cbc40d082e065c3378b42832f13c43eb83d3125a18844c88ae72482558c33893f527c22134ae38501032d13e63f085b90ae61ca2278c03b0fae22541e9892d0c422644206841715ce49044fe939d2ac6064c56d867122da2fb2269c72b296913361d581bd26ca2a4c08688610cfa149c41744a58d92129224bc4590bd100ee4de8417152e164c8a5923915d2010400787d70cde27dc4bf875d1186100c5048bf500761d341e583c502aa05941cc854708430bcc85a43d58d7624cc49f938128250cf614c835685bb0df43c142cd8d762c8a15dccbf0cde2dea09ac13505610a7e368833c83b318f40ec429da7ae0a7a147c6cd099909e62f28b2e84231b3c47341eb8fe221520efc4410e1904fe226813e826b0f0c1084127a7ae19e2090c6270269047ea6881208147028c093811e838f1bc455641b98fe213c20cbc12b0d51043608684d282f70df41ab413b8c423502028c91f00a24f4a06ccc3328ce309a069c03102b2065a063c7e10b6e1ffc0c9860f099e0b74055c4dd06b101fe338842080bb16ac03f885c80131c6c0698ae7001213dc0e3400981a62b9c02e8009038e23f431080d30fbe4e744fe862f0ffe064c7f888b504c21b9cad0850d0fa9017615d8009038e23f4069871f01561d5c062805d0ac60eb43e38727090902ae47e80d30012031c9ce80ab11da2b3c1e940ab87561f9c9c78857159e4832004c0d315ce02ac004875711fa034c25784c10e3e0eb42b180d913f902ae0698ae711fa002438f84c1095e1d5c25080d30156125c1d6856307aa03661ac8ac2815723f40e380090156034c13c84a115ad02ae26084af0eae5a44361871f0a0e140c1ac8563051e0cdc0a996e08013128406980090156261c0ef40ab81a6002405581b911da1c7c401862101a623f44fe87d702f624f2055c1b90012071c47e80d301b202ac13c873881574bdc31080d304c204ec19b80ab03d627f20dcc0d3037223b40bd83d28373034c00484a111fa0eac14e938f10ae06e214ec8fd038e193c05586712c2e55ea0f5c64f04c23d7cad08681059a01fca84417b959e4e72004c4a101a60024476817b03bf4e7427c8ff082f71b0c3a481c711fa034c38f850709da13fc2818ae7273a42340f582610ce224244fe81df0b6a05ec14e41b98e1e06e433588a480131b0c3a484a111fa034c004871f09da140c573939d1fe207ac332862f07a900263a484a111fa034c3ef939f0982002444d41eb8326595c30b8ac10225036606c825b03d651e410d40ab89fe457a02ec0ab02be01722b1c563111d04ee1d581ef02a6063488e813a90af25bc6cd8971128a317c627885680130eac36187df111223c436180c72d221d241d588e9050a00220e3c1c70577034c57341c7857623f40698a0311aa071c5054ad98b6e190425e85da9417034cb5f835f0fd2088648486291fe1071e50182bb11fa1d2411081c694070aec3259608907b282c2398ac6875b105c5014221ad22031c44482208577034c1d682bb06be225447e89fd0fd320144b8896f128a366c3f483d285770eb4069889511fa1f5c41e8f330e3e24b41e9862110060aea41ec0d3107a4e72515c4e108c120f606988fd075a1c7c41e862f15b209e45154ad981a623f444a83ad0e3e20f440186210fae24f649682bb932224f415d8ae6907b0eac44a83d31c3e253c428883d283a2ee2452c7d7125a25c47388804875b034c06384a111360eb447e489b93fa2b5a428c44919d51fa670f8f33114a253a1d6c8890d86031cb4887df075a532a39cc40d0e710d7e3f587e910a10aee4f982bb08aa226c40c841119e10aee0c993c3238a)) (q (ReplayFast.packedGroup 6 0x2069ce87eb00261b543908753103e16a4327938f036225bc0e391690a1618dc4358671131a446c13284550eba13543d5838909c100b627c80130fc21b54ad88720802700b438e802d00260e8c1e282a101020274243811b005203e208dc7ff07460f141508291124e015c3f1823902fa0564081811b0b3e27ea08dc7e70442061c08d841708e220ac2694187a25206c4590411b8236124420c8417285d05f63ff83a3078a0a84493863b0676061c8c983f081f3037c070820328d60fca04ec02d0e3a004c1d183c505220204016817d01f20a844938057013a167c0dd815913f506ee08a8651074617e419d82690376263422a83eb05aa0d9475541bb8ce2592204ec115271e25bc6cd897112621f9c11081b1013a29e4a0985831aea35fc1638d3682fb0e8c1e282a1124e037c07093d7018211ac1f583ef0e0a0b5207cc02d0e3a004c04083a3078a249c02b82a10de600b43a980f90daa068493e819707460f1414882210cde05f20d0c4170c5905f622685388103004c1d183c5005a020438e93f08103004c493815502d246041d183c50522015c09e802d0ea6020404789e527ae526c3e087971342151c547946715410206016871d00261ba40168753010203e62cf88248103004c493816923022e943f3815507460f14150829100ae04f401687530daa29c48948081037608b407c8547065e0684443817c83431b545d282910fce29c489481bb0a8e464c0d091bc8377105c1ec41a18fce29c45d284630f824832040c0130fce249c0b48a71100a25bc6cd83a3078a0a840168797252a02040bec3eb038a212a040c75d08aa2362009cae7005a0eb436a8081053e1ddc38e83ad053e1d4c323859f02da3fc49ce86650c5e1f9c0be80b1002e062439e96dd002505f632381930ffe170c12589110ce218620b6c19302da05f40e8835923262b0a040c02d0e3a02043bb852d082200b43c283cd12123fc49ce835f0b6a1994402897112de25e44839169125623dc339911b0d361a642fa95f90342041470e858c810300b438e864d005a06ec3cd84b72312167c4228a410f921f44b0e80a90a2202041f789091fe20d7c22a8629100a40a44b741bb89a200ec0168c830daa0a4415a81bb12123fc416d89f283771d4c42d87932ca900b636a8721037610fc272828f0fc60e8c989892705220a9c150813d056e121c11a8029012217e401695df09fe00da016c0d5236e038c0168885099616c420d85110c4214f211ac6d50e4206ec21f828f26260a8415389270472121c25f8159046912fe98982a1054e249c11c83a309ca17e431d833b1e56061ca5c867108aa1b32243c63f121510fe21f9313051d10fe0dd86d50e421ff414783a3054e0a844938487025e0564a4982d1087e000425f89fb11461d6427f958c897f19440ac83a30fc61ff436a89af0a222b2ca688b30825f0e8c3f187fd067617e45e0812f0df61f4a243c28f124e0e8c0dd86d50e421ff40ae949305ff1bec2d6428f95ce06ee36a872103760a1627286470b7e595a0ddc5e726260a143ca8759037602c420889091fe24e743f58a5d100906ee0dd84a9082224247f883d30ce6446c42891b50cf227ca0ddc9090fd606ea142c5e70daa1c8401d91810eee1ff4326816326f2303c65e87d10a0e12fc24381dd051e0a1418282ff2a99179e36a87210bce1e243df88210c711f06a0a946710451efe538875905220eb44848ff1273a1fac16d85b50cca20144f987bf0162276a3dfd31700ee3cca3c4c6d50e421e542f3c2910ffa13e43bb9181054e0a844938ba502aa29c43c492f70a32179a3c4c6d512c24c5a3c1c519080d1e063fe8bc107da1c5c0c792008eef071c7f881e92739004e8e28ac308aa0d640098a4d2319097e0b1825e8e0f1d843c44531ab6a00d2011c53109ba008a270d5872d3e03c20ddc1bb0953103438341bb9e66104490641198c8603c4254868109c206ec9b187d10231121e11984868ee700dc290809101621d2c00b86cb058a1dae0568f608e7b02b44ec4739860e0622399c74b0aa61cf498280a70ab91cae3a585230cfa19fc2a980a701e221a43e680f903e25752393ca770e791c3e29080348e1b02c43a58a050312005ca0d821b06060c1c8e8812b072a154ca9285568e071d2c554414586de1f340a246f78e965634aef85210d95047e564811e843307bc0a982188aeb1d2c28e85750a9d187e3a58a3a892b137c24a454d8a9a187a271c72109c61442281c50328d115be0af937488231efc208896486df148c6df41458a46072cb2e81f312460512186c74b0ade4c141b7873d061a15d42c5878082db00cca1e414b888624b2023c1f3029605b402393d28daf2ad46c045bd8a462372065c64b02d2032a278c7d913420edc2de448b8eca15aa091c59d0245074e27886d503a6003c2c98ae927ae452c9e7966f02ca01dc0e082b285c70b8ca0742bd96fe19b466741d389e2003c29181d3057a23749c184a10c4219c49c7911b12e21d74498848b0395074e00787e709e20104470844d0cda4834312813327be16fc0e994c327311b36310898c8d534ff432485a28d27185c085422994e6072c464875d045112061848a93037a084404580af069e12041fa810c8cf32c343ae876302e6253a320c52329021d2c2df9335253e4e6412186410aa602a4241819b0ed5) (ReplayFast.packedGroup 6 0x4e6432f87c90f9a1f44a5d812507dd13863a5851d09c20b6a24fc74b092a148424f451d8e96187c270d5d503e227fa26fc957132209ea123d4bb048e0ada0add3d30b7234cc0ad80350a3e2abc9c186611aaa153496a855089a71484aef44bf92fe366c4a18c4e89572cd43328b2488d31674234446b84c215142b7872b22bd11a613080b1006e457c32b821a88bb1f6492b8cf3087f1f648a38985077e24cc8b58a60877b113c1de8c971922323c64d87631209109640a86a488371f6456d8cc2880f190423443fd8ec652721f8c92513224f721eecdab15364f721ecc5b50ed202f21c6c7ef0ec625a422e948e84f71d8c13d43778fe219cc45c8a5484f709ec7a24365864e0ddc2518d6d2a4634c21afcce51fe633420dcc7d906be128c2c38a851af611d40dc435f9aba357c0f5847514a90cc65848a3518fd0cbea3889ac85b74e640e580752baa20a4121855c857b339466d82c7196d0ade2dc889e851b2a7c6a8403ba4ae33ca008c03b003200ac00886d505664c4c1d6422d85322a9c52580a284470a6405141878a3a0a320b6c193039e088c167851681471f641fe403b807605b415b822d0746004436a80a30b3652d40ae81868147004420c8417145a065c57880a315de19b44e440a388320044516819707461b54051862126260a440df85dd251a524c3e485db231212844b582208147004420c8417145a065c3f386d5271e48344b8866f1262251411080a305220e7ca0987fd15ed028e572914b276e2bac0518a5715f2144c55d42b7807605b41d187e300221b5493e83c5124e0a4442381bf00ae035c94682830832105c57794cb29262bc43fe862514fe2bda116c03b02da08b415e81970fce00443ec8419082e28b415b8ae515e6093c33489811102249c09e92eb041e025411042bd807605b43f3801124fa0ade20c841715ca2bbc9ed8af2845b00ec00881a1271e25c44bc892b045a065c3ec8419082e0b6ca258af2845b00ec0b681a1271e25c4483927d124e04f40e0c419082e2bbc4e3866515e504a65e081292925061ea5a86050c7a1f840ec93230bfa15620b6c03b15cd046e3ae8fee810f1154abd403b810e004436a803b02170be40a1403b810e0bf47f886d50022021c01d939d0cca18bc20b82b680774bac8b88a7d0ffe1c5401d40878022021c8c08417123a08b4197811b02da0af49898291228e12844d0859d021645740c3411b865e105c0439181021618943368b4c82171b54043801102da1f9c11682bd082e0cbc9898847052246041d1810b04620da444c827f038210dc08d808082170a4420b833106be309424890f90eca2264085808086bf105c6048bd505221c7444c921501021d2c29189f0865f021c3f3880512e224c420b816d045a0af48c0859d26260a4489486dd0942457404082fb16a90af63f3918114e20af216dc41717ae2f644398b40857b004420b891d11ae4832043c22d02da24244fe82bd00224e743f5840d100a25dc41a89711262105c4c582db005a55cc25083d30b3a193c3368b432d8a1f548ae8bf1010e27ca16dc011273a1fac2068417179e262c4028977106a193c2ce871d07a62fc433689a716861d8484687d50e7a1cac4f942bd845a3fc420b801113fa4e7433282b793160f4a14fc59f22b90a3e0a28544845b1e540b642098b1650d20b6c011045a0a3c14f9181137e00ec14887e704120adc1ad89510d761c7420b816c841326fc01d82910fce1f6436a820906b656f44ab8969228e22b420b8b0711320e0488b832d0a6e30543128c12856f1f8c894931703ce26da104c03b05221b541049316853f08b448481c707ba4e72147c0110eee46043f38a7100762e944028291262e10944b8422d845a180411680110daa08d4158803a846b09840b188d3071908b653e8235052208b211ac4d1007508b632693e10022058c58688d513d6451a0e8d3130542249c02b899e838b1e842a941bb93f61e64ada41b789560844290833506062b7a0c3c5cf01b105b62698c18823711549c4402d881a105c5f640138bb6224c2f14011802200b436a8013020213943218730802300b4008811b0ffa05b41d1802901be080cb5c416d802600b498982a1054e267c08d87fd0022249c1d187e3025e06dc203411b805a004c089c6d5020303dc390402d95ce004600986d5005a004498993f1278a080c0a64011805a004c36a83ad002203e63228193039e13943e181130a2e1cbc9f688f9059e1a041ed80f100fa2712008c29f0c8a064c3ff872102da207c2d496c5007600442e1809d22460994011887b01e100b6009802d01ee00b49898291124e05a409e86d501f2023c0708b2914d21d6420b8b3281f300b41d186d50e421ff43f193130542249c0b281550f05020620b8c26805b242401689fd01021c74484802d13fa02049ce85b50fd60eb40098805036225c40e389450eb2027407c811b030e27cc0e286bd0202270a0c3c59d0ffa061ca8681ba838b20144bb8835273a06c40e389710fb227cc35e87072252258c42883b7057a0f4a0ddc09d0b3a1ff40c383ef07da06343808530830f11544c6918d0ce21d74995967102e60c0c8eb411b8fb21f441cc87cf06b2258c26f84ab0d7a127c29089f281f3004c36a89090fd600b49ce89fd0362071c04e8291225227cc15a827f0381027605784bb1141))))) (q (q (q (ReplayFast.packedGroup 6 0x4d943d68455133248120d7cff10022021c5c0825326de16845f987d9196e11640d789f313420ba456641af80223fc404381af26de1684005814b045e334420382b7a2fe1c7422e422f80223fc40438397035f32dc22c936f0b421f647248cda810f002c7f88ae7002206bc11789f3056e0eac1998943010e4fdc14dc1f3087a0a6c94f43338fb224bca569501052e0eec250897f181e0bc2043cd9b010d0ade4f986bd00221f6422482b727ee45c4204909305e210fc2a889a112fe12840e382910643250c4e142b7802211244f98ff10fb21fc433984091822125c22c899123e624c417888c72a0108be0d7800b045e097e1d5825983e64e92117c1af0016052c5738011089208bc8b88407038e53fc2a89092845f06bc7f8814b15ce00443ec93f70fe210246088497073a11644c888c5241242d40f182f32a0a311c35d89630b6a30ac0b1920b056d0126058816304be087c00682592bfa16e40cd885b009106be0a5800b0ea63fc400887d926de1ec433481af075608bc4f989a110160a441df8883027e4b2c12981e3012610e41a5845506f217ba117c3ab00221ec43a98ae7034e4d941178f5f051f520c8c9801d00ee2752117d36508aa0c249fb92050f5a26620d7cff100221ec4334936f0296002c3a987d9035e27cc4d0880b05220a5c1df83b71106232460892cb066642d20d7c0110296002c0d787b126de1d4c7f886690fb224b4405836b014506be7f887b10cd24dbc3ec8297077e3044129845906420de456640858fb216e4ae395d50ce2021455593f68017052c5738011045e2fcc631829506f638dc7f887d9035e002c04f828f12a2449c35d82f32a0a33ca147c667051e330a142c7d912a2449c51486b92915002e14a837b0fb232dc22c800b13e61d1c1428cd10cca56f44a89127132217a2142d17102c60af44c8893113c2535a117cae702963fc41178011195238dc1dc809f050a179c3a383ab2b7a25444c8808727ee3d7c9d4845505ca1c74a3f4087810e48121dccae71fe208bc008831919520ee44f98b9d0cca13549fb917121251356a56892f1b36102424bc2c718210ee60a580111c6e0a141dc840905e10ee63a38011063232a43ec95bd0b06202c1b5c95113220ee44648496850b2b9c7f8822f00220c6471b917102c64fdc33984f50fe21f64ade8aa7045a47cc48984a10c42115426a85e0845f004418c8ca91c6e3fc43d886690b062a9c1b5813d13c106be63187d90b422e04af089a112a227cc35c86bb19e654143b782f3019e15aa0a5cae7002216c40a58cf919ca08bc0d78cd10cca00445f98ae70fb20b8c1ea8cf319b6064c0b6864702be01f40ee41af8a7200446728cf902c60a140d7856f8cce4f3466141af802233e46728a950f1e257c49581af08f64f8c34f41af802206ba29cc011152a33e467287d9196e11042c48cd10cca4fac2b785870522330c29c801703121c341af83630d6638e4561458988822a5467c8ce50fb2058c14293eb0f1e199c4ab8cc31262506c3818a05042f085c4f942858b0e44ac661422f8022052c54a8ce50b622b9c2d08b8126de0a1465b83ab0b12334412980110fb20f5417d8cdb119a08bc9d4458980224dbc2d081af835e33e2142c011029633945c082530b422a543ec84591599052e2d88ae700220a147f8814b0b12179c22484090b120044615801128ba3fc43ec88210a7a0f5421f8c4727ee128c0c981c72246073a2c4cff102c611242c48667279a071a2c4c01128ba06be3ec86d5035d052e7f882850b6200442c485e728ba17f420484492b7a249461580a3228e052c2e784a10946092c0e393bd29b9125e2048c11092e42d22fec44928ba0a4414b8c2b029610fc50284a3038d162614284d115cd13d6333912b038d052e3ec8c2b1822110c0a5880b087e255c46084a10946307427a871328350a1657385891fe200443d8866928ba4dbc3ec836b052e424c29e83d5188e0a149fb45899fe200443d8866928ba4dbc2d887d90daa17f40d7cff11042236c49681c712ae06bc3b38e870eba0de44f9885b0e9a0c242c445fd80221ec4334801126de1f64496899108122b9c0088c110a7a0b1c623876d27ed176661e866916ad16c600885b10bfa33e45f98ce518c633441be82950cca176230cc2950fb256f44b49147115a02622fec5b1002232a47f883d728ba17642f3c665212517660088e371fe21f644d0914727d627cc25085850b0e45740e3436b80ca028c849840902922d5a178cc3d0cca30aa04cc957113a0df46d9878f065a29b404c884906d60bc22d8c6d515ce13e439045ad8f2a2efa2c6c71d19e5160e22782228adf1f648a393eb09424ef48bf453999a21f64496853912ae128427a917e8ad7072c6614559a80e11d45094551894610fa1eac62307a915363b289a108e212421eac37708e25032171c7ef0ec60f544ac878b05d20b8a29ec7d908920e3229ccad50f7215b229bc7ef0fe230c2298c44108922f820ccd493232651ac1f780eb033109d61d19313124e05ac0ac928d2925044613a80c1818251cc7fb949281830fbc1f6811101810bb6364858b01e2240438b409b8bb2026c75a42df85d20b7c1768ebe8a3b1d94248941d0ad50c863a6851d06420a441a5834501260bcc107936d25a1147645d88bf11862204968820f05e6024c24941258a46) (q (ReplayFast.packedGroup 6 0x30dc4d0800d1895047e543811f0277064414881aa8253105458c40bf82522f72024c00b0daa012408580a30e3a002c02491810022028c05d8a7d00ca0a444d880bf279e04f404d40bf936201944d0813b034e56f44a8914713221ecc35d95d9017e263c3a8837b0509069e5b58c91191e321c83d8c72827717640d340498146002c1d187e30daa01240d49313124e211c09d80d68353028c02481a9017506e620a8b3c8353002c1d186d50352166a0d5c9510d76105459d41a98ffe1b541cf41a79336311a043c9510f721aec043404980161f8c00886d5009249f4989892704ea0a4402b813d0f8e1ff4ae48153034a069c04f87470e7e1e4c40941a793be026a0d2c4150955054e61e8c2b0ab230da024c0111362054c0c880492b7a264420a8b35165a0b1c58b40498022002c4d8815303220e8c36a914b279e0a440df8057251a56f4492899b0091064620a8a3e82a726c412787d9187a176458d8a55186d04a620a8b02823f093c61e85d90a6e2c6c61b87111821028e00583a30fc61b540518129023e4c4c493805702960e8c3f186cb19ba09320a5c6d5056604ee14194ca825f313420a8b3e8253064c08586e9262617040e793f0823f028c005811f124e4c4c1508129090e04ba094d3130542121c0be411f8146002c1d186d501f2093405d81bf00ae15a42fc40a380161b540519313124e056402b811f05422cc4390411fa30209d43fe87208147002c051892726260a9c150824d023e0554598411f849a002c49383a3014a1ff449383a305fe04ba051c00b10420e8c3f180110fb21b544d883d7071e02ec14881bf049a1ff405180f9027a015c0b482f92b92146403283ed178226844378245023e10f451381e314621b544d895bd12ae4ac43a2875d0f16225c26d411fab7a264422a89a10fb2463c4a891470f6602fc1048897157a4fac8f9868f037103e6493800a817f0a341e840a38ffa1b540df80111362002c1d182692926000494682d100a6015c9e7841301460f8c8df81a5166a2b8c1298f5c8147002c1d193cf0ffa00443ec83ef2662091c0328651022a028c84a9009084642ca05dd313001502963fe81288147351450683771a7d026e3ec8951130a1ee435d916b1b222a6c2e940878c6212346c840858e9a14a4393811e8093524c3fe8b3b1b722f241288daa80170044a60800a807702ec0f0400b80162b9c00883cd00922fcc01d96c519f20b8c67987fd01f2336c3f880850146071ca888cd122fe021c2208471196e0eac12c89f3136a5a3a043ccd10cd61f648a3897f027615b44b48291118627cc3dd8835017e0bcc18490b5196d02165f996c519f20b8c6798a950daa09840fd864f033e0ac46318085071e38dc14a861919a241e4815866b0b9611d466195d720ea4e242ce846b0eba13b44f987d5035500ee00880491702002c9b7808715ce00ec668866d056e193c38e8cf30fde1aec28586710fb215b451484a10eca26e44f9403b8fb2296433b84a1038e1c74337803a810f00449b7804917022fcc0058ae70fb233e454a82e319e603e466d808709f23344336963b0b6a0f9c4c0895722d623d43c5875d0ec227cc3a686c902e64cfc0e58cb70a26071c8bf8459159a15041028166810f00440248bf319f20b8c6798a950daa4dbc5c08ae70016193c3ec82b118c60e3c14a83571986021c668866d12d23fbc971875d032227ca043c4b7098a0b3c009809a80930044005804915ce021ca8890930146071c33584490aa1028e3278468810f00440058ae72d8a517432782610daa0ac471b8ca906320e3c1eb90791cba1c840429093010e17342e58f6720ea575c0a984ed0eba1d844f9815f0d6e0c94407860c810f088c2e78aa6810b44ac11a404995ce002c02480110f624dbc04290930cda15440e38759010e517465d824b0cda05243ec843f1016128444180a4810f1674336814900221f6421f80a31016128414b88831516024c29e820f188e092c23a80f926564fdc3388aaa810b01240058ae70c9e00443d8936f0fb21e540e384890cde4fdc4c2897f0fe224cc27889f3010a028c5259146810b00449b787d90f62071c337880b1192002c5738291052e133460886c108b2078c04240498022002c573864f06321ec49b780490cee021c11640a5841e024c34140878cde071a024d093029219b4111400d8e9a08ba005c08700163fc40a58ae70022069c00683ab00921ffc8b88f5f275206a4668837104be27cc05281c72d1e24bc4a1829a814b21b401b80270af2029209dc6bd0fb2085a024c7d919b609644f9804919a219941ea404982c615bc35e86730fe2012423d847126aa481431089910bc624c49cd40498fb20ddc09d856c801b069c043800b1fe22b9c00887d9196e1104006917119a2199402489f30d7a085e4d0877f12fe0a44250832122fd01267f88011010e069c573800d22e233443328cb70882002c0a5840708361632006c011010e32dc22c8441034e002c7f8814b15ce1b5415e8991126206bc66180b1051e058c024821700190a3e66d8cd10ab20bac09e824b043d06be3ec9552834f00440438bf30296002c3a98ff115ce1f642d08b8126de094c0d783ab06664ea422a81a713e6268449682e92ac1069e1d593a91ebe069c14743339fe21f6466d822f13e61dfc1bb84a10c424fd41af422f8612) (ReplayFast.packedGroup 6 0x1be4026867108c90136496899123e6481c0a1404580222b9c01d81532d8a1be4a0587f107ae1d542ce908d0e7a19c439589f30ec21e2c8ac88168077054c38d81530e3e054c3ef801115ce00ec0c987ff116a2b64322838f07ae1be402280b92b42076c0268ce702f100ee008815315ce05f438f907702022c341c783d70df200ec2c28a3d038e57b404a866f017500ee08083d7071e345483b8b0d147a071c04a866f0c9e4cac01d86711e2a37f445c417d82a60044573871f071e0f5c37c8a3d017304041259077161a02e40e380950cde37f4496898106ae220410783bf09be33ca0b5cc9b179a0d5c6b7415380161bd20a1c45508b255ec6a640998eba1d843d48dc08023002c00886fd0e3e0044573800b0dfa00647f8814b02864e743328098828700447f88ae700161bf400c89090c521fac4028977106a050c0098f29038d02667f889090c52002c37e882101320f4a00cc647008a0c5c004401180161bd438f801115ce002c37a8ad924a201140e380191c6e3fc41eb89d70df1011625c871b0eaa1f7c3ff81930c8e22d418b86e68023002c37a80190e3e004200ccff115ce006433284f7212500460a9800b0dea0f3438d909324a22b9c0cf8e371fe2011400883d519b5054e08086f9071e0f5c00586f51c6e3fc457384f70c9a004c83b81c7007602542c380bb9bfa4faa01dc831017200ea01ec2f3224d004e32684f7097a1d543d3879b0e36177490f803d0026150c44840198b5a0192008cd15017626044bf89171b3600446e38d951b5e1a8c1ec86730d4a1bac558401192d220d400c8c8f002236aa00cc94b192e364454d82930b6a02f40a48018808b313461b8c47008a2fca04cc7df013105364a5892d0d460fc20a5c40d1ff5050e20b93528243148cb1341138fde4d52081c37d224e24b417989571ef61d743b085f31b75040618c8c6281f3147c0a940bb889e0ef464340a38ec6026ea448f7a8133261c3a4881280bb19cc34c9409240d01163ee894a805709f44434019925a202c56a88b1013100461be89f4801b21b49fc400b8daa004400583a3001a00ac04780190052022c04880e114464f5c537931305220acc493805d0ffa5acc5688203082a11041f689d1134246040b489e5008a4cbc41c405d8016003401593d701c2037c048802905aa080ca2791772c4d003600586d5001a026c02e9313029a4fc202ec00b0136028c02e892702aa0594052c6e900662cc202ec0a301360034005801101761c7436a80a5037e211c148918113621ff41d187e307ae0e3c300892705f20da45e083ed04fe21bc0e485550202322c4d7883900ba03e48ab89a508c208fc2714101978207240c789cb05061ff41f681010f02463c0a0854b0b3a203c793410184fe455c4d28655070a1ac207cc7d912d222b48a389a106ca3262052c71d0daa211c3f187fd07461b243e99181071e249c0b28b1105f257245e080751396063c645805d05da162c30883250e8a194c40784f30d69028e005800d022602ec005809b001a1f8c36a884701f205940b486d50e4206b436a84cb0b52193c40f80a3261e1aba051c64f10cd026e00583a30fc6026c05180a5124e05640b5899c814b028c04d800d00160e8c052892726260a9c150823903a20cec50d40a58146026c006800b07461b542cd83a31345028e04d87fd00161b540519313124e05640b5827505422cc2051c09b0146040c00583a30ffa249c98982a702020292081c00b01464c4c15383a30136249c05282cf133e0032051c00b07461b54051859a80932bf40248b5682031f8c46740a38136002c1d186d5124e4c4c05281712519026e006800b0daa026c0519313124e05ac080800b07461f8c0a540a38016026c1d186d5014605f42cd40a3801a028c0ec809a8147026c3ff800d00160e8c36a80a30b361f8ca5a815d0b6e181408140a38e9a099c0be409b801a002c3f18011024249f498982910136028cad881ad017e06440dc81290286069620a8b248323312c6158c1d0287112c4e74121801a03e404d801100160484989829101ee028e097837301464e340dc41218022002c1d187e30daa26c4390881f2626166c1488057037e2c9c94695c929264dfc0d6812103721e7c3c8937114b2581c177412196ae311c1668c1c8137003400586d50135028e5418c4681371f8c0f38720810f04bc1eb891a809330dc0908c2a801b002c3f18049124e4c4c15382a1001a08e404386e903264f140a193f109ce299c8d993c6810f028c38e800b00924c4c15082a7124e003411c87ff05220e8c3f18011010e05f40ac8103013606e4a56892f12860a6c0d281911341026e6238c4b05e21532043c00b00924c4c1508487001b003438e80a2801b002c02493130522249c09e83a3002200348c086e902d2019404d813b010e52b449789371b3624ac28e83dd1b71054e2e2944125aa196a09dc6cf0d21026e03282910135021e6c98dad0ab236ea006c00b00924c4c1508291124e04f41d1801101821f240068153027601ec0d28087032310544f7413b8022002c493813d02a60454328931305420e8c06087c9054e0a4434b813b274a10f46d8947f0dde46dc414865c827700440a981a501372a1c04d400d8016012498983a3002249f4006811f082a1134571411f889a2d5a006c11f052204ec61e8b570bb2))) (q (ReplayFast.packedGroup 6 0x12544a9403d907201741eb89b107461a5c05f809d0132069421e87db007902e64cf8aa8815726fc4f483d280cb24749064049809a004403e803b054a01741d18755097202ac02480650fce12e43aa82ad027a01741d181110d2e1f2405c8515151616749bf961d255a050428885ff0cb902e608a880512e2241c0e04049815600ec25c8755009a004403e82a500ba0e8c0248065947a2c44346815308c603e2024c4b900ba1d54148813d0746044438f838f136202fc1eb812f009206940328515151616749bf961d01264ab40a08511010e17fc09240658fb6194408a806504d2040c05e8add207902ae01d8755009a004403e82ad054a0e8c0b4899f01821c7c410937e813b30ac6268c470fb60e3203fc2b9137e01fc31981f910b101fe15c807e81330ae405f83d7025e20e409481a50fb624b41ab8957132209ec5e44087817e0f5c04393e9065901fe0cb8a7b0cde088202ec2a9262500ee0088721007601fc493813d01ee017203fc03b0016013409e8025082e002c008803b009a04f4012872100ba008c1918bc706f601f414883570462359a03ed31300210176005805d082e36946c685591b6d01766178c390ab2308a026c927002100ee0088a7d003900966178b511882308c336946680472f6c20b8c94803b002c15d8c41082a2ce2008c00b00220074573804d0fbe193c011821304c25b1427b81c70296050c335871b02fa00ec3f780250326568405c807d07c100ee00e8ae70016013401184f70286031c00887570fe2084c0e3866b2d8a052c928826102fa009403f803b00260eac55981f3087a086c24e946480771d8c4fe8b7d0f0e446a012c4c1095e0d6427b92510eae5b1413082130c9e1b94283807f0ac6002443b8013066e0c14658402395ce00743278011001601343ab87df0e3600940c9805d007619d405c86e70b860aac12e82650046046201dc71f0eae12f426084b901562532012c01d15ce02740e380c702fa1fd4008800b009a1d5c080814b019a02e404c9251028619ac012807f26de3ccc00489fd05561b7c3f4969d0076254a03fc76307fa01fc5144025803a2b9c008800b009a026405c81c70202052c0be87570fbe0974132814d0756054c40986ab149e009437382ab068200d432d852508c203c41808436804b002c02687cd0d86009432d89f308aa03fa0a6c1430cd64944799838c813302e404c93ac8203002c38f804c819b2b9c005804d097a2534008809d001601342608757015715c437280cd1359027600e8ae70c9e0044005804d0eae167425c8891003a2b9c005804d002212e438f88a101721454289809d0b3a1d5c0808671265602ac4128a4f006904060a5817d0eae481c4c8894529da27cc361820c81570074573800b009a00440be87570fbe097498a805d0dce000419a83eb08aa48042f98bc313e501763e388b480771c6cb0e871f092a389434a401d803a2b9c0c987ff002200ec3ab87df0e36191c45a805d01721b9ca4182ab01550176323871f0e36064c3ab86e509da595c2b18516803b007438d803a803b2b9c01d801d09ee1c7c7f880c702fa05340a1814b0cca040402e845500762b9c00e84f7028605340638ff1002214240f54101802200ec0d380b903223fc4573801d09ee050c332871f029649440a6817d0eae040415581a92c2a0fac0c7818d02f2071c58f8587035a11c486b4179806a06dc4fd95df13e616140bc41a9807600440d3801d02020aac05c81911fe22b9c27b81430cca1c7c0a59251029a05f4063875703520fac0c7818d006a01740588509036e577c59594eb0dde27cc289830105e614c489741a9a8fe53ac0d541a780763fc4573801d09ee050c332871f029605340d3419180763fc4573801d09ee050c332871f029605340be80c70022140c02ec1c70b0e01720bcc5130ebe1afc83040cd819a0d2a00ec03b0e3e0072063c90928150076008803b0eae031c00e802f0d8e0a8c05c871b14c612d425e84b909fe3fc4573814b02f2071c4a681dd0b0e25f42b88193068651fc0d440c780761c6c0634143a73a424a063cae7002200ec3ab87df02861ffc0c994830c8e22d43e883af2cae031c27d886303b9050e0c8814d028506b62c3847c83573fc40a581c70b0e05f443c82d5252a27cc4468f62829b3fc420882772815050e01d817d032200443ab8143029a1b0c10681c683530024408940b212641dc2f68bf2829b052c7f8858716fa05320a1cd15028605f43f4814d828649447f8940b26de05320d3c17d0972071c2c38b7d00ba502a0c8c72915cd05f601694848297052c37c4153a8fe51cc21b40ab81560f6a05dc7df0f9a1b1405d414389520192080c0b90eae132205dc7ff06b221fc01a40b98eae1b1c15186e681331f346578232809b1bf437a40458132359a01dc00b0dfa054a00cc7950e5216e400e9143065d004e2208449196d0046005803b15ce004400c86fc80230044005803b0e3e1bf2008c03b12121fac00586fd15ce004432780130de2011427b8261273a27f433585b5274204f446981e0808b00ec0098ae7161a01144fe889507a501160058a810df9004e57380110c9e00ec0a5800b0dfa167451e80130e36457c4fe802d0ce2442a01dc01100760bf4573403b8076054c0088ae72d8a38dca0583d7008a08d40e39251212619ac38d96c50fe2) (q (ReplayFast.packedGroup 6 0x248c3e187cd226a1cca02ec449089632ac04e8c6c809b1114696876105ee013468680811a5217c40318d89128e199c499805d1a49013669682f70ec211140268d25010634643ed86652922362435f80ab1a51020e0268d251a5a02e49758d291a4217c48d0897a809b34b417b8761088a013468c8087005634a45c880c11b1101362ce8d2d05ee1d8422287db009a4f246c48513010634a2026c761083a0c74335866d1a1a2e440358cab009a0112040c0811a4a11143b082f701860bdc222851326462cbc0668d190fb619aca48880b14521eec4648671044a10b2066c5b92706198402481e3132223144a280e50859030e9d18949014a3464043c6492c1102062c380c318da02045c88453012a021c45688f3106a14fc066837d180d033619487250f19030e6428405195502ae38d8d2a810f021c333840519561f742288968810f24a463680811722114c05280ab1a310206636868b0e46027c0408087195502062c386670fba31b42278d9680ff020468c852d0e4601fc63685d102dd020633584a300fe31b40938d0308821dfa03fc0630102251c499807e810314b43918080818319b43348d190cee349205fc453013502ee25c86c30e3e1c6c3aa83530aea1a5205cc71b1a5612e453292eb1a4216e454086a9275a2c546968d250eca1a944cb892b04a22e442ef815b0ae60a049d540ab897a16e454096bf275a18aa052c7db081d0276532809d1a52159c3ab82a901e6163c31a409d824e340c60383831b421f8c3c28a65013a34b43a68201104200ec68680a50f161d743b18d2b267e14a436540a58fb211044ab8931125a19ac0618d18813b11041c18761271a1e2c160829112aa19c41e28d9b0fa2545456340819a5a0c74040808780d6340a040c3a5013e0a2c14d8cf70c42012c41b407fa89a578c03ec4a101a23462035c445063a15f44fc91c302c2500c68c83990f9e1f6c03582f305ee34b403a8d0d105a19ac0f1880b1192165a035c57d23860a4422c8c07088a01f46d9806b1a5e1c7c694407d888a22a446192d1084e32ac1cc8b1c80d7018c222832706f6301a032c44112d1018e14a8c0680c30a64980405dabc6513468c84a114b101363918c6d009226444a288c50cfe29940268d190cd6343402e8d030a8a34a43ef8755226a2ef45008df3069d0176462839d05ee42d2026c7230b72013468182d905ee078c39685130cc101362dc802b03e6259c9d640498ce219ec5978816808b340c221803d009226440228d731a5a4f7c5974049873a2b2453288c5128a1b0485a81e305e6197432f82e10f861f243e687d10a2634b43ad88a71a5231b467a8189054629d2022c0451a0636846b9881d165e19c4a8b40458d0a2cbc40b88190ce2115436b403b901e00f46038383007634643c5895712aa0bec6cd8b91008a048c6964045a7be2cbc40b80631ae500f63ae87610ec634b43d48d2a8077301c3008415162900ae015803b06fe356201dc16304c2087a015c02b03162c52015c0b1033e27e46ac402589ca1fec19f40238f7a018200ec98306ce22ba008d5430871002e008801d0046002c10193c480170074011918100224f5c005803b040600acb4894db0572009401e8a3d034626fc1e98625082e283a01ec41714210096a67808f144629bc51c802508b226ea01dc011001600ec38d802a8077004407180df0d12008c10180e101aa0244046950922ee198a015ca15082e2afa012c93915a1008e00883ad2981007600e80230e360e8c00880e301c2037c06a80292a12080c1f940238afe0046015871b004600441d187e300563374012801c80570044015802300fa249c02b82a501760c7a015c023002200744e98033004b1ba4085402380461c74015402380561c6c008801d009a05540b2802b014a004400e804d02d204f48c0802b0746002c1c780230646009401d8bc110de0b7c20b8bc71b860f5c6c6866d1fde0d5c022403b85f20042015c01100764604015871f003900ae01e80110076460493e801d079e00ac20b841915a500ae9899181003a0a9402e83a3124e05640cc87e50f8e1f2409e927d100a25c44bb8907128a20d402482210056105c032866b010230a45ea806b1849019620c89c680570e8c8c08927262605640cc87c7003a279c989874900560a9402e892702b22464075944f22c20dd42f9404989661d542f58841093e085420b83f904ad00f6008803b2302007438f80110076460498983a3124e05640cc801d00ba0a941e787c70f92015c148838f07ae00f4024833700ca1de41b990b906e60f5c1c787791d0202fc225812f010e14ec7f74065866e1d2404c40498252307201ec4b30eaa17ac24f88410126085404383f913bd00ee01d871f007601f4371803b0022013402e8049007a02744df87e70fae04f4032835b00fe24b44c88417113220f406c407f802200ec02e807d0092013414882a5055a00f404e807f02aa2c442428337013101964df806480ff26fc3eb813d07461a5c110819700fe054c421843d08aa0bcc06785a50156519c646935f19110276008803d0fce00ec02e807d0092013415682a502d2267c1108197034219bc032c41700c900f601d871f007601f43718011007601741eb838f009226c403e804d055a0a9414880b910721b9401e81551622121404c877906e63a04a4b816a8133) (ReplayFast.packedGroup 6 0x202422f808b0eba01c43a0867105e645d490b964e811b00ac1ff808c8057002c069841700550376436855281b320ac20b94fe818b1d844048427046e23243d98999158d023660686651811016e005805b120653fa02dc08d00b6199400580c51a31023602d86650113002c470405b811a1d64022800b01b2003c0e686f700b623bc2f580890d9600cc01881ba81b300ac062c3ff05e1023606c80450662035404680dd0ce203141e6800f27321f3411440dd81b21f9c022833101aa023422c881b1322231400587b514e6003a06ccc870cca324206ac145013d034e5fc866517f9031600587b4811b31bc3328c7081171fcc404845f10322644462964f149247fa022c00b03660ffc46b403781aa0114a0d860b02560234058808b002e0d8c022860b283604ac0628a1d01a61f7c0f98e270cb2474401b40c58f8e036425c80c481b30114a0d860b02560234058808a81ab0114a0d860b025602340588189011703d404540d381a61b0c67a969101161ce401a40d38966134a022c04501a628743ef88212561034e02296910fbe4ac405887570d5a1a9ca7983030585011605880f501a61d5c3ef86ad01621d5c2a980d31be6011428d826304b61d5c3ef88130d562b24073808b1545034e50e87df10424482068c139074a07bca7b850501a5033e18283110a8902fe05f8c46819b0c041a340c381ba187443a40c18fb20b7205fc00b160102ee01e95048173002c04b40a7874a260a00ec3a50039019e5c881491a31008e0118066813b092416940938eca1242045c2ab054600d2035c00b0b25018600589a880bb11646084049801615f2022c08b0122154a01ec03d0ea2167c3b5871f2b9100f613f82f30e3e572402b80530e3a0ac402493cb190609c445b831303c607b406d826d2302025c191803d008a1664a938a6b085a230c28088e10cd625fa022c03d0fce011201ec32329fe277c01e8d31142e34f2024c71f05621f8cae4805300ae087c0f383fb2961011628081b111c100f619194ff13be202c4648da1085500ee84382e71da900ae68c86651a49001e0038d2f02fe34a401d8b91005631b422980071a5e030429186091a561aec0318a9d09420a7a015c0071a5e00ec5c880c10056349429186091a56299403b84071b423484129867302260bac31085bd1a3100ee01581451a0607ec29180071a5e1824695871f0fde34a435d8da108820174636806b00c632ac1ce803b1a3216e49c1820b0c0d00ee0158d250cca05146818443073a148c0038d2f0c1234ac38f8d290d761fbc031861b29a62a7449285b30942172441f402b8a46001c69786091a561d2c9ef881f0c2e184c3498d210fee523463684a1005602046558d191a0616d438f8d2900c21aec23c892e800f1e1401d8007172200f40408044807b024c692803d0cca12dc68c403d8f0a00ec0038b91028a340c04e8c6d088a34a4031803d1a4a024c25080490c362a749cc89910f664efa04ec03d1a4a024c25087850076001c5c88d290a461d2c53280370b0a0424695873b0b46346433280491aaa0d52049c7850076001c5c893b10a46577c0a28d2529f6029c056915d14ca168c01e8d190cca01246aa84e10d920c3201dc5230175001e6978d290076349429180c103f600f402480b92baa4e64049867109420274ab982f3240634ac364800705b61fec05f8309062210d40fb853518da1a843f180631a325bb4655952b296d02feaea81e314ca340c34681211966006c0f28caa81731f640608a65126a24cc4b4841f088e31b403b8d02813b47949828d290d925a046954093abaa4e6412186710a461d2c5328d9f22ba53ec2c2810f01e21cec7568d2a809316e42df8d191a4219cc31186a5084a265c250892b270e457201dc52314ca0274364860900ea34bc01d827f0092196c3e187c90fa2171c1a084ef1625012604e85230c1234bc01d82910d9201d417980070eba1d2c39d8a650cfe01242c58ab71322024c05488ab18da114c195409d83f61a4c05c87cd0d864e6404e8d2881731d2c106890e813b07ec3498d2f0fb200f49ef8b2f018219c42268a288077030405c809d1a521f6422684811b42202c68188c9007632ac3608a4925a100ee05c809d1a5200ec31c40b998da0e04229874b0d921c6c69487d900c6449c179811b0e7d02ae22980bf0bca449a04ec4051351020e3dd8082810f1f6433381af153a202c4c887bb1192020e21082e480bb2e44058875100ba00e429181c480bb167c3b940458f0a36846818441010e32ac02e80830ce2011469288210ce634842df93332732144c696804d036a31b433288db1a31020e01e808719560e742208d49103a0bcc4c88999118a234436081e305c2013463680b129d626ac10d405d9a06021c65587dd1b42110468680830ce2017469286670b0e1d3c496897f11fe077c8b986211322230c2df81e304aa20749688661162a1d743b082f30a264de4696895d1a3217cc2518d28810734340438cab0fba110404e8d190cd624b44bf899111863d1436092d11a56078c17994011a422cbc902897310322b1c6928b150eba34b404181372ce253f204eccab0fba1104ae381e30d822324405866701563492043c09d00d631b202ec05d0ce219ec69082791b42021c68c80abaa221002043c7db057d020e130840081031d2c291836f2cba)))) (q (q (ReplayFast.packedGroup 6 0x332451b86d2818b16dc3f080c50ff6450c39440c5897a45c4975800b0fc21ca413f87210ea61e94abe40c1999221d205dd19928324d1c16983428167024438740ab96ae094c61e40a98d761fe2053c5b92312123a051c5230efa4e6204dc079189902560058146811b002c886403f881200fa014c02901a1022e3358166810f002c2804083801604ca020c00b0081016e096805a810302040a2407f8016327a025d181009501f636489fe80f3002c602407788b2020a037c14b076a00fc626406d801633fc1ff8c0c80cf098402440658d7a2a7202cc64d0091015ea63855e80ab1d945228941276901160338caa807f0ffc003401b80c2000602280010036207c06a800b00aa00fc2919405074a02cc06d824080ab015c9e7404d82d20122022c4b70002006c40f80d50ea21e8c02285530f5e015406d800b00c2029cae5914a808b006c40f802b0942000406a880d0a4612ec026802722960a443728044809b520428d851f0cae01342df86870a46147c32b834f24b61ffc5f7404d80f20d3c21c40458016022c05c89b1228d00e63ef8350805f075c024401b8ea2005e409800d8fc60182000c751008a0004491800d09d218e44098a430072005c1a5834501520c042ae886d0f55005e0008751001a204c27486391486248c022801706020cd406e401780721f145218751068e10dc05482af1609003640f8017101a0004a4080650152248c00d8483134a26a440f880d000252040328923003602bc00682cb03ee1d4402c879d1049006e00087510b2a03bc40f9481101a01940578923001611b441284a6802f000440f9481101a0194057800d03ee248c3a88305060200d44368824801b19843e896630681000602287510cae146c0008017001a204a00bc7c5007253e421c843d05a602a42d3804c801b146c0228091001a0b2c12496d300c10036000851f008a195c0488751001a455c01a82a700c100361a58975015e0c1401a4001802e148c02286530a3e146c32b80910ea200bc00d83b3093653e421e82d305960c0405485a706960034037880d103e14bc036807907be1ffc0ca811d0dc212640008cde80db207c036406f89d218e4afe406d876653e400d802f09362034297826919260f7c3ff86e102da126200bc0450a3e146c32b8091006e02c49e6860b047a0b2c00b915704e2035c1624045a9a201dc036802701d20112036d4d1139a197c32d87c30fa2171403280af094e58cc03683890016260a036c65f0cb61714a6887c300ca02bc3a88a4f10260164030406592461d442a981c5019a21b2022ca4f00ee1d44013851b0a3e18e402281f505960164153860e80b3129c01a8433054225d2026c751068e0d2c9fc830509ad011603b8027074a1f8c28f8a4f0ea210f432e95c7060a1f243e6803512420a9c05783cb069601643d093f8800f002c06f8b151956001c694840518da301c02283a522de500c68c8b910fb6114c3368c6d0e3e1c6c69780a3017d0116005840518da301c6818045078e0f14a01816502d2055414882a51a3201b4026806480db1f6c5328b9118da070c686817b00cb1c7c69740458732002c681840518da29946d08467008a130c68c87db00c61cdc696804d28ea34bc03680e480c70ea413784c6808b002c603840518da0dec68680451a3227e4aad8b910522322c04a8e0106ad0116005840518da34343e78399088a1f6c335947512fe34b46cd88c30e9242d4179873f0eba517c38d80be800f002c6558c0701be2c540318c6d008a2e440038d03229645bc14e82911a3204ec33683871a59001e00580451722111c3ec8a65000e34bc1c1806f1a1a1d642b28d190cda0bec062806527d6255c25081850b0a1e2c95285571a5a1d74057852110b611fa037c00b0706111c3ec8a650cde4fac2c38d2500de01f468c4007801601145c88447083a29940038d0d0cde01f468c81692ab60f1c15387d1075221941c9407d89460312003c41d001636840228b9114ca159468c800701ee3492003c66d0fb2002c12980071a5a01945668935062901163ec800b0fc629940b091c328061b2c9e782910fa2340c055808d273e349402280b10aca147c10e802b0cb6078c33881de808b002c0b093cf1a06470c1488d0d00fe34b46d08441008a01f4043408d8156026c0468d0d0cd6199c68c86011a4902ae3ac874d1a1a01fc696409b813634642378aa88137023422094d51a19018e36a800b180e2c5418e80cb017634bc17192e3017e34b43648063172205844fc93cf1a32340c222809a80c74b8c696837d00c61f6406080ab1a19032e00580e501962e44073c1612386098445b931c8197002c337866d1a1a032c68c40e580163494015866913f22e4205dc00b162a02ec5c884530016018c4a886bb0e3a02fa05dc00b00c60c740b091c3279e340c22289a112a234b435d80bb017d026e1be80630fb2026c8a391270eba128c17994351a19037e0cf804881b3162c0b940d38fe219cc2da86230fb6295405e924b130228a48f98227020a245c2b0836102a217d2062c7d9228e26042b68291121a532204bc2f7018a51d2004c77b001102360ff85ea8117074c04b407180360ecc9d280b280af015c8a5405b87865792022c4410946021a015c02b07fe00ac1e68045001e0bc2022c0d900b60c7402280d50056036404685230e96) (q (ReplayFast.packedGroup 6 0x19c04480170022001432e8c5b0d56086c139809f087a05041a780db0a3e02da04fc0c922ca147c169834c800b019c04480110fa2171421e915507f214ac18580cf22ca0b0c05c821b000a1b9a044c01101da19f432e89cd0fa2144c29385770af610e45f780df07f211540628bc3017d019e008809f0112019c29389cd0cc216045704089861e10f421d87cf2ce9019e008809f13c6013c044801f84e600d410c804880373294024401183e60044033821b00360e94030401b887a0cd41e280608023006c09180b9028a037c35e81f30fb200440148439007a1f4401586610a260342008c14503e600844108017002210ecaf8843906020ce43e883b304360874330865d1eca15e400f8477192600640bb4011828a07cc22a8147060a0ce4217821b043a004411d80d3139a198495085c50b8e0522069c0df0a262f0c05f87fd01a63d942958ac90293329c0af9148828f115406f81f3087a1f443e587cf0756198432e851314a605044d98bc306e21c5c05f414583e60c2406b843b00522082068c43b2be20bcc83680708037034400d8820828310f421d82490861048e9d38060822328140c4950f0c15026e3b1809a80bf017c05c40e9a2ce042a02bc99305420c1c02b40e38a46197a046c74d01190366b5980d88077199401d40c1ac9a507456340af81c6010433781c7015e03042dc804d2c5502561fb809481c702d4060c07b022a19b404c40af805602d4091409384a60442048c07b01e5002600480e880e301ec071405193ba014200ac075012202bc2a48035002a04ac038402980c24f5c014809300361d4c005801d018104ee03d80f0827301ec081409380c20c2406f84550e3e02e404981378e3a02fa06ac3f701c102b63a980d48127024c3b287ef0522372c17980ac826b01ec04c413387ee03e2098c9911035037e03d80de8013002418c40a38012028a022c009008902ae00480aa80df002403740078012001a05fc009017d0176004805c80270024009411f8012047a097c009150d04b600489b0825300241eb4127801204c2092c0091b41048e0048bbe8243002452d411d801235ea08dc0091a7d04660048c7a822b00245ab411380122eaa088c00916d5043e0048cb682170024655410980123342082c0091a31040e0048c3c8203002451140ff8012321a07ec009192103ee0048d3081f3002468140f7801229ba07ac00918d903ce0048c1081e3002460e40ef8012323a075c009186d03a60048c6281cb00245ee40e380122fca070c009180d037e0048c4a81bb00245dd40cb80122e4204cc0091855012e0048bb48067151455c80b8805b002464d87611931003e327804a801301840058049005a02e4007969100120ab41528033006211fa019c2a5055a1b0cb4887490e3e0cdc04c826e805b032c0058049005a003c0e996c50e9a023c03080a702c200cc1e540578e9a0d1402b8348802b563400a40779b3601da065c00b0092074c01680610daa039a019c2610c06067415380cb00660e4a014c1f327b203ec09380e9060200a433e82c315fe1182006c00d0949035e006820081ab00349cf40d3801a175a068c00d05110336006850e819700340f340c5801a0c92061c00d24b502ee00687d2816b01649fe4085810a4ed2059c3a5014d017e251805f011501d6368831100e902b63a983a5087a000c1a283490716085400d80b4814f500c02440a39aa61d846a8408d8606531c249404f8762013a044c4770091021e11d8a36810b265441a917a807700ec069408180fa2864150847e80fb0a9c827407b87fe102420b800680f34ecc1644069a95601a40b8815d00f216ec1378a1880d312f446f806880f312f4035d2c30091011e3ed92de8077002c023803b082e281a023c403007500fe3ec880a80530e8c3f181f327b204e40148305068203146df82f500f500ee01f8a2080671d340f8807d03da00cc4758084805b01ac023800b0fce003c0e98049005a1f8c7c191c32806022423387d10f961f3c1d480810c42023431781d500f2021c4c8881b0ce22ec430a82d71d8e137414386cb0bf600ec5ec40878092002c0e991c3052224c436e4081808e022401587e727aa01e6024800b03a6500c1d383a9001e128425180870e96029c2cf85ea808f002c0e9803d89a20122016c02d063a002c02481d3001e45c44fc8ff1018e19cc314898d007a1154023403d91da031c31483d31522199c3ae86f10e9616e405180ef030d00b6005802d00f2074c015831d0daa01243f3803d241a02047c19403238605841c7808908ce075409a8381146502067f895c1028500f600781d3063a113c01e88ed106626240f4808118a500b60e9831d0e3a00b4035803d80923e0c47d402d8092003c3a381d300560c74ade8991005a3e0c8e1803d0522003c015931712a20754172402d80563fc40a1802d0c5e1362053c74b0a9e155c05680b2811f023c04880e101c64bba00cc04911ca029c25684bd0fc2080427e8019148603f43c9885a80332a6405384ad2956156c07e80a70e9a45c497587e1060e216c3a1852700321fec06140a7817612b42db84cf094e45c431f80a6818b00d41a79662817745c431f92eb001613b447c80c501960d7405d40cb8c7e13b447c80c5153245c4975800b019a023c06540cd8c7e23e4256917125d6002c29983050197) (ReplayFast.packedGroup 6 0xac012807b013219ac0784025888210742338125005a04ec017807b0092470c04c8291055202e425180290e9a0092017c441006900ae220841d00e2119c092802d005600bc01ac129071e39f42758acd03c601241258206805f11040168037016202e4191803f09d623240f18111043a0f0c053402b883a01c4092802b005e07fc024402f8056201c016802f00dd00c606f82f30b2100be1d0841d00f6012405380e50202039c03180970e6e037a00fc01f18f900b603083b500f6012400380990fe6116c3ed802f01ca112c01680f1014a011c33589351192523c4c0875d121a00c4020803501e6452c9e78291027a1c7c02f403588961f6cac4964f01be0bcc3a387410be6144c41380b88063039403391c302c203cc41681e3096100b603d802f01ca02643ed83b5000e01243a8802d000a03cc38f81612386039c015931d0962078c909402d80f600bc072844b01321f6c1da800708b61fcc05791f3125a202c33889251322232401880f3005a08c40418ac527ba040a018c3a10962060c0f180e301bd00be03d80990fb60ed4003845b0fe6040402480030ea61c7c04080f301721104014802f015e47cc275867103c6171432e402f81625b140b0802b043a078c275402982020204018807d0fb61fcc0788047094619ac464948f2c9e1d741798547004a0a448e189ac8003005400040278b7219349f085db095a2a9200ec00b01f10046087800b0265000e0918015003a02b40178027027200a4af881e3074a02e406f86bd002202bc0018035027a0f241488b0e806b02e43ec813e800700a4af881f7115e0bcc1d280df19de02e400185bf006a0f2414882a7019a122c05f40358022045401483a501be00d415383c4806b33bc00880cd02ea02fc18d80550195000e008804b005257c40fa81f7115e0c041828cef01ba012449080350072000c989813d2112032a01cc75305220cd403c811310da147c2a94027805e005409180b9003a037c35e80290fb20044057807107ca261401385b30fa216fc2d7843903c6011401c804b01ba102c01d403981721f64405888300721c2c08e4045802a02b47f840278246007400a80ad005e3fc400883e500e200a4013804b07ee102c065804900760eac9d480dc804f004405780b90fb20f944c0892b1016220c0388039008a565c12986710286009c1c881e30cc5011631080df0fb2004405783e51016220c03883f704a6011433880270cc6078c1c88105023a28940244045802202bc1f2897f1b3621f409b403981721f6433986ff0c46050a017c061009a005401488af060a57c40fb83a500e616e409180b9003a037c35e8011015e17841e484a107d20a4432d800b0db60094338892f1b161134065401d802a00a4184843b03ea58343b88cef03360b2c0228852802b002c02d805119920044091803906121d3404780b9015e005454988750522014c03a8211069e00d49d285d5025602fc9e783e51335005602d805107ea00440918039002a0c2400e810d23da021c51b83b30902091472f9339005d016e0288011024600e400a8309037a214c0438a3706ce5b3c12295dd00b600ba028c011024600e400a8309029e583421b843b0e6a01940de8853011a016caee8051022e00bc06b94232952208432281e080cb0c2421d874d011e01140fa83092c1a053c2bd874d01b218742918874808b0c2421b806b029d0056184874d011e01143e7874300ca0054035c0a10a520d3a032c3b1074a06f464182b480a31f3c046839510a500563a6801500a10116184874d0c4e4d94b6780db146e0dd443a88530e8200562908014807301bc06f8011001600e43b0811f089a02140654039801601bc09180b901be1af43ec8011015e25a44bf89351292366c01c80712c16035201cc3a501821fcc027402d80ce00b2019c7bb153900b6005801900020ed458687dd015e261445e83f7008a022c0444001800201bc000802d00721f6c0194039803204d2019c129025a02fc0578969106a01ec04d878a805b01c41d2802d007200cc135402d800202bc00c80b90646019406f812d12d201bc41a92e301ca00b48bd406580e20e943fd86c90b7e02ea000c07100d6000438c85aa80031c7c0388019000202fc057812d01721aec1918969126a019404c80a901fd01ae038914b01be01ac38c80b9025a02bc115406b825a01c41d28019017e1c7c06f80af064612fa032c9ed0db2046414a80f0804b019406f4019804a1c7c00c871d00490066030863f13820064096863f00c2270405780b9017e1aec2b685b7094201aa012c5b70016027454c863f004a05a4030409dad7e1c82045c0f505260382044c3c100f60e6c070401f821219ac928897f1b36007c63080de803f0f34084866b24a225fc4618067021e041c0f1801f08ae16cc32e867101d1007e084866b24a225fc4618067021e041c0f1911505e626148b5896911e6366c9da95850eba02fc36485f30e8a02e4289801e80cf02cc030404f80f60382019d3d7024100863b180be803f128c0458a510a81005e40780110e9600ca007c01100f60392002c1f30042005c0338089000a013c4f1800f0fa2171c21c843d006a0db40c0400f93c6013c32e86ab003d001600880050f9a1f3c3e380c2800b019c0448005139a19843e88439087a02748b280110cf601840078048800b))) (q (q (ReplayFast.packedGroup 4 0x2c20e8467024a000400c800f018e0f945978049015e02e400a864b002e19c4ae393310045005e000800b024a00645978131001e0f9405795bd017100560008019018e1f6469a8ff0801f000400c800b165e012403d80af22de05a4041805d0b724f84adc862101561c240814007816a0002002c0fd0ce603ba000c02d00de01fc09a800500820014057802d00e200740038015000204a4007807b089a1f6c07280eb0fe2501c17d880b017a002c02491f30206233445886210ce217dc50f824b109e1434995400f805a0054094844d0fb600140578455115e0bcc03d80e508b6449c93a80e0800f001405787db089a202c4648017001601ec003812501e659cc544800f222a1d7405f813b05e61b242f996710e8a02e421480e4803b11343ed8017000a02bc016801d10162324005807b000e0494079967315124454083875d017e0bcc0fe967102522b3200ec13d279e01c200bc135002e037c3ed8761000a02bc097892d13224ed400e8005015e202c464892d132211640da948f103a144c3db8671044a165a00bc0df0ec200b400280af026a1f6c00a812d125a255c094878a800b002c002400f8fe600a4010948e800b01fc0128091005a003c002844b002e02cc0a5801f021500a63f9897f291e230c3ae87610062593a012c04f00e2) (ReplayFast.packedGroup 3 0x49c00280930d3900560068021000216e4009c12d015e02e40008049001e00240388299002d0036001800d00260074097400d800216e4006801b015d0036006801f027200042dc801b000216e49d684ad094258ac0018007017220ec3a68014801b007c05c8003000216e400380f700da1924b1593ad0eea12842568043017e008441d800d0d9203e402b96da804300f4000401f8006000400380b90fb200643458821003e03ec08d88b301ae028a00fc0b90fb225fc6cd800100320b1c041401588821f64405897f0ada232403b4011802a004200ec9150001005e3ec8985117a192cad485db027a128401983c0802b)) (q (ReplayFast.packedGroup 2 0x9c9f085db02ae12b4b1383e910b60c1c3b78b0b00210026000803d000216e4009812d01721f64057897f1b36001c0008019001e00240388ff1018e071c14c8095240a11cc1ab4005800e02e43ec800d004202bc096892d124a0054002800b001e052c376807107020cf46d14005815e001c000801901fa) (ReplayFast.packedGroup 1 0x1800100d20182001c021001e00840048003000a1d4c00085b9000e00640248059099e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43905 : (runProg 6 (evenMask 217) (s43905,get4 s43905 0) p43905).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H2_R1_H3_R1_H4_R1_H1_R1_H2_R1_H3_R1.H1 := by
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
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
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
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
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
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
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
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z467 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z472 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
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
  have Z490 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z506 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z517 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z518 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z526 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z529 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z535 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z552 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z553 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z559 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z563 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z564 := (m.upC 11 0 [15, 3, 43] (by decide))
  have Z565 := (m.upC 11 0 [15, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z583 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z585 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z655 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z669 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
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
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z819 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z821 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z885 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z975 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z987 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1050 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1078 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1100 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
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
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1205 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1291 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1300 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1351 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1484 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1485 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1591 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1736 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1738 := (m.lowC 33 0 [35, 37, 41, 49, 1] (by decide))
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
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1794 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1805 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1848 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1851 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1853 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1855 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1857 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1862 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1899 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1902 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1935 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1939 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1942 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1953 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2030 := (m.sepC 39 (by decide))
  have Z2044 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2059 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2062 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2068 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2070 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2072 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2073 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2075 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2112 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2121 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2123 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2125 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2149 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2200 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2206 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2221 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2234 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2237 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2238 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2239 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2240 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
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
  have Z2267 := (m.lowC 43 0 [42, 47, 35, 59, 11] (by decide))
  have Z2268 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2283 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2286 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2362 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2365 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2367 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2434 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2440 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2456 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2461 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2463 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2469 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2472 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2475 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2477 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2478 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2480 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2488 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2500 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2502 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2503 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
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
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2698 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2704 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2735 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2738 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2745 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [53, 54, 48] (by decide))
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
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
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
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2912 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2922 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2924 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2928 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2933 := (m.upC 56 0 [57, 58] (by decide))
  have Z2935 := (m.upC 56 0 [57, 48] (by decide))
  have Z2937 := (m.upC 56 0 [57, 24] (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2970 := (m.upC 57 0 [56, 61, 49] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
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
  have Z3058 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3060 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3156 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3193 := (m.upC 61 0 [45, 29] (by decide))
  have Z3194 := (m.lowC 61 0 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 57] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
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
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3732 := (m.bitC 43 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3899 := (m.poolC true [13] [2, 4] 1 0 (by decide))
  have Z3903 := (m.poolC true [19] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3935 := (m.poolC true [41] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3947 := (m.poolC true [47] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3959 := (m.poolC true [52] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3978 := (m.poolC true [11, 19] [2] 1 0 (by decide))
  have Z3979 := (m.poolC true [11, 19] [4] 0 0 (by decide))
  have Z3983 := (m.poolC true [11, 21] [4] 0 0 (by decide))
  have Z3986 := (m.poolC true [11, 25] [2] 1 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3990 := (m.poolC true [11, 26] [2] 1 0 (by decide))
  have Z4008 := (m.poolC true [11, 37] [4] 0 1 (by decide))
  have Z4010 := (m.poolC true [11, 41] [2] 1 0 (by decide))
  have Z4012 := (m.poolC true [11, 41] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4022 := (m.poolC true [11, 47] [2] 1 0 (by decide))
  have Z4023 := (m.poolC true [11, 47] [4] 0 0 (by decide))
  have Z4024 := (m.poolC true [11, 47] [4] 0 1 (by decide))
  have Z4028 := (m.poolC true [11, 49] [4] 0 1 (by decide))
  have Z4035 := (m.poolC true [11, 52] [4] 0 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4058 := (m.poolC true [13, 25] [2] 1 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4067 := (m.poolC true [13, 28] [4] 0 0 (by decide))
  have Z4078 := (m.poolC true [13, 37] [2] 1 0 (by decide))
  have Z4080 := (m.poolC true [13, 37] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4094 := (m.poolC true [13, 47] [2] 1 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4098 := (m.poolC true [13, 49] [2] 1 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4102 := (m.poolC true [13, 50] [2] 1 0 (by decide))
  have Z4106 := (m.poolC true [13, 52] [2] 1 0 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4110 := (m.poolC true [13, 55] [2] 1 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4123 := (m.poolC true [19, 21] [4] 0 0 (by decide))
  have Z4126 := (m.poolC true [19, 25] [2] 1 0 (by decide))
  have Z4127 := (m.poolC true [19, 25] [4] 0 0 (by decide))
  have Z4128 := (m.poolC true [19, 25] [4] 0 1 (by decide))
  have Z4130 := (m.poolC true [19, 26] [2] 1 0 (by decide))
  have Z4131 := (m.poolC true [19, 26] [4] 0 0 (by decide))
  have Z4132 := (m.poolC true [19, 26] [4] 0 1 (by decide))
  have Z4148 := (m.poolC true [19, 37] [4] 0 1 (by decide))
  have Z4150 := (m.poolC true [19, 41] [2] 1 0 (by decide))
  have Z4152 := (m.poolC true [19, 41] [4] 0 1 (by decide))
  have Z4156 := (m.poolC true [19, 42] [4] 0 1 (by decide))
  have Z4167 := (m.poolC true [19, 49] [4] 0 0 (by decide))
  have Z4168 := (m.poolC true [19, 49] [4] 0 1 (by decide))
  have Z4171 := (m.poolC true [19, 50] [4] 0 0 (by decide))
  have Z4172 := (m.poolC true [19, 50] [4] 0 1 (by decide))
  have Z4176 := (m.poolC true [19, 52] [4] 0 1 (by decide))
  have Z4179 := (m.poolC true [19, 55] [4] 0 0 (by decide))
  have Z4182 := (m.poolC true [19, 59] [2] 1 0 (by decide))
  have Z4183 := (m.poolC true [19, 59] [4] 0 0 (by decide))
  have Z4184 := (m.poolC true [19, 59] [4] 0 1 (by decide))
  have Z4189 := (m.poolC true [21, 25] [2] 0 0 (by decide))
  have Z4190 := (m.poolC true [21, 25] [2] 1 0 (by decide))
  have Z4199 := (m.poolC true [21, 28] [4] 0 0 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4215 := (m.poolC true [21, 41] [4] 0 0 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4270 := (m.poolC true [25, 37] [2] 1 0 (by decide))
  have Z4274 := (m.poolC true [25, 41] [2] 1 0 (by decide))
  have Z4275 := (m.poolC true [25, 41] [4] 0 0 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4287 := (m.poolC true [25, 47] [4] 0 0 (by decide))
  have Z4290 := (m.poolC true [25, 49] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4298 := (m.poolC true [25, 52] [2] 1 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4399 := (m.poolC true [28, 49] [4] 0 0 (by decide))
  have Z4407 := (m.poolC true [28, 52] [4] 0 0 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4516 := (m.poolC true [37, 41] [4] 0 1 (by decide))
  have Z4527 := (m.poolC true [37, 47] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4532 := (m.poolC true [37, 49] [4] 0 1 (by decide))
  have Z4539 := (m.poolC true [37, 52] [4] 0 0 (by decide))
  have Z4540 := (m.poolC true [37, 52] [4] 0 1 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4566 := (m.poolC true [41, 49] [2] 1 0 (by decide))
  have Z4567 := (m.poolC true [41, 49] [4] 0 0 (by decide))
  have Z4574 := (m.poolC true [41, 52] [2] 1 0 (by decide))
  have Z4575 := (m.poolC true [41, 52] [4] 0 0 (by decide))
  have Z4576 := (m.poolC true [41, 52] [4] 0 1 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4581 := (m.poolC true [41, 59] [2] 0 0 (by decide))
  have Z4582 := (m.poolC true [41, 59] [2] 1 0 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4594 := (m.poolC true [42, 47] [2] 1 0 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4606 := (m.poolC true [42, 52] [2] 1 0 (by decide))
  have Z4608 := (m.poolC true [42, 52] [4] 0 1 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4650 := (m.poolC true [47, 49] [2] 1 0 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4658 := (m.poolC true [47, 52] [2] 1 0 (by decide))
  have Z4659 := (m.poolC true [47, 52] [4] 0 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4666 := (m.poolC true [47, 59] [2] 1 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4682 := (m.poolC true [49, 55] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4694 := (m.poolC true [50, 52] [2] 1 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4702 := (m.poolC true [50, 59] [2] 1 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4710 := (m.poolC true [52, 55] [2] 1 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4714 := (m.poolC true [52, 59] [2] 1 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4733 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [11, 19, 42] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [11, 19, 49] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [11, 19, 50] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [11, 19, 52] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [11, 21, 42] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [11, 26, 42] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [11, 41, 42] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [11, 41, 50] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [11, 41, 52] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [11, 42, 47] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [11, 42, 50] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [11, 42, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [11, 47, 49] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [11, 47, 50] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [11, 47, 52] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [11, 49, 50] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [11, 49, 59] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [11, 50, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [11, 52, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [13, 19, 42] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [13, 19, 49] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [13, 19, 50] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [13, 19, 52] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [13, 21, 42] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [13, 21, 52] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [13, 25, 47] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [13, 25, 52] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [13, 26, 49] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z4970 := (m.poolC true [13, 28, 42] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [13, 28, 47] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [13, 28, 49] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [13, 28, 52] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [13, 37, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [13, 37, 52] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [13, 41, 52] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [13, 42, 52] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [13, 47, 52] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [13, 49, 50] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [13, 49, 52] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [13, 50, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [19, 21, 42] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [19, 21, 49] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [19, 25, 42] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [19, 25, 49] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [19, 25, 50] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [19, 25, 52] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [19, 26, 37] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [19, 26, 42] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [19, 26, 49] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [19, 26, 50] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [19, 26, 52] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5106 := (m.poolC true [19, 28, 42] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [19, 28, 52] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5139 := (m.poolC true [19, 37, 42] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5143 := (m.poolC true [19, 37, 50] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [19, 37, 52] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [19, 41, 42] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [19, 41, 49] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [19, 41, 50] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [19, 41, 52] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [19, 42, 47] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [19, 42, 49] [] 0 0 (by decide))
  have Z5160 := (m.poolC true [19, 42, 50] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [19, 42, 52] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [19, 42, 55] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [19, 42, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [19, 47, 49] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [19, 47, 52] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [19, 49, 52] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [19, 49, 59] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [19, 50, 52] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [19, 50, 55] [] 0 0 (by decide))
  have Z5185 := (m.poolC true [19, 50, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [19, 52, 55] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [19, 52, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [21, 25, 49] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [21, 25, 52] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5228 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [21, 37, 52] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [21, 41, 50] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [21, 41, 52] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [25, 28, 49] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [25, 28, 52] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [25, 37, 49] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [25, 37, 50] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [25, 37, 52] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [25, 41, 52] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [25, 47, 49] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [25, 47, 50] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [25, 47, 52] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [25, 49, 50] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [25, 49, 52] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [25, 50, 52] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [25, 50, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [26, 37, 42] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [26, 41, 42] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [26, 41, 49] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [28, 41, 49] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [28, 41, 52] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [28, 47, 50] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [28, 47, 52] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [28, 50, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [37, 41, 49] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [37, 41, 50] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [37, 41, 52] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [37, 47, 52] [] 0 0 (by decide))
  have Z5736 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [37, 49, 52] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [37, 50, 52] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [37, 50, 59] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [41, 42, 52] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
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
  have Z5781 := (m.poolC true [41, 50, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [42, 47, 52] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [47, 49, 52] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [47, 50, 59] [] 0 0 (by decide))
  have Z5848 := (m.poolC true [47, 52, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [49, 50, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 15] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [57] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 30] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 36] [57] 1 0 (by decide))
  have Z6010 := (m.poolC false [3, 39] [57] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 43] [57] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 46] [57] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 54] [57] 1 0 (by decide))
  have Z6029 := (m.poolC false [5, 9] [57] 0 0 (by decide))
  have Z6030 := (m.poolC false [5, 9] [57] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 12] [57] 1 0 (by decide))
  have Z6041 := (m.poolC false [5, 15] [57] 0 0 (by decide))
  have Z6042 := (m.poolC false [5, 15] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [57] 1 0 (by decide))
  have Z6057 := (m.poolC false [5, 23] [57] 0 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6065 := (m.poolC false [5, 30] [57] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 33] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 36] [57] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 39] [57] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 43] [57] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 46] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6106 := (m.poolC false [9, 12] [57] 1 0 (by decide))
  have Z6110 := (m.poolC false [9, 15] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6122 := (m.poolC false [9, 20] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6138 := (m.poolC false [9, 33] [57] 1 0 (by decide))
  have Z6142 := (m.poolC false [9, 34] [57] 1 0 (by decide))
  have Z6146 := (m.poolC false [9, 36] [57] 1 0 (by decide))
  have Z6150 := (m.poolC false [9, 39] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6174 := (m.poolC false [10, 15] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6186 := (m.poolC false [10, 20] [57] 1 0 (by decide))
  have Z6198 := (m.poolC false [10, 30] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6234 := (m.poolC false [12, 15] [57] 1 0 (by decide))
  have Z6238 := (m.poolC false [12, 17] [57] 1 0 (by decide))
  have Z6246 := (m.poolC false [12, 20] [57] 1 0 (by decide))
  have Z6274 := (m.poolC false [12, 39] [57] 1 0 (by decide))
  have Z6278 := (m.poolC false [12, 43] [57] 1 0 (by decide))
  have Z6294 := (m.poolC false [15, 17] [57] 1 0 (by decide))
  have Z6298 := (m.poolC false [15, 18] [57] 1 0 (by decide))
  have Z6302 := (m.poolC false [15, 20] [57] 1 0 (by decide))
  have Z6314 := (m.poolC false [15, 30] [57] 1 0 (by decide))
  have Z6318 := (m.poolC false [15, 33] [57] 1 0 (by decide))
  have Z6330 := (m.poolC false [15, 39] [57] 1 0 (by decide))
  have Z6334 := (m.poolC false [15, 43] [57] 1 0 (by decide))
  have Z6338 := (m.poolC false [15, 46] [57] 1 0 (by decide))
  have Z6346 := (m.poolC false [15, 54] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6354 := (m.poolC false [17, 20] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6390 := (m.poolC false [17, 46] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6462 := (m.poolC false [20, 33] [57] 1 0 (by decide))
  have Z6470 := (m.poolC false [20, 36] [57] 1 0 (by decide))
  have Z6474 := (m.poolC false [20, 39] [57] 1 0 (by decide))
  have Z6478 := (m.poolC false [20, 43] [57] 1 0 (by decide))
  have Z6497 := (m.poolC false [23, 30] [57] 0 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6529 := (m.poolC false [23, 54] [57] 0 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6586 := (m.poolC false [30, 43] [57] 1 0 (by decide))
  have Z6590 := (m.poolC false [30, 46] [57] 1 0 (by decide))
  have Z6606 := (m.poolC false [33, 36] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6614 := (m.poolC false [33, 43] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6638 := (m.poolC false [34, 43] [57] 1 0 (by decide))
  have Z6654 := (m.poolC false [36, 39] [57] 1 0 (by decide))
  have Z6658 := (m.poolC false [36, 43] [57] 1 0 (by decide))
  have Z6662 := (m.poolC false [36, 46] [57] 1 0 (by decide))
  have Z6670 := (m.poolC false [36, 54] [57] 1 0 (by decide))
  have Z6674 := (m.poolC false [39, 43] [57] 1 0 (by decide))
  have Z6678 := (m.poolC false [39, 46] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6690 := (m.poolC false [43, 46] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6749 := (m.poolC false [3, 10, 15] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 12, 20] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 20, 36] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 10, 15] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 10, 34] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 10, 54] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 12, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 12, 39] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 15, 36] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 15, 46] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 18, 36] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 30, 43] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 34, 54] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 36, 46] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 39, 43] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 39, 46] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 43, 54] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [9, 10, 15] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [9, 20, 36] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [9, 30, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [9, 43, 54] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [9, 46, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [10, 12, 15] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [10, 12, 23] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [10, 12, 39] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [10, 12, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [10, 15, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [10, 15, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [10, 15, 43] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [10, 15, 46] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [10, 15, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [10, 20, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [10, 20, 54] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [10, 23, 36] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7245 := (m.poolC false [10, 23, 46] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [10, 23, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [10, 34, 36] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7274 := (m.poolC false [10, 34, 43] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [10, 36, 43] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [10, 39, 43] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [10, 39, 46] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [10, 43, 54] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [10, 46, 54] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [12, 15, 23] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [12, 15, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [12, 15, 39] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [12, 15, 46] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [12, 15, 54] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [12, 18, 36] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [12, 20, 34] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [12, 20, 43] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [12, 20, 46] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [12, 20, 54] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [12, 23, 39] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [12, 23, 43] [] 0 0 (by decide))
  have Z7362 := (m.poolC false [12, 30, 33] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [12, 30, 39] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [12, 33, 39] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [12, 33, 54] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [12, 34, 36] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [12, 34, 39] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [12, 34, 46] [] 0 0 (by decide))
  have Z7382 := (m.poolC false [12, 34, 54] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [12, 36, 39] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [12, 39, 43] [] 0 0 (by decide))
  have Z7389 := (m.poolC false [12, 39, 46] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7392 := (m.poolC false [12, 43, 46] [] 0 0 (by decide))
  have Z7394 := (m.poolC false [12, 43, 54] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [15, 17, 36] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [15, 18, 36] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [15, 18, 46] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [15, 20, 36] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [15, 20, 46] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [15, 23, 43] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [15, 23, 46] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [15, 30, 43] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [15, 30, 46] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [15, 33, 36] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [15, 33, 43] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [15, 36, 39] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [15, 36, 54] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [15, 39, 43] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [15, 39, 46] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [15, 43, 46] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [15, 43, 54] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [15, 46, 54] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [17, 20, 46] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [18, 23, 36] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [18, 43, 46] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [20, 33, 46] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [20, 34, 43] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [20, 34, 54] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [20, 36, 39] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [20, 36, 43] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [20, 36, 46] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [20, 39, 43] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [20, 39, 46] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [20, 43, 54] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [23, 33, 43] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7715 := (m.poolC false [23, 34, 46] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [23, 43, 46] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [23, 43, 54] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [30, 33, 54] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [30, 34, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [33, 36, 43] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [33, 39, 43] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [33, 43, 46] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [33, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [34, 43, 46] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [34, 43, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [36, 39, 43] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [36, 39, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [36, 43, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [39, 43, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [39, 46, 54] [] 0 0 (by decide))
  intro h28 h32 h54 h63 h64 h84 h94 h96 h100 h109 h110 h116 h124 h127
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u54 := negOk (f:=f) (i:=54) (fun eq => h54 ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u92 := (R u28 Z1394 28)
  have u36 := (R u100 Z1818 100)
  have u45 := (R u109 Z2295 109)
  have u52 := (R u116 Z2666 116)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u63 (R u62 (R u57 Z3125 57) 62) 63)
  have u125 := (R u126 (R u121 (R u109 Z3156 109) 121) 126)
  have good : Claims4 f s43905 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),(R (R Z3069 u124 124) u127 127),Z7340,(R u1 Z4 1)⟩,⟨Z655,(R Z4127 u84 84),Z655,Z655⟩,⟨(R u32 (R u28 Z1400 28) 32),(R Z5097 u84 84),(R u32 (R u28 Z1400 28) 32),(R u32 (R u28 Z1400 28) 32)⟩,⟨Z2222,Z6065,Z2222,Z2222⟩⟩,⟨⟨(R Z188 u84 84),Z3456,Z7582,(R Z188 u84 84)⟩,⟨(R u65 Z845 65),Z4562,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1659,Z5271,Z1659,Z1659⟩,⟨Z2432,Z6529,Z2432,Z2432⟩⟩,⟨⟨(R u7 Z341 7),Z3694,Z7836,(R u7 Z341 7)⟩,⟨Z1051,Z4775,Z1051,Z1051⟩,⟨(R u100 Z1857 100),Z5425,(R u100 Z1857 100),(R u100 Z1857 100)⟩,⟨(R u116 Z2646 116),Z6916,(R u116 Z2646 116),(R u116 Z2646 116)⟩⟩,⟨⟨Z506,Z3874,Z506,Z506⟩,⟨(R u32 Z1197 32),(R Z4950 u124 124),(R u32 Z1197 32),(R u32 Z1197 32)⟩,⟨(R u71 Z2023 71),Z5770,(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R Z2876 u127 127),Z7169,(R Z2876 u127 127),(R Z2876 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),(R (R (R Z3315 u96 96) u124 124) u127 127),Z7389,(R u65 Z24 65)⟩,⟨Z705,(R (R Z4183 u84 84) u124 124),Z705,Z705⟩,⟨Z1458,(R Z5150 u84 84),Z1458,Z1458⟩,⟨Z2242,Z6134,Z2242,Z2242⟩⟩,⟨⟨Z285,Z3519,Z7672,Z285⟩,⟨Z895,Z4608,Z895,Z895⟩,⟨Z1712,Z5320,Z1712,Z1712⟩,⟨Z2485,Z6690,Z2485,Z2485⟩⟩,⟨⟨(R u1 Z389 1),Z3756,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1078,Z4864,Z1078,Z1078⟩,⟨Z1903,(R Z5479 u124 124),Z1903,Z1903⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u124 124),Z6945,(R (R u116 (R Z2714 u84 84) 116) u124 124),(R (R u116 (R Z2714 u84 84) 116) u124 124)⟩⟩,⟨⟨Z547,Z3935,Z547,Z547⟩,⟨(R u57 Z1248 57),(R Z4977 u124 124),(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨(R u100 Z2069 100),Z5803,(R u100 Z2069 100),(R u100 Z2069 100)⟩,⟨Z2920,Z7233,Z2920,Z2920⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,Z7443,(R u1 Z40 1)⟩,⟨(R u71 Z745 71),Z4275,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u62 (R u32 Z1504 32) 62),(R (R Z5181 u84 84) u124 124),(R u62 (R u32 Z1504 32) 62),(R u62 (R u32 Z1504 32) 62)⟩,⟨Z2272,Z6246,Z2272,Z2272⟩⟩,⟨⟨(R u7 Z305 7),Z3570,Z7717,(R u7 Z305 7)⟩,⟨Z935,Z4694,Z935,Z935⟩,⟨(R u100 Z1754 100),Z5369,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨(R u121 Z2535 121),Z6812,(R u121 Z2535 121),(R u121 Z2535 121)⟩⟩,⟨⟨Z452,Z3789,Z452,Z452⟩,⟨Z1121,(R Z4904 u84 84),Z1121,Z1121⟩,⟨(R Z1949 u54 54),Z5567,(R Z1949 u54 54),(R Z1949 u54 54)⟩,⟨(R Z2769 u125 125),Z7017,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u28 Z565 28),Z4014,(R u28 Z565 28),(R u28 Z565 28)⟩,⟨Z1313,Z5042,Z1313,Z1313⟩,⟨(R u121 Z2123 121),(R Z5858 u124 124),(R u121 Z2123 121),(R u121 Z2123 121)⟩,⟨(R u121 Z2951 121),Z7265,(R u121 Z2951 121),(R u121 Z2951 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3417,Z7483,(R u7 (R u1 Z89 1) 7)⟩,⟨Z797,Z4344,Z797,Z797⟩,⟨Z1590,Z5205,Z1590,Z1590⟩,⟨(R (R (R u109 Z2346 109) u110 110) u125 125),Z6370,(R (R (R u109 Z2346 109) u110 110) u125 125),(R (R (R u109 Z2346 109) u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z325 71),Z3645,Z7802,(R u71 Z325 71)⟩,⟨Z973,Z4747,Z973,Z973⟩,⟨(R u100 Z1796 100),Z5399,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨Z2596,Z6889,Z2596,Z2596⟩⟩,⟨⟨Z478,Z3833,Z478,Z478⟩,⟨(R u7 Z1149 7),Z4927,(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u7 Z1987 7),Z5734,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u63 Z2827 63),Z7077,(R u63 Z2827 63),(R u63 Z2827 63)⟩⟩,⟨⟨(R Z598 u92 92),Z4080,(R Z598 u92 92),(R Z598 u92 92)⟩,⟨Z1381,(R Z5074 u84 84),Z1381,Z1381⟩,⟨(R Z2187 u110 110),Z6006,(R Z2187 u110 110),(R Z2187 u110 110)⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7296,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u62 Z3193 62),Z7349,(R u1 Z12 1)⟩,⟨Z675,(R Z4132 u84 84),Z675,Z675⟩,⟨(R u32 (R u28 Z1405 28) 32),(R Z5105 u84 84),(R u32 (R u28 Z1405 28) 32),(R u32 (R u28 Z1405 28) 32)⟩,⟨Z2228,Z6078,Z2228,Z2228⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),Z3472,Z7599,(R u7 (R u1 Z207 1) 7)⟩,⟨(R u65 Z853 65),Z4567,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨(R u1 Z1674 1),Z5280,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨(R Z2452 u127 127),Z6606,(R Z2452 u127 127),(R Z2452 u127 127)⟩⟩,⟨⟨(R u71 Z361 71),Z3710,Z7847,(R u71 Z361 71)⟩,⟨Z1058,Z4789,Z1058,Z1058⟩,⟨(R u116 (R u100 Z1861 100) 116),Z5457,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2651,Z6925,Z2651,Z2651⟩⟩,⟨⟨Z518,Z3878,Z518,Z518⟩,⟨Z1212,Z4957,Z1212,Z1212⟩,⟨Z2046,Z5775,Z2046,Z2046⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),Z7179,(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,Z7399,(R u65 Z28 65)⟩,⟨(R u7 Z714 7),Z4199,(R u7 Z714 7),(R u7 Z714 7)⟩,⟨(R Z1470 u61 61),(R Z5154 u84 84),(R Z1470 u61 61),(R Z1470 u61 61)⟩,⟨Z2248,Z6150,Z2248,Z2248⟩⟩,⟨⟨Z289,Z3527,Z7678,Z289⟩,⟨Z908,Z4651,Z908,Z908⟩,⟨(R Z1738 u36 36),Z5324,(R Z1738 u36 36),(R Z1738 u36 36)⟩,⟨Z2489,Z6731,Z2489,Z2489⟩⟩,⟨⟨(R u65 Z415 65),Z3761,(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1100 u54 54),Z4871,(R Z1100 u54 54),(R Z1100 u54 54)⟩,⟨(R u109 Z1914 109),(R Z5497 u124 124),(R u109 Z1914 109),(R u109 Z1914 109)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6965,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z552 28),Z3959,(R u28 Z552 28),(R u28 Z552 28)⟩,⟨(R u121 Z1271 121),Z5009,(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u100 Z2073 100),Z5808,(R u100 Z2073 100),(R u100 Z2073 100)⟩,⟨Z2924,Z7241,Z2924,Z2924⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3375,Z7462,(R u1 Z45 1)⟩,⟨(R u71 Z751 71),Z4290,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u62 (R u32 Z1513 32) 62),(R Z5187 u84 84),(R u62 (R u32 Z1513 32) 62),(R u62 (R u32 Z1513 32) 62)⟩,⟨(R u100 Z2279 100),Z6298,(R u100 Z2279 100),(R u100 Z2279 100)⟩⟩,⟨⟨(R u7 Z310 7),Z3596,Z7727,(R u7 Z310 7)⟩,⟨Z942,Z4710,Z942,Z942⟩,⟨Z1758,Z5376,Z1758,Z1758⟩,⟨(R u121 Z2544 121),Z6818,(R u121 Z2544 121),(R u121 Z2544 121)⟩⟩,⟨⟨Z459,Z3806,Z459,Z459⟩,⟨(R Z1127 u94 94),(R Z4910 u84 84),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z1957,(R Z5575 u124 124),Z1957,Z1957⟩,⟨(R u126 Z2803 126),Z7027,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨Z576,Z4028,Z576,Z576⟩,⟨(R Z1339 u94 94),(R Z5049 u124 124),(R Z1339 u94 94),(R Z1339 u94 94)⟩,⟨Z2138,(R Z5869 u124 124),Z2138,Z2138⟩,⟨(R u121 Z2956 121),Z7272,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3427,Z7496,(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z807 u96 96),Z4399,(R Z807 u96 96),(R Z807 u96 96)⟩,⟨(R (R Z1602 u96 96) u127 127),Z5215,(R (R Z1602 u96 96) u127 127),(R (R Z1602 u96 96) u127 127)⟩,⟨(R u62 Z2364 62),Z6386,(R u62 Z2364 62),(R u62 Z2364 62)⟩⟩,⟨⟨(R u71 Z329 71),Z3661,Z7811,(R u71 Z329 71)⟩,⟨(R u28 Z981 28),(R Z4753 u84 84),(R u28 Z981 28),(R u28 Z981 28)⟩,⟨Z1817,Z5404,Z1817,Z1817⟩,⟨Z2613,Z6894,Z2613,Z2613⟩⟩,⟨⟨Z482,Z3840,Z482,Z482⟩,⟨(R u71 Z1165 71),Z4934,(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u7 Z1995 7),Z5743,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u63 Z2839 63),Z7112,(R u63 Z2839 63),(R u63 Z2839 63)⟩⟩,⟨⟨(R Z625 u45 45),Z4094,(R Z625 u45 45),(R Z625 u45 45)⟩,⟨Z1387,(R Z5081 u84 84),Z1387,Z1387⟩,⟨Z2196,Z6026,Z2196,Z2196⟩,⟨(R u57 Z3020 57),Z7303,(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u126 Z3204 126),Z7372,(R u1 Z16 1)⟩,⟨Z679,(R Z4156 u84 84),Z679,Z679⟩,⟨(R u28 Z1409 28),(R (R Z5113 u84 84) u124 124),(R u28 Z1409 28),(R u28 Z1409 28)⟩,⟨Z2234,Z6098,Z2234,Z2234⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),Z3500,Z7636,(R u71 (R u65 Z233 65) 71)⟩,⟨Z864,Z4578,Z864,Z864⟩,⟨(R u65 Z1694 65),(R Z5296 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2461,Z6638,Z2461,Z2461⟩⟩,⟨⟨(R u71 Z365 71),Z3716,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨Z1067,Z4803,Z1067,Z1067⟩,⟨(R u100 Z1866 100),Z5466,(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨Z2657,Z6932,Z2657,Z2657⟩⟩,⟨⟨Z526,Z3882,Z526,Z526⟩,⟨(R Z1231 u84 84),(R Z4964 u124 124),(R Z1231 u84 84),(R Z1231 u84 84)⟩,⟨(R u100 Z2057 100),(R Z5781 u124 124),(R u100 Z2057 100),(R u100 Z2057 100)⟩,⟨(R u116 Z2905 116),Z7191,(R u116 Z2905 116),(R u116 Z2905 116)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3328,Z7420,(R u65 Z32 65)⟩,⟨(R u7 Z722 7),Z4231,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨Z1485,(R Z5160 u84 84),Z1485,Z1485⟩,⟨Z2255,Z6174,Z2255,Z2255⟩⟩,⟨⟨Z293,Z3534,Z7700,Z293⟩,⟨(R Z912 u84 84),(R Z4666 u124 124),(R Z912 u84 84),(R Z912 u84 84)⟩,⟨Z1743,Z5334,Z1743,Z1743⟩,⟨(R Z2502 u110 110),Z6757,(R Z2502 u110 110),(R Z2502 u110 110)⟩⟩,⟨⟨(R u65 Z424 65),Z3776,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1105,Z4884,Z1105,Z1105⟩,⟨Z1928,(R Z5540 u124 124),Z1928,Z1928⟩,⟨(R Z2745 u61 61),Z6977,(R Z2745 u61 61),(R Z2745 u61 61)⟩⟩,⟨⟨(R u28 Z556 28),(R Z3979 u84 84),(R u28 Z556 28),(R u28 Z556 28)⟩,⟨(R u121 Z1279 121),Z5016,(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2080,Z5838,Z2080,Z2080⟩,⟨(R u57 Z2937 57),Z7245,(R u57 Z2937 57),(R u57 Z2937 57)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3384,Z7467,(R u65 Z66 65)⟩,⟨Z771,Z4299,Z771,Z771⟩,⟨(R u62 Z1519 62),Z5194,(R u62 Z1519 62),(R u62 Z1519 62)⟩,⟨(R Z2291 u124 124),Z6330,(R Z2291 u124 124),(R Z2291 u124 124)⟩⟩,⟨⟨(R u7 Z316 7),Z3619,Z7778,(R u7 Z316 7)⟩,⟨Z961,(R Z4716 u124 124),Z961,Z961⟩,⟨(R Z1787 u36 36),(R Z5380 u124 124),(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u121 Z2551 121),Z6835,(R u121 Z2551 121),(R u121 Z2551 121)⟩⟩,⟨⟨Z464,Z3824,Z464,Z464⟩,⟨(R u7 Z1135 7),(R Z4915 u84 84),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z1972 u110 110),(R Z5582 u124 124),(R Z1972 u110 110),(R Z1972 u110 110)⟩,⟨(R u126 Z2812 126),Z7038,(R u126 Z2812 126),(R u126 Z2812 126)⟩⟩,⟨⟨Z583,(R Z4044 u124 124),Z583,Z583⟩,⟨(R u28 Z1343 28),(R Z5058 u84 84),(R u28 Z1343 28),(R u28 Z1343 28)⟩,⟨Z2157,Z5966,Z2157,Z2157⟩,⟨(R u121 Z2963 121),Z7278,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩⟩,⟨⟨⟨Z141,Z3443,Z7509,Z141⟩,⟨Z811,Z4516,Z811,Z811⟩,⟨(R u32 (R u28 Z1607 28) 32),Z5228,(R u32 (R u28 Z1607 28) 32),(R u32 (R u28 Z1607 28) 32)⟩,⟨Z2401,Z6430,Z2401,Z2401⟩⟩,⟨⟨(R u71 Z333 71),Z3671,Z7822,(R u71 Z333 71)⟩,⟨(R Z993 u52 52),(R Z4759 u84 84),(R Z993 u52 52),(R Z993 u52 52)⟩,⟨(R u100 Z1849 100),Z5409,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨Z2633,Z6898,Z2633,Z2633⟩⟩,⟨⟨Z486,Z3859,Z486,Z486⟩,⟨(R u71 Z1172 71),Z4941,(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u71 Z2010 71),Z5754,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨Z2854,Z7140,Z2854,Z2854⟩⟩,⟨⟨(R u109 Z632 109),Z4102,(R u109 Z632 109),(R u109 Z632 109)⟩,⟨(R Z1391 u92 92),(R Z5085 u84 84),(R Z1391 u92 92),(R Z1391 u92 92)⟩,⟨Z2207,Z6038,Z2207,Z2207⟩,⟨(R u63 (R u57 Z3030 57) 63),Z7314,(R u63 (R u57 Z3030 57) 63),(R u63 (R u57 Z3030 57) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R u63 (R Z3233 u61 61) 63) u64 64),Z7380,(R u65 Z20 65)⟩,⟨(R (R Z701 u94 94) u110 110),(R Z4172 u84 84),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨(R u32 (R u28 Z1413 28) 32),(R Z5143 u84 84),(R u32 (R u28 Z1413 28) 32),(R u32 (R u28 Z1413 28) 32)⟩,⟨Z2238,Z6114,Z2238,Z2238⟩⟩,⟨⟨Z269,Z3506,Z7664,Z269⟩,⟨Z882,(R Z4584 u124 124),Z882,Z882⟩,⟨(R u65 Z1701 65),(R Z5308 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨(R Z2475 u64 64),Z6670,(R Z2475 u64 64),(R Z2475 u64 64)⟩⟩,⟨⟨(R u71 Z369 71),Z3729,(R u71 Z369 71),(R u71 Z369 71)⟩,⟨Z1074,(R Z4857 u124 124),Z1074,Z1074⟩,⟨(R Z1897 u45 45),(R Z5471 u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨(R u116 Z2693 116),Z6938,(R u116 Z2693 116),(R u116 Z2693 116)⟩⟩,⟨⟨Z541,Z3886,Z541,Z541⟩,⟨Z1235,Z4972,Z1235,Z1235⟩,⟨(R u100 Z2062 100),Z5798,(R u100 Z2062 100),(R u100 Z2062 100)⟩,⟨Z2912,Z7198,Z2912,Z2912⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3351,Z7437,(R u1 Z36 1)⟩,⟨(R u71 Z736 71),(R Z4248 u124 124),(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R (R Z1496 u94 94) u125 125),(R Z5172 u84 84),(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨(R Z2267 u36 36),Z6214,(R Z2267 u36 36),(R Z2267 u36 36)⟩⟩,⟨⟨Z297,Z3551,Z7711,Z297⟩,⟨(R Z916 u84 84),Z4682,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1750 100),Z5363,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨Z2507,Z6800,Z2507,Z2507⟩⟩,⟨⟨(R u65 Z431 65),Z3783,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1112,(R Z4892 u124 124),Z1112,Z1112⟩,⟨Z1939,Z5547,Z1939,Z1939⟩,⟨Z2761,Z6986,Z2761,Z2761⟩⟩,⟨⟨(R u28 Z560 28),Z3990,(R u28 Z560 28),(R u28 Z560 28)⟩,⟨(R u28 Z1291 28),Z5025,(R u28 Z1291 28),(R u28 Z1291 28)⟩,⟨(R u121 (R u109 Z2115 109) 121),(R Z5845 u124 124),(R u121 (R u109 Z2115 109) 121),(R u121 (R u109 Z2115 109) 121)⟩,⟨(R u57 Z2945 57),Z7260,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3390,Z7478,(R u65 Z70 65)⟩,⟨Z785,(R Z4307 u124 124),Z785,Z785⟩,⟨(R u63 (R u32 Z1557 32) 63),Z5201,(R u63 (R u32 Z1557 32) 63),(R u63 (R u32 Z1557 32) 63)⟩,⟨(R u109 Z2339 109),Z6350,(R u109 Z2339 109),(R u109 Z2339 109)⟩⟩,⟨⟨(R u71 Z320 71),Z3635,Z7790,(R u71 Z320 71)⟩,⟨(R Z968 u84 84),Z4734,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨Z1791,Z5386,Z1791,Z1791⟩,⟨(R (R Z2582 u52 52) u54 54),Z6885,(R (R Z2582 u52 52) u54 54),(R (R Z2582 u52 52) u54 54)⟩⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,⟨(R u7 Z1143 7),Z4921,(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨Z1977,Z5712,Z1977,Z1977⟩,⟨(R u126 Z2818 126),Z7052,(R u126 Z2818 126),(R u126 Z2818 126)⟩⟩,⟨⟨Z594,Z4062,Z594,Z594⟩,⟨(R u28 Z1349 28),(R Z5066 u84 84),(R u28 Z1349 28),(R u28 Z1349 28)⟩,⟨Z2177,Z5982,Z2177,Z2177⟩,⟨(R u62 (R u57 Z2970 57) 62),Z7286,(R u62 (R u57 Z2970 57) 62),(R u62 (R u57 Z2970 57) 62)⟩⟩⟩,⟨⟨⟨(R Z165 u36 36),Z3449,Z7518,(R Z165 u36 36)⟩,⟨(R u1 Z821 1),Z4539,(R u1 Z821 1),(R u1 Z821 1)⟩,⟨(R u32 (R u28 Z1617 28) 32),Z5264,(R u32 (R u28 Z1617 28) 32),(R u32 (R u28 Z1617 28) 32)⟩,⟨(R Z2423 u45 45),Z6474,(R Z2423 u45 45),(R Z2423 u45 45)⟩⟩,⟨⟨(R u7 Z337 7),Z3689,Z7827,(R u7 Z337 7)⟩,⟨Z1044,(R Z4764 u84 84),Z1044,Z1044⟩,⟨(R u100 Z1853 100),(R Z5415 u124 124),(R u100 Z1853 100),(R u100 Z1853 100)⟩,⟨(R u116 Z2642 116),Z6909,(R u116 Z2642 116),(R u116 Z2642 116)⟩⟩,⟨⟨Z491,Z3863,Z491,Z491⟩,⟨Z1182,Z4946,Z1182,Z1182⟩,⟨(R u71 Z2018 71),Z5758,(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R Z2872 u127 127),Z7163,(R Z2872 u127 127),(R Z2872 u127 127)⟩⟩,⟨⟨Z646,Z4111,Z646,Z646⟩,⟨(R u28 Z1396 28),(R Z5092 u84 84),(R u28 Z1396 28),(R u28 Z1396 28)⟩,⟨Z2217,Z6050,Z2217,Z2217⟩,⟨(R u57 Z3034 57),Z7336,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u28 Z3081 28),Z7342,(R u1 Z5 1)⟩,⟨Z657,(R Z4128 u84 84),Z657,Z657⟩,⟨(R u32 (R u28 Z1401 28) 32),(R Z5098 u84 84),(R u32 (R u28 Z1401 28) 32),(R u32 (R u28 Z1401 28) 32)⟩,⟨Z2223,Z6066,Z2223,Z2223⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),Z3458,Z7584,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u65 Z847 65),Z4563,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨(R u1 Z1663 1),Z5272,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨Z2434,Z6582,Z2434,Z2434⟩⟩,⟨⟨(R u7 Z342 7),Z3696,Z7839,(R u7 Z342 7)⟩,⟨Z1053,(R Z4782 u124 124),Z1053,Z1053⟩,⟨(R u116 (R u100 Z1858 100) 116),(R Z5429 u124 124),(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u116 Z2647 116),Z6919,(R u116 Z2647 116),(R u116 Z2647 116)⟩⟩,⟨⟨Z514,Z3875,Z514,Z514⟩,⟨(R u32 Z1200 32),Z4952,(R u32 Z1200 32),(R u32 Z1200 32)⟩,⟨Z2024,Z5771,Z2024,Z2024⟩,⟨(R Z2877 u127 127),Z7171,(R Z2877 u127 127),(R Z2877 u127 127)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3317,Z7391,(R u65 Z25 65)⟩,⟨(R u7 Z707 7),(R (R Z4184 u84 84) u124 124),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1461,(R Z5151 u84 84),Z1461,Z1461⟩,⟨Z2243,Z6138,Z2243,Z2243⟩⟩,⟨⟨Z286,Z3521,Z7673,Z286⟩,⟨Z897,Z4610,Z897,Z897⟩,⟨Z1729,Z5321,Z1729,Z1729⟩,⟨Z2486,Z6698,Z2486,Z2486⟩⟩,⟨⟨(R u1 Z392 1),Z3757,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1079,Z4865,Z1079,Z1079⟩,⟨(R u109 Z1905 109),Z5488,(R u109 Z1905 109),(R u109 Z1905 109)⟩,⟨Z2719,Z6947,Z2719,Z2719⟩⟩,⟨⟨Z548,Z3939,Z548,Z548⟩,⟨(R u121 Z1265 121),Z5002,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2070,Z5804,Z2070,Z2070⟩,⟨(R u116 Z2921 116),Z7237,(R u116 Z2921 116),(R u116 Z2921 116)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3359,Z7456,(R u1 Z42 1)⟩,⟨(R u71 Z746 71),Z4278,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u62 Z1507 62),(R Z5183 u84 84),(R u62 Z1507 62),(R u62 Z1507 62)⟩,⟨(R u100 Z2273 100),Z6274,(R u100 Z2273 100),(R u100 Z2273 100)⟩⟩,⟨⟨(R u7 Z306 7),Z3589,Z7723,(R u7 Z306 7)⟩,⟨Z938,Z4698,Z938,Z938⟩,⟨Z1755,(R Z5371 u124 124),Z1755,Z1755⟩,⟨(R u121 Z2538 121),Z6813,(R u121 Z2538 121),(R u121 Z2538 121)⟩⟩,⟨⟨Z453,Z3801,Z453,Z453⟩,⟨(R Z1123 u94 94),(R Z4905 u84 84),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨Z1951,Z5568,Z1951,Z1951⟩,⟨(R Z2770 u125 125),Z7021,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u28 Z566 28),Z4022,(R u28 Z566 28),(R u28 Z566 28)⟩,⟨Z1322,Z5043,Z1322,Z1322⟩,⟨(R u121 Z2125 121),(R Z5860 u124 124),(R u121 Z2125 121),(R u121 Z2125 121)⟩,⟨(R u121 Z2952 121),Z7266,(R u121 Z2952 121),(R u121 Z2952 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3422,Z7485,(R u7 (R u1 Z99 1) 7)⟩,⟨Z799,(R Z4362 u124 124),Z799,Z799⟩,⟨Z1591,(R Z5206 u124 124),Z1591,Z1591⟩,⟨(R (R u109 Z2347 109) u125 125),Z6374,(R (R u109 Z2347 109) u125 125),(R (R u109 Z2347 109) u125 125)⟩⟩,⟨⟨(R u71 Z326 71),Z3647,Z7804,(R u71 Z326 71)⟩,⟨(R u28 Z975 28),(R Z4749 u124 124),(R u28 Z975 28),(R u28 Z975 28)⟩,⟨(R u100 Z1797 100),Z5400,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u116 Z2599 116),Z6890,(R u116 Z2599 116),(R u116 Z2599 116)⟩⟩,⟨⟨Z479,Z3835,Z479,Z479⟩,⟨(R u71 Z1158 71),Z4928,(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u7 Z1990 7),(R Z5736 u124 124),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u63 Z2830 63),Z7078,(R u63 Z2830 63),(R u63 Z2830 63)⟩⟩,⟨⟨Z599,Z4082,Z599,Z599⟩,⟨Z1384,(R Z5077 u84 84),Z1384,Z1384⟩,⟨(R Z2188 u110 110),Z6010,(R Z2188 u110 110),(R Z2188 u110 110)⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7298,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),(R (R u62 (R (R Z3194 u54 54) u61 61) 62) u64 64),Z7362,(R u1 Z13 1)⟩,⟨Z676,(R Z4148 u84 84),Z676,Z676⟩,⟨(R u32 (R u28 Z1406 28) 32),(R Z5106 u84 84),(R u32 (R u28 Z1406 28) 32),(R u32 (R u28 Z1406 28) 32)⟩,⟨Z2230,Z6082,Z2230,Z2230⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),Z3489,Z7602,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u65 Z854 65),Z4574,(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R u1 Z1675 1),Z5281,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2454,Z6610,Z2454,Z2454⟩⟩,⟨⟨(R u71 Z362 71),Z3712,(R u71 Z362 71),(R u71 Z362 71)⟩,⟨Z1060,Z4790,Z1060,Z1060⟩,⟨(R u100 Z1862 100),Z5458,(R u100 Z1862 100),(R u100 Z1862 100)⟩,⟨Z2652,Z6926,Z2652,Z2652⟩⟩,⟨⟨Z519,Z3879,Z519,Z519⟩,⟨Z1224,Z4959,Z1224,Z1224⟩,⟨(R Z2052 u36 36),Z5776,(R Z2052 u36 36),(R Z2052 u36 36)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),Z7183,(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,Z7400,(R u65 Z29 65)⟩,⟨(R u7 Z716 7),Z4211,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨(R Z1471 u61 61),(R (R Z5155 u84 84) u124 124),(R Z1471 u61 61),(R Z1471 u61 61)⟩,⟨Z2249,Z6154,Z2249,Z2249⟩⟩,⟨⟨Z290,Z3528,Z7679,Z290⟩,⟨Z909,Z4658,Z909,Z909⟩,⟨(R u100 Z1739 100),(R Z5325 u124 124),(R u100 Z1739 100),(R u100 Z1739 100)⟩,⟨Z2490,Z6733,Z2490,Z2490⟩⟩,⟨⟨(R u65 Z418 65),Z3762,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R Z1101 u54 54),Z4873,(R Z1101 u54 54),(R Z1101 u54 54)⟩,⟨Z1920,(R Z5501 u124 124),Z1920,Z1920⟩,⟨(R (R Z2741 u54 54) u61 61),Z6974,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩⟩,⟨⟨Z553,(R Z3967 u124 124),Z553,Z553⟩,⟨(R u121 Z1274 121),(R Z5010 u124 124),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨(R u100 Z2074 100),(R Z5809 u124 124),(R u100 Z2074 100),(R u100 Z2074 100)⟩,⟨Z2928,Z7242,Z2928,Z2928⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,Z7463,(R u65 Z62 65)⟩,⟨Z758,Z4291,Z758,Z758⟩,⟨(R u62 (R u32 Z1515 32) 62),(R (R Z5188 u84 84) u124 124),(R u62 (R u32 Z1515 32) 62),(R u62 (R u32 Z1515 32) 62)⟩,⟨Z2281,Z6302,Z2281,Z2281⟩⟩,⟨⟨(R u7 Z312 7),Z3613,Z7729,(R u7 Z312 7)⟩,⟨Z943,Z4711,Z943,Z943⟩,⟨Z1763,Z5377,Z1763,Z1763⟩,⟨(R u121 Z2547 121),Z6823,(R u121 Z2547 121),(R u121 Z2547 121)⟩⟩,⟨⟨Z460,Z3808,Z460,Z460⟩,⟨(R Z1128 u94 94),(R Z4911 u84 84),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z1960,Z5578,Z1960,Z1960⟩,⟨(R u126 Z2806 126),Z7028,(R u126 Z2806 126),(R u126 Z2806 126)⟩⟩,⟨⟨Z577,Z4035,Z577,Z577⟩,⟨(R (R Z1340 u92 92) u94 94),(R Z5052 u124 124),(R (R Z1340 u92 92) u94 94),(R (R Z1340 u92 92) u94 94)⟩,⟨Z2147,Z5954,Z2147,Z2147⟩,⟨(R u121 Z2957 121),Z7273,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3428,Z7504,(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z808 u96 96),Z4407,(R Z808 u96 96),(R Z808 u96 96)⟩,⟨(R (R Z1603 u96 96) u127 127),Z5218,(R (R Z1603 u96 96) u127 127),(R (R Z1603 u96 96) u127 127)⟩,⟨(R u62 Z2365 62),Z6390,(R u62 Z2365 62),(R u62 Z2365 62)⟩⟩,⟨⟨(R u71 Z330 71),Z3663,Z7812,(R u71 Z330 71)⟩,⟨Z982,(R Z4754 u84 84),Z982,Z982⟩,⟨(R u100 Z1846 100),Z5405,(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨Z2625,Z6895,Z2625,Z2625⟩⟩,⟨⟨Z483,Z3841,Z483,Z483⟩,⟨(R u71 Z1167 71),(R Z4935 u124 124),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u7 Z1996 7),(R Z5745 u124 124),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u63 Z2840 63),Z7119,(R u63 Z2840 63),(R u63 Z2840 63)⟩⟩,⟨⟨Z628,Z4096,Z628,Z628⟩,⟨(R Z1388 u92 92),(R Z5082 u84 84),(R Z1388 u92 92),(R Z1388 u92 92)⟩,⟨Z2198,Z6029,Z2198,Z2198⟩,⟨(R u57 Z3021 57),Z7304,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u126 (R (R (R Z3210 u94 94) u110 110) u125 125) 126),Z7376,(R u1 Z17 1)⟩,⟨Z680,(R Z4167 u84 84),Z680,Z680⟩,⟨(R u28 Z1410 28),(R Z5138 u84 84),(R u28 Z1410 28),(R u28 Z1410 28)⟩,⟨Z2235,Z6102,Z2235,Z2235⟩⟩,⟨⟨Z247,Z3501,Z7637,Z247⟩,⟨Z875,Z4579,Z875,Z875⟩,⟨(R u65 Z1695 65),Z5299,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2463,Z6654,Z2463,Z2463⟩⟩,⟨⟨(R u71 Z366 71),Z3718,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1070,Z4804,Z1070,Z1070⟩,⟨Z1871,Z5467,Z1871,Z1871⟩,⟨Z2658,Z6934,Z2658,Z2658⟩⟩,⟨⟨Z529,Z3883,Z529,Z529⟩,⟨(R Z1232 u96 96),Z4968,(R Z1232 u96 96),(R Z1232 u96 96)⟩,⟨Z2058,(R Z5784 u124 124),Z2058,Z2058⟩,⟨(R u116 Z2909 116),Z7193,(R u116 Z2909 116),(R u116 Z2909 116)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3333,Z7428,(R u65 Z33 65)⟩,⟨(R u7 Z723 7),Z4239,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨Z1487,(R Z5161 u84 84),Z1487,Z1487⟩,⟨Z2258,Z6178,Z2258,Z2258⟩⟩,⟨⟨Z294,Z3545,Z7701,Z294⟩,⟨(R Z913 u84 84),(R Z4667 u124 124),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨Z1744,Z5336,Z1744,Z1744⟩,⟨(R Z2503 u110 110),Z6767,(R Z2503 u110 110),(R Z2503 u110 110)⟩⟩,⟨⟨(R u65 Z427 65),Z3778,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1106,Z4885,Z1106,Z1106⟩,⟨Z1931,Z5544,Z1931,Z1931⟩,⟨Z2746,Z6979,Z2746,Z2746⟩⟩,⟨⟨Z557,Z3983,Z557,Z557⟩,⟨(R u121 Z1280 121),Z5017,(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2083,Z5839,Z2083,Z2083⟩,⟨(R u57 Z2939 57),Z7247,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3385,Z7469,(R u65 Z67 65)⟩,⟨(R u32 Z774 32),Z4302,(R u32 Z774 32),(R u32 Z774 32)⟩,⟨(R u62 Z1520 62),Z5197,(R u62 Z1520 62),(R u62 Z1520 62)⟩,⟨(R u109 Z2332 109),Z6334,(R u109 Z2332 109),(R u109 Z2332 109)⟩⟩,⟨⟨(R u7 Z317 7),Z3620,Z7779,(R u7 Z317 7)⟩,⟨(R Z964 u84 84),(R Z4722 u124 124),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1788 u36 36),Z5383,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨Z2556,Z6838,Z2556,Z2556⟩⟩,⟨⟨Z467,Z3825,Z467,Z467⟩,⟨(R u7 Z1137 7),(R Z4916 u84 84),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R Z1974 u110 110),(R Z5584 u124 124),(R Z1974 u110 110),(R Z1974 u110 110)⟩,⟨(R u126 Z2813 126),Z7042,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z585,Z4055,Z585,Z585⟩,⟨(R u28 Z1344 28),(R Z5062 u84 84),(R u28 Z1344 28),(R u28 Z1344 28)⟩,⟨Z2159,Z5970,Z2159,Z2159⟩,⟨(R (R u121 Z2964 121) u125 125),Z7279,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩⟩,⟨⟨⟨Z162,Z3445,Z7513,Z162⟩,⟨(R u1 Z814 1),Z4527,(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u32 (R u28 Z1611 28) 32),(R Z5233 u124 124),(R u32 (R u28 Z1611 28) 32),(R u32 (R u28 Z1611 28) 32)⟩,⟨(R u63 Z2407 63),Z6434,(R u63 Z2407 63),(R u63 Z2407 63)⟩⟩,⟨⟨Z334,Z3675,Z7823,Z334⟩,⟨Z1023,(R Z4761 u84 84),Z1023,Z1023⟩,⟨(R u116 (R u100 Z1850 100) 116),(R Z5410 u124 124),(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R Z2634 u52 52),Z6900,(R Z2634 u52 52),(R Z2634 u52 52)⟩⟩,⟨⟨Z487,Z3860,Z487,Z487⟩,⟨(R u71 Z1174 71),Z4942,(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u71 Z2012 71),Z5755,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨Z2855,Z7144,Z2855,Z2855⟩⟩,⟨⟨(R u109 Z635 109),Z4106,(R u109 Z635 109),(R u109 Z635 109)⟩,⟨(R Z1392 u92 92),(R (R Z5086 u84 84) u124 124),(R Z1392 u92 92),(R Z1392 u92 92)⟩,⟨Z2210,Z6041,Z2210,Z2210⟩,⟨(R u63 (R u57 Z3031 57) 63),Z7326,(R u63 (R u57 Z3031 57) 63),(R u63 (R u57 Z3031 57) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R u63 (R Z3234 u61 61) 63) u64 64),Z7382,(R u65 Z21 65)⟩,⟨(R (R Z702 u94 94) u110 110),(R Z4176 u84 84),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨(R u28 Z1414 28),(R Z5144 u84 84),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨Z2239,Z6118,Z2239,Z2239⟩⟩,⟨⟨Z270,Z3508,Z7666,Z270⟩,⟨Z884,Z4594,Z884,Z884⟩,⟨(R u65 Z1703 65),(R Z5310 u124 124),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨(R Z2477 u64 64),Z6674,(R Z2477 u64 64),(R Z2477 u64 64)⟩⟩,⟨⟨(R u71 Z370 71),Z3732,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1075,Z4859,Z1075,Z1075⟩,⟨(R u109 Z1899 109),Z5474,(R u109 Z1899 109),(R u109 Z1899 109)⟩,⟨(R u116 (R u100 Z2695 100) 116),Z6940,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩⟩,⟨⟨Z544,Z3899,Z544,Z544⟩,⟨(R u57 Z1239 57),Z4973,(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2064,Z5799,Z2064,Z2064⟩,⟨Z2914,Z7199,Z2914,Z2914⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3352,Z7439,(R u1 Z37 1)⟩,⟨(R u71 Z739 71),Z4254,(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R (R Z1497 u94 94) u125 125),(R Z5174 u84 84),(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨(R Z2268 u36 36),Z6218,(R Z2268 u36 36),(R Z2268 u36 36)⟩⟩,⟨⟨Z298,Z3563,Z7713,Z298⟩,⟨Z917,Z4683,Z917,Z917⟩,⟨(R u100 Z1751 100),Z5366,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u57 Z2509 57),Z6801,(R u57 Z2509 57),(R u57 Z2509 57)⟩⟩,⟨⟨Z436,Z3784,Z436,Z436⟩,⟨Z1114,(R Z4896 u124 124),Z1114,Z1114⟩,⟨Z1942,Z5548,Z1942,Z1942⟩,⟨Z2764,Z7001,Z2764,Z2764⟩⟩,⟨⟨Z561,Z4008,Z561,Z561⟩,⟨(R u28 Z1299 28),(R Z5027 u124 124),(R u28 Z1299 28),(R u28 Z1299 28)⟩,⟨(R u121 Z2117 121),(R Z5848 u124 124),(R u121 Z2117 121),(R u121 Z2117 121)⟩,⟨(R u57 Z2946 57),Z7261,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,Z7479,(R u65 Z71 65)⟩,⟨Z788,(R Z4308 u124 124),Z788,Z788⟩,⟨(R u63 (R u32 Z1560 32) 63),Z5202,(R u63 (R u32 Z1560 32) 63),(R u63 (R u32 Z1560 32) 63)⟩,⟨(R (R (R u109 Z2342 109) u110 110) u125 125),Z6354,(R (R (R u109 Z2342 109) u110 110) u125 125),(R (R (R u109 Z2342 109) u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z321 71),Z3637,Z7791,(R u71 Z321 71)⟩,⟨Z969,Z4735,Z969,Z969⟩,⟨(R u100 Z1792 100),(R Z5388 u124 124),(R u100 Z1792 100),(R u100 Z1792 100)⟩,⟨(R Z2585 u54 54),Z6886,(R Z2585 u54 54),(R Z2585 u54 54)⟩⟩,⟨⟨Z473,Z3829,Z473,Z473⟩,⟨(R u7 Z1145 7),Z4922,(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u7 Z1981 7),Z5713,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨Z2821,Z7059,Z2821,Z2821⟩⟩,⟨⟨(R Z595 u92 92),Z4064,(R Z595 u92 92),(R Z595 u92 92)⟩,⟨(R u28 Z1351 28),(R Z5067 u84 84),(R u28 Z1351 28),(R u28 Z1351 28)⟩,⟨(R Z2183 u110 110),Z5994,(R Z2183 u110 110),(R Z2183 u110 110)⟩,⟨(R u62 (R u57 Z2971 57) 62),Z7287,(R u62 (R u57 Z2971 57) 62),(R u62 (R u57 Z2971 57) 62)⟩⟩⟩,⟨⟨⟨(R Z166 u36 36),Z3451,Z7533,(R Z166 u36 36)⟩,⟨(R u1 Z823 1),Z4540,(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u32 (R u28 Z1618 28) 32),(R Z5266 u124 124),(R u32 (R u28 Z1618 28) 32),(R u32 (R u28 Z1618 28) 32)⟩,⟨(R u109 Z2428 109),Z6478,(R u109 Z2428 109),(R u109 Z2428 109)⟩⟩,⟨⟨(R u7 Z338 7),Z3690,Z7829,(R u7 Z338 7)⟩,⟨Z1046,(R Z4765 u84 84),Z1046,Z1046⟩,⟨(R u116 (R u100 Z1854 100) 116),Z5420,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u116 Z2643 116),Z6910,(R u116 Z2643 116),(R u116 Z2643 116)⟩⟩,⟨⟨Z493,Z3866,Z493,Z493⟩,⟨(R u32 Z1193 32),Z4947,(R u32 Z1193 32),(R u32 Z1193 32)⟩,⟨(R u71 Z2019 71),(R Z5759 u124 124),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R Z2873 u127 127),Z7164,(R Z2873 u127 127),(R Z2873 u127 127)⟩⟩,⟨⟨Z652,(R Z4114 u124 124),Z652,Z652⟩,⟨(R u28 Z1397 28),(R Z5093 u84 84),(R u28 Z1397 28),(R u28 Z1397 28)⟩,⟨Z2219,Z6054,Z2219,Z2219⟩,⟨(R u121 Z3058 121),Z7337,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R (R Z3092 u52 52) u64 64),Z7346,(R u1 Z6 1)⟩,⟨Z663,(R Z4130 u84 84),Z663,Z663⟩,⟨(R u28 Z1402 28),(R Z5099 u84 84),(R u28 Z1402 28),(R u28 Z1402 28)⟩,⟨Z2224,Z6070,Z2224,Z2224⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),Z3470,Z7587,(R u7 (R u1 Z205 1) 7)⟩,⟨(R u65 Z849 65),Z4564,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R u1 Z1666 1),Z5273,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨(R u109 Z2438 109),Z6586,(R u109 Z2438 109),(R u109 Z2438 109)⟩⟩,⟨⟨(R u7 Z343 7),Z3707,Z7843,(R u7 Z343 7)⟩,⟨Z1054,Z4784,Z1054,Z1054⟩,⟨(R u100 Z1859 100),Z5454,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u116 Z2648 116),Z6920,(R u116 Z2648 116),(R u116 Z2648 116)⟩⟩,⟨⟨Z515,Z3876,Z515,Z515⟩,⟨(R u32 Z1202 32),Z4955,(R u32 Z1202 32),(R u32 Z1202 32)⟩,⟨Z2030,(R Z5772 u124 124),Z2030,Z2030⟩,⟨Z2878,Z7173,Z2878,Z2878⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3318,Z7392,(R u65 Z26 65)⟩,⟨(R u7 Z710 7),Z4189,(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1464,(R Z5152 u84 84),Z1464,Z1464⟩,⟨Z2245,Z6142,Z2245,Z2245⟩⟩,⟨⟨Z287,Z3522,Z7674,Z287⟩,⟨Z899,(R Z4614 u124 124),Z899,Z899⟩,⟨(R Z1735 u36 36),Z5322,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨Z2487,Z6713,Z2487,Z2487⟩⟩,⟨⟨(R u1 Z398 1),Z3759,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1082,(R Z4866 u124 124),Z1082,Z1082⟩,⟨(R u109 Z1908 109),(R Z5492 u124 124),(R u109 Z1908 109),(R u109 Z1908 109)⟩,⟨Z2735,Z6950,Z2735,Z2735⟩⟩,⟨⟨(R u28 Z549 28),Z3947,(R u28 Z549 28),(R u28 Z549 28)⟩,⟨(R u121 Z1268 121),Z5005,(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2071,(R Z5805 u124 124),Z2071,Z2071⟩,⟨(R u116 Z2922 116),Z7239,(R u116 Z2922 116),(R u116 Z2922 116)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3372,Z7457,(R u1 Z43 1)⟩,⟨(R u71 Z748 71),Z4286,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u62 Z1509 62),(R Z5184 u84 84),(R u62 Z1509 62),(R u62 Z1509 62)⟩,⟨Z2275,Z6278,Z2275,Z2275⟩⟩,⟨⟨(R u7 Z308 7),Z3591,Z7724,(R u7 Z308 7)⟩,⟨Z940,(R Z4702 u124 124),Z940,Z940⟩,⟨Z1756,Z5373,Z1756,Z1756⟩,⟨(R u121 Z2541 121),Z6814,(R u121 Z2541 121),(R u121 Z2541 121)⟩⟩,⟨⟨Z456,Z3803,Z456,Z456⟩,⟨(R Z1124 u94 94),(R Z4906 u84 84),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨Z1953,(R Z5570 u124 124),Z1953,Z1953⟩,⟨(R Z2771 u125 125),Z7023,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨Z573,Z4023,Z573,Z573⟩,⟨(R (R Z1336 u92 92) u94 94),Z5044,(R (R Z1336 u92 92) u94 94),(R (R Z1336 u92 92) u94 94)⟩,⟨(R u121 (R u109 Z2126 109) 121),(R Z5864 u124 124),(R u121 (R u109 Z2126 109) 121),(R u121 (R u109 Z2126 109) 121)⟩,⟨(R u121 Z2953 121),Z7267,(R u121 Z2953 121),(R u121 Z2953 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3424,Z7487,(R u7 (R u1 Z100 1) 7)⟩,⟨Z802,(R Z4364 u124 124),Z802,Z802⟩,⟨(R Z1600 u96 96),Z5208,(R Z1600 u96 96),(R Z1600 u96 96)⟩,⟨(R u62 Z2360 62),Z6378,(R u62 Z2360 62),(R u62 Z2360 62)⟩⟩,⟨⟨(R u71 Z327 71),Z3649,Z7808,(R u71 Z327 71)⟩,⟨Z976,(R Z4751 u84 84),Z976,Z976⟩,⟨(R u100 Z1799 100),(R Z5401 u124 124),(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R u116 Z2602 116),Z6892,(R u116 Z2602 116),(R u116 Z2602 116)⟩⟩,⟨⟨Z480,Z3837,Z480,Z480⟩,⟨(R u71 Z1161 71),Z4931,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u7 Z1992 7),Z5739,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u63 Z2836 63),Z7079,(R u63 Z2836 63),(R u63 Z2836 63)⟩⟩,⟨⟨Z620,Z4084,Z620,Z620⟩,⟨Z1385,(R Z5078 u84 84),Z1385,Z1385⟩,⟨Z2189,Z6014,Z2189,Z2189⟩,⟨Z3018,Z7300,Z3018,Z3018⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u126 Z3200 126),Z7365,(R u1 Z14 1)⟩,⟨Z677,(R Z4150 u84 84),Z677,Z677⟩,⟨(R u32 (R u28 Z1407 28) 32),(R Z5108 u84 84),(R u32 (R u28 Z1407 28) 32),(R u32 (R u28 Z1407 28) 32)⟩,⟨Z2232,Z6086,Z2232,Z2232⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),Z3493,Z7627,(R u71 (R u65 Z231 65) 71)⟩,⟨(R u65 Z856 65),Z4575,(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R u65 Z1689 65),Z5282,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2456,Z6614,Z2456,Z2456⟩⟩,⟨⟨(R u71 Z363 71),Z3713,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1062,Z4795,Z1062,Z1062⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z5462 u124 124),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2655,Z6927,Z2655,Z2655⟩⟩,⟨⟨Z522,Z3880,Z522,Z522⟩,⟨(R (R Z1229 u84 84) u96 96),Z4960,(R (R Z1229 u84 84) u96 96),(R (R Z1229 u84 84) u96 96)⟩,⟨(R Z2053 u36 36),(R Z5777 u124 124),(R Z2053 u36 36),(R Z2053 u36 36)⟩,⟨(R (R Z2902 u54 54) u64 64),Z7187,(R (R Z2902 u54 54) u64 64),(R (R Z2902 u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3323,Z7405,(R u65 Z30 65)⟩,⟨(R u7 Z719 7),Z4215,(R u7 Z719 7),(R u7 Z719 7)⟩,⟨(R Z1472 u61 61),(R Z5158 u84 84),(R Z1472 u61 61),(R Z1472 u61 61)⟩,⟨Z2252,Z6158,Z2252,Z2252⟩⟩,⟨⟨Z291,Z3531,Z7684,Z291⟩,⟨Z910,Z4659,Z910,Z910⟩,⟨(R u100 Z1740 100),Z5330,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨Z2500,Z6749,Z2500,Z2500⟩⟩,⟨⟨(R u65 Z421 65),Z3763,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨(R Z1102 u54 54),(R Z4874 u124 124),(R Z1102 u54 54),(R Z1102 u54 54)⟩,⟨Z1924,(R Z5504 u124 124),Z1924,Z1924⟩,⟨(R (R Z2743 u54 54) u61 61),Z6975,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩⟩,⟨⟨(R u28 Z554 28),Z3974,(R u28 Z554 28),(R u28 Z554 28)⟩,⟨(R u121 Z1276 121),Z5014,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u100 Z2075 100),(R Z5812 u124 124),(R u100 Z2075 100),(R u100 Z2075 100)⟩,⟨(R u57 Z2933 57),Z7243,(R u57 Z2933 57),(R u57 Z2933 57)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,Z7464,(R u65 Z63 65)⟩,⟨(R u32 Z768 32),Z4294,(R u32 Z768 32),(R u32 Z768 32)⟩,⟨(R u62 (R u32 Z1516 32) 62),(R (R Z5190 u84 84) u124 124),(R u62 (R u32 Z1516 32) 62),(R u62 (R u32 Z1516 32) 62)⟩,⟨(R u100 Z2283 100),Z6314,(R u100 Z2283 100),(R u100 Z2283 100)⟩⟩,⟨⟨(R u7 Z314 7),Z3615,Z7775,(R u7 Z314 7)⟩,⟨Z954,(R Z4714 u124 124),Z954,Z954⟩,⟨Z1765,Z5378,Z1765,Z1765⟩,⟨(R u121 Z2548 121),Z6830,(R u121 Z2548 121),(R u121 Z2548 121)⟩⟩,⟨⟨Z461,Z3809,Z461,Z461⟩,⟨Z1129,(R Z4912 u84 84),Z1129,Z1129⟩,⟨Z1969,(R Z5579 u124 124),Z1969,Z1969⟩,⟨(R u126 Z2807 126),Z7030,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨Z579,Z4039,Z579,Z579⟩,⟨Z1341,(R Z5054 u124 124),Z1341,Z1341⟩,⟨Z2149,Z5958,Z2149,Z2149⟩,⟨(R u121 Z2961 121),Z7274,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3430,Z7506,(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z809 u96 96),Z4411,(R Z809 u96 96),(R Z809 u96 96)⟩,⟨(R (R Z1604 u96 96) u127 127),(R Z5220 u124 124),(R (R Z1604 u96 96) u127 127),(R (R Z1604 u96 96) u127 127)⟩,⟨(R u62 Z2367 62),Z6398,(R u62 Z2367 62),(R u62 Z2367 62)⟩⟩,⟨⟨(R u71 Z331 71),Z3665,Z7814,(R u71 Z331 71)⟩,⟨(R u28 Z984 28),(R Z4757 u84 84),(R u28 Z984 28),(R u28 Z984 28)⟩,⟨(R u116 (R u100 Z1847 100) 116),(R Z5406 u124 124),(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨Z2629,Z6896,Z2629,Z2629⟩⟩,⟨⟨Z484,Z3854,Z484,Z484⟩,⟨(R u71 Z1169 71),Z4937,(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u7 Z1997 7),(R Z5748 u124 124),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨Z2848,Z7124,Z2848,Z2848⟩⟩,⟨⟨(R u109 Z629 109),Z4098,(R u109 Z629 109),(R u109 Z629 109)⟩,⟨(R Z1389 u92 92),(R Z5083 u84 84),(R Z1389 u92 92),(R Z1389 u92 92)⟩,⟨Z2200,Z6030,Z2200,Z2200⟩,⟨(R u57 Z3022 57),Z7306,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u63 Z3231 63),Z7377,(R u1 Z18 1)⟩,⟨Z683,(R Z4168 u84 84),Z683,Z683⟩,⟨(R u32 (R u28 Z1411 28) 32),(R Z5139 u84 84),(R u32 (R u28 Z1411 28) 32),(R u32 (R u28 Z1411 28) 32)⟩,⟨Z2236,Z6106,Z2236,Z2236⟩⟩,⟨⟨Z267,Z3503,Z7639,Z267⟩,⟨Z877,(R Z4581 u124 124),Z877,Z877⟩,⟨(R u65 Z1698 65),(R Z5301 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2469,Z6658,Z2469,Z2469⟩⟩,⟨⟨(R u71 Z367 71),Z3719,(R u71 Z367 71),(R u71 Z367 71)⟩,⟨Z1072,(R Z4811 u124 124),Z1072,Z1072⟩,⟨(R Z1893 u45 45),Z5469,(R Z1893 u45 45),(R Z1893 u45 45)⟩,⟨Z2659,Z6935,Z2659,Z2659⟩⟩,⟨⟨Z535,Z3884,Z535,Z535⟩,⟨(R (R Z1233 u84 84) u96 96),Z4969,(R (R Z1233 u84 84) u96 96),(R (R Z1233 u84 84) u96 96)⟩,⟨Z2059,(R Z5786 u124 124),Z2059,Z2059⟩,⟨(R u116 Z2910 116),Z7195,(R u116 Z2910 116),(R u116 Z2910 116)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3335,Z7431,(R u65 Z34 65)⟩,⟨(R u7 Z725 7),Z4243,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨Z1490,(R Z5162 u84 84),Z1490,Z1490⟩,⟨Z2261,Z6186,Z2261,Z2261⟩⟩,⟨⟨Z295,Z3547,Z7702,Z295⟩,⟨(R Z914 u84 84),(R Z4668 u124 124),(R Z914 u84 84),(R Z914 u84 84)⟩,⟨Z1746,Z5337,Z1746,Z1746⟩,⟨(R Z2504 u110 110),Z6793,(R Z2504 u110 110),(R Z2504 u110 110)⟩⟩,⟨⟨(R u65 Z428 65),Z3780,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1108,(R Z4887 u124 124),Z1108,Z1108⟩,⟨Z1935,Z5545,Z1935,Z1935⟩,⟨Z2757,Z6983,Z2757,Z2757⟩⟩,⟨⟨(R u28 Z558 28),Z3986,(R u28 Z558 28),(R u28 Z558 28)⟩,⟨Z1288,(R Z5019 u124 124),Z1288,Z1288⟩,⟨(R u57 Z2086 57),Z5840,(R u57 Z2086 57),(R u57 Z2086 57)⟩,⟨(R u57 Z2940 57),Z7257,(R u57 Z2940 57),(R u57 Z2940 57)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3386,Z7473,(R u65 Z68 65)⟩,⟨(R u32 Z777 32),Z4303,(R u32 Z777 32),(R u32 Z777 32)⟩,⟨Z1553,Z5198,Z1553,Z1553⟩,⟨(R u109 Z2334 109),Z6338,(R u109 Z2334 109),(R u109 Z2334 109)⟩⟩,⟨⟨(R u71 Z318 71),Z3632,Z7781,(R u71 Z318 71)⟩,⟨(R Z966 u84 84),(R Z4723 u124 124),(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1789 u36 36),Z5384,(R Z1789 u36 36),(R Z1789 u36 36)⟩,⟨Z2560,Z6848,Z2560,Z2560⟩⟩,⟨⟨Z469,Z3826,Z469,Z469⟩,⟨(R u7 Z1139 7),(R Z4917 u84 84),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R Z1975 u110 110),Z5710,(R Z1975 u110 110),(R Z1975 u110 110)⟩,⟨(R u126 Z2815 126),Z7044,(R u126 Z2815 126),(R u126 Z2815 126)⟩⟩,⟨⟨Z587,Z4058,Z587,Z587⟩,⟨(R u28 Z1346 28),(R Z5063 u84 84),(R u28 Z1346 28),(R u28 Z1346 28)⟩,⟨Z2161,Z5974,Z2161,Z2161⟩,⟨Z2965,Z7283,Z2965,Z2965⟩⟩⟩,⟨⟨⟨(R Z163 u36 36),Z3446,Z7514,(R Z163 u36 36)⟩,⟨(R u1 Z817 1),Z4531,(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u32 (R u28 Z1612 28) 32),Z5258,(R u32 (R u28 Z1612 28) 32),(R u32 (R u28 Z1612 28) 32)⟩,⟨Z2408,Z6462,Z2408,Z2408⟩⟩,⟨⟨(R u7 Z335 7),Z3677,Z7824,(R u7 Z335 7)⟩,⟨Z1027,(R Z4762 u84 84),Z1027,Z1027⟩,⟨(R u100 Z1851 100),Z5412,(R u100 Z1851 100),(R u100 Z1851 100)⟩,⟨(R Z2635 u52 52),Z6902,(R Z2635 u52 52),(R Z2635 u52 52)⟩⟩,⟨⟨Z488,Z3861,Z488,Z488⟩,⟨(R u71 Z1175 71),Z4943,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u71 Z2013 71),Z5756,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z2863,Z7157,Z2863,Z2863⟩⟩,⟨⟨(R u109 Z641 109),Z4107,(R u109 Z641 109),(R u109 Z641 109)⟩,⟨Z1393,(R Z5088 u84 84),Z1393,Z1393⟩,⟨Z2212,Z6042,Z2212,Z2212⟩,⟨(R u57 Z3032 57),Z7332,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R u63 (R Z3235 u61 61) 63) u64 64),Z7383,(R u65 Z22 65)⟩,⟨(R (R Z703 u94 94) u110 110),(R Z4179 u84 84),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1447,(R (R Z5146 u84 84) u124 124),Z1447,Z1447⟩,⟨Z2240,Z6122,Z2240,Z2240⟩⟩,⟨⟨Z272,Z3509,Z7668,Z272⟩,⟨Z885,Z4595,Z885,Z885⟩,⟨(R u65 Z1704 65),Z5316,(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨(R Z2478 u64 64),Z6678,(R Z2478 u64 64),(R Z2478 u64 64)⟩⟩,⟨⟨Z386,Z3750,Z386,Z386⟩,⟨Z1076,Z4861,Z1076,Z1076⟩,⟨Z1900,Z5475,Z1900,Z1900⟩,⟨(R u116 (R u100 Z2698 100) 116),Z6941,(R u116 (R u100 Z2698 100) 116),(R u116 (R u100 Z2698 100) 116)⟩⟩,⟨⟨Z545,(R Z3903 u84 84),Z545,Z545⟩,⟨(R u57 Z1242 57),Z4975,(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨(R u100 Z2067 100),(R Z5800 u124 124),(R u100 Z2067 100),(R u100 Z2067 100)⟩,⟨(R u116 Z2916 116),Z7201,(R u116 Z2916 116),(R u116 Z2916 116)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3353,Z7440,(R u1 Z38 1)⟩,⟨(R u71 Z740 71),Z4270,(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R (R Z1498 u94 94) u125 125),(R (R Z5176 u84 84) u124 124),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2269,Z6234,Z2269,Z2269⟩⟩,⟨⟨(R u7 Z302 7),Z3566,Z7714,(R u7 Z302 7)⟩,⟨Z924,(R Z4686 u124 124),Z924,Z924⟩,⟨(R u100 Z1752 100),Z5367,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u57 Z2512 57),Z6806,(R u57 Z2512 57),(R u57 Z2512 57)⟩⟩,⟨⟨Z440,Z3786,Z440,Z440⟩,⟨Z1115,(R Z4899 u124 124),Z1115,Z1115⟩,⟨(R Z1945 u54 54),(R Z5549 u124 124),(R Z1945 u54 54),(R Z1945 u54 54)⟩,⟨(R Z2766 u125 125),Z7004,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u28 Z563 28),Z4010,(R u28 Z563 28),(R u28 Z563 28)⟩,⟨(R u28 Z1300 28),Z5038,(R u28 Z1300 28),(R u28 Z1300 28)⟩,⟨(R u121 Z2119 121),(R Z5850 u124 124),(R u121 Z2119 121),(R u121 Z2119 121)⟩,⟨(R (R u57 Z2948 57) u61 61),Z7262,(R (R u57 Z2948 57) u61 61),(R (R u57 Z2948 57) u61 61)⟩⟩⟩,⟨⟨⟨Z87,Z3413,Z7480,Z87⟩,⟨Z791,Z4330,Z791,Z791⟩,⟨(R u63 (R u32 Z1563 32) 63),Z5203,(R u63 (R u32 Z1563 32) 63),(R u63 (R u32 Z1563 32) 63)⟩,⟨(R (R (R u109 Z2344 109) u110 110) u125 125),Z6358,(R (R (R u109 Z2344 109) u110 110) u125 125),(R (R (R u109 Z2344 109) u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z322 71),Z3642,Z7793,(R u71 Z322 71)⟩,⟨Z971,Z4742,Z971,Z971⟩,⟨(R u100 Z1793 100),Z5397,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R (R Z2586 u52 52) u54 54),Z6887,(R (R Z2586 u52 52) u54 54),(R (R Z2586 u52 52) u54 54)⟩⟩,⟨⟨Z476,Z3830,Z476,Z476⟩,⟨(R u7 Z1146 7),Z4923,(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u7 Z1984 7),(R Z5715 u124 124),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨Z2825,Z7071,Z2825,Z2825⟩⟩,⟨⟨(R Z596 u92 92),Z4067,(R Z596 u92 92),(R Z596 u92 92)⟩,⟨Z1358,(R (R Z5071 u84 84) u124 124),Z1358,Z1358⟩,⟨(R Z2185 u110 110),Z5998,(R Z2185 u110 110),(R Z2185 u110 110)⟩,⟨(R u62 (R u57 Z2972 57) 62),Z7289,(R u62 (R u57 Z2972 57) 62),(R u62 (R u57 Z2972 57) 62)⟩⟩⟩,⟨⟨⟨(R u100 Z182 100),Z3454,Z7567,(R u100 Z182 100)⟩,⟨(R u65 Z840 65),Z4543,(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u32 (R u28 Z1623 28) 32),Z5268,(R u32 (R u28 Z1623 28) 32),(R u32 (R u28 Z1623 28) 32)⟩,⟨(R u109 Z2429 109),Z6497,(R u109 Z2429 109),(R u109 Z2429 109)⟩⟩,⟨⟨(R u7 Z339 7),Z3691,Z7831,(R u7 Z339 7)⟩,⟨Z1049,(R (R Z4766 u84 84) u124 124),Z1049,Z1049⟩,⟨(R u100 Z1855 100),Z5421,(R u100 Z1855 100),(R u100 Z1855 100)⟩,⟨(R u116 Z2644 116),Z6911,(R u116 Z2644 116),(R u116 Z2644 116)⟩⟩,⟨⟨Z499,Z3868,Z499,Z499⟩,⟨Z1195,Z4948,Z1195,Z1195⟩,⟨(R u71 Z2021 71),Z5768,(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨Z2874,Z7166,Z2874,Z2874⟩⟩,⟨⟨Z653,(R Z4123 u84 84),Z653,Z653⟩,⟨(R u28 Z1398 28),(R Z5095 u84 84),(R u28 Z1398 28),(R u28 Z1398 28)⟩,⟨Z2220,Z6057,Z2220,Z2220⟩,⟨(R u121 Z3059 121),Z7338,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u62 Z3189 62),Z7348,(R u1 Z7 1)⟩,⟨Z669,(R Z4131 u84 84),Z669,Z669⟩,⟨(R u28 Z1403 28),(R (R Z5100 u84 84) u124 124),(R u28 Z1403 28),(R u28 Z1403 28)⟩,⟨Z2226,Z6074,Z2226,Z2226⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),Z3471,Z7597,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u65 Z851 65),Z4566,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨(R u1 Z1672 1),(R Z5275 u124 124),(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R u109 Z2440 109),Z6590,(R u109 Z2440 109),(R u109 Z2440 109)⟩⟩,⟨⟨(R u7 Z344 7),Z3708,Z7845,(R u7 Z344 7)⟩,⟨Z1056,Z4788,Z1056,Z1056⟩,⟨(R u116 (R u100 Z1860 100) 116),Z5455,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨(R u116 Z2649 116),Z6923,(R u116 Z2649 116),(R u116 Z2649 116)⟩⟩,⟨⟨Z517,Z3877,Z517,Z517⟩,⟨Z1205,Z4956,Z1205,Z1205⟩,⟨Z2044,Z5774,Z2044,Z2044⟩,⟨Z2888,Z7177,Z2888,Z2888⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3319,Z7394,(R u65 Z27 65)⟩,⟨(R u7 Z713 7),Z4190,(R u7 Z713 7),(R u7 Z713 7)⟩,⟨(R Z1469 u61 61),(R Z5153 u84 84),(R Z1469 u61 61),(R Z1469 u61 61)⟩,⟨Z2246,Z6146,Z2246,Z2246⟩⟩,⟨⟨Z288,Z3524,Z7675,Z288⟩,⟨Z907,Z4650,Z907,Z907⟩,⟨(R Z1736 u36 36),Z5323,(R Z1736 u36 36),(R Z1736 u36 36)⟩,⟨Z2488,Z6725,Z2488,Z2488⟩⟩,⟨⟨(R u1 Z402 1),Z3760,(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1098 u54 54),Z4869,(R Z1098 u54 54),(R Z1098 u54 54)⟩,⟨(R u109 Z1911 109),Z5496,(R u109 Z1911 109),(R u109 Z1911 109)⟩,⟨Z2738,Z6953,Z2738,Z2738⟩⟩,⟨⟨Z551,Z3951,Z551,Z551⟩,⟨(R u121 Z1270 121),Z5008,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2072,Z5807,Z2072,Z2072⟩,⟨(R u116 Z2923 116),Z7240,(R u116 Z2923 116),(R u116 Z2923 116)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3373,Z7458,(R u1 Z44 1)⟩,⟨(R u71 Z749 71),Z4287,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u62 Z1510 62),(R (R Z5185 u84 84) u124 124),(R u62 Z1510 62),(R u62 Z1510 62)⟩,⟨(R u100 Z2277 100),Z6294,(R u100 Z2277 100),(R u100 Z2277 100)⟩⟩,⟨⟨(R u7 Z309 7),Z3594,Z7726,(R u7 Z309 7)⟩,⟨Z941,(R Z4703 u124 124),Z941,Z941⟩,⟨Z1757,Z5375,Z1757,Z1757⟩,⟨(R u121 Z2542 121),Z6817,(R u121 Z2542 121),(R u121 Z2542 121)⟩⟩,⟨⟨Z458,Z3805,Z458,Z458⟩,⟨(R Z1126 u94 94),(R Z4907 u84 84),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z1954,Z5574,Z1954,Z1954⟩,⟨(R u126 Z2800 126),Z7024,(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z574,Z4024,Z574,Z574⟩,⟨(R (R Z1337 u92 92) u94 94),(R Z5045 u124 124),(R (R Z1337 u92 92) u94 94),(R (R Z1337 u92 92) u94 94)⟩,⟨(R u121 (R u109 Z2128 109) 121),(R Z5866 u124 124),(R u121 (R u109 Z2128 109) 121),(R u121 (R u109 Z2128 109) 121)⟩,⟨(R u121 Z2955 121),Z7271,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3425,Z7490,(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z805 u96 96),Z4383,(R Z805 u96 96),(R Z805 u96 96)⟩,⟨(R (R Z1601 u96 96) u127 127),Z5212,(R (R Z1601 u96 96) u127 127),(R (R Z1601 u96 96) u127 127)⟩,⟨(R u62 Z2362 62),Z6382,(R u62 Z2362 62),(R u62 Z2362 62)⟩⟩,⟨⟨(R u71 Z328 71),Z3651,Z7809,(R u71 Z328 71)⟩,⟨(R u28 Z978 28),(R Z4752 u84 84),(R u28 Z978 28),(R u28 Z978 28)⟩,⟨Z1805,Z5403,Z1805,Z1805⟩,⟨Z2611,Z6893,Z2611,Z2611⟩⟩,⟨⟨Z481,Z3839,Z481,Z481⟩,⟨(R u71 Z1163 71),Z4933,(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u7 Z1993 7),(R Z5741 u124 124),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨Z2838,Z7084,Z2838,Z2838⟩⟩,⟨⟨(R Z621 u45 45),Z4086,(R Z621 u45 45),(R Z621 u45 45)⟩,⟨Z1386,(R Z5079 u84 84),Z1386,Z1386⟩,⟨Z2194,Z6018,Z2194,Z2194⟩,⟨(R u63 (R u57 Z3019 57) 63),Z7302,(R u63 (R u57 Z3019 57) 63),(R u63 (R u57 Z3019 57) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u126 Z3201 126),Z7370,(R u1 Z15 1)⟩,⟨Z678,(R Z4152 u84 84),Z678,Z678⟩,⟨(R u28 Z1408 28),(R Z5111 u84 84),(R u28 Z1408 28),(R u28 Z1408 28)⟩,⟨Z2233,Z6090,Z2233,Z2233⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),Z3498,Z7634,(R u71 (R u65 Z232 65) 71)⟩,⟨Z859,Z4576,Z859,Z859⟩,⟨(R u65 Z1692 65),(R Z5283 u124 124),(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2459,Z6626,Z2459,Z2459⟩⟩,⟨⟨(R u71 Z364 71),Z3715,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1064,(R Z4797 u124 124),Z1064,Z1064⟩,⟨(R u116 (R u100 Z1864 100) 116),Z5464,(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2656,Z6931,Z2656,Z2656⟩⟩,⟨⟨Z525,Z3881,Z525,Z525⟩,⟨(R (R Z1230 u84 84) u96 96),Z4963,(R (R Z1230 u84 84) u96 96),(R (R Z1230 u84 84) u96 96)⟩,⟨(R Z2055 u36 36),Z5779,(R Z2055 u36 36),(R Z2055 u36 36)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),Z7190,(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3326,Z7417,(R u65 Z31 65)⟩,⟨(R u7 Z720 7),Z4227,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨Z1484,(R Z5159 u84 84),Z1484,Z1484⟩,⟨Z2254,Z6166,Z2254,Z2254⟩⟩,⟨⟨Z292,Z3533,Z7697,Z292⟩,⟨(R Z911 u84 84),Z4662,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u100 Z1741 100),Z5333,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R Z2501 u110 110),Z6751,(R Z2501 u110 110),(R Z2501 u110 110)⟩⟩,⟨⟨(R u65 Z422 65),Z3775,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1103,Z4883,Z1103,Z1103⟩,⟨Z1925,(R Z5506 u124 124),Z1925,Z1925⟩,⟨(R (R Z2744 u54 54) u61 61),Z6976,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩⟩,⟨⟨Z555,(R Z3978 u84 84),Z555,Z555⟩,⟨(R u121 Z1277 121),Z5015,(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2076,(R Z5814 u124 124),Z2076,Z2076⟩,⟨(R u57 Z2935 57),Z7244,(R u57 Z2935 57),(R u57 Z2935 57)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,Z7465,(R u65 Z64 65)⟩,⟨(R u32 Z770 32),Z4298,(R u32 Z770 32),(R u32 Z770 32)⟩,⟨(R u62 Z1518 62),Z5193,(R u62 Z1518 62),(R u62 Z1518 62)⟩,⟨(R u100 Z2286 100),Z6318,(R u100 Z2286 100),(R u100 Z2286 100)⟩⟩,⟨⟨(R u7 Z315 7),Z3616,Z7777,(R u7 Z315 7)⟩,⟨Z958,(R Z4715 u124 124),Z958,Z958⟩,⟨Z1779,Z5379,Z1779,Z1779⟩,⟨(R u121 Z2550 121),Z6833,(R u121 Z2550 121),(R u121 Z2550 121)⟩⟩,⟨⟨Z462,Z3823,Z462,Z462⟩,⟨(R u7 Z1132 7),(R Z4914 u84 84),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z1971 u110 110),Z5581,(R Z1971 u110 110),(R Z1971 u110 110)⟩,⟨(R u126 Z2809 126),Z7033,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z581,(R Z4042 u124 124),Z581,Z581⟩,⟨(R u28 Z1342 28),(R Z5057 u84 84),(R u28 Z1342 28),(R u28 Z1342 28)⟩,⟨Z2151,Z5962,Z2151,Z2151⟩,⟨(R u121 Z2962 121),Z7277,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3441,Z7507,(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z810 u96 96),(R Z4416 u124 124),(R Z810 u96 96),(R Z810 u96 96)⟩,⟨(R Z1605 u127 127),Z5225,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨(R u62 Z2368 62),Z6418,(R u62 Z2368 62),(R u62 Z2368 62)⟩⟩,⟨⟨(R u71 Z332 71),Z3670,Z7818,(R u71 Z332 71)⟩,⟨(R u28 Z987 28),(R Z4758 u84 84),(R u28 Z987 28),(R u28 Z987 28)⟩,⟨(R u100 Z1848 100),Z5408,(R u100 Z1848 100),(R u100 Z1848 100)⟩,⟨Z2632,Z6897,Z2632,Z2632⟩⟩,⟨⟨Z485,Z3858,Z485,Z485⟩,⟨(R u71 Z1171 71),Z4938,(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u71 Z2007 71),(R Z5750 u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z2852,Z7137,Z2852,Z2852⟩⟩,⟨⟨Z631,Z4099,Z631,Z631⟩,⟨(R Z1390 u92 92),(R Z5084 u84 84),(R Z1390 u92 92),(R Z1390 u92 92)⟩,⟨Z2206,Z6034,Z2206,Z2206⟩,⟨(R u63 (R u57 Z3029 57) 63),Z7308,(R u63 (R u57 Z3029 57) 63),(R u63 (R u57 Z3029 57) 63)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R u63 (R Z3232 u61 61) 63) u64 64),Z7378,(R u65 Z19 65)⟩,⟨Z689,(R Z4171 u84 84),Z689,Z689⟩,⟨(R u32 (R u28 Z1412 28) 32),(R Z5141 u84 84),(R u32 (R u28 Z1412 28) 32),(R u32 (R u28 Z1412 28) 32)⟩,⟨Z2237,Z6110,Z2237,Z2237⟩⟩,⟨⟨Z268,Z3505,Z7660,Z268⟩,⟨Z879,(R Z4582 u124 124),Z879,Z879⟩,⟨(R u65 Z1700 65),(R Z5305 u124 124),(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2472,Z6662,Z2472,Z2472⟩⟩,⟨⟨(R u71 Z368 71),Z3722,(R u71 Z368 71),(R u71 Z368 71)⟩,⟨Z1073,(R Z4824 u124 124),Z1073,Z1073⟩,⟨Z1894,Z5470,Z1894,Z1894⟩,⟨Z2665,Z6937,Z2665,Z2665⟩⟩,⟨⟨Z540,Z3885,Z540,Z540⟩,⟨(R (R Z1234 u84 84) u96 96),Z4970,(R (R Z1234 u84 84) u96 96),(R (R Z1234 u84 84) u96 96)⟩,⟨(R u100 Z2061 100),Z5796,(R u100 Z2061 100),(R u100 Z2061 100)⟩,⟨(R u116 Z2911 116),Z7197,(R u116 Z2911 116),(R u116 Z2911 116)⟩⟩⟩,⟨⟨⟨Z35,Z3341,Z7436,Z35⟩,⟨(R u71 Z733 71),(R Z4247 u124 124),(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R (R Z1495 u94 94) u125 125),(R (R Z5163 u84 84) u124 124),(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨(R Z2264 u36 36),Z6198,(R Z2264 u36 36),(R Z2264 u36 36)⟩⟩,⟨⟨Z296,Z3550,Z7708,Z296⟩,⟨Z915,Z4679,Z915,Z915⟩,⟨(R u100 Z1749 100),(R Z5338 u124 124),(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R Z2506 u110 110),Z6795,(R Z2506 u110 110),(R Z2506 u110 110)⟩⟩,⟨⟨(R u65 Z430 65),Z3782,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1109,Z4889,Z1109,Z1109⟩,⟨Z1937,Z5546,Z1937,Z1937⟩,⟨Z2758,Z6985,Z2758,Z2758⟩⟩,⟨⟨Z559,Z3988,Z559,Z559⟩,⟨(R u28 Z1290 28),Z5022,(R u28 Z1290 28),(R u28 Z1290 28)⟩,⟨(R u121 Z2112 121),(R Z5841 u124 124),(R u121 Z2112 121),(R u121 Z2112 121)⟩,⟨(R u57 Z2941 57),Z7258,(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3388,Z7474,(R u65 Z69 65)⟩,⟨Z780,(R Z4306 u124 124),Z780,Z780⟩,⟨(R u32 Z1554 32),Z5199,(R u32 Z1554 32),(R u32 Z1554 32)⟩,⟨(R u109 Z2336 109),Z6346,(R u109 Z2336 109),(R u109 Z2336 109)⟩⟩,⟨⟨(R u71 Z319 71),Z3633,Z7787,(R u71 Z319 71)⟩,⟨(R Z967 u84 84),(R Z4733 u84 84),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R Z1790 u36 36),Z5385,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R (R Z2581 u52 52) u54 54),Z6884,(R (R Z2581 u52 52) u54 54),(R (R Z2581 u52 52) u54 54)⟩⟩,⟨⟨Z470,Z3827,Z470,Z470⟩,⟨(R u7 Z1141 7),(R (R Z4919 u84 84) u124 124),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R Z1976 u110 110),Z5711,(R Z1976 u110 110),(R Z1976 u110 110)⟩,⟨(R u126 Z2816 126),Z7048,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨(R Z593 u92 92),Z4059,(R Z593 u92 92),(R Z593 u92 92)⟩,⟨(R u28 Z1347 28),(R Z5064 u84 84),(R u28 Z1347 28),(R u28 Z1347 28)⟩,⟨Z2162,Z5978,Z2162,Z2162⟩,⟨(R u62 (R u57 Z2966 57) 62),Z7284,(R u62 (R u57 Z2966 57) 62),(R u62 (R u57 Z2966 57) 62)⟩⟩⟩,⟨⟨⟨(R Z164 u36 36),Z3447,Z7516,(R Z164 u36 36)⟩,⟨(R u1 Z819 1),Z4532,(R u1 Z819 1),(R u1 Z819 1)⟩,⟨(R u32 Z1614 32),Z5261,(R u32 Z1614 32),(R u32 Z1614 32)⟩,⟨(R u63 Z2411 63),Z6470,(R u63 Z2411 63),(R u63 Z2411 63)⟩⟩,⟨⟨(R u7 Z336 7),Z3679,Z7826,(R u7 Z336 7)⟩,⟨Z1032,(R Z4763 u84 84),Z1032,Z1032⟩,⟨(R u116 (R u100 Z1852 100) 116),(R Z5413 u124 124),(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u116 Z2640 116),Z6906,(R u116 Z2640 116),(R u116 Z2640 116)⟩⟩,⟨⟨Z490,Z3862,Z490,Z490⟩,⟨Z1177,Z4945,Z1177,Z1177⟩,⟨(R u71 Z2016 71),Z5757,(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨Z2864,Z7158,Z2864,Z2864⟩⟩,⟨⟨(R u109 Z644 109),Z4110,(R u109 Z644 109),(R u109 Z644 109)⟩,⟨(R u32 (R u28 Z1395 28) 32),(R Z5091 u84 84),(R u32 (R u28 Z1395 28) 32),(R u32 (R u28 Z1395 28) 32)⟩,⟨Z2216,Z6046,Z2216,Z2216⟩,⟨(R u57 Z3033 57),Z7335,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u126 Z3304 126),Z7388,(R u65 Z23 65)⟩,⟨(R (R Z704 u94 94) u110 110),(R (R Z4182 u84 84) u124 124),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1455,(R Z5148 u84 84),Z1455,Z1455⟩,⟨Z2241,Z6126,Z2241,Z2241⟩⟩,⟨⟨Z284,Z3517,Z7669,Z284⟩,⟨Z887,Z4606,Z887,Z887⟩,⟨Z1706,Z5317,Z1706,Z1706⟩,⟨(R Z2480 u64 64),Z6686,(R Z2480 u64 64),(R Z2480 u64 64)⟩⟩,⟨⟨Z387,Z3754,Z387,Z387⟩,⟨Z1077,Z4863,Z1077,Z1077⟩,⟨(R u109 Z1902 109),Z5477,(R u109 Z1902 109),(R u109 Z1902 109)⟩,⟨(R u116 (R u100 Z2704 100) 116),Z6943,(R u116 (R u100 Z2704 100) 116),(R u116 (R u100 Z2704 100) 116)⟩⟩,⟨⟨Z546,Z3911,Z546,Z546⟩,⟨(R u57 Z1244 57),Z4976,(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨(R u100 Z2068 100),Z5802,(R u100 Z2068 100),(R u100 Z2068 100)⟩,⟨(R u116 Z2917 116),Z7227,(R u116 Z2917 116),(R u116 Z2917 116)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3355,Z7441,(R u1 Z39 1)⟩,⟨(R u71 Z742 71),Z4274,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R Z1499 u125 125),(R Z5179 u84 84),(R Z1499 u125 125),(R Z1499 u125 125)⟩,⟨(R u100 Z2270 100),Z6238,(R u100 Z2270 100),(R u100 Z2270 100)⟩⟩,⟨⟨(R u7 Z304 7),Z3569,Z7715,(R u7 Z304 7)⟩,⟨Z926,(R Z4688 u124 124),Z926,Z926⟩,⟨(R u100 Z1753 100),Z5368,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨(R u57 Z2518 57),Z6807,(R u57 Z2518 57),(R u57 Z2518 57)⟩⟩,⟨⟨Z450,Z3787,Z450,Z450⟩,⟨Z1118,(R Z4901 u124 124),Z1118,Z1118⟩,⟨(R Z1948 u54 54),(R Z5557 u124 124),(R Z1948 u54 54),(R Z1948 u54 54)⟩,⟨(R Z2767 u125 125),Z7005,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨Z564,Z4012,Z564,Z564⟩,⟨(R u28 Z1302 28),(R Z5040 u124 124),(R u28 Z1302 28),(R u28 Z1302 28)⟩,⟨(R u121 (R u109 Z2121 109) 121),(R Z5855 u124 124),(R u121 (R u109 Z2121 109) 121),(R u121 (R u109 Z2121 109) 121)⟩,⟨(R u121 Z2949 121),Z7264,(R u121 Z2949 121),(R u121 Z2949 121)⟩⟩⟩,⟨⟨⟨Z88,Z3415,Z7482,Z88⟩,⟨Z795,Z4342,Z795,Z795⟩,⟨(R u63 Z1566 63),Z5204,(R u63 Z1566 63),(R u63 Z1566 63)⟩,⟨(R (R (R u109 Z2345 109) u110 110) u125 125),Z6366,(R (R (R u109 Z2345 109) u110 110) u125 125),(R (R (R u109 Z2345 109) u110 110) u125 125)⟩⟩,⟨⟨(R u71 Z324 71),Z3644,Z7798,(R u71 Z324 71)⟩,⟨(R u28 Z972 28),Z4745,(R u28 Z972 28),(R u28 Z972 28)⟩,⟨(R u100 Z1794 100),Z5398,(R u100 Z1794 100),(R u100 Z1794 100)⟩,⟨(R u116 Z2590 116),Z6888,(R u116 Z2590 116),(R u116 Z2590 116)⟩⟩,⟨⟨Z477,Z3831,Z477,Z477⟩,⟨(R u7 Z1148 7),Z4926,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u7 Z1986 7),(R Z5723 u124 124),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨Z2826,Z7073,Z2826,Z2826⟩⟩,⟨⟨(R Z597 u92 92),Z4078,(R Z597 u92 92),(R Z597 u92 92)⟩,⟨Z1378,(R Z5073 u84 84),Z1378,Z1378⟩,⟨Z2186,Z6002,Z2186,Z2186⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7291,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩⟩,⟨⟨⟨(R u100 Z185 100),Z3455,Z7579,(R u100 Z185 100)⟩,⟨(R u65 Z843 65),Z4554,(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R (R u32 Z1630 32) u64 64),Z5270,(R (R u32 Z1630 32) u64 64),(R (R u32 Z1630 32) u64 64)⟩,⟨(R u109 Z2431 109),Z6518,(R u109 Z2431 109),(R u109 Z2431 109)⟩⟩,⟨⟨(R u7 Z340 7),Z3692,Z7833,(R u7 Z340 7)⟩,⟨Z1050,Z4774,Z1050,Z1050⟩,⟨(R u116 (R u100 Z1856 100) 116),Z5424,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u116 Z2645 116),Z6912,(R u116 Z2645 116),(R u116 Z2645 116)⟩⟩,⟨⟨Z503,Z3873,Z503,Z503⟩,⟨(R u32 Z1196 32),Z4949,(R u32 Z1196 32),(R u32 Z1196 32)⟩,⟨(R u71 Z2022 71),Z5769,(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R Z2875 u127 127),Z7167,(R Z2875 u127 127),(R Z2875 u127 127)⟩⟩,⟨⟨Z654,(R Z4126 u84 84),Z654,Z654⟩,⟨(R u32 (R u28 Z1399 28) 32),(R Z5096 u84 84),(R u32 (R u28 Z1399 28) 32),(R u32 (R u28 Z1399 28) 32)⟩,⟨Z2221,Z6058,Z2221,Z2221⟩,⟨(R u121 Z3060 121),Z7339,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43905 ok43905)
