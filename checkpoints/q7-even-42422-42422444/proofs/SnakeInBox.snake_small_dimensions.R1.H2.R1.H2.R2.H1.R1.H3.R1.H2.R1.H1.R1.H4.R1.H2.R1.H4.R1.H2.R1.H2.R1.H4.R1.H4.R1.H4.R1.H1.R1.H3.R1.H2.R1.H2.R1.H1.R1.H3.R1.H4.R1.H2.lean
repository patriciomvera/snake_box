import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s24086 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 102262098051083) (lf 155659) (lf 155659)) (node (lf 1333096279248764936) (lf 1116992771199991862) (lf 1333096279248764936) (lf 1333096279248764936)) (node (lf 112713566560397) (lf 7969669054559328321544) (lf 112713566560397) (lf 112713566560397)) (node (lf 2023635) (lf 7969849224932702535736) (lf 2023635) (lf 2023635))) (node (node (lf 7526974222789667537028) (lf 8456634379) (lf 7526974222789667537028) (lf 7526974222789667537028)) (node (lf 106114751783085) (lf 112158642667596) (lf 106114751783085) (lf 106114751783085)) (node (lf 1098999269854716114) (lf 6051207673089068548108) (lf 1098999269854716114) (lf 1098999269854716114)) (lf 3227927)) (node (node (lf 7896026205551422750854) (lf 9150395803058917769260) (lf 7896026205551422750854) (lf 7896026205551422750854)) (node (lf 8120639543) (lf 1117018059967430756) (lf 8120639543) (lf 8120639543)) (node (lf 999920078253801626) (lf 828759092217905172) (lf 999920078253801626) (lf 999920078253801626)) (lf 3195211)) (node (node (lf 12953313437) (lf 954862085505450036) (lf 12953313437) (lf 12953313437)) (node (lf 14161600707) (lf 1103489671985922086) (lf 14161600707) (lf 14161600707)) (node (lf 15369543845) (lf 8191210137324945391642) (lf 15369543845) (lf 15369543845)) (lf 1008892084880637963))) (node (node (node (lf 1335435) (lf 1008922871206674443) (lf 1335435) (lf 1335435)) (node (lf 26941055131661) (lf 954865383100809274) (lf 26941055131661) (lf 26941055131661)) (node (lf 5302214727) (lf 7453223270889304653832) (lf 5302214727) (lf 5302214727)) (node (lf 7986798679) (lf 8781623061066245931070) (lf 7986798679) (lf 7986798679))) (node (node (lf 1302663) (lf 9150395794262824747036) (lf 1302663) (lf 1302663)) (node (lf 12282388643) (lf 9150611997831264501844) (lf 12282388643) (lf 12282388643)) (node (lf 119311441649815) (lf 7010528436916257636364) (lf 119311441649815) (lf 119311441649815)) (lf 3522845)) (node (node (lf 32437673631771) (lf 7822284272944942678060) (lf 32437673631771) (lf 32437673631771)) (node (lf 1414164371814629418) (lf 1103486371437723656) (lf 1414164371814629418) (lf 1414164371814629418)) (node (lf 69825498701915) (lf 936859778536783892) (lf 69825498701915) (lf 69825498701915)) (lf 3539285)) (node (node (lf 11476967587) (lf 1116991672091082804) (lf 11476967587) (lf 11476967587)) (node (lf 15369543813) (lf 1103490772705525816) (lf 15369543813) (lf 15369543813)) (node (lf 9076870067985174806694) (lf 7010591500505180471332) (lf 9076870067985174806694) (lf 9076870067985174806694)) (lf 94566456066059))) (node (node (node (lf 13221798021) (lf 117655261069323) (lf 13221798021) (lf 13221798021)) (node (lf 1062946280693907596) (lf 1116994970223247418) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 8781650092566125297862) (lf 7305739390291907379208) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 1941725)) (node (node (lf 11879456909) (lf 864776897878818844) (lf 11879456909) (lf 11879456909)) (node (lf 1499191) (lf 9150593984532266614870) (lf 1499191) (lf 1499191)) (node (lf 5973401685) (lf 747680004065902612) (lf 5973401685) (lf 5973401685)) (lf 3522861)) (node (node (lf 8043618172539944263818) (lf 1026915280557473836) (lf 8043618172539944263818) (lf 8043618172539944263818)) (node (lf 69823216705567) (lf 1103512759985618956) (lf 69823216705567) (lf 69823216705567)) (node (lf 1008928926708908190) (lf 7674593214670058078230) (lf 1008928926708908190) (lf 1008928926708908190)) (lf 3539301)) (node (node (lf 125905692565637) (lf 864791191529979958) (lf 125905692565637) (lf 125905692565637)) (node (lf 1630405) (lf 5534653800828964536328) (lf 1630405) (lf 1630405)) (node (lf 129757540335786) (lf 6789194543922755797030) (lf 129757540335786) (lf 129757540335786)) (lf 98965107114036))) (node (node (node (lf 352267) (lf 123153758814219) (lf 352267) (lf 352267)) (node (lf 12819243183) (lf 1026926275673751616) (lf 12819243183) (lf 12819243183)) (node (lf 14430150867) (lf 8781623031379431981064) (lf 14430150867) (lf 14430150867)) (lf 3318163)) (node (node (lf 945853788618670227) (lf 8265123215508996046876) (lf 945853788618670227) (lf 945853788618670227)) (node (lf 100617327796375) (lf 1026940570264436826) (lf 100617327796375) (lf 100617327796375)) (node (lf 16711885013) (lf 882795691481792532) (lf 16711885013) (lf 16711885013)) (lf 3522875)) (node (node (lf 2080595991) (lf 7822257255745224917044) (lf 2080595991) (lf 2080595991)) (node (lf 1581121) (lf 1103496267982045206) (lf 1581121) (lf 1581121)) (node (lf 6913040483) (lf 7674701301061115166742) (lf 6913040483) (lf 6913040483)) (lf 3539321)) (node (node (lf 1035923583015338118) (lf 9150548930943806783542) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 12175256455500754599946) (lf 828737101985120264) (lf 12175256455500754599946) (lf 12175256455500754599946)) (node (lf 16040911055) (lf 7969786166841337839658) (lf 16040911055) (lf 16040911055)) (lf 1008906381418037302)))) (node (node (node (node (lf 548883) (lf 105560632983563) (lf 548883) (lf 548883)) (node (lf 10994520702001000833034) (lf 7822284280641524072506) (lf 10994520702001000833034) (lf 10994520702001000833034)) (node (lf 121509793800333) (lf 6125012661583527231496) (lf 121509793800333) (lf 121509793800333)) (node (lf 1728691) (lf 7674728341350577111096) (lf 1728691) (lf 1728691))) (node (node (lf 253969) (lf 136347898544139) (lf 253969) (lf 253969)) (node (lf 97318457409680) (lf 8412679184486756958292) (lf 97318457409680) (lf 97318457409680)) (node (lf 1761367) (lf 6789077436038792790028) (lf 1761367) (lf 1761367)) (lf 3408153)) (node (node (lf 3825393673) (lf 7527091331768779194412) (lf 3825393673) (lf 3825393673)) (node (lf 991289) (lf 126452293828710) (lf 991289) (lf 991289)) (node (lf 14832853205) (lf 882806686598234132) (lf 14832853205) (lf 14832853205)) (lf 3490125)) (node (node (lf 15101075601) (lf 9150548929844295155764) (lf 15101075601) (lf 15101075601)) (node (lf 1613893) (lf 1103503965637296166) (lf 1613893) (lf 1613893)) (node (lf 13208400242012121219110) (lf 7010510435711887654948) (lf 13208400242012121219110) (lf 13208400242012121219110)) (lf 85769423388683))) (node (node (node (lf 1597603) (lf 116555749425163) (lf 1597603) (lf 1597603)) (node (lf 1351104630041640972) (lf 9150548933142830039098) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 7449731143) (lf 6789149491433807593480) (lf 7449731143) (lf 7449731143)) (node (lf 16712130775) (lf 7969930297422576746566) (lf 16712130775) (lf 16712130775))) (node (node (lf 1695903) (lf 7822239228152575868956) (lf 1695903) (lf 1695903)) (node (lf 6863008549520194945170) (lf 1117009263874408532) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 135804653068487) (lf 6789194529629104635916) (lf 135804653068487) (lf 135804653068487)) (lf 3309863)) (node (node (lf 85231410240267290920763402) (lf 864785694911365164) (lf 85231410240267290920763402) (lf 85231410240267290920763402)) (node (lf 102816351084699) (lf 1103496267042521096) (lf 102816351084699) (lf 102816351084699)) (node (lf 69825364451415) (lf 6051225692985136201750) (lf 69825364451415) (lf 69825364451415)) (lf 3440987)) (node (node (lf 12013854883) (lf 8264979114614571089974) (lf 12013854883) (lf 12013854883)) (node (lf 1630279) (lf 1103512762938409016) (lf 1630279) (lf 1630279)) (node (lf 16644882660) (lf 7969849213937586257956) (lf 16644882660) (lf 16644882660)) (lf 918833285130780683))) (node (node (node (lf 319495) (lf 117657073336406) (lf 319495) (lf 319495)) (node (lf 3288719403) (lf 918839884616663104) (lf 3288719403) (lf 3288719403)) (node (lf 12396716465226540220432) (lf 8191183105831576469512) (lf 12396716465226540220432) (lf 12396716465226540220432)) (lf 69826438225983)) (node (node (lf 1450129) (lf 8043735265026314502172) (lf 1450129) (lf 1450129)) (node (lf 34638307581975) (lf 9150611998930776129622) (lf 34638307581975) (lf 34638307581975)) (node (lf 66526963769429) (lf 855766396733407252) (lf 66526963769429) (lf 66526963769429)) (lf 3391797)) (node (node (lf 15944730714125) (lf 1116987273641852972) (lf 15944730714125) (lf 15944730714125)) (node (lf 96114251527134608588390430) (lf 134701985955860) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 53332690018385) (lf 7969759134248457289750) (lf 53332690018385) (lf 53332690018385)) (lf 3162479)) (node (node (lf 1026915284114751620) (lf 918834387058524214) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 1630345) (lf 6493884492663606050824) (lf 1630345) (lf 1630345)) (node (lf 1941677) (lf 7231952430489609371686) (lf 1941677) (lf 1941677)) (lf 98964502642699))) (node (node (node (lf 1400971) (lf 1117018061242564708) (lf 1400971) (lf 1400971)) (node (lf 16040452267) (lf 1116998268758130752) (lf 16040452267) (lf 16040452267)) (node (lf 14698602707) (lf 747674506507747340) (lf 14698602707) (lf 14698602707)) (lf 3178765)) (node (node (lf 5704687637) (lf 9150611967044938924060) (lf 5704687637) (lf 5704687637)) (node (lf 135801968320663) (lf 1117012562812010586) (lf 135801968320663) (lf 135801968320663)) (node (lf 52232909840411) (lf 999889283538255892) (lf 52232909840411) (lf 52232909840411)) (lf 3326271)) (node (node (lf 6375596055) (lf 864790092018352180) (lf 6375596055) (lf 6375596055)) (node (lf 12953526449) (lf 1103483074781839396) (lf 12953526449) (lf 12953526449)) (node (lf 15369789603) (lf 7674728322658879438870) (lf 15369789603) (lf 15369789603)) (lf 3383707)) (node (node (lf 3288653861) (lf 981884782781349942) (lf 3288653861) (lf 3288653861)) (node (lf 8043708269824413548682) (lf 972852292208459784) (lf 8043708269824413548682) (lf 8043708269824413548682)) (node (lf 974947) (lf 7969822198936891752496) (lf 974947) (lf 974947)) (lf 100064887177270)))) (node (node (node (node (lf 1138821) (lf 112157702848523) (lf 1138821) (lf 1138821)) (node (lf 102815948431523) (lf 8486367067296275890234) (lf 102815948431523) (lf 102815948431523)) (node (lf 8707800064226900869260) (lf 7969687068957837836296) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 2007253) (lf 8191264197013148352568) (lf 2007253) (lf 2007253))) (node (node (lf 1187979) (lf 8412490002516081475612) (lf 1187979) (lf 1187979)) (node (lf 3691421747) (lf 963886876946251860) (lf 3691421747) (lf 3691421747)) (node (lf 52232641372183) (lf 7453178237092054122508) (lf 52232641372183) (lf 52232641372183)) (lf 3195163)) (node (node (lf 5972860937) (lf 819749697698054188) (lf 5972860937) (lf 5972860937)) (node (lf 136902151184565) (lf 134699301371912) (lf 136902151184565) (lf 136902151184565)) (node (lf 15101305037) (lf 999900278654697492) (lf 15101305037) (lf 15101305037)) (lf 3244369)) (node (node (lf 123158188507280) (lf 1008905281033994292) (lf 123158188507280) (lf 123158188507280)) (node (lf 14295802051) (lf 1103489672657010736) (lf 14295802051) (lf 14295802051)) (node (lf 15504007335) (lf 7453250307880231714852) (lf 15504007335) (lf 15504007335)) (lf 918828887084204043))) (node (node (node (lf 1409392645) (lf 116556688949259) (lf 1409392645) (lf 1409392645)) (node (lf 130304007577771) (lf 1008908578629353530) (lf 130304007577771) (lf 130304007577771)) (node (lf 14966989007) (lf 7969741112153366380552) (lf 14966989007) (lf 14966989007)) (node (lf 16577650871) (lf 8191291228506517274698) (lf 16577650871) (lf 16577650871))) (node (node (lf 1140957193) (lf 9150404801462079504412) (lf 1140957193) (lf 1140957193)) (node (lf 11363446580124630417428) (lf 8412697199984778100822) (lf 11363446580124630417428) (lf 11363446580124630417428)) (node (lf 8191327264458147414166) (lf 7231952416195958210572) (lf 8191327264458147414166) (lf 8191327264458147414166)) (lf 3522857)) (node (node (lf 102815008792731) (lf 954857686519414828) (lf 102815008792731) (lf 102815008792731)) (node (lf 102816283967642) (lf 134699569807372) (lf 102816283967642) (lf 102816283967642)) (node (lf 105785658223678075989245982) (lf 6125057705276382412822) (lf 105785658223678075989245982) (lf 105785658223678075989245982)) (lf 3318163)) (node (node (lf 6778363941) (lf 9150422830154240180278) (lf 6778363941) (lf 6778363941)) (node (lf 12027736550504854511622) (lf 1103490773510832196) (lf 12027736550504854511622) (lf 12027736550504854511622)) (node (lf 15906463915) (lf 7674737337554715590692) (lf 15906463915) (lf 15906463915)) (lf 963869285632622644))) (node (node (node (lf 1368199) (lf 119856096591962) (lf 1368199) (lf 1368199)) (node (lf 3154468903) (lf 963875880890449984) (lf 3154468903) (lf 3154468903)) (node (lf 15101206733) (lf 7674701293364533772296) (lf 15101206733) (lf 15101206733)) (lf 1040449)) (node (node (lf 1543675923) (lf 954848890426392604) (lf 1543675923) (lf 1543675923)) (node (lf 101717107957927) (lf 1117010363386036310) (lf 101717107957927) (lf 101717107957927)) (node (lf 123709622509781) (lf 972859988789870612) (lf 123709622509781) (lf 123709622509781)) (lf 3522869)) (node (node (lf 1279038238836817932) (lf 7527091336166825705524) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 106115691405471) (lf 134705073340436) (lf 106115691405471) (lf 106115691405471)) (node (lf 15101321437) (lf 7969786155846221561878) (lf 15101321437) (lf 15101321437)) (lf 3309935)) (node (node (lf 1368103) (lf 8486457137089800208438) (lf 1368103) (lf 1368103)) (node (lf 1613961) (lf 7674476113383164837896) (lf 1613961) (lf 1613961)) (node (lf 1957999) (lf 7969822193439333613606) (lf 1957999) (lf 1957999)) (lf 954863185889493046))) (node (node (node (lf 80999653353768227677749252) (lf 126453166243942) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 8781505959783715651750) (lf 8412679180088710447180) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 8043744303020015894674) (lf 855760899175251980) (lf 8043744303020015894674) (lf 8043744303020015894674)) (lf 3326221)) (node (node (lf 5838725143) (lf 85770363600924) (lf 5838725143) (lf 5838725143)) (node (lf 9076626847213796245654) (lf 1026943868799320160) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 1558295504352788506) (lf 891803990382395412) (lf 1558295504352788506) (lf 1558295504352788506)) (lf 3227973)) (node (node (lf 1564831) (lf 918833288486420532) (lf 1564831) (lf 1564831)) (node (lf 5033730115) (lf 1103492970386636836) (lf 5033730115) (lf 5033730115)) (node (lf 1876069) (lf 6493992588950267789338) (lf 1876069) (lf 1876069)) (lf 819740897712504843)) (node (node (lf 3288653833) (lf 9150593966940080570422) (lf 3288653833) (lf 3288653833)) (node (lf 42336231399437) (lf 6124994647185017716744) (lf 42336231399437) (lf 42336231399437)) (node (lf 811059) (lf 7969849220534656024624) (lf 811059) (lf 811059)) (lf 100064887291958)))) (node (node (node (node (lf 1204359) (lf 963886877818667092) (lf 1204359) (lf 1204359)) (node (lf 12550758563) (lf 918836586081779770) (lf 12550758563) (lf 12550758563)) (node (lf 5436465227) (lf 6789140484234552836104) (lf 5436465227) (lf 5436465227)) (node (lf 8121147447) (lf 7969885257028256448574) (lf 8121147447) (lf 8121147447))) (node (node (lf 1695889) (lf 8043591149838238384156) (lf 1695889) (lf 1695889)) (node (lf 12550840499) (lf 1008922872280514644) (lf 12550840499) (lf 12550840499)) (node (lf 119311441748119) (lf 7305649320498383061004) (lf 119311441748119) (lf 119311441748119)) (lf 3375389)) (node (node (lf 1261056277933637652) (lf 7527109346167288709164) (lf 1261056277933637652) (lf 1261056277933637652)) (node (lf 136352328261814) (lf 1103473177297993736) (lf 136352328261814) (lf 136352328261814)) (node (lf 14832738461) (lf 909834881834975252) (lf 14832738461) (lf 14832738461)) (lf 3391829)) (node (node (lf 2885984291) (lf 1035926877858742324) (lf 2885984291) (lf 2885984291)) (node (lf 15369609413) (lf 1103500667773452336) (lf 15369609413) (lf 15369609413)) (node (lf 16577781959) (lf 7231916400593078714404) (lf 16577781959) (lf 16577781959)) (lf 1008900883859898412))) (node (node (node (lf 11074084997) (lf 1026938371845161046) (lf 11074084997) (lf 11074084997)) (node (lf 130304007577741) (lf 9150611983537613340730) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040714443) (lf 7010555456314998652936) (lf 16040714443) (lf 16040714443)) (lf 16711884985)) (node (node (lf 5435957257) (lf 837755300114546716) (lf 5435957257) (lf 5435957257)) (node (lf 1098979476296319140) (lf 981902374967394390) (lf 1098979476296319140) (lf 1098979476296319140)) (node (lf 9076798001593970114710) (lf 7674737324360576057356) (lf 9076798001593970114710) (lf 9076798001593970114710)) (lf 3391789)) (node (node (lf 120409073901723) (lf 8486466138791496826924) (lf 120409073901723) (lf 120409073901723)) (node (lf 69823350956087) (lf 1103478675124649996) (lf 69823350956087) (lf 69823350956087)) (node (lf 122610245099727) (lf 7231862349700968775702) (lf 122610245099727) (lf 122610245099727)) (lf 3391845)) (node (node (lf 125905692565667) (lf 7896071254737473241142) (lf 125905692565667) (lf 125905692565667)) (node (lf 15503843527) (lf 1103512763877933126) (lf 15503843527) (lf 15503843527)) (node (lf 15235375275) (lf 7969930278730879074340) (lf 15235375275) (lf 15235375275)) (lf 1026919677798285323))) (node (node (node (lf 139273) (lf 123152819290123) (lf 139273) (lf 139273)) (node (lf 7449468967) (lf 8486511185782886891584) (lf 7449468967) (lf 7449468967)) (node (lf 1728595) (lf 7969876220142187741192) (lf 1728595) (lf 1728595)) (lf 925793)) (node (node (lf 12013723795) (lf 8265105201110486532124) (lf 12013723795) (lf 12013723795)) (node (lf 101717107859607) (lf 8486511200076538052698) (lf 101717107859607) (lf 101717107859607)) (node (lf 136904298930391) (lf 747687700647411732) (lf 136904298930391) (lf 136904298930391)) (lf 3359035)) (node (node (lf 121506572230797) (lf 8412535051706494795828) (lf 121506572230797) (lf 121506572230797)) (node (lf 864796144299327646) (lf 1103478675795738646) (lf 864796144299327646) (lf 864796144299327646)) (node (lf 15101305049) (lf 7969822184643240591382) (lf 15101305049) (lf 15101305049)) (lf 3391859)) (node (node (lf 6912663591) (lf 8265105215404137693238) (lf 6912663591) (lf 6912663591)) (node (lf 972891882010476680) (lf 738665108095533064) (lf 972891882010476680) (lf 972891882010476680)) (node (lf 13503521126143398363182) (lf 8191210143922015158310) (lf 13503521126143398363182) (lf 13503521126143398363182)) (lf 981884780365135883))) (node (node (node (lf 112711552868493) (lf 136348502524016) (lf 112711552868493) (lf 112711552868493)) (node (lf 4362477613) (lf 1026932873683042380) (lf 4362477613) (lf 4362477613)) (node (lf 1531270608053633044) (lf 936825693675880460) (lf 1531270608053633044) (lf 1531270608053633044)) (lf 3260687)) (node (node (lf 819742003734659206) (lf 7084360466799689891884) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 3825655861) (lf 123153758945376) (lf 3825655861) (lf 3825655861)) (node (lf 122610245001371) (lf 999890383049900052) (lf 122610245001371) (lf 122610245001371)) (lf 3260743)) (node (node (lf 14966579355) (lf 8412670159695316156468) (lf 14966579355) (lf 14966579355)) (node (lf 13624713411) (lf 1103475378334548006) (lf 13624713411) (lf 13624713411)) (node (lf 1603336999258325028) (lf 7453250302382673575962) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 954848892238331932)) (node (node (lf 3825508361) (lf 9150611981338590085174) (lf 3825508361) (lf 3825508361)) (node (lf 1495237412451287052) (lf 7010438362724686807048) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 2007267) (lf 7969930285327948841008) (lf 2007267) (lf 2007267)) (lf 963872584167505978))))) (node (node (node (node (node (lf 286731) (lf 102263910432826) (lf 286731) (lf 286731)) (node (lf 1400875) (lf 100064014762038) (lf 1400875) (lf 1400875)) (node (lf 121509793849485) (lf 8191029983444245594120) (lf 121509793849485) (lf 121509793849485)) (node (lf 2023603) (lf 8191210153817619808312) (lf 2023603) (lf 2023603))) (node (node (lf 7527046280383705464964) (lf 9329164400) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 1117004866230616140) (lf 106114751766673) (lf 106114751766673)) (node (lf 1098997070630109380) (lf 6124994649384040972300) (lf 1098997070630109380) (lf 1098997070630109380)) (lf 3277079)) (node (node (lf 1543675913) (lf 810742499382820908) (lf 1543675913) (lf 1543675913)) (node (lf 466997) (lf 125352782200932) (lf 466997) (lf 466997)) (node (lf 990912328639266970) (lf 936845484885409812) (lf 990912328639266970) (lf 990912328639266970)) (lf 3244363)) (node (node (lf 15101075615) (lf 8265105214304626065460) (lf 15101075615) (lf 15101075615)) (node (lf 15235342531) (lf 1103490771497566246) (lf 15235342531) (lf 15235342531)) (node (lf 9003074083391570215076) (lf 6272640672762163413028) (lf 9003074083391570215076) (lf 9003074083391570215076)) (lf 1008892087766876188))) (node (node (node (lf 1597579) (lf 1008922874092453972) (lf 1597579) (lf 1597579)) (node (lf 24741897609229) (lf 9150539925943575281722) (lf 24741897609229) (lf 24741897609229)) (node (lf 6375989323) (lf 7674584199774221926408) (lf 6375989323) (lf 6375989323)) (node (lf 7986798647) (lf 7674755370644922777670) (lf 7986798647) (lf 7986798647))) (node (node (lf 1433735) (lf 810733703289798684) (lf 1433735) (lf 1433735)) (node (lf 12282388627) (lf 1026937271729553492) (lf 12282388627) (lf 12282388627)) (node (lf 135804250415255) (lf 7453250294686092181516) (lf 135804250415255) (lf 135804250415255)) (lf 3211559)) (node (node (lf 32437539397651) (lf 8412580083304722071596) (lf 32437539397651) (lf 32437539397651)) (node (lf 1414164371814629402) (lf 1103489669972656136) (lf 1414164371814629402) (lf 1414164371814629402)) (node (lf 69825498701911) (lf 972891874627551252) (lf 69825498701911) (lf 69825498701911)) (lf 3359063)) (node (node (lf 12013838499) (lf 7527109351664846848054) (lf 12013838499) (lf 12013838499)) (node (lf 125907840311429) (lf 1103496270263746616) (lf 125907840311429) (lf 125907840311429)) (node (lf 1892581) (lf 7305739405685070168100) (lf 1892581) (lf 1892581)) (lf 819754097288069172))) (node (node (node (lf 882795696314450053) (lf 117657073221718) (lf 882795696314450053) (lf 882795696314450053)) (node (lf 1062944631225090188) (lf 102263038017594) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 1712209) (lf 7453313342881852227592) (lf 1712209) (lf 1712209)) (lf 16376496348)) (node (node (lf 14026940557) (lf 864776898818342940) (lf 14026940557) (lf 14026940557)) (node (lf 34638441930791) (lf 1008923972731666518) (lf 34638441930791) (lf 34638441930791)) (node (lf 66526963769431) (lf 765694402843820052) (lf 66526963769431) (lf 66526963769431)) (lf 3244337)) (node (node (lf 8043618171440365453450) (lf 9150611975841031946284) (lf 8043618171440365453450) (lf 8043618171440365453450)) (node (lf 69823216672799) (lf 134700240912404) (lf 69823216672799) (lf 69823216672799)) (node (lf 1008928926440472734) (lf 7969741119849947774998) (lf 1008928926440472734) (lf 1008928926440472734)) (lf 3359079)) (node (node (lf 125906229436549) (lf 864791192469504054) (lf 125906229436549) (lf 125906229436549)) (node (lf 14564335815) (lf 6051162634893771505672) (lf 14564335815) (lf 14564335815)) (node (lf 130857051963562) (lf 7305703377987562766374) (lf 130857051963562) (lf 130857051963562)) (lf 98963563118603))) (node (node (node (lf 614411) (lf 1035953267681312868) (lf 614411) (lf 614411)) (node (lf 16040468655) (lf 1026926276613275712) (lf 16040468655) (lf 16040468655)) (node (lf 14698586323) (lf 675616911396077580) (lf 14698586323) (lf 14698586323)) (lf 3326211)) (node (node (lf 3557007381) (lf 981870489130188828) (lf 3557007381) (lf 3557007381)) (node (lf 105015642742935) (lf 1035947769519194202) (lf 105015642742935) (lf 105015642742935)) (node (lf 16711950553) (lf 891802890870751252) (lf 16711950553) (lf 16711950553)) (lf 3162431)) (node (node (lf 4228112411) (lf 837768494254080052) (lf 4228112411) (lf 4228112411)) (node (lf 106115691389105) (lf 1103500666028621846) (lf 106115691389105) (lf 106115691389105)) (node (lf 15504023779) (lf 7969849206241004863510) (lf 15504023779) (lf 15504023779)) (lf 3187075)) (node (node (lf 1035927981061849222) (lf 963870384271835190) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 13893214411) (lf 855758700151996424) (lf 13893214411) (lf 13893214411)) (node (lf 16040911023) (lf 7010591507102250238000) (lf 16040911023) (lf 16040911023)) (lf 1026920779659116598)))) (node (node (node (node (lf 548899) (lf 105562176995392) (lf 548899) (lf 548899)) (node (lf 10994520702000933650442) (lf 7896071256936496496698) (lf 10994520702000933650442) (lf 10994520702000933650442)) (node (lf 130305886822541) (lf 6493947543058389352456) (lf 130305886822541) (lf 130305886822541)) (node (lf 1108019663920054450) (lf 8191237175415384080440) (lf 1108019663920054450) (lf 1108019663920054450))) (node (node (lf 647185) (lf 136348771008632) (lf 647185) (lf 647185)) (node (lf 105564995960976) (lf 8486466160781729382484) (lf 105564995960976) (lf 105564995960976)) (node (lf 52232775721031) (lf 7969669056758351577100) (lf 52232775721031) (lf 52232775721031)) (lf 3490073)) (node (node (lf 5972877321) (lf 7822239236948668891180) (lf 5972877321) (lf 5972877321)) (node (lf 106115288719541) (lf 1117019159881777254) (lf 106115288719541) (lf 106115288719541)) (node (lf 14832853197) (lf 891813885987192852) (lf 14832853197) (lf 14832853197)) (lf 3539277)) (node (node (lf 105563720745104) (lf 981883683269722164) (lf 105563720745104) (lf 105563720745104)) (node (lf 55531042086981) (lf 1103478677137915946) (lf 55531042086981) (lf 55531042086981)) (node (lf 13208400238163494748198) (lf 7305658340891777351716) (lf 13208400238163494748198) (lf 13208400238163494748198)) (lf 1116978478823964700))) (node (node (node (lf 7158066364012550996100) (lf 116557561593940) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1351106279510409228) (lf 963872583295090746) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449862223) (lf 7010510420318724866056) (lf 7449862223) (lf 7449862223)) (node (lf 16712130743) (lf 8191291226307494019142) (lf 16712130743) (lf 16712130743))) (node (node (lf 1695919) (lf 7896026204447548293148) (lf 1695919) (lf 1695919)) (node (lf 1482805) (lf 116556689178708) (lf 1482805) (lf 1482805)) (node (lf 122609976533143) (lf 7010555458514021908492) (lf 122609976533143) (lf 122609976533143)) (lf 3326247)) (node (node (lf 85232590831888008332066826) (lf 918828890439909420) (lf 85232590831888008332066826) (lf 85232590831888008332066826)) (node (lf 104466155454634) (lf 1103500665089097736) (lf 104466155454634) (lf 104466155454634)) (node (lf 105784551419033653416149022) (lf 6125012669280108625942) (lf 105784551419033653416149022) (lf 105784551419033653416149022)) (lf 3539291)) (node (node (lf 15235080355) (lf 8412553067204515938358) (lf 15235080355) (lf 15235080355)) (node (lf 56630687883331) (lf 1103489673596534846) (lf 56630687883331) (lf 56630687883331)) (node (lf 16040960171) (lf 7305793448880598712356) (lf 16040960171) (lf 16040960171)) (lf 954862086377865268))) (node (node (node (lf 581639) (lf 1008926169741606923) (lf 581639) (lf 581639)) (node (lf 3288719399) (lf 918839885556187200) (lf 3288719399) (lf 3288719399)) (node (lf 12396716473473078771728) (lf 8781478916191355863048) (lf 12396716473473078771728) (lf 12396716473473078771728)) (lf 1040505)) (node (node (lf 1712273) (lf 8265096193911231774748) (lf 1712273) (lf 1712273)) (node (lf 93696104730989123407855654) (lf 1026938371241181270) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 6510288981) (lf 891795194289242132) (lf 6510288981) (lf 6510288981)) (lf 3424565)) (node (node (lf 1279038238836817932) (lf 94566456623148) (lf 1279038238836817932) (lf 1279038238836817932)) (node (lf 96114251522628260181950494) (lf 134702522892308) (lf 96114251522628260181950494) (lf 96114251522628260181950494)) (node (lf 6510338137) (lf 6789194535126662774806) (lf 6510338137) (lf 6510338137)) (lf 3244399)) (node (node (lf 1026919682161262724) (lf 9150503894947532996662) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 1712325) (lf 7010393326728413020168) (lf 1712325) (lf 1712325)) (node (lf 15906676941) (lf 7305739406784581795878) (lf 15906676941) (lf 15906676941)) (lf 837769595577647158))) (node (node (node (lf 1663115) (lf 125352782102539) (lf 1663115) (lf 1663115)) (node (lf 12819226791) (lf 105561572900928) (lf 12819226791) (lf 12819226791)) (node (lf 14430134467) (lf 765688905285664780) (lf 14430134467) (lf 14430134467)) (lf 3195149)) (node (node (lf 46732801187861) (lf 1026906485403975708) (lf 46732801187861) (lf 46732801187861)) (node (lf 7010591510958326464662) (lf 8486529217773582450784) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1558297154224275530) (lf 792724797103849492) (lf 1558297154224275530) (lf 1558297154224275530)) (lf 3350935)) (node (node (lf 6375858207) (lf 9150449850652492824628) (lf 6375858207) (lf 6375858207)) (node (lf 106115624272048) (lf 1103486373316771876) (lf 106115624272048) (lf 106115624272048)) (node (lf 1892579) (lf 8191327228716233981974) (lf 1892579) (lf 1892579)) (lf 810733698323546123)) (node (node (lf 3825524773) (lf 8412724203990356328502) (lf 3825524773) (lf 3825524773)) (node (lf 1679437) (lf 999873890375335944) (lf 1679437) (lf 1679437)) (node (lf 974931) (lf 8781478938181588418608) (lf 974931) (lf 974931)) (lf 1116992772475125814)))) (node (node (node (node (lf 1204357) (lf 1117004865827602443) (lf 1204357) (lf 1204357)) (node (lf 11611234467) (lf 864793390553235514) (lf 11611234467) (lf 11611234467)) (node (lf 8707854109071898132620) (lf 6125057697579801018376) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 2007221) (lf 7969930289725995352120) (lf 2007221) (lf 2007221))) (node (node (lf 1187975) (lf 6715425576528734748700) (lf 1187975) (lf 1187975)) (node (lf 3959857203) (lf 981901275455766612) (lf 3959857203) (lf 3959857203)) (node (lf 103367511432038939215151126) (lf 7969687071156861091852) (lf 103367511432038939215151126) (lf 103367511432038939215151126)) (lf 3277083)) (node (node (lf 5973155861) (lf 9150404810258172526636) (lf 5973155861) (lf 5973155861)) (node (lf 105565532897460) (lf 1103464381204840456) (lf 105565532897460) (lf 105565532897460)) (node (lf 15101304989) (lf 936853181466918932) (lf 15101304989) (lf 15101304989)) (lf 3293521)) (node (node (lf 123158188490896) (lf 1026919678603984948) (lf 123158188490896) (lf 123158188490896)) (node (lf 15369543875) (lf 1103490772168654896) (lf 15369543875) (lf 15369543875)) (node (lf 16577847527) (lf 7969759141945038684196) (lf 16577847527) (lf 16577847527)) (lf 954857688331354156))) (node (node (node (lf 4630618117) (lf 981902372551442443) (lf 4630618117) (lf 4630618117)) (node (lf 95119232770189) (lf 1008908579568877626) (lf 95119232770189) (lf 95119232770189)) (node (lf 16040730831) (lf 6494019600652427411464) (lf 16040730831) (lf 16040730831)) (node (lf 2039929) (lf 8781623070961850581072) (lf 2039929) (lf 2039929))) (node (node (lf 3288473613) (lf 819740902544556060) (lf 3288473613) (lf 3288473613)) (node (lf 1387137825643986964) (lf 8486484176279750525014) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 9076798002144061571222) (lf 7453313345080875483148) (lf 9076798002144061571222) (lf 9076798002144061571222)) (lf 3195179)) (node (node (lf 102814874558611) (lf 9150539918246993887276) (lf 102814874558611) (lf 102814874558611)) (node (lf 1564735) (lf 1103464381473275916) (lf 1564735) (lf 1564735)) (node (lf 123710025195735) (lf 6272631657866327261206) (lf 123710025195735) (lf 123710025195735)) (lf 3342687)) (node (node (lf 6778429477) (lf 837769594705231926) (lf 6778429477) (lf 6778429477)) (node (lf 98531217821735768159698950) (lf 1103496271069052996) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 16040878283) (lf 7969885242734605287460) (lf 16040878283) (lf 16040878283)) (lf 981883680853491723))) (node (node (node (lf 1630343) (lf 1026943867054456843) (lf 1630343) (lf 1630343)) (node (lf 4228243499) (lf 963875881829974080) (lf 4228243499) (lf 4228243499)) (node (lf 14027432081) (lf 7969849198544423469064) (lf 14027432081) (lf 14027432081)) (lf 991345)) (node (node (lf 1812111379) (lf 9150539909450900865052) (lf 1812111379) (lf 1812111379)) (node (lf 101717107957911) (lf 117656200806486) (lf 101717107957911) (lf 101717107957911)) (node (lf 14564384981) (lf 999881586956746772) (lf 14564384981) (lf 14564384981)) (lf 3359031)) (node (node (lf 156132597465100) (lf 7822239241346715402292) (lf 156132597465100) (lf 156132597465100)) (node (lf 105015911309487) (lf 134706147213332) (lf 105015911309487) (lf 105015911309487)) (node (lf 123710025179345) (lf 7010591492808599076886) (lf 123710025179345) (lf 123710025179345)) (lf 3342703)) (node (node (lf 3691307043) (lf 954863184077553718) (lf 3691307043) (lf 3691307043)) (node (lf 1777873) (lf 7969624018563054534664) (lf 1777873) (lf 1777873)) (node (lf 69826572574823) (lf 8191183122324250886182) (lf 69826572574823) (lf 69826572574823)) (lf 963870384875814966))) (node (node (node (lf 81000833945388945089052676) (lf 126452897923174) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1450033) (lf 8486466156383682871372) (lf 1450033) (lf 1450033)) (node (lf 48933972254741) (lf 882782497342128140) (lf 48933972254741) (lf 48933972254741)) (lf 3162383)) (node (node (lf 5838921751) (lf 1116978477951549468) (lf 5838921751) (lf 5838921751)) (node (lf 9076653869361651826838) (lf 1035951067114553440) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 122610379350219) (lf 909818389160312852) (lf 122610379350219) (lf 122610379350219)) (lf 3162439)) (node (node (lf 1826975) (lf 7896161325630509187124) (lf 1826975) (lf 1826975)) (node (lf 5033746499) (lf 1103496268921569316) (lf 5033746499) (lf 5033746499)) (node (lf 195719848542276) (lf 7010501423015074758682) (lf 195719848542276) (lf 195719848542276)) (lf 819740903416971292)) (node (node (lf 3825524745) (lf 1008906380545622070) (lf 3825524745) (lf 3825524745)) (node (lf 44535388872717) (lf 6272568599774962565128) (lf 44535388872717) (lf 44535388872717)) (node (lf 679987) (lf 8191210149419573297200) (lf 679987) (lf 679987)) (lf 918836587893719098)))) (node (node (node (node (lf 1335431) (lf 981901273039798283) (lf 1335431) (lf 1335431)) (node (lf 6862972516324592599178) (lf 9150503897146556252218) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 5436465223) (lf 7010501413119470108680) (lf 5436465223) (lf 5436465223)) (node (lf 8523800679) (lf 8191246185913173721150) (lf 8523800679) (lf 8523800679))) (node (node (lf 1302667) (lf 8412526031313100505116) (lf 1302667) (lf 1302667)) (node (lf 12148170915) (lf 9150593983432754987092) (lf 12148170915) (lf 12148170915)) (node (lf 122610110881991) (lf 7969732107153134878732) (lf 122610110881991) (lf 122610110881991)) (lf 3391773)) (node (node (lf 10330573028832359645192) (lf 8412553061706957799468) (lf 10330573028832359645192) (lf 10330573028832359645192)) (node (lf 136352328261812) (lf 1103475376321282056) (lf 136352328261812) (lf 136352328261812)) (node (lf 8265136760400524181660) (lf 936856480001851412) (lf 8265136760400524181660) (lf 8265136760400524181660)) (lf 3424597)) (node (node (lf 2886000675) (lf 1035926878798266420) (lf 2886000675) (lf 2886000675)) (node (lf 13758931077) (lf 1103512762401538096) (lf 13758931077) (lf 13758931077)) (node (lf 16577781927) (lf 7305703376888051138596) (lf 16577781927) (lf 16577781927)) (lf 94565516541963))) (node (node (node (lf 13221568645) (lf 1035945571099918422) (lf 13221568645) (lf 13221568645)) (node (lf 130303739076749) (lf 1026922978078392378) (lf 130303739076749) (lf 130303739076749)) (node (lf 14966972615) (lf 7305703361494888349704) (lf 14966972615) (lf 14966972615)) (lf 1121531563521802424)) (node (node (lf 5436219409) (lf 9150422815860589019164) (lf 5436219409) (lf 5436219409)) (node (lf 134152768102578) (lf 8412724221582542372950) (lf 134152768102578) (lf 134152768102578)) (node (lf 1777753) (lf 8781559983183671934988) (lf 1777753) (lf 1777753)) (lf 3440941)) (node (node (lf 120409073868947) (lf 9150548925446248644652) (lf 120409073868947) (lf 120409073868947)) (node (lf 69823350956063) (lf 1103483073171226636) (lf 69823350956063) (lf 69823350956063)) (node (lf 1008928926708973774) (lf 7969732112650693017622) (lf 1008928926708973774) (lf 1008928926708973774)) (lf 3424613)) (node (node (lf 125906229436579) (lf 8265006136212335362102) (lf 125906229436579) (lf 125906229436579)) (node (lf 15503909063) (lf 1103512764549021776) (lf 15503909063) (lf 15503909063)) (node (lf 130857723248842) (lf 8191291207615796346916) (lf 130857723248842) (lf 130857723248842)) (lf 1026919680415924276))) (node (node (node (lf 79174032212100) (lf 1117015860944044043) (lf 79174032212100) (lf 79174032212100)) (node (lf 7449600047) (lf 1008911877164236864) (lf 7449600047) (lf 7449600047)) (node (lf 5839167571) (lf 7969885227341442498568) (lf 5839167571) (lf 5839167571)) (lf 925761)) (node (node (lf 14161207443) (lf 8412679153700431380508) (lf 14161207443) (lf 14161207443)) (node (lf 135802102669479) (lf 1008926170815397978) (lf 135802102669479) (lf 135802102669479)) (node (lf 16711885015) (lf 792723697592205332) (lf 16711885015) (lf 16711885015)) (lf 3391803)) (node (node (lf 14832345229) (lf 819754095744565300) (lf 14832345229) (lf 14832345229)) (node (lf 864796144299262110) (lf 1103483073842315286) (lf 864796144299262110) (lf 864796144299262110)) (node (lf 15101305041) (lf 8191183113528157863958) (lf 15101305041) (lf 15101305041)) (lf 3252619)) (node (node (lf 88859811120685952352403462) (lf 8412679167994082541622) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 1663051) (lf 747672307484491784) (lf 1663051) (lf 1663051)) (node (lf 13503584177088541343790) (lf 7305793449980110340134) (lf 13503584177088541343790) (lf 13503584177088541343790)) (lf 981884783653765174))) (node (node (node (lf 112711552835717) (lf 136347495825419) (lf 112711552835717) (lf 112711552835717)) (node (lf 7583703085) (lf 1035940071998275660) (lf 7583703085) (lf 7583703085)) (node (lf 1531272257522401300) (lf 972854491231715340) (lf 1531272257522401300) (lf 1531272257522401300)) (lf 3293455)) (node (node (lf 963857191810515078) (lf 7822230229749414133804) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 3825655861) (lf 1117015861346893920) (lf 3825655861) (lf 3825655861)) (node (lf 120410684874907) (lf 1071947978161569812) (lf 120410684874907) (lf 120410684874907)) (lf 3293511)) (node (node (lf 12819095703) (lf 8486457135990288580660) (lf 12819095703) (lf 12819095703)) (node (lf 14161584323) (lf 1103478676869480486) (lf 14161584323) (lf 14161584323)) (node (lf 195719848296484) (lf 7010555466210603302938) (lf 195719848296484) (lf 195719848296484)) (lf 963856087935844363)) (node (node (lf 3825606665) (lf 1026920779055136822) (lf 3825606665) (lf 3825606665)) (node (lf 114912724082885) (lf 7231799291609604079624) (lf 114912724082885) (lf 114912724082885)) (node (lf 2007251) (lf 7231979461982978293816) (lf 2007251) (lf 2007251)) (lf 981886979388424203))))) (node (node (node (node (node (lf 548875) (lf 1116994971498381370) (lf 548875) (lf 548875)) (node (lf 90067113590792198824411146) (lf 1116992771602710582) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 130305886871693) (lf 8781325793804024987656) (lf 130305886871693) (lf 130305886871693)) (node (lf 1859795) (lf 8781505964177399201848) (lf 1859795) (lf 1859795))) (node (node (lf 7527046286980976582794) (lf 136347898544135) (lf 7527046286980976582794) (lf 7527046286980976582794)) (node (lf 864788446912544912) (lf 8043744303011894837332) (lf 864788446912544912) (lf 864788446912544912)) (node (lf 1098999269653364932) (lf 6272568601973985820684) (lf 1098999269653364932) (lf 1098999269653364932)) (lf 3293463)) (node (node (lf 3825393685) (lf 6863008545114027376684) (lf 3825393685) (lf 3825393685)) (node (lf 8120639541) (lf 1117018060370149476) (lf 8120639541) (lf 8120639541)) (node (lf 999919527894007962) (lf 972874282441244692) (lf 999919527894007962) (lf 999919527894007962)) (lf 3342667)) (node (node (lf 12953297041) (lf 8412679166894570913844) (lf 12953297041) (lf 12953297041)) (node (lf 14161633475) (lf 1103496269055787046) (lf 14161633475) (lf 14161633475)) (node (lf 1892455) (lf 6494001601647080685604) (lf 1892455) (lf 1892455)) (lf 1026906486276390940))) (node (node (node (lf 1335443) (lf 1035944471588290644) (lf 1335443) (lf 1335443)) (node (lf 26941055082509) (lf 954865384040333370) (lf 26941055082509) (lf 26941055082509)) (node (lf 7449731147) (lf 7969732104954111623176) (lf 7449731147) (lf 7449731147)) (node (lf 7986667575) (lf 8191264204709729747014) (lf 7986667575) (lf 7986667575))) (node (node (lf 1695879) (lf 6863008536317934354460) (lf 1695879) (lf 1695879)) (node (lf 12550824099) (lf 1035944470044786772) (lf 12550824099) (lf 12550824099)) (node (lf 122609976631495) (lf 7969759128750899150860) (lf 122609976631495) (lf 122609976631495)) (lf 3227943)) (node (node (lf 50031738724379) (lf 8486367059599694495788) (lf 50031738724379) (lf 50031738724379)) (node (lf 1414162721943142426) (lf 1103490769484300296) (lf 1414162721943142426) (lf 1414162721943142426)) (node (lf 53332690001951) (lf 1071971067906097172) (lf 53332690001951) (lf 53332690001951)) (lf 3424599)) (node (node (lf 15235063971) (lf 7822257256844736544822) (lf 15235063971) (lf 15235063971)) (node (lf 125908377182341) (lf 1103500668310323256) (lf 125908377182341) (lf 125908377182341)) (node (lf 2040039) (lf 8781478931584518651940) (lf 2040039) (lf 2040039)) (lf 819754097556504628))) (node (node (node (lf 73735) (lf 1117010364661170262) (lf 73735) (lf 73735)) (node (lf 1062946280693858444) (lf 1116994970625966138) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 62128917192781) (lf 7674674271766769500168) (lf 62128917192781) (lf 62128917192781)) (lf 8523735103)) (node (node (lf 1187977) (lf 9150503880653881835548) (lf 1187977) (lf 1187977)) (node (lf 34638441930775) (lf 8486529212276024311894) (lf 34638441930775) (lf 34638441930775)) (node (lf 6510288983) (lf 792716001010696212) (lf 6510288983) (lf 6510288983)) (lf 3309873)) (node (node (lf 8043618172539877081226) (lf 1026915281496997932) (lf 8043618172539877081226) (lf 8043618172539877081226)) (node (lf 96111964126363120197550110) (lf 134701180551188) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1004422578034032798) (lf 8191102048734865047574) (lf 1004422578034032798) (lf 1004422578034032798)) (lf 3408231)) (node (node (lf 810742502000967812) (lf 8412634131997808754742) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 1712327) (lf 6124949611188743929864) (lf 1712327) (lf 1712327)) (node (lf 1941733) (lf 7969786164642314584102) (lf 1941733) (lf 1941733)) (lf 98965375549492))) (node (node (node (lf 1155211) (lf 125351842578443) (lf 1155211) (lf 1155211)) (node (lf 11745452199) (lf 1035933474928508992) (lf 11745452199) (lf 11745452199)) (node (lf 14295916739) (lf 693631310173995020) (lf 14295916739) (lf 14295916739)) (lf 3350935)) (node (node (lf 5704491029) (lf 9150593952646429409308) (lf 5704491029) (lf 5704491029)) (node (lf 135802505322663) (lf 1117012562409291866) (lf 135802505322663) (lf 135802505322663)) (node (lf 1117015867454570708) (lf 936838887815544852) (lf 1117015867454570708) (lf 1117015867454570708)) (lf 3277119)) (node (node (lf 6375596059) (lf 8265006135112823734324) (lf 6375596059) (lf 6375596059)) (node (lf 12953575609) (lf 1103473179177041956) (lf 12953575609) (lf 12953575609)) (node (lf 1876195) (lf 8191210135125922136086) (lf 1876195) (lf 1876195)) (lf 3219847)) (node (node (lf 1035927981531652230) (lf 8265123229802647207990) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 13758980291) (lf 882780298318872584) (lf 13758980291) (lf 13758980291)) (node (lf 131407076245678) (lf 7305739412282139934768) (lf 131407076245678) (lf 131407076245678)) (lf 1035927978913873974)))) (node (node (node (node (lf 77978150488493595035746308) (lf 105561572507659) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 102816082665643) (lf 8265006138411358617658) (lf 102816082665643) (lf 102816082665643)) (node (lf 8707854109071898132676) (lf 6789095448238279049224) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 2040053) (lf 8191246182614638837816) (lf 2040053) (lf 2040053))) (node (node (lf 647215) (lf 6641602571436743295004) (lf 647215) (lf 647215)) (node (lf 105564995944592) (lf 963886876006727764) (lf 105564995944592) (lf 105564995944592)) (node (lf 52232775720983) (lf 6051225687487578062860) (lf 52232775720983) (lf 52232775720983)) (lf 3522841)) (node (node (lf 5973155863) (lf 7896026213243641315372) (lf 5973155863) (lf 5973155863)) (node (lf 136901614297269) (lf 136347898544240) (lf 136901614297269) (lf 136901614297269)) (node (lf 14832853149) (lf 936849882931986452) (lf 14832853149) (lf 14832853149)) (lf 3178833)) (node (node (lf 123155906789520) (lf 1008905280094470196) (lf 123155906789520) (lf 123155906789520)) (node (lf 11953868503918561476612) (lf 1103483075587145776) (lf 11953868503918561476612) (lf 11953868503918561476612)) (node (lf 16040911075) (lf 7969741127546529169444) (lf 16040911075) (lf 16040911075)) (lf 85770362912779))) (node (node (node (lf 1089541) (lf 1117009265149542484) (lf 1089541) (lf 1089541)) (node (lf 97318390292645) (lf 981886981804605498) (lf 97318390292645) (lf 97318390292645)) (node (lf 14027448523) (lf 7305658325498614562824) (lf 14027448523) (lf 14027448523)) (node (lf 16577781975) (lf 8781587036667273412678) (lf 16577781975) (lf 16577781975))) (node (node (lf 7600842271574581133446) (lf 8486322014807327686684) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1387139475112869924) (lf 1117009264277127252) (lf 1387139475112869924) (lf 1387139475112869924)) (node (lf 135804116066455) (lf 7969786150348663422988) (lf 135804116066455) (lf 135804116066455)) (lf 3408169)) (node (node (lf 85232590957989897410068490) (lf 7896161321232462676012) (lf 85232590957989897410068490) (lf 85232590957989897410068490)) (node (lf 104466155454618) (lf 1103503963624030216) (lf 104466155454618) (lf 104466155454618)) (node (lf 105785658228184424664121374) (lf 7010456384819777716246) (lf 105785658228184424664121374) (lf 105785658228184424664121374)) (lf 3211615)) (node (node (lf 1351717) (lf 8486340043499488362550) (lf 1351717) (lf 1351717)) (node (lf 12027664488512300269574) (lf 1103490773108179006) (lf 12027664488512300269574) (lf 12027664488512300269574)) (node (lf 15906660555) (lf 7969876235535350530084) (lf 15906660555) (lf 15906660555)) (lf 963869285364187188))) (node (node (node (lf 1122439) (lf 119854284357643) (lf 1122439) (lf 1122439)) (node (lf 4228259887) (lf 954868681635692608) (lf 4228259887) (lf 4228259887)) (node (lf 14027448525) (lf 7231979435594699227144) (lf 14027448525) (lf 14027448525)) (lf 1040497)) (node (node (lf 14027202705) (lf 8412670146501176623132) (lf 14027202705) (lf 14027202705)) (node (lf 93696104730989123407855638) (lf 1035945569556414550) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 8120901717) (lf 909809593067159572) (lf 8120901717) (lf 8120901717)) (lf 3473717)) (node (node (lf 156132597514260) (lf 1116987274044571692) (lf 156132597514260) (lf 156132597514260)) (node (lf 106115691405495) (lf 134702925594644) (lf 106115691405495) (lf 106115691405495)) (node (lf 6510338129) (lf 7010555464011580047382) (lf 6510338129) (lf 6510338129)) (lf 3260783)) (node (node (lf 8412526040113556504708) (lf 918834387998048310) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 1777861) (lf 7231754255613330292744) (lf 1777861) (lf 1777861)) (node (lf 15906676909) (lf 7453313359374526644262) (lf 15906676909) (lf 15906676909)) (lf 954863185621057590))) (node (node (node (lf 1155085) (lf 126452897808486) (lf 1155085) (lf 1155085)) (node (lf 16040452263) (lf 1116998269160849472) (lf 16040452263) (lf 16040452263)) (node (lf 14430134419) (lf 792710503452540940) (lf 14430134419) (lf 14430134419)) (lf 3244301)) (node (node (lf 1237015) (lf 1035913684658733084) (lf 1237015) (lf 1237015)) (node (lf 9076653869361651925158) (lf 1026943867859796064) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1558297154224275482) (lf 828753594659684372) (lf 1558297154224275482) (lf 1558297154224275482)) (lf 3547567)) (node (node (lf 1302683) (lf 864790092957876276) (lf 1302683) (lf 1302683)) (node (lf 1597507) (lf 1103489671851704356) (lf 1597507) (lf 1597507)) (node (lf 1859779) (lf 6125057707475405668378) (lf 1859779) (lf 1859779)) (lf 810733704162213916)) (node (node (lf 2617548809) (lf 8486511180285328752694) (lf 2617548809) (lf 2617548809)) (node (lf 44535388921925) (lf 1071931485487005704) (lf 44535388921925) (lf 44535388921925)) (node (lf 974899) (lf 7305766433879904206896) (lf 974899) (lf 974899)) (lf 100064618856502)))) (node (node (node (node (lf 1335429) (lf 963886877550231636) (lf 1335429) (lf 1335429)) (node (lf 12550774955) (lf 8412634134196832010298) (lf 12550774955) (lf 12550774955)) (node (lf 8707854109071898083468) (lf 6272631650169745866760) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 8523817079) (lf 8191291218610912624696) (lf 8523817079) (lf 8523817079))) (node (node (lf 1302673) (lf 7822230220953321111580) (lf 1302673) (lf 1302673)) (node (lf 3959873587) (lf 8412724220483030745172) (lf 3959873587) (lf 3959873587)) (node (lf 103367511405016791359471638) (lf 6493992581253686394892) (lf 103367511405016791359471638) (lf 103367511405016791359471638)) (lf 3293467)) (node (node (lf 5973155849) (lf 819749698637578284) (lf 5973155849) (lf 5973155849)) (node (lf 1116998273120780468) (lf 1103466580228128776) (lf 1116998273120780468) (lf 1116998273120780468)) (node (lf 14832804045) (lf 972881979022753812) (lf 14832804045) (lf 14832804045)) (lf 3342673)) (node (node (lf 1335331) (lf 9150611980239078457396) (lf 1335331) (lf 1335331)) (node (lf 125908377182403) (lf 1103492971191943216) (lf 125908377182403) (lf 125908377182403)) (node (lf 16040911047) (lf 6789194542823244169252) (lf 16040911047) (lf 16040911047)) (lf 981879286095626284))) (node (node (node (lf 4630683653) (lf 981902375839809622) (lf 4630683653) (lf 4630683653)) (node (lf 97318390243469) (lf 8486529196882861523002) (lf 97318390243469) (lf 97318390243469)) (node (lf 13893198023) (lf 7969759126551875895304) (lf 13893198023) (lf 13893198023)) (lf 1693419988264353848)) (node (node (lf 5435957261) (lf 7084387479601361141788) (lf 5435957261) (lf 5435957261)) (node (lf 1387139475112755220) (lf 981902374027870294) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 9076770979996205891734) (lf 7674674273965792755724) (lf 9076770979996205891734) (lf 9076770979996205891734)) (lf 3309867)) (node (node (lf 120407060603027) (lf 954857687458938924) (lf 120407060603027) (lf 120407060603027)) (node (lf 35738356244535) (lf 1103472078054785036) (lf 35738356244535) (lf 35738356244535)) (node (lf 123710025195727) (lf 6493992586751244533782) (lf 123710025195727) (lf 123710025195727)) (lf 3514795)) (node (node (lf 55528894341157) (lf 7527136373262611120182) (lf 55528894341157) (lf 55528894341157)) (node (lf 14430036163) (lf 1103512763743715396) (lf 14430036163) (lf 14430036163)) (node (lf 16040878251) (lf 8191246171619522560036) (lf 16040878251) (lf 16040878251)) (lf 981883684142137396))) (node (node (node (lf 1122313) (lf 1035951068658057312) (lf 1122313) (lf 1122313)) (node (lf 7449468971) (lf 981890279399964736) (lf 7449468971) (lf 7449468971)) (node (lf 15101206673) (lf 8191210127429340741640) (lf 15101206673) (lf 15101206673)) (lf 991329)) (node (node (lf 1812127763) (lf 954848891365916700) (lf 1812127763) (lf 1812127763)) (node (lf 105015777091751) (lf 1117010363788755030) (lf 105015777091751) (lf 105015777091751)) (node (lf 136903762043093) (lf 747682203089190932) (lf 136903762043093) (lf 136903762043093)) (lf 3408183)) (node (node (lf 10537361549) (lf 7896026217641687826484) (lf 10537361549) (lf 10537361549)) (node (lf 7084410014100092207262) (lf 1103472078725873686) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 15101321433) (lf 7231952421693516349462) (lf 15101321433) (lf 15101321433)) (lf 3482023)) (node (node (lf 6912532515) (lf 9150539923744552026166) (lf 6912532515) (lf 6912532515)) (node (lf 1712265) (lf 675614712372822024) (lf 1712265) (lf 1712265)) (node (lf 69826572574767) (lf 8781478932684030279718) (lf 69826572574767) (lf 69826572574767)) (lf 963870381587218443))) (node (node (node (lf 81000834017446539126980612) (lf 126452293746699) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 3288719405) (lf 9150548943038434689100) (lf 3288719405) (lf 3288719405)) (node (lf 1531272257522516036) (lf 891789696731086860) (lf 1531272257522516036) (lf 1531272257522516036)) (lf 3211535)) (node (node (lf 84023517546408279781031942) (lf 6715425585324827770924) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 9076653868811560468630) (lf 1035951068054077536) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 122610245066955) (lf 936839987327189012) (lf 122610245066955) (lf 122610245066955)) (lf 3211591)) (node (node (lf 10671579287) (lf 8043735278220454035508) (lf 10671579287) (lf 10671579287)) (node (lf 6644359235) (lf 1103500666968145956) (lf 6644359235) (lf 6644359235)) (node (lf 195719848542244) (lf 7453223280784909303834) (lf 195719848542244) (lf 195719848542244)) (lf 837755301926486044)) (node (node (lf 3825606693) (lf 8486529194683838267446) (lf 3825606693) (lf 3825606693)) (node (lf 1495239061920104516) (lf 6493929528659879837704) (lf 1495239061920104516) (lf 1495239061920104516)) (node (lf 1666396739890462770) (lf 7305793455477668479024) (lf 1666396739890462770) (lf 1666396739890462770)) (lf 954865381221548043)))) (node (node (node (node (lf 1597575) (lf 981901276328181844) (lf 1597575) (lf 1597575)) (node (lf 1417261) (lf 918836587021303866) (lf 1417261) (lf 1417261)) (node (lf 6376005711) (lf 7231862342004387381256) (lf 6376005711) (lf 6376005711)) (node (lf 8523800663) (lf 7969930293024530235454) (lf 8523800663) (lf 8523800663))) (node (node (lf 1433739) (lf 8486313007608072929308) (lf 1433739) (lf 1433739)) (node (lf 12148170899) (lf 1008922873220038740) (lf 12148170899) (lf 12148170899)) (node (lf 122610110881943) (lf 8191093036038052151308) (lf 122610110881943) (lf 122610110881943)) (lf 3440925)) (node (node (lf 1261056277933621256) (lf 9150422824656682041388) (lf 1261056277933621256) (lf 1261056277933621256)) (node (lf 1531963) (lf 1103478674856214536) (lf 1531963) (lf 1531963)) (node (lf 1826911) (lf 936857579513495572) (lf 1826911) (lf 1826911)) (lf 3473749)) (node (node (lf 6644097059) (lf 1116991671688364084) (lf 6644097059) (lf 6644097059)) (node (lf 15369674949) (lf 1103486374658949176) (lf 15369674949) (lf 15369674949)) (node (lf 15503777959) (lf 7674638258362913259556) (lf 15503777959) (lf 15503777959)) (lf 94567329038380))) (node (node (node (lf 11074117765) (lf 117655261069319) (lf 11074117765) (lf 11074117765)) (node (lf 792728653582860428) (lf 1035930176393625658) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 16040714439) (lf 7969786148149640167432) (lf 16040714439) (lf 16040714439)) (lf 2007277)) (node (node (lf 9731940489) (lf 837755301054070812) (lf 9731940489) (lf 9731940489)) (node (lf 134152566751396) (lf 8486511197877514797142) (lf 134152566751396) (lf 134152566751396)) (node (lf 53332287348821) (lf 693636807732150292) (lf 53332287348821) (lf 53332287348821)) (lf 3457325)) (node (node (lf 6862900449933387776138) (lf 8412724198492798189612) (lf 6862900449933387776138) (lf 6862900449933387776138)) (node (lf 34638576148527) (lf 1103486371706159116) (lf 34638576148527) (lf 34638576148527)) (node (lf 8265145767599913156766) (lf 6494001593950499291158) (lf 8265145767599913156766) (lf 8265145767599913156766)) (lf 3457381)) (node (node (lf 99517413499013) (lf 8412580088802280210486) (lf 99517413499013) (lf 99517413499013)) (node (lf 8486466157489704943750) (lf 1103512765085892696) (lf 8486466157489704943750) (lf 8486466157489704943750)) (node (lf 130857723248810) (lf 8191327236412815376420) (lf 130857723248810) (lf 130857723248810)) (lf 1035926879402246196))) (node (node (node (lf 106507) (lf 1117015862219309152) (lf 106507) (lf 106507)) (node (lf 11879702699) (lf 1008911878103760960) (lf 11879702699) (lf 11879702699)) (node (lf 6107603027) (lf 7969930263337716285448) (lf 6107603027) (lf 6107603027)) (lf 794689)) (node (node (lf 12013756563) (lf 8486466129995403804700) (lf 12013756563) (lf 12013756563)) (node (lf 135802102669463) (lf 1008926171754922074) (lf 135802102669463) (lf 135802102669463)) (node (lf 15101272277) (lf 828752495148040212) (lf 15101272277) (lf 15101272277)) (lf 3440955)) (node (node (lf 120956816408716) (lf 819754096684089396) (lf 120956816408716) (lf 120956816408716)) (node (lf 864796144030826654) (lf 1103489670912180246) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 1013431976714764496) (lf 8781478923887937257494) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3408249)) (node (node (lf 127005875298467) (lf 8486466144289054965814) (lf 127005875298467) (lf 127005875298467)) (node (lf 99739700883462732043010058) (lf 765686706262409224) (lf 99739700883462732043010058) (lf 99739700883462732043010058)) (node (lf 110621361578709332299202606) (lf 7969930279830390702118) (lf 110621361578709332299202606) (lf 110621361578709332299202606)) (lf 1008906381149601846))) (node (node (node (lf 112711552966797) (lf 136348770959472) (lf 112711552966797) (lf 112711552966797)) (node (lf 7583834161) (lf 1035940072937799756) (lf 7583834161) (lf 7583834161)) (node (lf 121510330785989) (lf 999876089398591500) (lf 121510330785989) (lf 121510330785989)) (lf 3326223)) (node (node (lf 963870385950048390) (lf 7896017206044386557996) (lf 963870385950048390) (lf 963870385950048390)) (node (lf 4362543159) (lf 1035953266137808996) (lf 4362543159) (lf 4362543159)) (node (lf 999920078253867210) (lf 936842186350477332) (lf 999920078253867210) (lf 999920078253867210)) (lf 3342663)) (node (node (lf 14966579351) (lf 954862084565925940) (lf 14966579351) (lf 14966579351)) (node (lf 15235326147) (lf 1103483074916057126) (lf 15235326147) (lf 15235326147)) (node (lf 15906676933) (lf 7231952423892539605018) (lf 15906676933) (lf 15906676933)) (lf 963856091493089308)) (node (node (lf 1333096279248781348) (lf 1035927977370370102) (lf 1333096279248781348) (lf 1333096279248781348)) (node (lf 114912724082829) (lf 7305586267904576503816) (lf 114912724082829) (lf 114912724082829)) (node (lf 2007219) (lf 7305766438277950718008) (lf 2007219) (lf 2007219)) (lf 981886982677020730))))) (node (node (node (node (node (lf 286739) (lf 105562176880704) (lf 286739) (lf 286739)) (node (lf 10994466657705893576714) (lf 7527136375461634375738) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 121510062301325) (lf 6051225685288554807304) (lf 121510062301325) (lf 121510062301325)) (node (lf 1859763) (lf 7453367412465659838520) (lf 1859763) (lf 1859763))) (node (node (lf 7527046286980775231620) (lf 136348502573176) (lf 7527046286980775231620) (lf 7527046286980775231620)) (node (lf 105564995961004) (lf 8265105231896812109908) (lf 105564995961004) (lf 105564995961004)) (node (lf 1098999269854716100) (lf 6493929530858903093260) (lf 1098999269854716100) (lf 1098999269854716100)) (lf 3326231)) (node (node (lf 5972877333) (lf 7084369473998944649260) (lf 5972877333) (lf 5972877333)) (node (lf 532537) (lf 1117019159479058534) (lf 532537) (lf 532537)) (node (lf 15101305051) (lf 855785088431357972) (lf 15101305051) (lf 15101305051)) (lf 3457357)) (node (node (lf 15101075613) (lf 8486466143189543338036) (lf 15101075613) (lf 15101075613)) (node (lf 8338874188302428700867) (lf 1103500667102363686) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 61029808136231) (lf 6789149506826970382372) (lf 61029808136231) (lf 61029808136231)) (lf 1035913685531148316))) (node (node (node (lf 1597587) (lf 116557293158484) (lf 1597587) (lf 1597587)) (node (lf 1351106279510458404) (lf 8486466146488078221370) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 6375989319) (lf 6494001586253917896712) (lf 6375989319) (lf 6375989319)) (node (lf 16712130791) (lf 8781560015069509140550) (lf 16712130791) (lf 16712130791))) (node (node (lf 1433759) (lf 7084369465202851627036) (lf 1433759) (lf 1433759)) (node (lf 12550824083) (lf 1035944470984310868) (lf 12550824083) (lf 12550824083)) (node (lf 122609976631447) (lf 8191120057635816423436) (lf 122609976631447) (lf 122609976631447)) (lf 3260711)) (node (node (lf 50031738740763) (lf 864785693971841068) (lf 50031738740763) (lf 50031738740763)) (node (lf 105015911211163) (lf 1103492968507588616) (lf 105015911211163) (lf 105015911211163)) (node (lf 69825498701855) (lf 999917870841004052) (lf 69825498701855) (lf 69825498701855)) (lf 3359067)) (node (node (lf 11476983971) (lf 7896044233139708969014) (lf 11476983971) (lf 11476983971)) (node (lf 8412670172895966150788) (lf 1103503966845255736) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 2040037) (lf 7453340379872779288612) (lf 2040037) (lf 2040037)) (lf 837768496066019380))) (node (node (node (lf 188423) (lf 117656200593419) (lf 188423) (lf 188423)) (node (lf 1433647) (lf 8486421113790339317824) (lf 1433647) (lf 1433647)) (node (lf 12396644407632502292496) (lf 7969822176946659196936) (lf 12396644407632502292496) (lf 12396644407632502292496)) (lf 8523604031)) (node (node (lf 11879456905) (lf 7896161312436369653788) (lf 11879456905) (lf 11879456905)) (node (lf 31339772698647) (lf 1026938370301657174) (lf 31339772698647) (lf 31339772698647)) (node (lf 8120901719) (lf 828744798566531092) (lf 8120901719) (lf 8120901719)) (lf 3375413)) (node (node (lf 1286173) (lf 1035922479812231212) (lf 1286173) (lf 1286173)) (node (lf 96114251527134608856891438) (lf 134701314785300) (lf 96114251527134608856891438) (lf 96114251527134608856891438)) (node (lf 1843297) (lf 6494019608349008805910) (lf 1843297) (lf 1843297)) (lf 3539303)) (node (node (lf 1026919682631049378) (lf 8486421108292781178934) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 1777863) (lf 6272523563778688778248) (lf 1777863) (lf 1777863)) (node (lf 1941709) (lf 7010591501604692099110) (lf 1941709) (lf 1941709)) (lf 98965107228724))) (node (node (node (lf 1269899) (lf 125353654616164) (lf 1269899) (lf 1269899)) (node (lf 12819226795) (lf 1035933475868033088) (lf 12819226795) (lf 12819226795)) (node (lf 14295916691) (lf 738667307118788620) (lf 14295916691) (lf 14295916691)) (lf 3514795)) (node (node (lf 3556941829) (lf 1008892086894460956) (lf 3556941829) (lf 3556941829)) (node (lf 135802505322647) (lf 119855224062042) (lf 135802505322647) (lf 135802505322647)) (node (lf 1794139) (lf 972867685371379732) (lf 1794139) (lf 1794139)) (lf 3309887)) (node (node (lf 4228112407) (lf 8412580087702768582708) (lf 4228112407) (lf 4228112407)) (node (lf 12953575601) (lf 1103478676735262756) (lf 12953575601) (lf 12953575601)) (node (lf 15369789635) (lf 8781505945485701529622) (lf 15369789635) (lf 15369789635)) (lf 3416479)) (node (node (lf 8486322024707295297670) (lf 8486484158687564480566) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 14698520779) (lf 936823494652624904) (lf 14698520779) (lf 14698520779)) (node (lf 62129856716849) (lf 7674674293757002055728) (lf 62129856716849) (lf 62129856716849)) (lf 100064618741814)))) (node (node (node (node (lf 1106053) (lf 1026932871938015243) (lf 1106053) (lf 1106053)) (node (lf 11745468587) (lf 8412580091001303466042) (lf 11745468587) (lf 11745468587)) (node (lf 8117504253868195217548) (lf 7010456377123196321800) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 2007269) (lf 7674755362948341383224) (lf 2007269) (lf 2007269))) (node (node (lf 81605370723245044590002182) (lf 7822194192156302082076) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1466419) (lf 9150548947436481200212) (lf 1466419) (lf 1466419)) (node (lf 48934106488855) (lf 6272586616372495335436) (lf 48934106488855) (lf 48934106488855)) (lf 3162395)) (node (node (lf 3825377289) (lf 8412535047308448284716) (lf 3825377289) (lf 3825377289)) (node (lf 136902151184567) (lf 1103458883646619656) (lf 136902151184567) (lf 136902151184567)) (node (lf 15101305045) (lf 972878680487821332) (lf 15101305045) (lf 15101305045)) (lf 3211601)) (node (node (lf 123158188507292) (lf 9150593965840568942644) (lf 123158188507292) (lf 123158188507292)) (node (lf 11953940561512599404548) (lf 1103486374122078256) (lf 11953940561512599404548) (lf 11953940561512599404548)) (node (lf 15504007367) (lf 7010528450110397169700) (lf 15504007367) (lf 15504007367)) (lf 810742500255236140))) (node (node (node (lf 872488965) (lf 116557293273172) (lf 872488965) (lf 872488965)) (node (lf 97318390292621) (lf 8412724206189379584058) (lf 97318390292621) (lf 97318390292621)) (node (lf 14027448519) (lf 7674593206973476683784) (lf 14027448519) (lf 14027448519)) (node (lf 16577781943) (lf 8781650087062056714310) (lf 16577781943) (lf 16577781943))) (node (node (lf 1187857) (lf 819740901605031964) (lf 1187857) (lf 1187857)) (node (lf 1387139475112869908) (lf 8265123247394833252438) (lf 1387139475112869908) (lf 1387139475112869908)) (node (lf 9076798002144061571270) (lf 7010591487311040937996) (lf 9076798002144061571270) (lf 9076798002144061571270)) (lf 3457321)) (node (node (lf 87421711769747) (lf 8412670155297269645356) (lf 87421711769747) (lf 87421711769747)) (node (lf 104466155389082) (lf 1103512759717183496) (lf 104466155389082) (lf 104466155389082)) (node (lf 105785658228184424395685918) (lf 8191048005539336503318) (lf 105785658228184424395685918) (lf 105785658228184424395685918)) (lf 3277151)) (node (node (lf 3557138469) (lf 837769593765707830) (lf 3557138469) (lf 3557138469)) (node (lf 12027736546106338197510) (lf 1103496270666399806) (lf 12027736546106338197510) (lf 12027736546106338197510)) (node (lf 15906660523) (lf 8191237164420267802660) (lf 15906660523) (lf 15906660523)) (lf 963869282075574283))) (node (node (node (lf 1237127) (lf 1117012563684425818) (lf 1237127) (lf 1237127)) (node (lf 7449485359) (lf 954868682575216704) (lf 7449485359) (lf 7449485359)) (node (lf 15101206735) (lf 7453340364479616499720) (lf 15101206735) (lf 15101206735)) (lf 1040481)) (node (node (lf 1204243) (lf 8486457122796149047324) (lf 1204243) (lf 1204243)) (node (lf 93696104703966975552176150) (lf 1035945570495938646) (lf 93696104703966975552176150) (lf 93696104703966975552176150)) (node (lf 8120967257) (lf 936831191234035732) (lf 8120967257) (lf 8120967257)) (lf 3506485)) (node (node (lf 156132597514252) (lf 7084369478396991160372) (lf 156132597514252) (lf 156132597514252)) (node (lf 106115691405487) (lf 134704670638100) (lf 106115691405487) (lf 106115691405487)) (node (lf 123710025212113) (lf 7674638250666331865110) (lf 123710025212113) (lf 123710025212113)) (lf 3285391)) (node (node (lf 1026919682631049348) (lf 8043735279319965663286) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 14564237449) (lf 7453115184498247565320) (lf 14564237449) (lf 14564237449)) (node (lf 15906480301) (lf 7674674288259443916838) (lf 15906480301) (lf 15906480301)) (lf 954863182198259723))) (node (node (node (lf 42334217805837) (lf 126451354222603) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583343) (lf 9150539935839179931724) (lf 16040583343) (lf 16040583343)) (node (lf 14698569875) (lf 828739301008375820) (lf 14698569875) (lf 14698569875)) (lf 3293453)) (node (node (lf 3691241495) (lf 1116978477548830748) (lf 3691241495) (lf 3691241495)) (node (lf 9076653869361651925142) (lf 9150612004428334268512) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 1558297154224209946) (lf 882796790993436692) (lf 1558297154224209946) (lf 1558297154224209946)) (lf 3195205)) (node (node (lf 1302679) (lf 7896125296833490157620) (lf 1302679) (lf 1302679)) (node (lf 4765294659) (lf 1103490771363348516) (lf 4765294659) (lf 4765294659)) (node (lf 1859747) (lf 6272631660065350516762) (lf 1859747) (lf 1859747)) (lf 819740903148535836)) (node (node (lf 3825606695) (lf 1008906379606097974) (lf 3825606695) (lf 3825606695)) (node (lf 44535388921869) (lf 6051207670890045292552) (lf 44535388921869) (lf 44535388921869)) (node (lf 811091) (lf 7453340386469849055280) (lf 811091) (lf 811091)) (lf 100064014286859)))) (node (node (node (node (lf 1597573) (lf 963886874261880843) (lf 1597573) (lf 1597573)) (node (lf 12550791339) (lf 8486421110491804434490) (lf 12550791339) (lf 12550791339)) (node (lf 1695823) (lf 6493992579054663139336) (lf 1695823) (lf 1695823)) (node (lf 8121147479) (lf 8191327247407931654200) (lf 8121147479) (lf 8121147479))) (node (node (lf 1433745) (lf 7896017197248293535772) (lf 1433745) (lf 1433745)) (node (lf 12282405043) (lf 8486511196778003169364) (lf 12282405043) (lf 12282405043)) (node (lf 119311441748167) (lf 7010501415318493364236) (lf 119311441748167) (lf 119311441748167)) (lf 3326235)) (node (node (lf 1261038683465875464) (lf 7084387488397454164012) (lf 1261038683465875464) (lf 1261038683465875464)) (node (lf 136351858475188) (lf 1103472077786349576) (lf 136351858475188) (lf 136351858475188)) (node (lf 14832803997) (lf 1071961172301299732) (lf 14832803997) (lf 14832803997)) (lf 3375445)) (node (node (lf 2617548835) (lf 1026919679543509044) (lf 2617548835) (lf 2617548835)) (node (lf 14295867589) (lf 1103496269726875696) (lf 14295867589) (lf 14295867589)) (node (lf 16040911015) (lf 7010555471708161441828) (lf 16040911015) (lf 16040911015)) (lf 1008900880973791243))) (node (node (node (lf 9463472261) (lf 1008923970718318603) (lf 9463472261) (lf 9463472261)) (node (lf 130304007577765) (lf 1026922977138868282) (lf 130304007577765) (lf 130304007577765)) (node (lf 14966972619) (lf 6789194527430081380360) (lf 14966972619) (lf 14966972619)) (lf 16712130745)) (node (node (lf 3288473609) (lf 8486340029205837201436) (lf 3288473609) (lf 3288473609)) (node (lf 101716973740197) (lf 9150566962934502342742) (lf 101716973740197) (lf 101716973740197)) (node (lf 9076798002144061472918) (lf 7453340366678639755276) (lf 9076798002144061472918) (lf 9076798002144061472918)) (lf 3375405)) (node (node (lf 120409073885339) (lf 8412679162496524402732) (lf 120409073885339) (lf 120409073885339)) (node (lf 69823350956091) (lf 1103473177566429196) (lf 69823350956091) (lf 69823350956091)) (node (lf 123710025162959) (lf 7010501420816051503126) (lf 123710025162959) (lf 123710025162959)) (lf 3375461)) (node (node (lf 99517413499043) (lf 7822284278442500816950) (lf 99517413499043) (lf 99517413499043)) (node (lf 14430101703) (lf 1103496271203270726) (lf 14430101703) (lf 14430101703)) (node (lf 16040681643) (lf 8781559996377811468324) (lf 16040681643) (lf 16040681643)) (lf 1008905281637974068))) (node (node (node (lf 73733) (lf 123154362925152) (lf 73733) (lf 73733)) (node (lf 4228243495) (lf 981890280339488832) (lf 4228243495) (lf 4228243495)) (node (lf 1008921229322190992) (lf 8781505937789120135176) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 991297)) (node (node (lf 10403111059) (lf 8043744272225569259548) (lf 10403111059) (lf 10403111059)) (node (lf 105015777091735) (lf 8412724223781565628506) (lf 105015777091735) (lf 105015777091735)) (node (lf 15101272279) (lf 792718200033984532) (lf 15101272279) (lf 15101272279)) (lf 3424567)) (node (node (lf 14832345243) (lf 8264961099116549947444) (lf 14832345243) (lf 14832345243)) (node (lf 864796144299327662) (lf 1103473178237517846) (lf 864796144299327662) (lf 864796144299327662)) (node (lf 15101321425) (lf 7674674279463350894614) (lf 15101321425) (lf 15101321425)) (lf 3359091)) (node (node (lf 3691372583) (lf 954863185017077814) (lf 3691372583) (lf 3691372583)) (node (lf 1777801) (lf 693629111150739464) (lf 1777801) (lf 1777801)) (node (lf 69826438291535) (lf 7969849215037097885734) (lf 69826438291535) (lf 69826438291535)) (lf 963870385144250422))) (node (node (node (lf 95118293082253) (lf 126453166358630) (lf 95118293082253) (lf 95118293082253)) (node (lf 7583703087) (lf 8486511192379956658252) (lf 7583703087) (lf 7583703087)) (node (lf 1531272257522515988) (lf 909804095509004300) (lf 1531272257522515988) (lf 1531272257522515988)) (lf 3244303)) (node (node (lf 118209782210711) (lf 6862999537914772619308) (lf 118209782210711) (lf 118209782210711)) (node (lf 1515577) (lf 1117015860944175200) (lf 1515577) (lf 1515577)) (node (lf 122610245066907) (lf 972868784883023892) (lf 122610245066907) (lf 122610245066907)) (lf 3227975)) (node (node (lf 12819095707) (lf 8265096207105371308084) (lf 12819095707) (lf 12819095707)) (node (lf 13356277955) (lf 1103512761596231716) (lf 13356277955) (lf 13356277955)) (node (lf 1603336999258325028) (lf 6789149501329412243482) (lf 1603336999258325028) (lf 1603336999258325028)) (lf 954848888546885643)) (node (node (lf 3288637449) (lf 1026920778115612726) (lf 3288637449) (lf 3288637449)) (node (lf 1495239061920104460) (lf 6789077433839769534472) (lf 1495239061920104460) (lf 1495239061920104460)) (node (lf 2023669) (lf 8781541988576371720240) (lf 2023669) (lf 2023669)) (lf 954865384912748602)))) (node (node (node (node (lf 1204363) (lf 1008922873824018516) (lf 1204363) (lf 1204363)) (node (lf 26941055131685) (lf 8486457139288823463994) (lf 26941055131685) (lf 26941055131685)) (node (lf 7449747535) (lf 7305649318299359805448) (lf 7449747535) (lf 7449747535)) (node (lf 8523800631) (lf 8191327250706466537534) (lf 8523800631) (lf 8523800631))) (node (node (lf 1695883) (lf 810733702350274588) (lf 1695883) (lf 1695883)) (node (lf 12550856883) (lf 1026937270790029396) (lf 12550856883) (lf 12550856883)) (node (lf 135804250415303) (lf 6789149493632830849036) (lf 135804250415303) (lf 135804250415303)) (lf 3490077)) (node (node (lf 1269787) (lf 837764097147093036) (lf 1269787) (lf 1269787)) (node (lf 34638576050203) (lf 1103483072902791176) (lf 34638576050203) (lf 34638576050203)) (node (lf 53332690034775) (lf 999907975236206612) (lf 53332690034775) (lf 53332690034775)) (lf 3490133)) (node (node (lf 11208532131) (lf 98964503134260) (lf 11208532131) (lf 11208532131)) (node (lf 14295801989) (lf 1103489673193881656) (lf 14295801989) (lf 14295801989)) (node (lf 131407143297191) (lf 7969786163542802956324) (lf 131407143297191) (lf 131407143297191)) (lf 1116987274916986924))) (node (node (node (lf 13221601413) (lf 117656804786262) (lf 13221601413) (lf 13221601413)) (node (lf 1062946280693907620) (lf 1035930177333149754) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040845519) (lf 7010591485112017682440) (lf 16040845519) (lf 16040845519)) (lf 2007261)) (node (node (lf 1187981) (lf 8486367050803601473564) (lf 1187981) (lf 1187981)) (node (lf 134152768102564) (lf 1008923971792142422) (lf 134152768102564) (lf 134152768102564)) (node (lf 66526426882133) (lf 738672804676943892) (lf 66526426882133) (lf 66526426882133)) (lf 3506477)) (node (node (lf 8043492070650799079562) (lf 9150593961442522431532) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 69823216705591) (lf 1103490769752735756) (lf 69823216705591) (lf 69823216705591)) (node (lf 1008928926708973726) (lf 6789149499130388987926) (lf 1008928926708973726) (lf 1008928926708973726)) (lf 3506533)) (node (node (lf 125906229502117) (lf 8486367065097252634678) (lf 125906229502117) (lf 125906229502117)) (node (lf 14564253893) (lf 630578715964833800) (lf 14564253893) (lf 14564253893)) (node (lf 130857723052202) (lf 6789167522324991524902) (lf 130857723052202) (lf 130857723052202)) (lf 1035926879670681652))) (node (node (node (lf 221195) (lf 123154363039840) (lf 221195) (lf 221195)) (node (lf 11879702695) (lf 8486529200181396406336) (lf 11879702695) (lf 11879702695)) (node (lf 6107619411) (lf 8191327221019652587528) (lf 6107619411) (lf 6107619411)) (lf 3195139)) (node (node (lf 14161240211) (lf 9150548916650155622428) (lf 14161240211) (lf 14161240211)) (node (lf 105015642841255) (lf 1026940569324912730) (lf 105015642841255) (lf 105015642841255)) (node (lf 136904298930389) (lf 855774093314916372) (lf 136904298930389) (lf 136904298930389)) (lf 3506491)) (node (node (lf 1302559) (lf 7084387492795500675124) (lf 1302559) (lf 1302559)) (node (lf 860289795624386718) (lf 1103490770423824406) (lf 860289795624386718) (lf 860289795624386718)) (node (lf 1859683) (lf 7305766419586253045782) (lf 1859683) (lf 1859683)) (lf 3449251)) (node (node (lf 819750800901554310) (lf 963870383332311094) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 12175202411205714526218) (lf 792708304429285384) (lf 12175202411205714526218) (lf 12175202411205714526218)) (node (lf 13503584176538181550126) (lf 7010555475006696325162) (lf 13503584176538181550126) (lf 13503584176538181550126)) (lf 1008906378532012043))) (node (node (node (lf 6346382602072256233604) (lf 9060728944) (lf 6346382602072256233604) (lf 6346382602072256233604)) (node (lf 91882494649641645491191824) (lf 1117004865827897420) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 9003002018649834406084) (lf 1071933684510261260) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 3162391)) (node (node (lf 963870386419851398) (lf 810742498443296812) (lf 963870386419851398) (lf 963870386419851398)) (node (lf 466999) (lf 1035953267077333092) (lf 466999) (lf 466999)) (node (lf 999920078253867162) (lf 972870983906312212) (lf 999920078253867162) (lf 999920078253867162)) (lf 3162443)) (node (node (lf 14966841503) (lf 9150539922645040398388) (lf 14966841503) (lf 14966841503)) (node (lf 13624729795) (lf 1103486373450989606) (lf 13624729795) (lf 13624729795)) (node (lf 15906676901) (lf 7674674281662374150170) (lf 15906676901) (lf 15906676901)) (lf 981870490002604060)) (node (node (lf 1333096278577676296) (lf 1035927978309894198) (lf 1333096278577676296) (lf 1333096278577676296)) (node (lf 121509793849541) (lf 7674521149379438624776) (lf 121509793849541) (lf 121509793849541)) (node (lf 2023651) (lf 7674701319752812838968) (lf 2023651) (lf 2023651)) (lf 1008908580441292858))))))
set_option maxRecDepth 524288 in
private def p24086 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x17c09643af80960eba038c05d00e10f7e03183de875b012c1d643b380960eca1d8c04b0761076e02481da81eb011c07a43dd80c60f72039c05d00e50fd622283f48417018410543e180c60f82104c06104111c963af87248daf1d7c36b47358ebe1cea35cc7670d711a6e3b3869a8ce71d8c33946ff8ec61d22376c7630dfd1b8637686e08da31bb436846c18dda1b02358c6ed0d611a8637686a08d1b1bb4346471f8e6a1c7a384c7350e111a7e39a869e8e0f1d54383473d8eaa1cf22fac7690be91cce3b487428dd71bac3a947318dd61cca38ac6eb0e291cbe39887508ddf1d3c397465f8eca197a331c7650ddd17d63ab85f4801b198c006465f8cbe003279dc31f02c6094c1a24ecd80a23b32740c6291d010fa603583e8810f0194043408380ca020a15ec6130579077e02881de83cf01440f341e380a2078a0f0c05103c1079602881e4843701a410d44818c22120207cc04f01f103fe02780fe8203013c080408180ca020203fc06500fd0216032808481fb013c07e40fb809e03ea2c1c60f0b05121e308848689071844241447f8c2211fa242c61109090aee30982ba857f184c15f42b98c260ae231dc60d0c7538ee0338e3a827f019c09f413d80ce04f20a1c067028538de0288e369e7315b40154f378b8e190a79ac6cd0d7b1d5435e4ec7809e3b1a799c5cf047d3a16027816f1d093cc62aa818e877b014c1de46e78e621b9a382c6eb0e091a3e33487630d1d3cbe01383a69e3f01440b782d901f1016e02880c500b600541368f1e9e5b014478f4f2b877612d2359c6b3041519e64d783371405023e33c808e8d4f00dc02686a69caf00e472b4f298ca62b9a793c0cd1d5f10c405648b59d5e01d2452c8a5067222d2742ce8501f13c960278e8501f53c8e131828a9e43179c2244f1f8b2e078278ec0611d49199602280630cca3bea78dc6910de93c6624485449e2f1d643a24f1586e60f82380c7650e013c4e034825d01593c46064818c8a6319242984f0f86d2062a786c05104be02b2781c16300be3c0a785c0991e1302ac1444f0786c20d22782c0c901593c0e06a82c91d493c0622980ac9dff00bc03a4efd81320a2a77dc419008a0dcc1d74ef9808a0eba77bc70d08913bd605f80ac8cfb19f40474ef3843a0a22778c0951ddf029c14446738ce6023a3acc7670eb217d2776c64906911b963a786e49dd70254053828a9dd308741424e9b801a023c74d865e8d6b1cc435a475b809e05f424e80fa8de31d6c37846fd8dd61bf2773c36305153abe757808e846700f411981a1038919d633a808e9d3b0c7c0478e9d02513a8e0cf8ea29dcb192c5814205863e0812771c51f15e13a360288e8c9dc301841024edf81920da476846db8ece1b6a76ec36905dd3b6e1b482ec9db3097c76bc0c905153b5638a86eb0ce13b4e35a87310cdd3b4612f828a9d6b019406082351d693b3e01c8e4e9d9b097c0ef4ecb83fa3b2636686af8eaa1aba763c16f01f13a3612f8e8c8cf719ec04747198ece1c62762c293055d3b0e14983229d830a4c1564ebf852a0cfc1914ebd886602b275dc43f0a813ab605e8eac9d23013c0bd8e909d0b004c74246b3811e3a6c3594eb98aa612d275bc19b0b0e076a352c75b0d493a96023808f1d4a03d236cc7690db119ae3b2866a9d2b17d474a87369d6b00f403f4eb38d463ac63b286b29d5f19cc3b186689d5b019401b807e8ccb1bf404786650cf919de33b808e9d57023c1d786770def1d6c37b46a98d521cc437d4ea986e612441d946c58d8a023a753c06b085a02b2340c75b0d013a96340875b0ced1b1633d827f0cc31984362467f8ec619fa751c26b00a20b540ef46938e9e1a4a750c17101593a7e0d98aba8d231d9434846f38ec61bca74ec6911d371d9433a4e9984c20d6e1b3835a8283019c0a046a7817a016a341c6830e9e1a9a74bc17106b53a563b487569d2719843544e9185ae03e20e7c6a9011e198433d41c7838e00540e74e8f80a209ac746c19f03bd3a2e028826b033e0782744c01700520712743c359129a19344a44e85818a016a0a2c06702890d66325865312950d5e1ac80a706ad3a0e30883970a2a11fa737ce6f0db13a0630884d50c7539fe0d481ab0c1539f6092814c8d931d9c3644e7b8c260a5c15d4e798156150a73bc62b0c1a0c3c31d4e7584fa2502739c60d08c2135424046d38ed21b4a738c1d91bb939be3b486c69cdb117423b471b81e60b32345c75f0e35199e333868a9cd71c5c393c7690e4d39a638b87238ed21c8a733c0e3055d39961578e638d3a1b2e3af86ca9cc319344a24e5f8c4a131407984929cbb116c23a4e5b834606841984e59895612940704e57809a031c02d44b786fe12da371c7630dc5395604c80a90319394e37c8d278e9e1a0a2ccc58f0b32182a68fc1a3034a182a669cd2719a6123c68f4e5182e614f2727c0c51c9b013402d41938a2210520c7c193012a063a725c5cf0c85392606483690515391e13185e4896f01ac21a83e8896312dc30084b09c8b156c321453f82e606342a8864287f701ac1bc83fa8a7714fc054853a9c8705cc2ab84310a810fee1fd842d07d139060e181bb005538fe28c86428e731d9c39c4e3d8a22190a22ac44f08aa02b271dc0df027d38e62328467005538de0d3826503cd13ae28f845f09d538d60ec82fd03f9) (q (ReplayFast.packedGroup 6 0x42c68a4835852a01a4033884f055e1b1c424885d01e60b2441a8cc3824a335242eccc3063e32f2427c0670f6a1ec409280f31979212614a86d30db20c8c09288350e37189438d484580220c4404e80911c9a0bdc7b9809b00d6019c42290030a02140c28e845906be0a5480887b110920abc19f86cf19922f8c38f810b08ed211604d809110591fae22d879f898211da3c5c09b012220143cf885d0f16049442787eb105b141c0c647eb900a1e7c42e878b024a213c3f5806b00ce400c2808503108a147422c8463105a404631280f3098203942498e6908ed21760c3885ca01f117426580e9201b11dc805c2af20131b443904c8d80ca01a40338c8d1ade08846b84d7388c6140a434c06500d20da411e479f80d6004403480210f3e08744348f49039121a6804879f00ce21a41b28d7290d301ac03481b11e9221a2804d00b0fd51e7e804879ea0170cfc445500980ca01a41b48ea89ee7026c7b9458d8b1a182a43ecf950485217643e885ca00f06c47ed485190a20cfc3ed46db8db61b52802c6130c85400e0358067200311a42814ffd8c5218ea7fcc265034e07827fbc25f1ee93fce03082490cf53dd60cf81e09e8b15542a14ed38b0e0ec275bc5490a5d3a860bb8327027935260648ea099ff0da41434c8b81922fce0b980ac97bb09741444bd384ba08b4536c1a1043529a65e88a6d0c9a19445344a6d961a196c5364bd18ca6192c32b8a6a979f113c2ae4bcd809e3fda5e0c4d11f6516b61f783ed18e5003618c8171032218a426c83570c763fcc7fc862906ae05c40c8818b0a261834321831d09b20cc40338155026e04cc763835d014602ac123826b04c209bc00684b50c0a11ac068438398f6042c63140d18b86171c1f4400d8c52064426c863b1d8e062c289860d0c86051c1e2855d094a182c1c18313057a0f241e08d1f005600b42d6800d01a22f04081811119163adc6a44bc19782042c6318eb719852f0663d8eb719fd03467fe810302223542006cfff17ba2f4c5f98bd1179e3dd45e38bc1178a2f3403183ed06e20f7c02380d103361c140064bf39d6e041c5f94eb7816608840388ed304112f765df8bdd17b602cc0cd8f4497a72f4c6188c35016600c41108eb69fff2fd45ef810718793ff6662810b1a093fee0f88c689ff305c47e64ff780a612c27fac0cb017e31e27f9c29906253fc61f780729eeb10647ba426780d2099c0564fef896e171c2de4fed81a203546324feb808200aa7f4c2bd05320d5a7f3c62f0c1501e614185cf00f209020ccc2490332087c1034fe582ea035c0804fe382ee0c9c13383549fc318ac186863a851b08e40608082850f0a3404b82869fbf08fc120815b0ec93f761a6829f06553f6e2b085749fb3116c25e84769faf16247eac7330e6d3f4e28786429fa3143c23f4fcf88d213fa7e6c26706b93f2e26f8fc49f93030c22b4fc78da20ab243ac6070b0521be43a864d10dd3f16284846309013f0e14c83309f831c6439c85730bde11d27dfc46309093ef614c82bc9f7718c41774fb9873a3ede23084829f6b0e742434fb388c212027d8ce6f1d893ebe10a83309f5b142c1f384fc9f5714842774fa980be018c7cd845d0e521a2c23b4fa78cc61c3a2b3c5690ace00aa7d2c0eb02a13e8e36c86989f4308542de4f9f842a0caa7cec29306491116031805d088a0fda7cdc45d09e13bd60328ef49f33004c0e24f178a16140a6c0cf170b1134be01f808086970c7c1a54d2d9a5a05847cc4d2d9a5e34b40b48d809a5f059c0b1816b1a5d3e660b281631ac93e5e33586f49d5f05cc0658eae9ca7011c24887491ca603d233fc67f0cd13e56309860f03953e4e2b585ba806f00dc0404f9181ae3b1a29cc53908d213f27c7c4f71c753e362c083a7079a14242404f8b88d2141c29984fc9f13071c0e4829b05753ade128819b1d6d3e1e05a803307e601d27a4c5c51e91050609e814101be13f27c2c16f06ce064279cc171032138c62b78f389c4738c420e84271c4538c6718841b1c493e0e27385449f03145430886429eff01940ae4f7d8a2e190a1c0c3830702182a74ec06104a63a72359c06104a60c7c3594f0f81923c3a7bdc29705713de6066828a9eef10ec1de4f75883e32ea7b9c01f01f121f632c887c9ee3155c0c84f0f82de3c3a7b7c17d01f13db62e385c09ed7004c7264f6984c60a227b3c0a703153d961b38f5d81923d72773c2611dcd3d8e18f816302513d8614f83309ebf0d9c1454f5d84c20a2a7adc35101593d66130817f1e4d3d5e2f28f558ad617027a9c4d308c23a0a7a8c36f07593d3e24480fa9e9b17241214f4b887e3c827a4c5650b810c8614983209e8f0fcc0394f4584423ada7a1c2b703953d0668f81c89e7f18343214f3d892203d277bc6731ded3c8613785e49e2b1cbc2ed4f03863a0d5277fc36f075d3be672281909d6f01c476982069d531724120437d819606321bdc37d06f6182a45ac03d0476102c041476982ca19ca3b3c6d30d8d1d9611d864285e70bcc07d476380723932179c63105d90bae175860305e51aa635483ae8ebf017445a475781763c82332c4210cc9081603082048eab02e4223475380c63c52298c42b0a611d4612b8f028e9f012c75b474988463aa23a1c41b1df11cee02e8efe8253017c094407580ba01d2103c061040d04ae02f812a825b) (ReplayFast.packedGroup 6 0x30446c6836903ee3712608c1ed03e20da46cf487190aa0284049804d18be21c460881909ae703a45f44c11862239dc028804d1862013c600800f0036169c0e58c2503d230f41b18c5305921e8c0d987e2908718ac186884290ab233473b8c971822169442a8c1b0fa535ae3f381d910d934ae2478d30999b362c0fb8dc2983718a460d4cc383d207b461e47b18f623f6a65ec1f10222336a655cbf5020e2f7a64bc051009e013464b8bf10222330264bc051009a042c0838bda991b0a440d985611fb6188c74a4c1b80a6013c23084b4982316943ee84cb104b20940ec87cc9783169c0e548cd8142024c0c84855898a1f763ee81d910a921de315863a8fa720ec0ec87d290e30294050887090d30294050804f10d221dc466810b10e2356a466c877014a02844388e1690ef21a405280a1009e042408a8d6b10e33ff42a14869814a0284027804d1ffa150c62f8c49021a300a433c1db0d0603d242ecc491ab6040c68848518d920aba142c22d0509213e2868642909303a476286cf0e3e1faa422c1f103da3652421c051009e0a5c178483583e23792402c45b100a39a472f480581d23f62347c0b502ca05242748f470d1e2012011c017003a008c0148e39090520ae2b585c2904716747ba481d815202640c8481986f20fa2402c0d3029204aa27bc4f70289200e73f81de8fff13a409640d582c2035407a47fd808e05a433d47f986ca0caa3fbc25103b51fc626b855d179a11523f4c0fb05e91f863f080e301d223323f0c89b01ca25e23edcce319ce123c65f47d780a2078401080ac8fa318c430547cb89c23a0a3e2c5eb0bda40323dfc7090e7d083e2b2820f0b791eee14e82bc80fb173c03e82408f6b0e4c1d0802a8f17004c7974775807e021a3a3c06b00d23d522afc11701361dd43da878b0abe19343f8455f822e026c3ba87b50f16157c32688768abf026c0ec862300d6019403485c90b82090412185bf0abe09cc0d685d10b121d1c35882ff03f91e2e03580690fd221c414a81d90c461eec43385610b921e2c2df863b0ba2136c2708d811086116c41547bb80ca01a42e687ab0482090c3e28273035a0be47658ec08f6b01ac0348f490b511ec67e387408f57019403485cd037e090a3bac8030ca620143ba86590ffd1dd63e581171ee601ac03381870f2a1dd43fc87ab09be1fdc22d80e501e6404465e8ccd0a3a13a42ac85010ff91eae08b863b0f17027c04e806b00d217fc313878a8f4f03943f547a5836215ea3cfc06b00d216fc04f809d00d601a47ab409b822e027404d809106be0a241b5479d89b63ff23ccce031aca0b1c6ec479589b23ff23c5c5e50b85045e08b878b0f27194c32588828f1f137423f47878aea1e1639e86cc8f070a44733477f85220aba3b9c62d1e551db62878bc08ccf088c10f8caa838b325c1108d96822f3dcc04e809100d6004403480210c1a0c4472681df0eda0da41b281870ee6045c3d3877f038a1e3c33381b11e921eea333c0690ccd1dfe1b480690f063f7a08bc31106ca061c1b480910022393430682f7022e145c321877f0f061e6432c879c8f07004401088690b9a072a3bfc011004208740e287830cb2200c034877e8f0701a43ff877f835e199e6468667063e362460d81f11b2d199e6c78d330592360a08bc065002201a4010806702ba19042868241038a045c40e879501d206bc65f8cd90592337a08bc291022e1fdc80787fe822f0a4404880111c9a1e0c367877f0cce1c7c411879901d211740d7811708ee042c65f47839d8a0ab407481af0f251dfe3bf80e90cb220aa3bfc09100223934367871f0cce1b1c369806900ce045c3eb877d0f2620640d78cbf09b621223bec4cb1cd91dce3f086590fd11db604e802103be0c447b9879f0f561db43b980e30f491dce0088311012239343e8806701c61e9c3da81250ee603cc08381030f621354608477380ce34ac0ec85a50f7d1db63e88011013a00840ef87730eda13843ed877d01e61dfc2878fb50b4a1e140e5878703660764698477f8efa1dfc04f809b0f0614f4262851f1ad51eae3cf831105ee3dcc03480670f561dcc3ba876d052a0abc36386d309c21f5c3be87db88c218a47db83c109691f5e14a88508fa301ac03385091ae51eae3d5879f0022027401081df012239347b987d1109e137c2878fb30ff203cc6608bd503e20da466247d18122026c0c687ab0f3e3f2c41a47ab8f3e0c4417b87cb0f4a0a4c15786cf0d3e053409287db09c23f123cfc31105ee1de442287cb0f4a1f4414982af0d9e1a7c38f8773013602440358067031a053409287db0a0e3e2c28187d708b21e7a3bcc77901ca038c3d547798eda03a43bc4845908a0c4417b8f7301360244035806900ce1fdc3bc87ab052a0abc36386d3031a20d47c5881910a31894079885d0599211604e802103be3dcc4228775052a0bdc188876d055e1b3c33380110122393404d806900ce0d940c6811709c62124428484580220c4404e802103be024472682f71ee621143d38291055e1b3c333884f06d20d9408b84e3109233040f88cc49093212408582c919ed045e08b8be305922f6a427c09b01220632422c091013621140c688359ee60bdc188809d0042077c41a80910022393426c8f73013a026c034806706be213c428c85d1991213e03388490592330c428484997c6))) (q (ReplayFast.packedGroup 6 0x1c8434681188f7f18b41dd84ae87f30fe43df8578a02f00f4043493f929a193c49f5015897e132455d487d8caa21f2808cb050c9e2bba806c29f069a0cb27c7c03d010111ee38f847a9f1b06cc7ed4f8b871639727c2c07b04813d1e054835c9563148c558483f90fe215c291883e95f72a74326864b15512a7655586531559267e4cf8a998c9a193c54c499f9556196454e49919322267c326864b15ed267e4c88af90ca62bea4c8c64f0cb21954586498d933e26343268990933f193c32c899e8caf195432b864b14b925967a386550cae25927a3c98f0cba25aa7a2c01703953b4e2888f3e9d6f18a42574e9d88f23a5638f873e9cdf0bbc735c1751ccb035c09f4e5b8eba394e3648719055e17cc23b4dc380560a9c6dbc46d0c15369e22e8f9b1cd611d255ec5291579364605d8ef69af3029c0c84d759f3a39bc7604ca39946293c3268a4c9947194432d8aaa96a72d4c32d865d19452d4e5a9864f0c9a296a5a9ca6b0cb229725a8c45109c615721d1c3a3038307042c14b4d91de03ac554488796a22d343248b5290f321e43268653110d21e643f864b10f135be6b7864d0cb625b26b7c99f0ca225a26a4c16d015932ee3258653133d32de647864d0ca62682653caf10c9a2bb2651caf90ca2296a647c99f0c96267260dc64b153921f6325899090d7132425e898890cb01047c6485582c63a72359c1630d65199e31e887c838b199c0e24853883a3ada426c1691ca50d2e129834a908b107c3ab466581721992416c16d105920a60648f84904307cc42247ff82ca1ffa400c4291da51f0e05a8f468f4309846a4479b88b640423c8c1731e89081612982048f1f10843a9453182d614c23a7c2550e9d1d2602587488f13143c3c7473b8a1a21aa384c1a91f151afe20c8e948d6f05e442a464582f2370a2ffc2631c91083e2e4820e89df05bc07d40b181621cea222c299065502f60bc80bc87ef16442ff422989aa306a0e6c1791f1d053e3e1805f00c6017403084450b9217143cd8865036a08a435b86d9102620041fb814f194632442d583271976191465b414f87ee11142e288650f861e4402e806300c217243cd81b504521afc38483f9071620a435b86d91026200439383eb00be07346bc8d91029e00f428e808709de04dc42641cd87ee11142e288650f86017403180610b921e6c0da82290d6e1b64409880100be16ac10c81cd1b6e35d41938da70c8b191444043f7888a171443287c30f22017403180610b921e6c0da82290d7e1c241fc838b10520fdc35b872700be16c43c48c8f0f42147427c84ef10991e86221805d00c21e84653854d10411e262d884450b8a21943e1879100ba018c03085c90f3606d411486bf0e120fe41c588290d6e1b6440988010e4e017c0a7851d09de213427c8d6f1cb6073601e81cc829f018c02e879100c21e6c11486bf0e120fdc22186b70db2204c400869f0e4e017c3d08821029e214c426854d09dd053e02f805d029e1e2242cc8590c9e2202435c1370a01214e320813709fe1824198481380be01847ce47a18c82204a3bbc43f0e1709a405646c185220bec0a780e31cc911162e285c90f86111438586c10c9a1e82222c7c3101a1e442228821030e1f0c3c8880d0b8a017403183f9088a208443585c907d6062404288530fc20e2c071877690d7018c02e879107f20e2422288210c821374243480d8c9a196c40647a180ba01843d0886b036a08a2429c06300ba018463585b118ed20863c8864100c6017403085c90b8a1e5c42981b504521adc35f87270e120fe41c4838b1042121402f806308b2118c278884a902713742ae480f833e077a3c8c5c50f22171c40747918f22171c4084791902617243c84813a01a158443786530b4a204a806c06100ba06d4114900d0d75204e2e388128f23171c3c8501381d21faa3e4c1b30ae91f0e3e487c2a01b1cd42ba50038cb21f0a23fc4d308fd1f2632687c89fbf097c0f24fd783623f2e0ff8fdb1f8f1ce43564fa7804a004c0e54f8b85a2078a7b9c19f03c53d5e2f9847481a303442de400d86ca00327aac29906591fde0cd87f69e5f143c2404f2b82262f5227bc0c7051502f606f84f6806f02f401b4ecb8342072274ac37107da0f726cbc33106bd333666681f11b2d215621b88549d23035c748489b913622340d98890913706bc0d8889a905b055c416813e9d0715847ed85d31fad17fe2ff85f90c0a39fc734c25f03c1399e01f807e8cc72fa40848cd0871b0fcc01980b508360dbc7338f510dea1bdc3318711071a132c2234e6787e600cc05a84c1098a0e347d384469c2f130426284c7153503c61b7841b07e600cc7c3875f0cda03c437b83ac9c0707a45f74dd98aa6139c29e4dc389f204fa6cbc1ed1b351a3e28b8fb2806b00d43474d8b83e233d26c4c3691ef1360e3c2857a9ad71b3435781fe919b18142ff84b490ab13e42a048438e021a8a40fc6c905691f761f385ba8f6f15842b940a190aa136c3ee8843119a215431c80a50142150c6b5881f0f6e03a41818d109ad7193c608c65910fd233627088548fbb23342d287dd0cb235aa466c8550c72014402788cd182136064388d3e98230144026804f18522fc40828bda919b233469f810f19812336028810910e3040c67648698b9a190a42ac5a7119a21c442a8051001e006c43483110396) (q (ReplayFast.packedGroup 6 0x26560d781b11329243e8848959035e243a884c1b3036223d2883c1e503c20b6c73f51058c96194c478510382ee0c9c0a05101886e206287fc1a71e5943f6273813ea1f7164430550f984ae19ca87bc37308420eba191c295064532e60be80fe9913107c2148cb89907320c1618c88a1eb172485550f3818a05bc0c850f1834e09940ef50efa1b6079406d80a701f143b60f280a701fd05d606b8174a1d703140c850e9886a0dfc1de50e79ef6071a872c2631dfa391a867c5c5219d438e21585de9e2f0f9c78b50e184da079286fc17b01fd21460748850a1331064224492d925a4262396c52b02561a443964fc98b8e3cfa186c297061928be517833f13d53dee1858e7a8e0f0c2c7bd46e980821ba21fec3fd1f910fd625e83f50e0e397286ec16d02790d6e0b8835aa1b739fc0f150d98e120ef482e802905b6078a86bc4271ea1435603482650159434e21083730759434606b86449e7b05a479e50cf8aca16f2804cec520123f62866c56b1d05304642b8c110c9e215a702ce050b0e37f26a2c2c505863512620cc290b0e3102865cfd50b15432614a83350595217e10a844490af215c326885e9f433a0c10a90329d0717247d0459f8b3e17aa5a8c51116a132f630d8e828697058c1a543a38b9e0e8a656c507195904d6286813481e3011c078441183da32f2207c4110c82103a863c283050202b2862c7390af5430e0758ec49d7b032c75e50c19cfa398c76250b384c6322a823c663208d257e300860301c114e6286895f0a0614e40bc80aca0870e948594fcf812e35e26f0c16d0289377e15181449b27371c0f68c3e9b1f00ac099904292d70c244b54c1983863062656c5331f9d32961ca8465090932860338069066107160e28ddf194208946c746e980d61ba2482c17f06591f463e88de1195a088c6cf47d18fa2087c1128ca48fa3326c1108d9285430ce419b890482b30a843e84135826a05623e8c4690fa142fe12e82630b7905d60ba80fa8f8700cc3e150ad85320aea7ccd00d06ca3d5418b46638cc6043c0828c009c8300947cc46e986f200aa1c2c6eb0dd10bc61c283e885db0bc4176817b01f536de30790ad0c1e36dc7204c47988e37a40f88dd0a0ff025483f50bd84d60782825d04b0a0504be097816f01c142b614b87d085e70bcc1754d15a15a345260cd0b70575282631782a10c1520865048c191042361a85dc1af03f942e617880db0c1536de3188db6a16f0a6c14e802aa1670e5485842a1854242ca85ac2d30c1542be24c860a941342bc50450b3854600aa2f5c26d03c111d62f58474a1631eec15e829b005542be0fb81e91851269e19b8339134d42b66b1810318a528266e08821186d25ae181896a936f282419f89b6a14f18ac85350ab8a263cfa854c5c90c85187e30a861ea14f0a8c17650a582e6150a4afc50d09f9253e50183351485056623784fe80ef253c19f895e803b01dc00e8b5280ef183c851401d8b9201dc00e82150aca17242e085bd087201f42d18e4680ef183c427401d842a15942e485c10b7a10e4035860f07d2007410a85c900ee3d6c1978131015a0a0412081590c853d6e1a78f5aa1471724850c5130c8501de03b82830481427e55484c115a124b626684c71259427647f864d1205426e84d86510c9a249a84dc94b0cb624a284cc933098224ea6c1cd8305593dbe25a8f6f095d425e30a861715a5425630a86191405424e21b855ca123025c04a835c9ab303cc6ac508f84c20d72846c75d0c69422e07487c4a113420c5745087830e29a2842c1b111f5420e3268ae48c3f187430f89e0a1031c0438744938a52117c249507f8132151283cd07920fb194483dc65b15cd41e652b90778c9a295283ac51709010c16182830112b12a262618a8892d70c1c4b54fb389a63eca839ced5088d41c60d88d3a89271894249500fa01e2b7a653cca720df193c32c8b02a0db27cc835c64d13dd413e82786c6892703cc2495069836a418a833ca931c6b0a4417d900a8927124c27646b18e821ac471a430d861a0aea832c08f0dde14aa82bc29105f6415a831c1b3120535460818d50956b14842918ab49e6b3cd415a506183b23f5a780c6c90d111c960ec858889271c94249444d889a3c0282fc02908e1403e14882fb201d41761c083bca0b73a542bd4add95ba193456d431986320aea82cc65b157d415e07482ae9c8311ac720505581b603f2829c0cb032202a422b50518e4a13aa827c72709d940a614881af205141367f3803f02b9397e22f851f1cbd3f361988fcd0659402e074900a8efb1ca434580e90ef91c1e383871c9fcf057405f80828ac7183c2b18fe6844f09ec113504b886e150a824d03d065520162918804a08f356462381031a1d411607d82eaa0870cb41978069207941060338069065d40fe04c853ca07b0a94153802a9eff019c7bf47e9869a0a7c3f4503b835e0ab275bc4611d6d1c963928728a073147c4f14ab18a422ac275bc4d51d6d40de0f88c44a06b02a409f4abb8a522aea819c607065540c63c382b4a05f3f1c0fe502d83662da255bc45d08b62ada6d3c38b1b4d40ae32a8af0a0530be41564fc187163f02813c0bf00fd409639a8fda88f711ec39f50238c560c3c1764573871615ca810c6cd0e7a3f6a80fc2910c4617d280ec2910559406e3c282b4a017402c809501981e6) (ReplayFast.packedGroup 6 0x3c347898c690d5231aa279cc7f08521d2c06283d118e60dbc1d686f70e22110c0b783d70bce02ec3ab8c7b089634842a38549031a31f421b85410d6e13cc0ae474b89120f5c63d848f18c61bfe0b78f248bb700ec72743cf937a31a40cf80bb0dfe1c343a586f70e5e10a4025844b079e16147fc8f7518d609ac7f98c7102ce318c0fd81e305b231ba1e7c4290e863bec1d883cf18ee14942ed8c7c941b07a463389bd83e23b3c5df45db883626f43a586ff0dee1c341d7875706da0dbc1f585db18e526f612785e7083617622edc43700d6440427c84f518ca21940b1816118ce31c463185db03d231a22edc04f02be09ac17180ad1356031463781fb177d0f3e1b98c7706de31cc002836d049e179c05d841b009619f433d8ef70e2a1bac35a83eb0bb2176c2c2858718d20f3c63e910109ea219463381991ff231aa1e7c0bb0bce112c2a4864918f631c41e7826b135b2efc7ba81f718cd16d613785b49357057c76380d701fe31940b18c7106ca424400646a987a231cc1e483d518ea32242c3836f0d521d3c1608e848b273ec4761458d8b26163248fca11147e0cd44ff491793f6298c19a8a3a895312a44de833f141d12a619c83371355127e5088339066e26b224bc49f092e182a150c2a1120e245c19f892885430a8448a8335123d129625284a91cfd26ee4dd833f1419321e5f48ce703ee3412447c0951c99088e4478223043e321a447cc81044234d2446cf99111e03a44464f9981c6039447d4d1b8b5a346a690cf991a420fc463c4f9987e60fb463b4b27964610045934f7f8c1e184c0cf81ca874f01041d34f1b8c1a184c78d4f618c1a184c18d896b16753c6e18d896b173d3a6e3068613063625ac5b44401807e183c308840095df0fb45778e658e1e1c041ef4d6b85821d3a200c37908012bbe1f69098846b01c40c2c60d0c22184c11a8185097a130c4bf4185846a18343098d6b030908d6307860d046a061425f81b315dd08d6307860d0c2212f426182349ad712fc4c74d459daa1122619cff91fee090a60dc60d0c260c6c4b58b1e801300241d648cf85ee35143cc4177866205dc195489d919e03a444e48a381d2039445145b58c0e16d46cb49a9866e0ce44d44a2593ae289419a8a4e982b28ac4f1833514a50ffe1ff84f322012f1e28b8f7e96b71174072847688ff0e7423f4b358a1e13747da4021802200840e54b1589ba3cba4c4c2230442336a3a3c5c90e8d20ae2e78e3e824701ac034882a824304840918e9a92c301a40338f60914322844b08bc3043e2f224b0c2210446305a49ec5430a0e140a465c06900ce3f0a3a4c7491e361ffa450cbc7182a089461948959ad60ac23bcc06900d63d220e0c5cd074a0702371cff907ee16f2089c60f0c26044a333c4391e4101962fe802100d200440328ca10cce026a337c0b9016e2e5a11ac1b3154104de0d981af1279044e11a81c680fb17c41564071897601c42669127099e044408987790c1e184431e861300fa1a9c76780c5026e061433787e1131244b454d818b01561b8c86382448dc7183c30886131136038c842466f8d4e18343098187226e0c6c59d83d507920d1e5d1838d1741061630786110c262a540d98976826f031459a834680fb01c426684cf0222044c30686110c262c7c18d807d030e306a073c137201901f608881071626044c58f84bb00e21334267863f0bee184430985fb131201f425780e701c644cc4bb40e78c7e184489988ca80fb05bc309860d0636184403e889512ee14cc4ba8e651f322c54092896080fb1844071864b11a901c608881070226183c30686110c262284816912f12fe2a840d980e716b60614038913506d20d1c5918b17038e01040e58029034201f41d343479c9a3b3c01d8b6c80e30d84308860d0c2625fc3078aa103662cd458f8b17062e0d941b482c1164201c40aa8233162a442c58d4071963a0934309860f0c2218344bf8aa103662c5c0e3821d028e18fc31e815d161e090408f80b3040601c46ba86690cde1b8c33083470c9a09fa59ac6a71d9e2cd41ea83c916e60e345b74b5b8c1a184c18d8b5b21e62c7a816c60f0c1a18443098187226e0c6c2398b1f12fe2a84767902c9143228489551378c1a184c0c3831b226b2e7c1e88b1ea2670f142ae51278c22449c40a5131842a3f7254dc63f0fe202b2450c60d0c26133407480e51141262630886131312133446380e312e5100620083a69313183430989890c1a184454780eb11bd239647280eb153544be3068613099603a44c7512d8bee17ec0b9816f09651fc629b87f0a2571834308861312fe038c469512991a603a445047798c7e18443098778945f28bc57851278bee17ec027805309691de67bf8778a24b085410c81c88e4b188c392512382da3c427becec92175200e3088f7c85bf168440182df0c153a3e1358e8f03be06a415c480384d6200a108c2110661448614d82b8a23f03140c650b3887e42ca39dc3e70e75447621f84371f2524160bc8904a23711a4178511983b20a541654bfd808a011c0258bfc9bef106c20f8df6a22f18442848642a22b141c289813ea2271904120491b923606cc47b51118a2e121223fc46108fd443e03482691d7928465338a11067e26fa886c26b03bd442e101811f063e0cbc51150c98c46076486445158a2a121a884c0cb0ab9)))) (q (q (ReplayFast.packedGroup 6 0x19f4382867b0e5e065c63e81db0b0e31d487483c518ee0f0463c84e90d7e31ca0edc649011a438a0cbc2e918d2012406b8c6500be02340b1893d0cee1bdc33d8e93004e3ddc63a8587032e31bc161800b83b6002c1d7419799720ba463485870092035c632805f011a058c33d8e9301b603640098b3105820b743fb81db0c1631ac0cb8a0d18ce31b42b2912517a524f606c80d7085610a42128c7d18ea31dc72c90e88b5b057c2d6862d0c5e03fa2d6c0db01b22cc42b5860a85d3036c06c8b310b5a0ba4305856b0fff00940f045ad804a077a046c08d048e00942d681de8d2f1ffc63b45ad811a16b463f825b18e20b8c16a8c6318de167e084859e8b5b023412380251e59023600c801f18d2095c1258c7118da02343d0435b927a11bc2a2408d98d2092c636825718e2091c1ad825918fe10e463b843d18ea0dcc21f8c7d04a231ac12b8c71011a033c18e832718ca13a43ff86970e0a0f822c7c16b13560b5c63844ad82d205940b58c6318ca31c408a8e9118dd0d0602280530a9212ec20e8f4d02be2cc4339870d0eaa0d041c183eb00d60dfc21a84b709ce419424483bd095a03fc2c7801308de2822256c0450a923d340af9065091a03ec63144978b5a2cc42528c7d035206ac24b8c7b0a9231fc0d383c1079231cc5df83711fde11a473f84ad07050dc620f844318ee34841a083711cc916b601483bd21d2105c21d8c7718fa0f1c1e483c118f62efc63985ad0a920dc473287549d87096424885871d853b7e20f825b0ced35ae638816b18fa0324638816718c6058c63280d702be26ac1b482d301f6064419585330289349e0648e49051231bc11681f918cd33fe03584370886057c00880c9177e0f64786855518d207cc0c8874b86d231ba1a0cf4d088631dc6908419088d02de05b8c6904120b7e5068c6c816f0dbc2148585075e1bdc02584bb1dbe31b405b81f718ce0e0c75182d918e243c44d58a0f18d508260088bbf019a057c5988c6903e607b46378c6719fe0da4093c2371df10026004816b1eca31c2004cf4d0852012c12a8061011e19f469386fd024e08242c38c691fbe0b047ae8c630922002479e420980c20954214812700963d3433d8e930cfa1bf40af8ff30762318c2448f5d18d235ac07f412780963d3433d8e930cfa1bf40af85850e863fcc1d8800b18c6122407d80ff0546036c160874b0ac6076c6338fa718d20b6473d40bd84be0a2410e85d107ee106c1d48b31086e1acc63b8efb0dea1bec75887010e5e40b42cd908518d609543c786650bbe082418e8341024e31c463280bd05bd421612f821d086e31dc77d86f51d6240b4118911ca05b3fe40f08c6b032a3fb612a82068d6716140088bbf0d6631a412f8ff71fbe0a2c1448c67186617342d4830f03f231ba359c011177e161420d8f4d0096057c2c38c7f087e098c7a58c711fda3c4c0568c6b00ce066c3598c649fdb013c63181090bff17fc63743c39d261fda0afc3c318d200440b78bbf18c604240f88c6f02be31b42ff8c7e9e9b02e42cf4d89816e167e0088bbe8a5f16740f043c3878605bc63143c3814e14bc1608011177e057c63f83c302da05cc0cf8f751fda31f42cf858518ea3cf424884270d0e1bf41d8452f812a029c0ef8015033e39345df815f18fe0f0e63381f71e9a31b20bec48b21ae14bc37786f882bf057c0b7838282bf05f4053816f02da05cc0b88c6318ca31f4638810902be31bc6348d890ea212441e38c7482fb10ac1e18c7d02fa0e0a1e1c429083e31d41e18c7882bf042463780ed0706011c053815f1b1302dc05c8c6d1b1231e27f9c4910761057e0b88c7104b605cc63e8649085605b4632805f02be029c047867d0dca1bac7f985dd0b0a07947fc82c1069631aa7f9c0a71c9231b42f383d318f13d3604a85971ed23fe47a64feb800a31ac1d985851ff13f0e11682889f6b0b040ef4fb19c9a2efa7ccc43d07793d7612f8ff703ca1d2c633405b88320dc41ef4011879231d402d8c69002231fc7ae81eb03d231bc2ff8c6c9ebb3b3c6334f258b0a09946358047141e1bdc2ce83b118e9219e05580a70c9231f42ab8542800f0994635806104be31b41368c7f008e091c05d841f0bce19f437585d88007059c02382c9000219dc75286a5000e076a000c0010006219a77bc24704be09846348c7103360b24761c1db0d0603526c8c5e71b21322663182e318e128fe1e28c78927b05fc2db893d0a8928ee2c285e49423013406380ac941f01841298676937b106c20c841f18ea31dc63f859521d11d2e0fc81ed18de0b6463446ff86f63faa35bc17d01f513ce12382490496093c6358c6921fe31fa253c0c503ee2efa170c0c91ebd04060808c6280b7004402d8c7e802317440088c63094e0b8463644a787a231cc214874b07ae31ec7a886fb1d26395c63384a704be39240868c6e894f31a412c8587032e07ac0ed8c6f05920da47ae8c7085c3031472680c507a231cc3a58429009a00e463381e918d20f5c63d83d51ea231e437a86f70bce02ec75887110892112c690854918fa05cc21b90d5033231aa008c01107aa31e2008cc7f018a0f44639836f0dfe05bc3a5842916620eb437c86ef09e631b41eb8e571c9e3a1463d8c67002218c435b80ab1dae0d9c1b48c7118de07ac63482e107ee182c2538c7d02d6192442946b7809a) (q (ReplayFast.packedGroup 6 0x86c63682050032057c6c4834b015a022c631816100be047c023808d019e009c00986750d22001c160835f063a40f409680e109ce11b483f400780be001c634808b18c6058410d8c6d1b12113463a808d019e3a9424781f118f60d6e1eb8bbe83b7086c636800718d2022c63182c903b5086e10d8c7f0032007c0af8263011e3c141a5c21b18fe022c631816100be113463a8047011a105c21c843f0cfa31dc63e86fd06950d1610d8c7f0116318c0b0805f089a31d4023808d18da36241f0867d0dfa0d1421c843f18ee31f41a5c37309220eb21a2cc6d0116318c0038c69068a0b2463882c1040a047c01380130032007c0af834b0116318c598815f023e257c10d8c7f18da08141a282c1000e31a41648c7106b631f46c48161011a017c02383e10cea1a44067815f06be16dc18e869686b7007c00c8027002600942da835f207a370c1ad833087c3022c631800718d20d141648c71058231b4102821b18fe047c2268c75004e004c00c801f02be108463b85b706970d7c81e8d96868b31b4102844d18ea006400f815f068a31b40ed8c711b12086c63f808b18c6058402f844d18ea02340678ea509223d2c63e41db840a362410d8c7f000e31a40458c6302c2017c2268c75008e023400c801f02be0d2c33a87510b321c04244849118d631f40ed80ad0b6e31dc1b983e109ce41fa1a5c44d18ea006400f815f068b105c20d8ff5015908166c4821b18fe001c634808b023e257c6318161089a31d4067815f015609bc1348c7118d60b2418f82050b3204b4213841b09ce31f463c85451d7611b475c421b800e31a416f821b0156113463a800718d2161c0458c6302c2033c0af825d04c231ac638819b1dee0c7c1648ec30912123c3a7834518fa31ec3518f4d0d2231e46ec812c8437113463a800718d2161c0458c63019e006400f815f04360d2c0578f4d1b1204a40568c7918da0b241638431085a31c46378c7d18ee0d8c78187488697001c63482df0116318c0038c69068a0b1c63782c918e2086c0af8530868b113463a84290116318c0b0808d00be011c33e86fd0cf63a4c0038c690b0e002a10dc44d18ea10a40038c690b0e022c631816100be011c04682c10252082633d867d1d261bf40054129889a31d40458c63019e006400f815f015e3d340568c79086210b463e884d18ed001e0128007025236247348c6c8253001c0948025043609941358c6b18e208242cc421b800e1ffa094c44d18ea006400f815f0852106c63f8c7904da3af2003c025000e09ac0ef82d518de022c2cf8c62800f022c08f895f004a001c7a68d8918f231b4766825f1ef20a8c76e40078b0a31c42c885970b1a113463a8c7f0852022c631816100be011c04680cf0032007c0af867b0cfa3a9437386fd091212442478c7d18f6001c0948c6d1e4e0f5c63c8bbf1df631dc1e68cfe8253022c631858518e2165c63f85910b1a011c2268c7508520584046805f0cf61b9c0678ea50912001c2478c7b092231f439780250b3231ac094831d043608742e4911d0bbe113463a84290116318c0b0805f008e02340af83370d8a179c2a1855318f104a62268c750116318c02f8161019e0234752848f18f6124463e80470cf61b9c33a8691068a0d2c0944599889a31d40458c6300be0584067808d1d4a123c63d849118fa011c33d86e70cea1a447b18f3b0697051c1b08f30800f0584132800718d631e4433834a8b1b113463a8c7f0852022c631816100be011c04680cf004e009416082e918da36240ef90f10cea02ac6358691063e04b427380d0885f10bc63c453186c60d72296c1f118d903360458c630032007c0af8f59019a31c478682c918d1126e24d8382889b022c0088bbf078e0e0a1d7c6830fed0ba612f80251f690b7675282098582078a102c6950dce1ad40cd82c9040a09e479d408b8116082463f826d18d2004c04b826318da0b0e0f88fb084130b0c04580d718ca017c06d80d9011a2cc416e8c6d04be0ba41d782090b3231d2104cc69009210a433a8f4d041231e21d7c2e901160b74636825f18d2012406b8c6504ba31ac161805f011a24f433a86a900b22efa174c0d718ca022c16e8c6d04c231c412e8c6b063e097c634819b011a3ac410542dd941a31a416e8bbf004a036406d8b3103f631bc16c81e30b3643ea16ec08b012e3daa161c08b0156035c6328019003e058c63880110f4209ac5df8ffb18d9022e00f801902be0b0c056808b18e20ba46348a0d18da28445df81f318de0b5c1b19090858702640458c7105d231a45068f5f18d9076e20b843d087e10e463a8c7d058631da045c2e918d2012406b8c6500be02340b1808b011e076c20b843d087e10e433e8c7518fa31dc38282c389d21d4a0edc08b01b60364598858d0bca022a0cbcc6d03e22efa047c019003e057c0578f4d015a10cc63c408b81ae31940b182e918d202340678019003e057c63f808f015e3d340568c79085e10c463a8c7d0b0e1924045874d21c5022e7a68c79086231f42168c7709d2022c34986ef025614b40a385471ca9023e63f80d718ca058c1748c690092017c04685ad127a023c33b86ef0dee065c24481db100231d20edc48901ae31940b18019003e057c25584a118fa31ec324853110a6139c2748c7918ee113425b419781ae319402f808d02c60ba46348049127a) (ReplayFast.packedGroup 6 0x3c3463481db03ce31ac0f9828b1e4631bc1308c7f18e235ac50786f70d4a0ec43a7848905820b2408041db8006057c0358f0d03a904a620d8011177e3d34022820303e631bc1b18c711ad60b2450786a50fed02f612e8fc280130974142400398ea02ac0ed828b03aa3c24320808b082e02ac052809f00222efc0af8c330b2e31fc0048c791e4e31f405e812903ba349c1b38c6b18e2095432485df070a000a05ed0f11d1a090a004c0ab00222efc05e8c7d0012349c63541db81560a240558011177e076c11b8c6703f2392463741db9662190a0e7c36718e1022e0e78c6903b63c8c63f8587011631d20f3c25d0515022e0e78c6903b63c8c63f825902be014c1e283c7078231e463981e71e26022c6358c7d00c2074a045c011177e1614102808b21d1081663c815f06e2151c0c841e7887610d463e8c7700c6074a0edc1cf03ab31a40088bbf03e61d2a0e9c3c118e60f1c63d8011177e12b41a041cf8b0a097c7fb8ff91fbe073c63c8f790512090c2e685a907a639da0e7c5851ff231ac0af81d318fe097c3eb81cf18ea00445df80090d6631f20e9cf690b9230ca0e7c25f01be10ba0cbce7f03c1058637b8f4f075904b620d8efe825305a40b58c8881bf037c21e80f5892e14ba06fc0c902be1f5a047c15f0876023c12f80c90fad023e1e3843b18da023c04583bc819f3d34135826504da31c46358c7f02ce018476f408f9e9a00a41b6837706fe31cc63b84190bd631fc2f38aee811b0324636408b89560e0a044c0cd1ee60b641c1401f8aca160a00cc0fb01f2126425190b4800f001c636843302be00440658bbf03e231a4005c26d0b2e1f5a003c3d5177e0f4c63d81150bfd00162e482448007097c0ef8f7905823c1a000c44d18ea001c6328001084e108420d8c7d18ee31e427c8e428003000c63f808f18d2000463e8019003e00448598196800702240008c7d019e31b4005808b18c6023c6348005011a113463a858700060b8463840cf811e03365068c688113002c0478c69089a31d40458c63011a022406f8c7f0b0e000c0948c70811302ac005808f18d2000463e844d18ea022c63180cf01123d346c48c7918da0334131825d01ea31fc63586850b0e0f0a06fc00b011e31a40458c63011a033c137826918e231ac0b382c91e39002e0478c69000231f42268c750116318c0af8489091e31ec0058f4d1b12001463c8c6d0156154c066826304ba14f463f8c6b0b0e1fdc42180de8017113463a808b18c6123c63d8489011e31a40008c7d0032007c005816718e200442aa8bbf025a07c46368c8b06ce2072096c0ab0f21002e0478c6903aa31c4005812984c20b7a005c48902c2022c631808f18d2002c1638c6f05820754638844d18ea123c63d800718ca011c046815f0cea3ac40e9812918da0d8c7f1835518d60c74770821d050d04a60f8835a801712240008c7d0252073c63f812d087e28ec00541d5889a31d40458c63091e31ec244808f18d2011c04682c9039e31fc096867500160eac0478c690116318c02380cf03aa197c02b835a8017022c631808d008e19dc35286f7011e31a4226800b18e9073e094808f18d2113463a808b18c6011c0468587041205860008c7d000e319400c801f02be018c63b843709f241fc0564129825231b404b808f18d2004c1614129811e31a42268c750116318c023808d04c6097463f8c6b0b0e01840e787f6811f000463e844d18ea022c6318047011a057c04780ab04ca09ac12f8c6b18e231b403081671b1219f438280df02521224247853d0aaa31ea094c1290116318c047825f18da36241358c7102ce3c92094c00118fa023c1328c6b00c2023412f8c6d1b12022c631804704d631c40b3867d0e0a037c05580cf004a057c78c82dc81bf001c632844d18ea139c27c878f18ed023e0038c6501be009c0098019003e009459881df03c2164450440058032007c0af80af1e9a02b42188c78800300940008c69011e09ac7da800118d2023c135808b18c605a42268c750922001c63280df01ba0234067802516623cf434386fd02523a940308063000a31ac63b83b30b0a079c2dc82e50c1504a60128128811f0004634802518e2023c0b08d8918da097c094c1290b0a07820b0cc7102c2113463a80cf0116318c0478f3d0d0e1bf4340800118d205a4248800718ca0374023808d004a3a94507800518d60ecc1328585025a079c63f8fbb0c92211a0b0c44d18ea033c0458c63011e3cf434386fd0d02000463481690922011c04681611d4a283c7f54161800e319406f8b311b1231b412f91070b0a04a2047c00118d20ba46368d890582022c6318169089a31d4248802503c63c940ef40018116318c00082c903b631c2000ca0d18da113463a808f18fe161c0b0808b18c605a4248808d019e04a40008ea483b72834636844d18ea023c63f858702c2022c631815f05820b1c2988c6e82c3113463a808b18c6033c12e826118d631c416483af1e79023e5068c6d0116318c0b4844d18ea12440038c65011a033c0af8263011e04b475282c1059231c41b380c906aa04cc0c5412d80c2018c63585b718ed001e2268c750116318c023808d00be058410d8c6d068a36242c2800718fa109c33e86fd1fe5001e00f821b18da081400c815f1b120d2c056844d18ea001c070c41b1fe9001e0ed8c71003e))) (q (ReplayFast.packedGroup 6 0x41a221ec5bb0b8210f438544bd838e072c0d09112895b02fc69744ab808e059c33d44a784b63bb224dc26b03c90b962b082e51d2a15ca24bc62322310ca62e783291f0a40f2070c17301c111360e684b48863142c2a0442f852a1c6a20bc4df09010fde2b0872487c7131c6ac43e18da61c5a1e7c6111fa50f0e2ba878505650ece573812511e10bce17980f8875f06bc0d889928757133454843978b8216ec16dc2690bc9088e16d822319090e160648190841703cc105438383ca09ac19542b385260aca1bfd02105690ae615c86030c750dde2b0857286e30a5c6db436d8b8e38fa1adc46921b5007e2e2801e86ab07ec617434b8da20ac21a2c3a909690d0620d8448863b06d403ec7390d9201f42ba42e981d224ba172c4bd1f150b86319899085bf0a4c6c142dd8b2e43820bcc13d028605e427e42db80da088c69982251a8d0b4604b8f66858f227407280e312f50b0e05f8084851712dc1ec842d07d10a1601e815c84cb172479f42598ace06fc05b4255958608be32c8ad2845b13844c8421b853a03f2105c0e305f60464780877e841306cc81842058c82410c43a82bc83cf269c4dc41df8b8e1f720eec025002607220edd00d1fba0d3406b8ff905e907560de8fbc83a7074c07280e9113d074e46880e312f9073e0e788c901c625d20e7c0e501d22262093ce17024e13342678a86834f01ac21b8bf282bf23bc071899c824f385c0938ac0825311440c941279c2e132c54741238246333c6ab810f17fd048e0918be702123432091c1050206311208ac51f15a50436559852315b1040656d8ab515cd03d614f8dde8117411c04580f5198e04445fb40f58216041c5f040e19caa150a06fc6010c120bba067c60f10d1033662f8c610c92314a060c60d0c5639dc81182ef06d60fdc8578174817b0e5c28a40b78b9a160a04ec5c9042a1702047c3e71ed902360de82bc8117198c08681151e55006620e816b0ce500462f284390b81001e060822f17b9000e1f185c71f2500060008003019213cc63640018002006420e8c7d011631d40038011177e126c4de408b81c2000a000c08b18d200040038c630006025c0088bbf02be042463782d51d460d941aa8fbd06250006001808d000200445df81f703e2023c633819f18d1023e001809700222efc0f881df18d10006638808b18d2027405b8c730002018463581a700c631dc00180930dd2319c0478c6d094e000a05bc003011a027402f8c6500c631dc0308c6b00063fd405e86f3034e000c04b8ff90a5e02da05ec011177e000c04c8b310e1a07ec7fc8c6f0b2e164431782d118fe182c3ab84fb07d60bc204ec00718c6059c00180af012e00445df80450cee1bdc00c808f013a31b463981f718ce208c7ba80b798ea1614096409d800e318c0088bbf0006024c04880011662023c636810918de0b4416d809d094e319a04ec19f0dfd023e06480028117000c0088bbf019214b2003c0030192001a044c22d050d006663c80cb0005001e63680cd18da00445df800102be03e416c81fb18dd000e00180cd00222efc0018007048e099463581f718ce067c0448c7900c202740288001166207ec637808f18ea0064045859b0015023e0088bbf0b3a074c0478c7c803331cc0088bbf000607ec637800704da31fc0fb8c67011231e420f80ab008a0ea41b783d900323dcc16c8c63019e1bdc1d6848909221e4463e401980222efc022800102be2cc42c285910e86006437b80cf18c50226003826d18fe000c0088bbf03ee319c0fd8c6f078a0f4c1e58c7518f631cc05b8088811701440088bbf00022cc40fb81fb18ce31bc0cf8f7305b6002e02085811e861bfa003c051000636240088bbf008a057c0058c791d4e31dc031808b18ea10841b981f703f6001c6338c6f18fe3dd4751880f05b2093c2c28c7118c6059c755408b947e002e0018011177e002c63a841b011616142cb8c7f049e179c0fb8c67079e1762045c003002226b2005c59d01ea16740af843d0fad000e6368003001631e40458c6904be167406f408b801631e4636800300a6057c091808b083e106463f8c7704c601ac056408b824e048c05e8c6b04a201840088bbf03e631bc0058c791e9a31b40018053011601140af86770d4a1fdc160810118fe098c79180ad022e0d8c820410198da022c05e8c6b04a2002c63c8f4d00222efc022812700c219dc35287f70cf61ad433e86eb0336040413085df04160cfc6384127817a00445df81f318de31b47738d6a824702f4635819b04a200445df81f318de002c63c8f4d18da000c02280ab082e10ec21e8c7d18fe04042c7816918c50406030867b0d6a3bcc7f640bd80222efc0f68c67017a31b2005cc6d078a000e08081d50016001c001815f04be1f5c0918f0c820307740058011177e057c59881ed050e049c633400b800631d4045815f18f2040463b800b18d601a47898f0d18d2079c0278c6300222efc094866504ae073a094c167039d002e63a808b00222efc63c810118ee3bec37d8e9303b6002c63482510fee04a433282c103e6318c4d58c6e8017080c080800302be0fdc00585c283b7040463b8c7518f2076c0eeced118d1076e101808b00222efc77d86f51d62066c128866503e63c8c6378c7f1ad63fb41308ee8820331d463c841b00222efc7a6800301160114000815f00d6) (q (ReplayFast.packedGroup 6 0x65e01480170391037e06f81968d071a0c56b48e7a1ce1c1a470c8eb128a01bc53c48d98dee283a220c61108c6182a1dcc3b9088123565448a9491a305d47aa42ef853e0bbc19648c1847e22bc12043ab898e0eaa45ec189015921fe14f834d1cde40322c6c87f1d8915363268afe89e7194c77242ed89e60bb2099c29903aa3ebc099854c89a313442c6431986323cba45cc5110f9917862f085e3015922be01e81ca914f0a443d8420b898a082a451c2a71edd21fe092904e90f319041224873837a06dc015486d82de03fa1f8c3f110da0fbc1f68cb090db381c1f98cb287e332d470783f11c1121a66f0815c8633182418c4725827e07747de46b18362401c13c86b0801f003c3924685801e1a123a9c00f0ea510f6007843c8653003c1944259801e09620d3c00f034d081600782048017003c00546e9801e1ba2433c00f1535218e0078a0890af003c6e14843801e443a41fc00f209120ee00790c69073003c859482f801e363a28ac00f0a2905660078158904f003c60c4371801e0dc2412c00f1eb5208e00790b6902b003c85847ed801e40f23dac00f0f691f9e0078f128fcb003c6454267801e099a3f1c00f1de91f760078eae815b003c0564455801e1152015c00f00551f4e0078e3889db047c27642ef82ea0bba3e6c5cf200915362a68e8285af0b5c86f4141828214023e5cfc121191f1e2e78f3e878715841e147c18f0a401a3dec0e92035146628c8fc88f5b009482f47a3824a01bc0a8476f842a40cc04e43f987b60fe22dfc0870eea00f400f408f811e0c9c78b408f8b8e0f9c04785bf0ad63d2a39dcfad0e76181428583e7011e440c280454d801e38c22a5c2d521e10cf62e5833c8a07171c19ec51120090abe14882b08453182428141d790d20af2052c2bd0c121202051c1e9163102862e485bc81270a540eb833d0595014645182bc809f1334072847a803733ac5ef81ed19b5003e027800f05ee1f7443c879d00360144029c4e31ced014641187ec809f0bfc007404d80de08aa007c879001e210c027804d0115003e029800f0fba0c4418788430b4a024c02887ad0f7a1e8c0ec854a8127209440a854b0f9901463ee830f0622014c2d28843009a03a402887d309822fa41b481f110cd01460288c9719ed014e0078c110fba0c441878053009e13643148bcd096a11642d380a1014a028c04980e90fc617c410440a58f8219343e340a38522024a050c8270c9a20ba049c053009a03a415786cf0e3e11e41c4855707b1003e114800f0037215c0508659107d003e270800f0c76180420b400f8a1e169c3ee84e11cee169411480a30126013c026800f00360c440e580a510761f9443187bd0a9606cc0798bef04ca07c4144887e814b1f7418885a709c239dc05282290a9a1f8c3d185610412038c0c3876e8a9b07642a58839191a1eb22a5c051009e03cc64b8d42814b02942d2886d0c9a21ca052c4590fba0294049805109c21f2c73b88a710ae028422b86590a96153473887e6914f116420b48a589823972451c6091e5d22862848fbe913f3544682489d9c062fc244cc1110216331243fc051009e34d43e8c1ed1a79088e45087d10216088a43ac4e707d121a630484848de71bcc6b2486780a20134007801b187a37140f68bc11b3d214e888884d8c120aea421c4e31821201e4038da28fbb1f7432887dd0cb621fa411c64d0fcd203e0f78c169017189c31d48078b0e36923eec7dd101520060fb8c308fff1bcc6b147dd8c9a201a3ebc0411f111e8614a829312ad1e3e28b84868ecf1d9c167477787de02c23b4c64b20551d5e47088d90a52239a3a9c0671a911d463a88cb5017632a23a8c0b3016a379a27cc66b1f0d03d627c80f48e9f01740318c9089eb13d421b82f081eb03d43a6c32b0289185e4a5827914d50ec621483b08bbb107c12785e70bb9129e30b84a68e9710641f784471daa01d23a4c4dd0e87143c24347259c721212385c33f14251bfe6f8848f1bd91b6e1b786da8de71bcc248848d1c311bce70d848f1c3d1bbe582864d16011bae24786868db7012c2148eaa8d67192c354c65315011a8e2e781288d2f37942478d4a8d2b106c20f84191c4d00c601881491fe1112e20f85e70895154e2a984b28d2705cc2ae4409881234ba128c09d08723a0a0cdc19b04a2081a084c5c90ade084c2de4105821230fc0828be28213040c0848d06821f33246a9810f17f11a1e2168f971f0d1a1603487768b1f017c3b4453d8b1e14f445e45778ac206cc2bb468395762bc2340c1b120c5198e32688ae8cbf23cc32688ee8c2b1e6c56845ff883e36422f5c9890001177e76482008b6b0854867447b871611ec2b945ad891612346af440d8826399c2064415813202a40c5432387aa105217ec3230db60bf22cfc8c101c625a22cdc43907d116665f1810b1991164645188d501c626022a9c16f0aa5163e452853d8a7a230c19f88a68b1b11847e84567a0fa295a2a9d1090315150e89480e501c625fa191c335064514f619b83351165095e51088b901d6258a129c25704a636fa281c603096912a6254891682f305e428144a78c3218544f142a382d6129a0edc2a303b50bf617e90c88a7305cc7b8453187da016a20bc50f082d10b620d8f5087fb10b41fe452f80a24352296c4d31f711456234853889e70a8c85c44cf8556) (ReplayFast.packedGroup 6 0x186450686350eba039434d871902a22d6c08f8cad15c1024e02b808509a616a2042c6530c96280c02b852d0b4626ac0f186530c962bec4c88b0911e2135c26680e503b233da02bc2bd0c120a3c14d829d0756015c3da8a3f152a193c049811b01fa193430f8121033a075c0bc8913139602140d8838b20b5075e272812713e241c449f417983ae237c53a893b11ae06c403780e520b611e455b85ef07f205e20ebc1d70e2e1e9c45288c483af1b4c62f82cc833b234c5378933150e129c0d8806f0daa34dc64086b9221a3ab41158d3103e22fba090caa1159223a421783e10f4d046e32686470c29024e4d88a39144628a448e8a1b03620e2c07e88bb01e61dd469c40859162275202bc3ab057a0a741478a4511e62a0c4a6806f0126015c07e8c85010a1dd44508c8881270eac4798a83129a01bc52282bd051e075c02bcad5155a116c5028625110a23cc51282ff155203943d384c10e2e1c8436987230bea1a343508093059e12541ba811b02a20674213805700b20482645cd931b410eae3da8a3f07552a3e3298aab0f961aca1d5c309075528fe15e8609053628fc4c847b5857a0a7414d87b5003d129e5478a3b13a90eae32584a707562bec32986b30f963b92642c8f3150625345128c85191532463298a42917726c445d8a391452247450d80f30362322e0378c80991329144798ae9144a32140928d28990b2c140d8894c827b131c5694085810e0214009813c98ff1a9c72b82409877025481f419b9d66066a616cccd185a07a461d472585320cc40bb8724850b0a147f34c7d959a07644ef4c7b8b8a16a263bcc7707ed31e631181d92196401a63bcfd5200d31d61d382bc864b0c947cd8c6b84060f6c7a448d798d62a3a463c8d7118e117c46443f587160fd24f0c1f3056e2002458c9e10f4e22c2639c1e31ee6448246bc45d08b6235a638c7170da60b3a637c39d003d31b655a81e498d70e2c53a47bb81ca3052041c86901064132269c7bb09a52b0632d8b0293e327c45604ab7956e11e2452c38b11492f765ee8a7e98d3117460a4c678ac2305209ec095027931962b08588810700fc04149bb8c321f2a4d4c5c71f010cd619a89a91375318e19b8339135d30561c58e9d0ae527e67c88fcd02f60cb2217ca3913f210bc564435d865605dc1ae44c98992427a512cad501e62812505c6930315281e505833f0672281a505c9a3066e26d2041c08310d1043e082810e8107020c04a81448203193408049ad81563d1a1c3c609070d0cd65198a5d066a27ca4d3c097013217920f3cc1503ce0cfc4d38a0a821b04344d6497b8c9a25ea4dbca25134b26dc19b83391349064e22885c703252a5e54b8aa698bf28040798ad0988f270c32689c0986715ec7ed838b14f530661de83d898233b8c5704bf781520e5a554cad5155a1e6c47946159552280430a88ee87cb0f947b64bf3a09613fa56fca9f1cda2b7a5eec38b15512a5e3278a96979b193c4f7435186a23d52086c10d15c6147c56749ad821a2bd225cc4b3078e12e21c0c381096906f615f81bd13592f061f28f48977f355c6ff82c91b9d0d7e0b890ad06bd2cc640c839695df348468d8d1895cf07c4660420597b207a45ed41d7840a075a56cc18713212b5e806834d02ea0baa55ed0f105ba433a04dc8cb01352aee7458ff706d5157e465855e91a3193454648cf8a062642008c0110b790b5e16b88d0900320046618c2503e2367a400cdc51002363244fc8cf03e2227a467ccf70206350a1bece4506f907ce62388cf03de07cc61e48cf986207ec6e24799919e1e646ad82c91ba50c06329864b14060c045694ab5812e029c0c64ab19dde063254dc1fb03f207cc6c24a9585ee0afa08bc30b1196045a544c64d1505045632c89f28203045408043878c0e0e1a543ca8f01e6275253cc64d13f527c607989f082032afc57c85290201045655a8115020125de0798976937318ec30182ba92ef35746ab85e71a95214e07284c38ac211ea1d2c5ef08f1075e65281d7074a205225fc4bf12e6130c4bb47d78e9228840db805088ff143c23f4395872a1f5a413c1b320390e564298bc7072a209a47cc1f11bc51f5e15f87d710a5208e0d981b111f1096630189b8825f03f407f80d9025d02de3dd8259016e181c0464133919604ca018c0b50061112e05d844a8ed31da48084783978e208a17dc2fb0f05029628b80a48a73032c29c474f80be1d3a090c05f0241030618780c08bff093c2ff472d82ca1cb2078c0b501e105f6213817c84b31eac12c483fa08220fa413c827057d134e31683bb08c2134c7b74a3f94421e2251dc33f085d28861cf89838fa62c521f1c4d713050c6626e818706310c0618083e2943b03f42338f2e930711a429987be8993131c2668a8c897f132425f898294230a444d74a0f873e121a007c02b0722003a341cab10d05247e7aa84450262085c056449f893e247a46ad01511a904360868521157928362668aa29047214c15d839f0722208a504ca4b066a28724dec02708d63dba4dcc609053a3dba4d6c823057526ae14d82bc93270e2c525493d927a08fa4c4c0bf04810ece1d98a4292fb01bc075800082f3141c0bc497b8ca229824bac63315f525ae05583bc88af032c22b49638c6625aa4afc0970101255e874840e927b3e3c12049178a3e2bd20e4c5070c85))))) (q (q (q (ReplayFast.packedGroup 6 0x20fc3f686671f5e01e40bb81431c76129a417c8510d1204623b3c29103b21d9c8144823837e013a39ac27b03b23df481446bb867e125a113c1b3044e1aec3658735207617c43e447238e46208a413c10717cd208e530827b12450fee88083fb0ab920865e18bc903d22f121f4ce891c8240d41f442c599060b141648c9e82b303ec0ac80f8901f02fc7c747f187e61a8e33686f10dee0dbc096838f0b0a1a8a3e8c82312ce06bc49142438c82090c122825d09ed07ae0f588208d0724bc0d789788107145c7e290750f1e119c04145c780820e74765450b988631242748c0c82831f443418aca816f142c2e38141016d1afe30787748833106484086be883310641f68754872b1eb468f41978c861d942bf819703ba071c7a0839508e10a163b282848fa31a0c60847cb81fa03fc009888e86f7184c1bd8c748dff1bfc3e587d103d230b42478bf08fa3307c2478bee8f9733340fb81f11a551f1640e89a71af21792208c1110822042c66047698ed209f413d89208ed324c413c8a4c8dff1da42478d350fa22fd2379c6ff1a9916b62d686f288770f642ae843b20b91ed611b828686bb43c41ae826b08891eae0558efc8f4b34542ccc5990222041c5fc479386ba098422243859dd60e121cbd0f11fbe08f2178c2f1072d1dd62e58e3c8ed330b46cd474b83b203cc660473b885610a4706443388661792176c60105d9197e882865e8e4b074c2c885d3058d1c8e13c8e748383061c09341b9837207043c4471989c239da2b4cff9217a0caa1fcc3f90a8506e62e685690372160a0e0c60503821f4a35cc9891279115e22b83d88c57142c3e3443d8fe202b221aca8914fd00462b2801083f310d421e41f583ea07e2159c2b30c561aa67bd8a688d4715c42d441539cc6054a1c9c3930c5e21fa315c2b3060632da30ac30313390ace15982f70c56138c31d42b385ee39ec159437586060c1c4b642eb84fa09e447f40938362024a0fdce952025037e315860d01be0baa0fcccdb03f62f620fac1f503f22f7a190c3750c2907ae0f58a9b101e304a0f5c1f503d607e461342b386062632101c5c90d460acc0d68245047e01b410181531f460c82351c6c70d9e1b6434f832102a6080c0368ea88cff29143268a408c3f19345534619931a03a44cf40c1853e0d34060900c8c2b429c82245ef82ea2fca176c6050c120bb22f6c29f1f3d17a64c7886b12fd114e04c84531831178e2c8864d03a501ee03d839b0d4515b62698bd080071784001452d878e1682259cf910965134e3198991030e0142268c0291e890946128882e898f071c007405186120142217c21506b9094610c883e80a30b84128850300a109461288633067b2bec266833c84a326a402841d7899a075a047c3e7013a1dbc302808e80f308547cf825100f22092028c57100a1050e10a90cd0bc60d72028c2e10d660c2402883e5085e143c26e8a0f028606dc3c98982828710bc287805107ca1374507864b0ca6405c0ee8ecb11e20d640378fc50e4a0ecc0a18c93098e1db456940518d660c243258633197626441f2805100ae071a267c293142101461f281ad0c66014223cc38b08f1035603a867f01a9129e2b5886287cb18cc1f28a6888eb00dc69783d887cb0c24007413d8c96194c09e43cf8ac231e214bc2f9104d096614b8258865315b41f2408f811e1cea0e7c147039d0676033832882f317243a3911d107504862728ba480a32bec155838b0af61d0436884d2801f0b840bc864b00a2003c02b812119221acc31981b305be0e2c57d41218ca6003c898805702f218cc090417982a218cc3b4864b02a2003c2e48051079e0672028c2e11976014465d81790e0e10be31986530243425409040578c2217247e9400f8c66264402b870702f2192c217850f08ea133c1ac831d0eba194c25387410da23b0415685ed0c6a12ec243848108ce0e7c4418a43001e08647ee44a78af615d41c485e909a204f431a447580ae1c1c65d442f8d6611d42678633085e129c3a086d1055a17b4090442f926a0e2c217857a89a7164415a44a78f4a0e2c4ba44759302240c4b8838b0f4a10be39f871f099a0e2c23a87ca833b2a8c506819c82f30544279405780ae0b82049c1b311fd015e02b805100ae18cc18b84dd0eda05e202bc1510c9610bc26980930eba1ce43d2805707161aa2049c093094d134e48a892b126a13344dd44a78c6a194c84a405189ba014224ac38b0af510be3298b02881b06cc45343f98ca6074a1f0c0b50e950eae19b8a3c82a32f44042c08502a10e4e7ee900d1ff20e4a0a8c15105c10e861e8858282a32cd40a88b35009e0c2419e43939cd60baa1bac16f05d50676074819c867b18cc3298cb715f6074c0ce430187960f342ae42cd8456264214dcf0b100108ae2e2860f2141077e0ec8aa683af03ac0cec7c51cb618d20bcca1d060105061f381df0a1602741cb843f0152050208dcda11b8e07a46f140b787ce077c1cb89a708661032027c04f023602da0a8c64b0125046e02787ab07420e4c40a4093899a015a027c04f17a202163198ad8809f013c319870714d1015e3298aaa809f3ef402b8633009e0cf44c8405781362f42027c30900ae0214329864b01262a0408d864b02a222cc4eb804f099a17a43e541518c3204863258afb099a2a3a08dc64b0ed227ec47088eb1546) (q (ReplayFast.packedGroup 6 0x3d940334019812a30a402283f31eca01ac10e8f870ce21c543aa8547070a0064788803582de360200cc281043a3e1c3348dc7012a2df40c0883b0032094c12d82311baa190c41c843902ae33b46e98dcd006a35da00ccdc7016a017401786730032059c0b18dd31a7e35dc21b80d71f2205d428a82f3053e3782035cf651b8e02546148045016a0174017806b028e1f0c33486ed05123bc4123825d0ce600640b381631ba614c469f8d771b9a035c07a8f9080d73d946e38095185201141f980b500ba00bc035870f0e1a1c0414482470ce600640b381631ba614c469f8d7721a23732035c7550a8e2ac2033cdc700ce01a403590411aee36fc207831f0fe5016e0658c29193e370402d86f1019630a46e08c9f023a016e1f9866d0e061c440588845044237546df85b700b6373208ecc2907e600cc37b81eb19da04440818dd11a7e05640b7836f085a0e3c244857109de03fc73d8fa68197327c1eb83c91ba20e346e540af8d12047204ac41f083a375441c8dd281230fcc83987c2808f21c4614402f818a30a420980c5017e327c1e38dcb008e026404b809118521f9404a81eb02d206b40488099012e1f946e080cb1b9e00bc1b780af0cda19c437b86f10e2a10b4096838f108a18846328fd51fb502be0488099012e1f946e080cb1b9e02bc058827b06821c4437b8791091210b204ac0bf193e032c0ca8dce808f032c6e78dd3008e15246e8809502b30f1c6e54095812a025c04c80cb1b9e374c3f18c9f0a9237440ac819587e605a20acc1591b9a025404b80990196373c3f18c9f00ba031461480450192370420e8195044236fc2db8dd5049e179c2ff88450a4e3c543894195812a025c04c80cb1b9e1f8c64f80c5185200bc02280c91b8215246e8841d015e02c433686710dee1c5422482770ebe14942168169879a37220acc0cb1b9e03246e08095012e02643f18c9f018a30a420e837307de05643bb866d0cd21bdc37690d30a3e0f720acc0cb1b9e0fbc05783df0dda1c3413d8448808f032c6e78dd3008e372c05f8c9f018a03246148dc1005e05646e683a504ea0f820acc0c5185203246e081690196373c20e80af02b2111c387866b016208841b8415981923704062805d0096032c6e7841d015e026404a809116fa0fac1f985b70b6637246df8379103209240ca8eb10d6a19d43fe81eb02ca34fc0208d7701ae05620cac22104920de41038199032a361c374846f10c905a66ea83a300ba012c0658dcf083a02bc04c809516fa09cc127844b0e1e1c3433586730032163c06281eb02d2371c6bb8c29074a34fc0178dcd01ae0d341f583f301f205d46e482e72236347c37440479ba6011c1c98dcd0746093c12483711ba90e4e0658dcf083a0e4c38787010196373c1e085311b910e4e0658dcf015e111c1f683b8808f0e4c0658dcf1ba61074057805d07d234fc02381690ce619f43868731088e0fac1f983ef1b92373425b84e70a5612341df8dd087d3032c6e78dd3083a02bc0628c29008a0fa42c78d77185205d425084139ba2044467643e98196373c057870d088e0fcc1dcc3c11b910e96614802f008a370402e80cb1b9e1074057809707de0f84223821d04421c340f58dbf0b1e00645368d77064e371a1d1c0c91b810e4e05f8c9e86e316dc6df434d80ea01cc11081471d4236fa182c2b309a60c1203cc27b03620bfc0ec902f200d007600e80788697430c36387270db23e6c6358f9c865342fc49e419d9f3e08547d0876f06520cbc21c8e4703390bee2e482151f421dbc21c89a71c8e24f2177c0e302a60bea14dc1251d7d099e18b8b6883b715e438f83a4839b1d0414882f9069505fe583864d161505b6188879c828712bc258846d1d8d04fe14c8792827737746fc81f118b904e637f880081cf16b43ff401f89d21cb2001c0030182007c042c60f0b51007e00f86430006030463d4003869a40340b6800301ce15ac317829f010a39ac71d82f50c1618f42cb8f92810b061c0424003803e3f7410b829f194244c4806834d01820acc2d885b702764014321816d0c1e02b40d381c70006003c56c8138813b02744ca81b3120104ee0608189132104e630781c70c2204fa073c56b0c5e3f7414f9131201a0d3406080e7088204ec09c83e70b6e191427d85630c163dec0e383e5027f150c5a288870d02027209cc62f201a04ec09c813f08d21fa414f8ca11fba3dec07381cd0bf615ac220801f042e44c41a680c105de190c79b85c50b56071c1f285431c92050c297818d08aa0ee20a1c0c5031213940938c86827f403409c862f053e15ac22080e7003e3f7410b8ca12262030427e85630c16239c31e81c71f2644742f0863d0192210c3f180c508260f942a18b45169207dc588401f803e141c042401f803e190431f90a1010b03044c8401f869a0e4c1b4900d02da04fc31f829f194238ec0098027094e03042d4900d22620d340b6813f00260e4c727863f053e328471d8027094e076c3188fdd043215a41858e411cd6030400f8c6f0732146c04281430a86427c496827b08222f7a0a1c7790c5e3f7410c829f0ad2050c898900d0b8a159430790a10c8607243ba817f003e0f342ed829b166105fe2e285651c820fa45fb911482871594185870706e22b5a04ec9951285023e0bf826680f315941d1860f011e0854741809d1782) (ReplayFast.packedGroup 6 0x225435686d50e8a1b34022805903fa0b3c16583f70b161cf412680ef085215cc40886c487d339dc54f89f704ca43d4286900f15d90f7e02d85a701b60bdc1ef840d0c9a061c32c8af087bf061c73b83e0822b0d8473b805b05ee036c10e85a707be193430d89df108220f45638115052207642b081b308b20fa440f88950d5a1b543a2805903fa0b2c1678589049a059c2eb86c487d303a483a8a8c87bf39dc1ef89e287c3196483643df81b6016c17b840d15950e96353876304890e8e1b2805a872f091401c84bc87030f047b7415b82b607641cb40db80b60c441c0405b93720e8c02d8e7701b60e5e326895c81b70e5c4058e7701b50e8e4dc805b072e202c73b895b01b70a34058405b81b6016c1818d0e80b70e941d1839701b618ec300880b1ffa39dc1ef8fd100b60be44ef84c113a5016e0f18f7303ca3f7c00a80971c9a016a1efc38f13be13144f742f983b20be400c43a387be0e9473b83a30b4e27da1efc389072e036c2bb83dd83661d0436883bf86060ad21d2c64d072e39dc405838f07490ee67148e330b0e37721d2c5a71cee27ec1cb82ab01b606cc0ba837e874739dc405838f072f0e94405839707450e9631d8601082e202c1dc8aa507720e944058ffd1cee2b3471a89fc87730e944058ffd1cee193456789ff1c6a2a9a1d2c9b90749013613d804c874b202c1d243ad959e1934566439d8716416c23c40db81b618ec30182bb10160e7416383ad0c76180c15d8380875b0e7406d863b0c060aec40582c7030e03a454b43a5933619344cc439d8c76180406d880b082e0e741d1caf50cb22c221cec63b0c02036c4058417072f19343278af28727234454840db901639dc14680b101b50e3e0ec82f9051a006208acc8d158d036e08a8e770726036c1c780eb0cc50e3e1c781151cee06521c9c38f022a061c54c80e901b50e3e31d86011cee105c08a864f20d5036e73b863b0c060aec06d81158c76180c15d8e7712ba1804501838f116603ac4eb841702290e3e31d8603057639dc4ae860120ea03a44eb4381830e26321bcc337135d0dce0d7893686e3147c471436f8ab2033a0c9c6a70bb6064a1a7cfff1132227a102c801003610441a781071139006e00d820503ee07c466c435599aa2f5c0f88cd680cf019c60581e918110d3e2088caa860f0bfc18389c0869b27dc80389fc83df0d340f79036869b0d5400c4329856217cc60a40118aca028400889a706510a5e2878a21090d04c62b0829703661e1a052c1b32189020e2d384df0a1e02945e387831f8a1e3c15b8a0f02ca41d41fd8fe701063b2c0ee8605060204c43a68f4b0b85065e650819686970be439a43259ee60e5a0dcc39d03710c667bd8318860b0c144b1432188d60e0218fc8cb123d00fe019803e85e70c3c74042ed93da2bd419c8a5885cf0bfc24b419d833a0bea146cfdf09360daa142c659049109de13d81af0bbe40ea13ac1b30af61e1415840b183b202c212ecd0d0c72348a129c639186d01f60d9827d040201f435642499466193451842398f820a5a048c0b5012101462a180510fc108b626e822c846b414472f423187ee3f543db42218442108c2158e26844338942128e2e840f04941a541f591f230fa0efc03d1f7906663408945035e265a0cbc8250655062e5888b17046a2caa025c04b05fe062a025c2b3009504be82a812e832b19344e9418d8bc243320c5c2b3061228120bac2b3060625720b4c5430001059626e87d682c7213458a416181ca038c4a9414589fa0512025c64d0095056e0ec895a82b31ca436e8324826b08341a7832e825733a467c81ed17d504761688ed681eb196c5014009801204fa06dc64d12b5035e62581f11bd5034e6208c4a819731cc00c40b185fe006204ac0f30ecd01ae0d888fc80cf301c6b681f11ae1016e0fa8cdd1a0207dc5f0404b85fe2802023c1df13ad007e0698149003d00fe20d83f300b500de25f85e8806b10fc056402f8b4a3dda00cc02f1852104c00c83d31b9d00be00c83d51b9d006600c802f0d4e30a2017c037009600bc01a818d0ab2104a01bc02f009600fc01b818a807f00643538046806f01ac2a3804b00ce372c20d801916fa060c01b8c2901720254161902719da0fac009803f0206111c6e48d3f0e220dbc0b0409596fa006402580370eca190c11c81ea806f00dc7258eac80d70064353802f00960634023c16f008e34fa025c0671b96106c025801916fa051c0aa815b19da35dc069806b185202e408181111a7e37440b7809501ae02c46e4836f0196374c06d8dc701ea0eb424480ff05da0c8424284e481eb017c37a86f70d2219dc76f812b048e375427487e30872373206dc15b019605bc321882901b6128c24c81eb007a15fc3b28f4081b703fc07d82e7002604d40cb81ea819705bc06540d782de05946e980cb8eb6127406d85ef0a7502c65be8643007e00bc0584095803201ac0ad802f16fa190c04a8dc9007e02c645a840b051a07aa04ac01902aa35dc676806b185204446e885551ba6151c04a8dcd09d2106204ac01902b62df4321806b185202e467681551aee034c0a380671b96106c02584050b620a146df81eb10aa3d946e3406b8d4e0062033c0190d4e33b46148111078e374200cc0191b920f4461483cd0825016e05a8d4500e5006664f83f30712110c065805b0032))) (q (ReplayFast.packedGroup 6 0x16c0038e77062203447d380fd038e18ac2e78059017a13440d682f70102056c1b48ecf048206840e5839b00f6114c72a8ab507de39443a98355018603540868bea81a30204003805900b60c4417b8e77028601540fe8203017a0da40688239159a2b1416385eb044d080e4aa898711fa41844c241fd80b602042e7819d86d209120a1ce77000e21b473b805b05ee0c4400380810286056e71b81e31ee607947ef8325002a009404b80fd1c9a088c068c93903fa23f2040c0591cee169c0688e3703c63dcc0f28fdf002a025c04040d180b6016418880d1038e3e9c268803d0396068c0d2880f00b6001c30680bd0c5611c40a4c6370c15050e018805a81a3001c73b886d00b61a9c018c3690409001e018800708c2169c314805b062239dc7db83c107a23dbc1b48148817f012487c4007800e016c18880590062169c31482f71cee0da410180d1017e015435385db07aa0f247678e4f028612d400a817308d2078c1a685370326446c57782a50c5218340ad819d052608ec08a81d9121108ee13b824c833b28644d18a1500f2246205fc0311cee016c18885a706d2080c314860d017e071c00d90e11c6e1c240f181e51cfe0c840d580ab033902fe02c80071cee016c18885a700620da40a490dd0406034417b8231035a3dcc2688355017e03541d3823b05e333dc660810b17b508ee0ec823b05e2254c4ac834f071607c45f242f1856a1b3439e8fdb14f227da11dc951138a0f0c4d140d58002087402d831107d61f1c25e802d01862f6c5ef8bd503b202cc06a40c3869e227c0858ae6817f39dc02d83110b4e0da40a490dd04623dcc1aa805f04060d94306823b101e02fc3b280c30812100c1ad83eb1da614fc1db8ab51a5a1794154c34f068a07c40248bed0bfe2f9a118c01b1c6e078c0f283251e6600544af42039d8e3a140a440d180b60da418885a70c5239dc06880a7015205cc0f284b909620f2400d81ad0406071a068c05b06d20c442d386291cee183411889bd028612d446684690552071c1a685510aae14dc0c48f3708ea446c068801b0bb60bc2068d0e11c6e03421a6d11f156a079400d42a98c5208c425a8469054b39dc02d862902860da42d383110c1a42a42e4855106b60df488f851b017e0f641cd84bd048908c63068e7700b60c4431485a706d20d941e483c1078a0edc0a48231035a071c15281cb055200f4101860b1d5216e42078aef14fa285c1b989c68407016c188836906ca0bdc73b846904060e02178caef14fa193453d42038c0a11642e482f11da626341a68203143d0e0645688ed116e0dce19f87a4869b0ad4367871f08ee080c2658248840743041018ae3067e279a152c6290c1a06840d28d1f08d242a42e48ea90b82100c1784231876e0ed4314860d0036438471b81e31cfe06ac0cec46901a105260128fa703c6006a003c0590062052402d8365000d010e7c8804281bb33841c68ce2800f016c2d38311038e39dc03386290c1a410406e8007065a3e441b9801b0792010e22684b0800f182430382a7054a3dbc1e483c1076a006c42b80070085037602d85a70622071c73b80670c520cbc19580dd0c123dbc1e4834c82b7071c84e815b19b206740cc85d3075d06760e38cfb19b2269c1d78f6904f633aa0a4c3a30339019e71b8709070500c602c80311f6e0fa402d40318b4e016402d83111cee0e2401882c702c21f8439282308063016c73b862907820f2c1e8831100b2169c1c0860d08c23d4c7398eb7096a19041ff8f9121b600c41fd811106d212b403382451042052444d403180b2016c01883fb86d22002018c111183e308c6108c0721a61bd43358031095a2f0a1c0c1ad1f4e0fbc23083811f6d0fbe163816103a61f840ec8cbd0b210fb6088889e8187030c7c784071e7d05860b088a901d2224a1f4c3110bc50f7e47a88f7067e240a040c07f1e6602021b9c36900b50d6e3148e770c1a14fc0a1434d86d2006a1a2ccef17b633dc67a8cf319f2042c2a48cc108323e442748cd4859730c4083886d17e10ac64aa80e31155076e0d9838b05621b34367873d03b501662d28058839b06cc65340db8216044465f405980b20b2c28c80db1cee169c34781cd068a15321a5c65903990d1673b805b0d1e0bdc0d9834513a2271c074838b04eb0e742f98274868b1a3c30f805b05ee03a414882750716193453e41cd93fa2bf455281b301d20734619432980b60c444c642cb80b216941d642af83660dca02cc0db00b60c4417b8e7700b218dc2d381c704721a3c1658329122224c44a081d901d2158404982af068a1b1a194c0db0b4e016c02c8311038e39dc17b82390d1e0b2c30683291cc10d1614886230da61ccc80f82cf0b1611640768344865315840d987c9081a1d0448586d101d20ca41b689088597016c31b82f71cee18340d7824d05960ad40748187133d0b2e366873d200e0d2c53c424d835e161412689d30f7a0d32126c1af0b0a188c0ec90290ece1b34367873d0d5e1c7c80390bb03fe09cc02a8103021620041ad8ade847307f412689df04722b1a126c34b0c9a278a0fec90d081a24da08accf5000233c43438cee80b3036c02d82f71cee18341b085a7022a1a3c1ef83e910560164077c1b3114e274a02cc1b30ac201644e480e91fb61e141944059843a0764148862303661584074881f055e) (q (ReplayFast.packedGroup 6 0x6bc1328796822b196442c40ef8c9e2222073c8890c9e216a06dc64d14c9035614c835c81a30bfc18182b312b619340ba40c389c6263200fc423003d02f63b68990814b2bcc0ec89ee812b00a42e4856f042601fa015c02b0fda0842040c187063501fe2de859b0b8101ee2e488030eda063c3b682f31321019e049894080b71b2402cc2ad10f900f630488a2806b2d2c321403182e600d2017c7f11f0d002e2d2800a8047067c457400b8b4e016c188800b005e2632005c00700b2019c018805b0622001c01780231cee0bdc005803d00b2019c32c80ee80cf39dc02d82f70622001c005802f004641bc01e40599cee016c17b8311000e002c0178023069600f64c6899f08b600f45758a77036603a41ce403d8c4200c44f59013052203cc0ec8c70806307ec7c6402380461e3c01180310afa200a018ce7700b600c40e88637071200f40118007091204bc01782f70b4a0f04384806703c6079424d81ab0156110485280e7065207343ed8059014a0b7c356824903fe13140ad40598912050451784c51b7900c602d85db007a008c73b8007091204bc018403d807a008c2bf8802807b008c3c7805b0622071c7d380230a2e183402081cb0342068c0d2863708821d943fc88688047016c188803d00461a9c01c8e570b4e12f408a4023807a016c188860d0046010431b8581038e072c0d181a50c1611f48544023800e1224005802f0046169472a83bd08ad00f602c805b007a3f140178007091239dc24384830c82181482a858300f600c455a85a503c901ee03f802f000e016c1888e770d4e0f541e4807b033a036a03dc7db01c601ec6dd8db51b7a32741c68dae80ff00bc194405980b60da402c407b89121d5c291837080b301642d28e77005e31b202cc5db000e39dc244886d078204e201ec02f000e122401e85090a7500f60038489005e1204231853a805f01fc320803d0b4e39dc003848900b600bc3e586a700aa0c4428785130b4a0bdc1e48369048a025402c807a807b00bc02d831100fe190406a8080805f00bc03f85070a1e1694003848900b639dc306803d03c61c240d587ad029100f602d8e77000e12244368030805f016c188807f0a1e144c28385a50016001c2448e77005e0d941b481890ab63dcc0d6860d0c6e169c1ca84d11f4e00841d3802b01fa0a2c01e882d07b234b43a78f9907de2bbc154402f8a1e153c2d384d1074e00bc1ec407f8b4e016c73b8007091221b42d2860d00fe02f4061802f179e0ef2061c05b0622005c2688e4f006102f60f280ab21b101fe30690a900fd02563ed8161058e1f840ec8fca80ff060c0c3805b06d239dc003848910da1694005831105ee0b0c0e3807f00f601643ed888d02c20b1c312809480b3243c06180bd01e601642458cca80f7071c03d87db02c20b1c3f080f303b23f2c0888d3a80ff39dc02d8007091221b42d287431f8a176c1808545006202ac0f2407b921e03cc0a1800100b23314260822511f5002e09b819300b60c440058e77000e122409b886d06ca1e940c4836901a201ec01890f1030e169403381e307be005403f8222828722340d887e0826f016c188800b1319034602d8311001626342e78ed28017002c2888fc8817b06cc44d890f0f361a0a03dc05b06220202005c05b0622002c03d80818b4e071a03dc5a50016146405e85a700f639dc02d8fdf06c60c4400380db09123bc407f808119ce36a46c68d3b0592058203dc5a50016146405e80070102001c02d831105ee39dc06881af111a34140f48cf70b4e019c03d40db9136243c105813681a3339c6cf888d04f6074a005c00709121694068862b0c1a02f402d8637072a0c442d380211f4e002c0e5803d021a39dc07e81ad0a32036a086c3c512ad036e00384890a76016c18880db028204347ed873f0e3e404c4cf40db8bc6334a06ac05b06221a9c72b85a7072d03463158519017a001c244805b062239dc06d87cb0b4e0f242d280d10fc2058406a8c8d058d034600384890a76034466981b30281036e2e7862b0a3202f400384890c1a036c61d853e81b7169c06d412ba1e23f7c11f40db800e122402d83111cee036c06881b3028204ac16e85a50212078a06dc7e102c2035464685a5058d0356244845f039e231a068c0070102339a061c1af03660ba2040c4c1133d01ee0d781b3026e246c804892e80d738d44cf4059838e334467380f3121d001e2d2807b1cee016c17b831100b2001c2d3806b035a030c0ec808101a23e9c07e8f7301aa0b2c1b483ec81ab01ec73b805b05ee0c4402c80070b4e01ac0d680c303b202040688fa701fa3dcc17840d1838e00e472b84bd04c9030e4aa82b106fe276a03dc00700b60c4402c85a700d60bdc4c388dd01c62b1403d8a731cee277414881db15163f1455981c706ca430417d8a2680d739dc02d82f706220164003808100f6169c436836506d2030c0688955112e25bc4c281d901aa03944b9814300d6080c06d815b820634ea0a1c05b1cee0c9412280310c8204562ed848681ab225c000806f11fa0c9411885db07aa0f2408a40d19cee016c1888059000e020403d85a710da0bdc1b280c306d2034446d8a7101c600040378937048a190413240d181a2103445540d18ac2038c10440c391ba261c4ee8a73158a038c0d98001197e337c03782c912720c9466c407b8b4e) (ReplayFast.packedGroup 6 0x184c534809d060a003c0cc8b8d07d604545c884010b75045602280b900a21834309812d0dee1c4418b834105aa0b642ea8b8f16b2059c0fd40f781ee2e62036c051172e00bc5b3860f0c1a18f4309806d048a0242017c0510c1e183430980371efe008c0e38b91005a2ce410e802e816310045ca403780823dfa010c3d3004200dc0588b74822707b45bd4037804200dc0898114806f008458b8051163a028c0108b17006e0144307860d0c7a184c0bc845100ca2c7c2a582d5047e0c54263809c82f300840c5403787a6008401b8b17022a2dd2090c1f116c904560288b670c1a184c0f8819316ca042c5b4831705b22d5201bc3c5010a01442fb85fb0162045458e8b21164a0f2c59181e91632165c5978121165a12bc0b58649006e151c0be41218042155c0c541158162044e0fb80f780a204445a440b180a22cac0fb8b9880430f14010811280bf0144307863d0c26067c16c90f11182071a010c3d3004203b408180b08043183407b861300422d0c18b805116920b640f88b468043183430780f70b52184c7d381c700420f4c028863f0bf217dc31e85fb062e048416c85a102de045407d82410f7e155c721805f07fa0554800412182222d8a089c60f0c262c941e98fa71656044c5898b1100e2122424586b71659044e2478071162103de0328b1f07a603da048c20b013900de307860d0c22184c01b81850366235456440518c7e1834308863d0c260194028811d06d20fe401a405180a204840a380c900ca18343098eeb0636306c0c88f231752024459d81131d3607b476c801881231834309831b00ca024407bc0f7174902462a383c707a60f342aa873b174602445cf40f78c7e18f4088803480a30194028860d0c220da407b412180ca0144306861107a20f5c1e483d50d4e04841b481c117490486032860d0c260c6c78d8f61068e2e9207bc18703820482028c05100cb184c0684051847217dc2fe805100ca3b6c1b3823880cb014411c85fd00ca0144171823905b20324042859d1742165c5d48b9d01ee097c16083610b0a12241d882890df21b941518179174d01961b483671f7501460d2823905060a04032860d00a202a4433899080a308e4032860d0c2620ec18b81810c7e183c30686110c7a184c02841a58472183c3068613038e069404e8266834b183c0d242398c1a29a2042c60d010908d630686130366323a118c09d168901460288034844f16141c7401d8f3e0072112c2871b29088e18284c6842706c4582421182e2423a0cdc19b0fed082e3258198817f1444067407b97a218cc4c886530566084403d8e7b0c96194c105865319760acc32580be80f701ec32982b30c960c2c65d8213017f18d484580be8427194c2668aab08fe3d4c263407b8ca60acc7bd807b0423425c09e863480f7061c31982b300f60cf2105c4cd017f1db4555405d80ba02fa104c05d0db5081602e84aa840701742ff41ff80ba19f20fec05d0ce507ee02e867683bf017433d41d38c2e09ec13e8928825f109c09741cf871606cc0c9827482573dcc095419385fe064a0e6c70b14d5072e5318993149d069626984f28327064c0d1c3090095064e159819314060c1c00584e3179906763288a0283270acc0c982b30016138c1f041938cb619344e1404d835e01320bac5210a5227620b0c64f0285056e3268142829f194409b414b89be002a061c0c30015052671a89e480d7273c0358a8482873ca457481430016159a0a1c1371316050c4f48f2915d2136c27090671571050e09b898b1e522ba4159907b14ae002c060871909b628b45498849157104de7948ae9061a27a417f81370acd023604687d28283094c61e413981d2394a09bc2c11e522ba42d280cb03b22b8a065c3110b4a032a097c12f08561074716412f9c56107c717411582de210a077c2d301b23b1a073c5a90b020f62058cb4f1622042c5a14087862e0be2031c1df010d017e55a87dc80bb017432586531101007610a801d0021017602f805d101a220202fc65100ba2024406805d80ba017c030c4e30015017e444864d10f5017602e806101de017c18885a5061a31cc437864f025d017e05880e72006018c02f811509d63eac423800b09aa20c208ac72b0dc2204c005806309c2136c3fa8817018208d43e740e7801612ec7d480e701ca1dac08a85190f51045600584bb00c6017c6d385a70f71039e031805f0efa3e6a058c00b0162136c41940b181a21ecc00580b109c2206a058d01310921c843fd86d10182415c3ec406180ba216c42580e7106e117c02f8063016213c44c6872b0dc2204c030824881630c442d2830d18e621bc05887de81cf002c25d816d09aa039c4c6406190c2002c25d80c1022a1f7c4c68061106e1354073c99f01d23ea2030c00b0976017c249405d81ce018408a80c10016183409b814f109e04e426d805d0f1a1dac3bd88050ee1017602f805d01ca052c34e868b1fb21ebc17787d48273017c02e898d0fbe1b043c0413780c204544cf814f222d045606083110b4a31cc08a412f81621fba030c06106221694186828d022b21bc05887ef0c9e1f7a030c859050a21643068061029e213c4c6805f00ba204c36f869f1f4a19343c640618016018408a898d10c2267c3ef87a11026135419f86dd106e1b5c068871a80c30acc02f8061022a26344cf8d750a12)))) (q (q (ReplayFast.packedGroup 6 0x2dc011864b15f6290c1d9815882533b0412b82b4810f2f440468003157a194c02786330c96280c0438b08809f192c0274037815600da090c121128e09f4492412184f209ec532407f84f2270202cc91104fa241a027c05b009e06ec02c88230ef2048403f898300b6208c2df86330ca61acc1ac8afb11e201bc0728000824319543298af8812b28dc19f89f680ff016403f408d8b46016a03fc5cb0732409c094405b801e13ca02cc1c3009d003e00782b30ad9003e0908633026e04f400786050c121194231856d00f61d7439c86c907ca06b42bd8575071217c402c85c9012a01fc034808d055a1d244b240598ada3dec2b6807b0eba1ce409b83e5035a15d42f886c9027a048402b8058801f15b409e807b0eba1ce4007813707ca06b42bd83890f12195a007cf7b026e04f4007807b0eba1ce40d6857b07121e242ba85f100b502564508094827b15b44ba807b0eba1ce409b813d092a06b41f2413d8d6604de09080f105c104b61f18022824304841ac412789fa008a090cbd109a60acc03d875d063a18cc3298f7b191d04561608a071411044e71184210441040607287a709824062075c0eb0b2503de26d800a81e3173c2888034817706dc4d540b19c16381c2748d7c814706d415a409d94a219345294021804210ea042c0212145020601081c880e3008479b406d8042392a035c0210949019601090ee80bf008441540538042436a028c0212141012e010860a808b002c5a94041804242a201fc305009500e6010836c806f085c0cb40358042190a017c6330599008e0119079030e058456e402d832600b2011c143006e00bc0119088805f00fc020802f006a0c3c1598045028614ec01c81011a21011601a830f0f39010638c8034807f014c01a403981c603a4464403582b600d40118ae4806b002c27084e309b600bc0358143006a00e2017c02f018500e63278aae806b193c0a4402f806a00e4271800b005d00de32680368073008c8418136806b00d409b864f15b500de3288a54806b193409b402f826e053c83b402d83b2032a011c64b02850086010860f0c7a184c0118039038e3e540d08c7e804700841eb802d006a01c4244802f0046183430886130a86049c3068613010100d6017802100a2183c306863d0c262dd404e86a7048900b631e8051005a0914017860f0c1a184c118402f8042008c062802100a218fc307860d0c7a184c1d286a707a20c6c1918222805b1a9c010402380ca008c5d1802107920f5c1e88ba1174a2e7c1c686a71675008e1ea8021805a0214011802100a2183c31e8613032600bc0e38241006e00fc5948b19163e2c6c12580bb0c1e184c0e3821d0b0a183460d831706c20b043fb86ab0d4a1bf4361827f0bce2cbc2ca8034807f184c028860f1f4e064c2c2860d008a19bc0f88b8500322de418d8b470222040c5c38b57079a0f1c1b2875b17022e0c5bf8b89083604b40b588d8806f00b40288023032602140108b97163a2e2c5bd8b8d006e2e441e680f6806f1614028860d0c2600dc5c9812d0df63a4c18b82c10fed00de02883c701ed00b601080510c1e18343098037038e0684119821d1f2a00b4020803f172e2c7459c8b9116923e1c1f986a3172604441e38b98807f00dc0d08f95008200b43078613038e0874119808500460084306803f03e22e1459b8b81168e3e1c1f986710d461c545c18111108a16541e38bbc807f00843098037046606847ca8041005a183c0e3821d010a18345948b0f16463e1c1f986710d461c5459288450b2a2cba01bc023005d00d659290f7025a2c9a017c02f006a048458b403583ee028a017c051163a044c5b340238c1e18342d4802f0042183c30686130b3a008c0e3803516522c5c2cb8b2f0bce323c04981af128100d62ce8023005e008401a85970c1e184c0e383cd022a00dc2f380b0806f17dc30686130bf6064c0fb8b6916ea00dc25a82d9062d00de3068611099100d630786130b3a008c0e3802f0b0a00842cb803502f22eda01ac585016207dc5b78b6d025a1bec37b872f0e221774327844a80470874017858500420144307860d0c7a17ec0118b290b2e2cbc2f38193163e00d401b83cd162e08fc595823521e22c0416c8773027900d659485e7049e2c9405d8b23025a1bec330872f04fe19442ee4023805e00843078613008a00d45db85971772064c0fb8ba116de00dc0118ea300be2ec459f8bad16be0fcc0b38202806b165c10e802f0b0a0084307861300da05e401a8bb5025a1bd43358f8703ee2d040118b76806b0144010866f005e161431f860f0c1a18f430985e7191e064c0fb80f116d22e7c0118b3b007e00d2078c21d0c1a184c18b85e70c1e184c16a82d901e22d545ae802316662d0c01fc0e3007d03c6127860f0c2605f45b58bab004603c459e417d8bce093c20d82050e5e17620bcc0510cde18343098bbb1766093c10480d117460c5c16a82d9175e059c5b0406d80a218f401b8245047e1004036811583ee2dca036c06d016307dc5bb406da1e20acc12781f716e22da4332854b05b22dac0b38b54805f161401080510c7a2e5c58e859d0b2e02e45c98b9b005e01b459c8115047e43c41598b8d0a960b645c78b5904b6059c104866501622e4208ac0510042161458e859d1726165c5cd8b9700da2ce40178b671bee183c2fc860d0c7a) (q (ReplayFast.packedGroup 6 0x26a4001400f95b2003c65b865f00de264403881af02a60efa017c011034d003e7bd8991006e003c00181b700e226a402b865f005e068c00180070c9a3a1c0bc816700b61e8c0718698805f00bc0014037800606dc46581d7004a00f401b8219015900f600188cb02c9003e001815902ca000c0db804f135202dc03882c3027a01bc00040039322000c05f8a68800729a40078003007e2a744c880710b46018c0c580bd073a140c05b4011814e39e2007c00f196d000e57d803d02f2003c65b804d037e062c0d6899114d2000c0388011073a1934031404d80061934026803d13222a7405b8a69001e32dc2d1818b00e2061c027806308f21c843508fbd0b92023473e809880c7117422d812d010d01360488a68807f1934001403d801e233c65b400f9322000c326800f003a02da007c1a30006003c743814b0cbe29a403881af1e6a0132007c0030c9a29a403882ab002203c40c8800e800704dc00186bf0006140c647851114d201c457d818b007a061c0a4806300f601b40a1803f099200dc08b80a280c70544647817f109100f653481870b5204b40a48a6915f6144401e807b0a06323c22e812500c600fc094864701d5018e0a48c8f00e205fc2c6400395f629a44c8807100c6000c3f58150800729a44c8814d01360584001807b02d205f40a18071029e04a4354805b03921b54115869b02921e8c0bb40638e421a845348991029a026c0b082ab029e018c0bbc2010b8a40120b4c5a30299026e0a68a691322026c0b0c5a30021057e22d861d0be9026e5348991030e0b0c04d414d8316057c0a181b1029e2bec534899100e216a40a6839c80c7050c03881870292018c3d1807a82bf29a44c885a9029e01c40c58afb039e323c09481870292053423c871702c21b6438e873d02be3dec02d857b035a3ef414d807a82c3172404c414d88b611740968150826b0f5c00540cf875a14a448b409180222642040c21506560a9c7d0876f08720cbc2e4818d21fa391c105893c808727e406c80f8807b000c01e89611fba08340c48183087900f600180cf029616a431681890306135c1dd803d008604d4650843c8007052c001400f8b46062a001c007001e2644001805b00c600740bc829115f605840ed818b0b7e0242007c00f0007000c534400f94d2018c007864d027a064c32680810cbe1dfc36686bd132200740268178801f018c00380710cb2003a056c29902d1018e65b8a69132201c432f801d015a018a09bc14d026d05a60bb90fd0661058e0b9821682b738741dc849e817b061409e40079f6602f428784d5000e2d4a0a6c64f025100d610280348297421c4c84127840a0102073c2231c1d02fe2d486bf002216a411585bf00e202460488000813702440b440118022060c04d4099840200d2008c0990b5202fc2e6818700e201042b280e70022160c1d08ff9034634bc43c836900322f840f68cdc81cf16a42e68565024e113c04c80e6824f02a404c809f03f1039e3b185a906de039a04dc5a9030e02fc04d81b9041e22f204dc5cd05b60042017c02f16290246056865e806f00dc0c3865e806f01c40018201006a17140488183006e06b47de403780e2000c10080350b8a024414c8037013611540a5832d088a047c87885b10b5616bc09382091179049e0c5820100e215740938601029a14b434e902502f9052e0388003040200d42e2809106ca42b2048c1a3062e071c0488cdc80c7018c000411795f61b3c38f8b5a81c71b4c51d864d02a102b6743806f02f101c6056806100e22bea056c061030e039432f4071830e01c40a58b3502c6045c0c48183015a17842d440ad83060da41b281890a1e038c08b8749073e0e4426e8b151306059440a8605033e171c1388455015a424c2e140e3830e01c60a5815b0c9a01c4071804e844738542748d7e840700bc10184808443139c28d421789ce1502011c4ff0045084e280802284231414011420b87ce008a104c5350045081e2998022840b143401142038a12008a100c507004507ee234802283b7064c0ed41f583263f2a01ec29f007904361e0810c83af137414b407d832601f20c6c747031907260c986ba8387064c7eb41c18326080201bc097006d06ee1b38210837317243cf41b782960c62003c489000d06d60c981f48237064c08d41a58326322a0d0cdab1bb607a46fa41979bde35ec2748df2832302dc03881cf1539003e00788e48317003c3774185801e084a0bfc00f0c2905a6007816882fb003c0bf4179801e10d20b3c00f0cfd05860078b4c82bf003c5ee415b801e057a0acc00f111505460078ad0829f003c53f4149801e23ba0a1c00f129104f6007894c826f003c57b4129801e2c3205bc00f150502360078a44810f003c56a4081801e281203dc00f148101c600789a080b7003c500404f801e23ca017c463004500762888070801f194c00e800f1dc90076017805b0ef2013c03d85c9011a0c2431982e103720074329864b15f6290c4788081040e008a027c04f197501ee0278cbb009e021c0e380b7025206bc0278309001e18cc3f082b519ba1b4418b876100f504a605b80870612003c44881d7125d02de0278087038e26a41f24087810e2cd4170408782a2021c1ac81af0ca6013c18481290da21b2c3b0807b099e02dc325901711e22aac4be8a80816f1594329808d0c66) (ReplayFast.packedGroup 6 0x21c6fc83c9018e3c8c7de815a8013002c00480ed09760124031803b06ae0234083810b134a2f9c26081e7079208a40484095811204fa01dcfbd1d9e042c413400980160124031803b053203547de89f91a823b3c5ff81f1001203246a7403b8016012404a806301323a147278d61199e00ec4d284731ad10266024809500c602640468003001621b43148ec70b4e0cd42d2849f00ca026c61781d900b5026e0018025022233d40f681f119ca340c0ee90f51e1d0266667811117fd00260058063053203547de89f91a8200240f88d4e812b002c031835721220a6406a89f91a823ef400487631a9e07c45ff40919d9e0af2046c0911ac2018c742808d18a102460838d12811b044468940878006009431c8c5c80c3002c030407b8016036a012c0030022034403d8c45004a136c70981111a190096001800b010e05bc00880d100f6311407d8d0d0222384c2718fcf070a379c001802500f616940f081ee810f048c03dc003010e0234271807a811b002c0018fcf21d643cc0b885a501bd021e00880d11d0a34346ab810707ae384a03dc0030022034470988771a1a04440838c451d0a355a03bc00b0326074c11240718006004431c800e80df002c5a940618ca201da026c00b082a05cc7c14049801635ba01fc00b031d00f6001800b09b218a410081fb040e154a01bcca30017000c0058639009a000c024803f01a2002c25d803d08b611dc390868d0232000c01f80d1006e01bc68580610092122424880e11a2101be0378002807b000c01e8061133d012601e80490726000c024803d001613644cf4049809203a400185a70006012407b8061007e03440058071043a0f4c1eb83c7079a34345f08d0b1a121a1c000807b19ba06cc74f8659158d01ee01f80d1006e00bc55d8eb5003207c46804071800603dc01f80d10092071c1578cdc809b00fc01e80710c3100de03d86590006021c07b804d0182061c024803d133e2b0c01b89f2810f193403dc03d030e267c001804d018200e402485a700f603a401b89c9039e27da03dc0030b4a03dc02489df044e0eb2026c07b0c9e01ec043807b009a061c159803d133e000c024884901ee08ba03dc003009a0acc01e81870092267c124829300f6402c07b8ac280f70acc0c3800300920a4c01e899f20161934046404d809a19340018049099e00f40c3803f01a201ec4cf900b011b03dc55f407b8c9e0136026803d030e267c0018049001612ec07481390d1201ec08c40878cb2290a03fc293052226ca03dc003009203dc03d884904a901ee4d980f3145501b62d38002809b00fc06840498006030c01fc0030622004201ec00309c2002a01bc00301e60a4400880d1001612ec074882e806b03a409c80ae8023018c008402d98ae30e42f38c508023064c016835f006a00b401781e50006004408d81a507ae002c27b4035806a004401e402f8b4a000a016c003007e0984017802d00163a3c00c826f01ae0f1c0268003006e00fc017816d0b4a002c130826f07a621b41d680490c9e27fc4bb8b08809327b44bb8af2807f004401a80a701fe354c017802d020900d63ce8002805f00dc7e7402d826a000a008c003006e00fc0b6806306660dac0648011005e00d40168049001621b40c983d710b901260ba903913e500b60018037007e05b4199836b01920044017803500c621b42d2828d0f3200b40674035800600fc2d2816d002243a4005806310da0a34199836b019201240a38035040a0aec304828f0532008c0aa85a707ae0f341e982bf17fa06b411b82891ed2091c036879902d601ea036c003007e018c00584e10b4a05b401b806d0a3201fc4e689f313fe27ec17289e280ff000c01f85a500161384031806d00220f6c0b6803700fe021c1d689c713da0fd44fe40879fb619342b0873702be277a03fca2f0cb2025203dc003007e16940b6801121d2018c436828d06660b143cc812f0326032c5df82c9016a35540fe86690f8501b60ca89d6809300fc199836b019200dc55a8289057e00fc01b833306d63c44891835117a6000c01f82bb006e0ccc72a836b0b4a391c30380a08023000c01f833306d605b401b801101c2448c024884d04210126001803f06660dac008800b09c200dc0248221200a2ad40648289046e0afa024c003007e002c199803700222ad42d280630abe0dac064816d05760afc14e8eb5021a0a241e6838710e50046008815700920812008c003007e0ccc1b580c9006e01b4055831f02da00440c0807b0576182414e814480f7000c01f803700da05b400882130093064c001803f02da00dc03680110016018c43683331a5a01ec1b58263048e16941b080cb00920f5c1e683d30a1602c408980e70172077c0ff86e70e0a01fc06781d902ea0d2203fc5311c2101ee001803f00df0f1c005406d800600fc00583c7007e0ccc1b580c90512000c01f85a500c6157c00581bd05760f341c34063861a000a02dc64d06f2270202bc9c304fa280a026c587106a3102022c48f075900fe5a98037a15a000c02280370b4a3dcc01f804d093e064c00c81d9188e196c33c404f84f601fa01fc03f009b0184001403f808a00fc8568356807f00fc022c00309c63f8201ec86d007900fe00180370f2a0aec10d803d9d9e043a01bc00309c60ae2007c50f008a000e53480031322015c743800f02f2))) (q (q (ReplayFast.packedGroup 6 0x58401884330295001e037800f0902181410189a9000e00bc180817309ea3e0c21f802b1ff2170a026cbed180a041c630402b801e120430089a9005e001c1018301009a020c02e81731f0610fc055809f09ea119c35b86090c0a0e7c1c882f5028600ac19385c2805700ac7f34035832600d2053c1930201000e0c98002801703bc005409785ae002a049c70900150036006800a811f064c760408b85b2002a040c0fb0015019e15b800a80c3064c167405d8172002a022c00f090d00a605b800a804f194456040259f8e0702005c06f020a002a00cc17b0086033a008c3af00cd002e075800b0052004405d815900da071c0c98019004a024c6ca81210ca202f409880c8804b194406540198c9a00a2005c159002203440858025001602a407f400b808a042c0128fe50016020407580fd01fe009c06c80a702b60ef419685e5003206d40698134808b042c86f80258116002e0758081004a056c0b28129018e05c43f38e850792002c19586030169002e00c80290016042c6a98e051bfa0114700402580de03c4037854707aa00941e883c900da3b3c10e86a70ea221e411e86930aba0314342808f00ba3a1404b405d804a020400c802900c2069c34a83f1088e017438640618102006407580290022083409a8061026e06cc403408f82aa023a02ec05d06760d0c06f400b826a076400540979c0237f46578dfb0dd6354a040c0eb02b2078c8708108805300a40178011023605647ef801901ea01fa014c0eb005201fe04a80778cb62c22014c06d0022046c014801903b201dc02a818a80ef043403680770022046c014801903b2035c053809703d6034c0d6826f00de004408d8159010a25744fd808100fe1ec2086c06d002200a406b80ab079207ac26883bd021a05e2014c0d704d602ac0ac81890022046c6f18de903c606a40148ff902160cac1de90ed0d2e05420c4c0d702b2078c136810902ed035e0c48011023600640ec80d700aa01b40c5c159140625744fd807d0145035e0f98011023600640ec80d7186e044468040d782b2015a069c01901ae034c2c3883480ef00440e3819900ed06260ac81e481d703ac05a418783c60794014896a830b193404a416381ee12d4258816303f5060e0ce80bc802b048c00a414b8aba144c0a24115822a052c4e64181838a04620a0c0631d8d03d60ec80f50145016e01280b71b71002e005805a80af002c02b404f8016013a021c00b0085016600580588243002c090411580160452001c141000505fe00581cc82fb002c0e5417980163f3a0bbc00b03a505d600582ec8107020c00141718016423a0b6c00b048505ae005872282d3002c829416780160e120b2c00b0f55058600587c482bf002c3b4415b80163baa09fc00b027d056643b800282af002c2174155801626b20a9c00b0669054600581e6829f002c4bd414d8016282a0a5c00b140d052600589f8828b002c20a414380163a5a09ec00b0a7904ee005859e8273002c1684137801612a209ac00b093d04be00582a0825b002c4db412980164392092c00b0a71048e0059090823b002c40e411b80160dd208cc00b2135045e0058fcc82272d44001410f80163b5a086c7950005042e7fe8002820b138c00140fb8c6e000a07bc629000503ae313800281cf002c52540e3801622fa070c00b1185037e00589b4813b002c04e40db8016291a06ac00b1491033e00583568197002c53040c9801625a2061c00b14bd03060058a64817f002c4df40bd8016270205dc00b050d02e60058312816f18e400140b58c76000a058c00b125102be0058926815b002c52d40a38016270a04dc00b14d502660058a62812b002c533409180162972043c00b1425011e3288b088013000c2d38009010e2f9c0488fa7008e340c01282f704ba07c40858cf51e3e333a048c003008e340c04885a500c602ec0f18d8a810f3b3c00440478016000c00487b5070a42ac01d40098006002c04885a5004a0bdc12e8639010e339404c82ab00c6002405d8fbd03c60af41ab809519ea0a746898d0303da011c24f8eeb17ce076426080f9079208a44f1409999ca02540058d03013206cc6b740998016000c2d290e51a4a026404885a715fe17243718cf503da161c5f383c91a390266001800b0f563bac048821d0b4a169c043800921ca06cc69285c90dc633d40f68be70792031c27b8d1d0fce09842c38cfd1a26297c19c819a812b000c1398ce5012216940fb81e917ce33d47fc86a70479024600580030b4e021c1438d030e4602440e38ce50126196c3e8409180160aac00481d2810f000c270800f090e0f445f3848108ce348c003810b09de333a01dc00b023900263278008802b002c79c4009801601240318009002a021c7f4803b0016000c031802501220236005806301a9021e0018063010e002c001801500c6009404a808d01230d5c04840958016000c01287632122024631c8e1c811b002c03180950006009431c813a802b000c0128333002a023404884450c720224767813a8113002c04440918016000c00a808d004a0adc0318335134a138c69180e50a7a42ac04887b5027502360018063010f16947b940158016000c1998063011a43c4222833509c616946dc81e51fbe078c04b8df9002a07dc7268086811b0ccc01dc0030016018c01286390b4a36e46ee81ed03d2) (ReplayFast.packedGroup 6 0x22e401f400380da01fc00280630006002c007865b00b6028c31181d900f202c402f80e7000e130c1bb8fc102061cfc36a871f1eae0182007c11100b6003c32d8072801f01bc01480050ac2018c2898051001e305432d80e70146173c03c80b0801f018c22c845d040e008a006cc691501002e04d807f0cba00140318a0315f21ac428980410231000e017800300920014008808b00da2bfc03e8b088007000c2a3806e8007002c0018039007d000e00184bb005e00840058063002a05840b4817902ce047401f81e5001a058c1da800f02a605d4465825103aa0d3c02b804c801f002c0b38169005e0584031817903ca003400a8030801b002c031802f1f2200647aa8153185600b4052400b80420114012801d001a05bc005400d80da000c07b8bf501122fc40f48bef00ce2f5401b8086801700840128045003a003c0278063001a03dc244802f1f220504005804308da0af402585c9010a010435c8035101e15442dc8bcb181e2f8c62a801f189d003e006800f02de006a007c003097600bc5fc80590026003c222401b80da018c001800d01ee00bc7c8806501f23d5401381dd00263134035801a80b300bc6028bf50242015e0158176802701b40318135026e04bc02e81b1002500d60318035027a1174072806d00c604d409b8c670229013e093803c804b0094022c0bb010a00ea012c0250006041c0768063097600bc0448bdb069e0b240478057009e016401588b9009a003c2e480850d7100c62cc8002804b000c07684bb0f4a0036031800c8043000c01280630042033c00184bb006203b43d2803509820542018c0630042033c001805b098205444368bf8804301b404082990042044c01b80031f7a01cc03a8097011a018c655827d006201145ea808797f601ae239805a808b000c0178107091a31f45ed40318006300c0838bea80430494036800309760a64040802f0aa2008400e8036804b021c260905900e5000e0148002802700947ed4003812630c4009801100c600bc018812900d2000a018c093186201ac62d80130022018c0178c610b0e000c05d81bb00620112001c06d002600bc06180810126004402d89e10006036c01b838b18b1024e009801100c600bc0468ff91fbe3dcc0f1849b21c230d461e8c250356314c630821f026a00ac05080b080d701b4009801100c600bc049808d1fbe078c0c3849b21c230f40358c530782033402e8c59000e173c095409380da004c01780930186004404a806300b60f0462c838b01b6000c05d81bb02ca056c09487cd117210c40664003805e004c02d80030242017c5f480e501c5024e61880130022018c034c1d9008f00cc0514045826a314a009c02f008a314c0348013093605546188f2118c2011c0ec802b1405011e0178069008d004e0178063009200146b9801280d30114629802f04fa30f405d81bb02b604a40348e98808b0ccc022809300c60a64046814918623004164809f04fa30f442f80ba813f018c0c14093805e0124002809300fa011a049c06d008a0ccc0178afd15fe09f419c8c3d13ea17b405d404580da00bc022806300920014049807d146a0cdc57f409387562c22022c65b0089023e05f827d13f9022e3288010800f001c0be4087800e267a01bc00706f500d6003812c804f001c3c54013800e2a92008c02f002200140604011805e0614002c005001301b4013400580b6012407480491f1a0f7402440019d9e00043538273000900060038055006e05dc01785db1c9e1a9c09083d50792004c004864d010e000401a400980561a9c76782730052018c0388fbd02820174045800f03010006003806d038e00dc043801101d2002406e800080bb0174022408b9c42359c0838d168033018c00c407180c6033c0918070811300bc03180931ee60af203ac063011204fa039c007006e130404e40718ec63ef202ec27b025d01160228c63129d016e0038036804703dc2598022800f01bc11680070e85009e013814f013101160bf80bc80671934022402b806600ac2e980458ca202f2019c07100c6174c02d85d7011e01b400881c7017600a404f816b03ea07442c3803300ba0f0460e808b08e601140af403380da00440e380bb0d4e0f542ed83c9193236c40d080b300660fcc224870f0cd601d40398279028e04ec045409f982e1a9c1ea85db079232546ce8d99071a366a047c07100c6174c0368011038e02ec02d811119b6022e008816b1fb61d0436883bf010f0bac064405b80e2018c01485d70ba601b405d81c70022367c0b5805b100230940458d3b0206339a02dc02900aa1a9c1ea85db0792326c02d8dad1b6602cc1f985870892070c27c870e80e3018c02485d30ca201c40d9808280e31744034808700e2020e03680ca80e3408404740698212172403185ed0b6a0d4c10a810f118101766098587183d014e32780ac805700ac32882c10ba6186c0ec805d019e05fc043829505ce1b5439c85850052020403680cb0ac2401c3ac80af08b21724802805300e2375c01b84cb08ba0804056405d83b20b042e88299011a0524014808100da00c406580af03860f3c80383a90e6e1c9c02e809d096212d428e890508b207ec276811680bb07640798d4302221d2a015c6510056174c064400d82460032018c29902ae04cc09c402b85560b0402e400f80d200bc4d3826905b6)) (q (ReplayFast.packedGroup 4 0xbc0028013003200240148007000a0034000809d04b20af40d6806903e90006002800d008e00bc006805b0036000409a84c1001500060068009002a000c014801900de1224008800f000201c43e586f3010a02ea009c18501810046001801100de001c01780091c9e005c00080c5003a0af414e801b00e2144c288820102da20b42a8803b028a21d40098196803b3b3c001401b800600247678fbc80330f24001401587aa000a008c6a700050036031800980220016017806f0006003408283d5000a003c28882010ca2016c22e800900b6158432d88f10f762a02002c003001a0014353851302ba047c7678fbd0ca2196c002806314060bf4521400f800603140a6400d8ca201da005c0030052001403184890f96076407980891a85001e02a8003805e001c001807b0ca2000a003c003000e00140318032800f000c00380050ca2016c01583f718ee1d1439c83770c9a02bc06a88b900a5001e036814f00070024005809b001601fc002800300c6280c00780050ac223c402d80e5014e2b4c00384cb15f203c4006803c800f016c23d80071501003e00786b11295003e00280631405002e001807f0cb6001402d856100c6028c070807901ca02c400584cb00e60244078803d18d2039a005c00500c6028c03c80b101c2016c42980e7000f) (ReplayFast.packedGroup 0 0x2193400140018002001404140038002001403680988003))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok24086 : (runProg 6 (evenMask 217) (s24086,get4 s24086 0) p24086).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H2_R1_H2_R1_H1_R1_H3_R1_H4_R1.H2 := by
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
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
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z337 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z362 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z364 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z370 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z387 := (m.sepC 8 (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z436 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z456 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z499 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z500 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z503 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z538 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z549 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z554 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z555 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z556 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z560 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z561 := (m.upC 11 0 [9, 3, 43] (by decide))
  have Z562 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z566 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z602 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z605 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z615 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z621 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z646 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z687 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z693 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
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
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z806 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z807 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z810 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z851 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z853 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z919 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z921 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z943 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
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
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1101 := (m.lowC 21 0 [20, 17, 29, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1106 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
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
  have Z1183 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1206 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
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
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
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
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1461 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1487 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1553 := (m.sepC 30 (by decide))
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1564 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1575 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1590 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1600 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1601 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1602 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1603 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1605 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1698 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1700 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1701 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1706 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1740 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1741 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1793 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1796 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1797 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1799 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1847 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1850 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1856 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1858 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1859 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1861 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1900 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1903 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1905 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1945 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1948 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1954 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1959 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1960 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1965 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1969 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2053 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2067 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2069 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2080 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2167 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2186 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2194 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2196 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2217 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2220 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2222 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2223 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2225 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2232 := (m.upC 42 1 [46, 34, 58] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2282 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2285 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2291 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2310 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2316 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2318 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2319 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2320 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2323 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2404 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2407 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2408 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2413 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2427 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2438 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2448 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2449 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2450 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2451 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2452 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2459 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2460 := (m.upC 47 0 [46, 43, 63] (by decide))
  have Z2462 := (m.upC 47 0 [46, 39, 63] (by decide))
  have Z2482 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2484 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2493 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2495 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2501 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2509 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2538 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2544 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2550 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2551 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2642 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2643 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2644 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2647 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2648 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2665 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2695 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2700 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2706 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2714 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2719 := (m.sepC 52 (by decide))
  have Z2749 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2751 := (m.upC 52 1 [53, 48, 36] (by decide))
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
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2806 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2815 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2818 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2849 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2864 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2876 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2888 := (m.upC 55 0 [54, 39, 23] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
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
  have Z3071 := (m.sepC 59 (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3155 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3204 := (m.upC 61 1 [57, 53] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3207 := (m.upC 61 1 [53, 45] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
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
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3694 := (m.bitC 39 4 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4060 := (m.poolC true [13, 25] [4] 0 1 (by decide))
  have Z4062 := (m.poolC true [13, 26] [2] 1 0 (by decide))
  have Z4063 := (m.poolC true [13, 26] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4068 := (m.poolC true [13, 28] [4] 0 1 (by decide))
  have Z4083 := (m.poolC true [13, 41] [4] 0 0 (by decide))
  have Z4084 := (m.poolC true [13, 41] [4] 0 1 (by decide))
  have Z4087 := (m.poolC true [13, 42] [4] 0 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4095 := (m.poolC true [13, 47] [4] 0 0 (by decide))
  have Z4096 := (m.poolC true [13, 47] [4] 0 1 (by decide))
  have Z4100 := (m.poolC true [13, 49] [4] 0 1 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4119 := (m.poolC true [13, 62] [4] 0 0 (by decide))
  have Z4192 := (m.poolC true [21, 25] [4] 0 1 (by decide))
  have Z4211 := (m.poolC true [21, 37] [4] 0 0 (by decide))
  have Z4216 := (m.poolC true [21, 41] [4] 0 1 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4227 := (m.poolC true [21, 47] [4] 0 0 (by decide))
  have Z4228 := (m.poolC true [21, 47] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4254 := (m.poolC true [25, 26] [2] 1 0 (by decide))
  have Z4256 := (m.poolC true [25, 26] [4] 0 1 (by decide))
  have Z4260 := (m.poolC true [25, 28] [4] 0 1 (by decide))
  have Z4271 := (m.poolC true [25, 37] [4] 0 0 (by decide))
  have Z4276 := (m.poolC true [25, 41] [4] 0 1 (by decide))
  have Z4278 := (m.poolC true [25, 42] [2] 1 0 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4280 := (m.poolC true [25, 42] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4286 := (m.poolC true [25, 47] [2] 1 0 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4292 := (m.poolC true [25, 49] [4] 0 1 (by decide))
  have Z4294 := (m.poolC true [25, 50] [2] 1 0 (by decide))
  have Z4296 := (m.poolC true [25, 50] [4] 0 1 (by decide))
  have Z4302 := (m.poolC true [25, 55] [2] 1 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4316 := (m.poolC true [26, 28] [4] 0 1 (by decide))
  have Z4330 := (m.poolC true [26, 41] [2] 1 0 (by decide))
  have Z4331 := (m.poolC true [26, 41] [4] 0 0 (by decide))
  have Z4332 := (m.poolC true [26, 41] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4336 := (m.poolC true [26, 42] [4] 0 1 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4340 := (m.poolC true [26, 44] [4] 0 1 (by decide))
  have Z4342 := (m.poolC true [26, 47] [2] 1 0 (by decide))
  have Z4343 := (m.poolC true [26, 47] [4] 0 0 (by decide))
  have Z4344 := (m.poolC true [26, 47] [4] 0 1 (by decide))
  have Z4346 := (m.poolC true [26, 49] [2] 1 0 (by decide))
  have Z4350 := (m.poolC true [26, 50] [2] 1 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4360 := (m.poolC true [26, 55] [4] 0 1 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4366 := (m.poolC true [26, 62] [2] 1 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4368 := (m.poolC true [26, 62] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4383 := (m.poolC true [28, 41] [4] 0 0 (by decide))
  have Z4384 := (m.poolC true [28, 41] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4391 := (m.poolC true [28, 44] [4] 0 0 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4396 := (m.poolC true [28, 47] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4412 := (m.poolC true [28, 55] [4] 0 1 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4458 := (m.poolC true [31, 55] [2] 1 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4466 := (m.poolC true [31, 62] [2] 1 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4531 := (m.poolC true [37, 49] [4] 0 0 (by decide))
  have Z4543 := (m.poolC true [37, 55] [4] 0 0 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4554 := (m.poolC true [41, 42] [2] 1 0 (by decide))
  have Z4555 := (m.poolC true [41, 42] [4] 0 0 (by decide))
  have Z4556 := (m.poolC true [41, 42] [4] 0 1 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4560 := (m.poolC true [41, 44] [4] 0 1 (by decide))
  have Z4562 := (m.poolC true [41, 47] [2] 1 0 (by decide))
  have Z4563 := (m.poolC true [41, 47] [4] 0 0 (by decide))
  have Z4564 := (m.poolC true [41, 47] [4] 0 1 (by decide))
  have Z4570 := (m.poolC true [41, 50] [2] 1 0 (by decide))
  have Z4578 := (m.poolC true [41, 55] [2] 1 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4584 := (m.poolC true [41, 59] [4] 0 1 (by decide))
  have Z4586 := (m.poolC true [41, 62] [2] 1 0 (by decide))
  have Z4587 := (m.poolC true [41, 62] [4] 0 0 (by decide))
  have Z4591 := (m.poolC true [42, 44] [4] 0 0 (by decide))
  have Z4592 := (m.poolC true [42, 44] [4] 0 1 (by decide))
  have Z4595 := (m.poolC true [42, 47] [4] 0 0 (by decide))
  have Z4598 := (m.poolC true [42, 49] [2] 1 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4620 := (m.poolC true [42, 62] [4] 0 1 (by decide))
  have Z4623 := (m.poolC true [44, 47] [4] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4648 := (m.poolC true [44, 62] [4] 0 1 (by decide))
  have Z4651 := (m.poolC true [47, 49] [4] 0 0 (by decide))
  have Z4654 := (m.poolC true [47, 50] [2] 1 0 (by decide))
  have Z4662 := (m.poolC true [47, 55] [2] 1 0 (by decide))
  have Z4663 := (m.poolC true [47, 55] [4] 0 0 (by decide))
  have Z4667 := (m.poolC true [47, 59] [4] 0 0 (by decide))
  have Z4668 := (m.poolC true [47, 59] [4] 0 1 (by decide))
  have Z4670 := (m.poolC true [47, 62] [2] 1 0 (by decide))
  have Z4671 := (m.poolC true [47, 62] [4] 0 0 (by decide))
  have Z4674 := (m.poolC true [49, 50] [2] 1 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4700 := (m.poolC true [50, 55] [4] 0 1 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4708 := (m.poolC true [50, 62] [4] 0 1 (by decide))
  have Z4722 := (m.poolC true [55, 59] [2] 1 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4727 := (m.poolC true [55, 62] [4] 0 0 (by decide))
  have Z4728 := (m.poolC true [55, 62] [4] 0 1 (by decide))
  have Z4729 := (m.poolC true [59, 62] [2] 0 0 (by decide))
  have Z4730 := (m.poolC true [59, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4732 := (m.poolC true [59, 62] [4] 0 1 (by decide))
  have Z4921 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [13, 21, 49] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [13, 25, 42] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [13, 25, 49] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [13, 25, 50] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [13, 26, 50] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [13, 28, 50] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [13, 31, 50] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [13, 41, 42] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [13, 41, 44] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [13, 41, 49] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [13, 41, 50] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [13, 42, 44] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [13, 42, 47] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [13, 42, 49] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [13, 42, 50] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [13, 44, 47] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [13, 44, 62] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [13, 47, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [13, 49, 62] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [13, 50, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [21, 25, 42] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [21, 28, 49] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [21, 31, 50] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [21, 41, 49] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [21, 47, 49] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [25, 37, 42] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [25, 41, 44] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [25, 41, 49] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [25, 41, 50] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5383 := (m.poolC true [25, 42, 47] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5401 := (m.poolC true [25, 47, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [25, 49, 62] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [25, 50, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [25, 50, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [26, 28, 37] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [26, 28, 42] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [26, 28, 49] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [26, 28, 50] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [26, 37, 49] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [26, 37, 50] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [26, 41, 44] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [26, 41, 50] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [26, 42, 47] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [26, 44, 47] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [26, 44, 50] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [26, 47, 49] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [26, 47, 50] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [28, 31, 50] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [28, 37, 49] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [28, 37, 50] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [28, 41, 50] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [28, 42, 50] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [28, 42, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [28, 44, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [28, 47, 49] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [28, 49, 50] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [28, 49, 62] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [28, 50, 55] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [28, 50, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [31, 37, 50] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5624 := (m.poolC true [31, 42, 62] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [31, 47, 50] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5644 := (m.poolC true [31, 50, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [37, 42, 49] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [37, 42, 50] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [37, 47, 50] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [37, 49, 62] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [37, 50, 55] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [37, 50, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [41, 42, 44] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [41, 42, 47] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [41, 42, 49] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [41, 42, 50] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [41, 42, 62] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [41, 44, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [41, 47, 49] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [41, 47, 50] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [41, 49, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [41, 49, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [41, 50, 55] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [41, 50, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [42, 44, 47] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [42, 47, 49] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [42, 47, 50] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [42, 47, 55] [] 0 0 (by decide))
  have Z5800 := (m.poolC true [42, 47, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [42, 47, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [44, 47, 49] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [44, 47, 50] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [44, 47, 55] [] 0 0 (by decide))
  have Z5822 := (m.poolC true [44, 47, 62] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [44, 49, 62] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [44, 50, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [44, 55, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [44, 59, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [47, 49, 50] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [47, 49, 55] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [47, 49, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [47, 49, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [47, 50, 55] [] 0 0 (by decide))
  have Z5846 := (m.poolC true [47, 50, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [49, 50, 55] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [49, 50, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [49, 55, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [49, 59, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [50, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 10] [57] 1 0 (by decide))
  have Z5966 := (m.poolC false [3, 12] [57] 1 0 (by decide))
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
  have Z6034 := (m.poolC false [5, 10] [57] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 17] [57] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [57] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 30] [57] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 34] [57] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 54] [57] 1 0 (by decide))
  have Z6102 := (m.poolC false [9, 10] [57] 1 0 (by decide))
  have Z6114 := (m.poolC false [9, 17] [57] 1 0 (by decide))
  have Z6118 := (m.poolC false [9, 18] [57] 1 0 (by decide))
  have Z6126 := (m.poolC false [9, 23] [57] 1 0 (by decide))
  have Z6130 := (m.poolC false [9, 27] [57] 1 0 (by decide))
  have Z6134 := (m.poolC false [9, 30] [57] 1 0 (by decide))
  have Z6154 := (m.poolC false [9, 43] [57] 1 0 (by decide))
  have Z6158 := (m.poolC false [9, 46] [57] 1 0 (by decide))
  have Z6166 := (m.poolC false [9, 54] [57] 1 0 (by decide))
  have Z6178 := (m.poolC false [10, 17] [57] 1 0 (by decide))
  have Z6182 := (m.poolC false [10, 18] [57] 1 0 (by decide))
  have Z6190 := (m.poolC false [10, 23] [57] 1 0 (by decide))
  have Z6194 := (m.poolC false [10, 27] [57] 1 0 (by decide))
  have Z6202 := (m.poolC false [10, 33] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6214 := (m.poolC false [10, 39] [57] 1 0 (by decide))
  have Z6218 := (m.poolC false [10, 43] [57] 1 0 (by decide))
  have Z6350 := (m.poolC false [17, 18] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6362 := (m.poolC false [17, 27] [57] 1 0 (by decide))
  have Z6366 := (m.poolC false [17, 30] [57] 1 0 (by decide))
  have Z6370 := (m.poolC false [17, 33] [57] 1 0 (by decide))
  have Z6374 := (m.poolC false [17, 34] [57] 1 0 (by decide))
  have Z6378 := (m.poolC false [17, 36] [57] 1 0 (by decide))
  have Z6382 := (m.poolC false [17, 39] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6398 := (m.poolC false [17, 54] [57] 1 0 (by decide))
  have Z6402 := (m.poolC false [18, 20] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6410 := (m.poolC false [18, 27] [57] 1 0 (by decide))
  have Z6414 := (m.poolC false [18, 30] [57] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 33] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6430 := (m.poolC false [18, 39] [57] 1 0 (by decide))
  have Z6434 := (m.poolC false [18, 43] [57] 1 0 (by decide))
  have Z6438 := (m.poolC false [18, 46] [57] 1 0 (by decide))
  have Z6450 := (m.poolC false [20, 23] [57] 1 0 (by decide))
  have Z6494 := (m.poolC false [23, 27] [57] 1 0 (by decide))
  have Z6498 := (m.poolC false [23, 30] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6506 := (m.poolC false [23, 34] [57] 1 0 (by decide))
  have Z6510 := (m.poolC false [23, 36] [57] 1 0 (by decide))
  have Z6514 := (m.poolC false [23, 39] [57] 1 0 (by decide))
  have Z6518 := (m.poolC false [23, 43] [57] 1 0 (by decide))
  have Z6530 := (m.poolC false [23, 54] [57] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 30] [57] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 33] [57] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 34] [57] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 39] [57] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 43] [57] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 46] [57] 1 0 (by decide))
  have Z6566 := (m.poolC false [27, 54] [57] 1 0 (by decide))
  have Z6570 := (m.poolC false [30, 33] [57] 1 0 (by decide))
  have Z6574 := (m.poolC false [30, 34] [57] 1 0 (by decide))
  have Z6582 := (m.poolC false [30, 39] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6610 := (m.poolC false [33, 39] [57] 1 0 (by decide))
  have Z6626 := (m.poolC false [33, 54] [57] 1 0 (by decide))
  have Z6634 := (m.poolC false [34, 39] [57] 1 0 (by decide))
  have Z6650 := (m.poolC false [34, 54] [57] 1 0 (by decide))
  have Z6686 := (m.poolC false [39, 54] [57] 1 0 (by decide))
  have Z6698 := (m.poolC false [43, 54] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 10] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 43] [] 0 0 (by decide))
  have Z6731 := (m.poolC false [3, 9, 10] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 9, 30] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 9, 43] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 9, 54] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 10, 20] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 10, 30] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 10, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 10, 43] [] 0 0 (by decide))
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 12, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 12, 43] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 20, 43] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 43] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 30, 36] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 30, 43] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 30, 46] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 39, 43] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 43, 46] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 43, 54] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 9, 10] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 9, 12] [] 0 0 (by decide))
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
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 10, 18] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 10, 43] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6952 := (m.poolC false [5, 17, 34] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 43] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 17, 46] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 20, 43] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 20, 46] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 23, 43] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 30, 36] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7040 := (m.poolC false [9, 10, 18] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [9, 10, 36] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7049 := (m.poolC false [9, 10, 43] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [9, 17, 43] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [9, 17, 46] [] 0 0 (by decide))
  have Z7096 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [9, 18, 33] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [9, 18, 36] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [9, 18, 43] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [9, 18, 46] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [9, 20, 39] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [9, 20, 43] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7123 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [9, 23, 43] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [9, 27, 43] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [9, 27, 46] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [9, 30, 43] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [9, 33, 36] [] 0 0 (by decide))
  have Z7147 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [9, 36, 39] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [9, 39, 43] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [9, 43, 46] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [10, 12, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [10, 12, 18] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [10, 12, 30] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [10, 12, 46] [] 0 0 (by decide))
  have Z7202 := (m.poolC false [10, 17, 18] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [10, 17, 30] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [10, 17, 43] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [10, 18, 23] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [10, 18, 43] [] 0 0 (by decide))
  have Z7224 := (m.poolC false [10, 18, 46] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [10, 20, 43] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [10, 23, 30] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [10, 23, 43] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [10, 27, 43] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [10, 30, 39] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [10, 30, 43] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [10, 30, 46] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [10, 30, 54] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [10, 43, 46] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [12, 17, 18] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [12, 17, 20] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [12, 17, 23] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [12, 17, 30] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [12, 17, 36] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [12, 20, 36] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [12, 23, 30] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [12, 27, 33] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [12, 27, 39] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [12, 30, 46] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 43] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [17, 30, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 30, 43] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [17, 33, 46] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [17, 34, 46] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [17, 39, 43] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [17, 43, 46] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 27, 43] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 30, 43] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [18, 30, 46] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [18, 39, 43] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 23, 43] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [23, 27, 43] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [23, 30, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [23, 30, 43] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [23, 30, 46] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [23, 34, 54] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [23, 39, 43] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 30, 39] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 30, 43] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 30, 46] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 36, 46] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 39, 43] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 43, 46] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [30, 34, 43] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [30, 34, 46] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [30, 39, 43] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [30, 43, 46] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [30, 43, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [34, 36, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [34, 39, 43] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [34, 46, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [39, 43, 54] [] 0 0 (by decide))
  intro h12 h20 h64 h74 h76 h80 h84 h94 h100 h116 h117 h120 h127
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u74 := negOk (f:=f) (i:=74) (fun eq => h74 ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mp eq))
  have u76 := negOk (f:=f) (i:=76) (fun eq => h76 ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mp eq))
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := negOk (f:=f) (i:=127) (fun eq => h127 ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u16 := (R u80 Z758 80)
  have u36 := (R u100 Z1818 100)
  have u52 := (R u116 Z2666 116)
  have u53 := (R u117 Z2719 117)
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
  have u125 := (R u126 (R u121 (R u117 Z3155 117) 121) 126)
  have good : Claims4 f s24086 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4411 u120 120),(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R (R u20 Z996 20) u52 52),(R Z5506 u120 120),(R (R u20 Z996 20) u52 52),(R (R u20 Z996 20) u52 52)⟩,⟨Z1957,Z6760,Z1957,Z1957⟩,⟨(R u121 Z2956 121),Z7737,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z295,(R (R Z4727 u120 120) u127 127),Z295,Z295⟩,⟨Z1210,(R (R Z5751 u120 120) u127 127),Z1210,Z1210⟩,⟨(R Z2185 u74 74),Z6903,(R Z2185 u74 74),(R Z2185 u74 74)⟩,Z3425⟩,⟨⟨Z545,Z5206,Z545,Z545⟩,⟨(R u12 Z1404 12),(R Z5860 u120 120),(R u12 Z1404 12),(R u12 Z1404 12)⟩,⟨(R Z2345 u125 125),(R Z7118 u74 74),(R Z2345 u125 125),(R Z2345 u125 125)⟩,Z3663⟩,⟨⟨(R u80 Z787 80),(R Z5381 u127 127),(R u80 Z787 80),(R u80 Z787 80)⟩,⟨(R u65 Z1700 65),Z6418,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨(R u116 Z2602 116),Z7367,(R u116 Z2602 116),(R u116 Z2602 116)⟩,Z4095⟩⟩,⟨⟨⟨(R u65 Z29 65),Z4563,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z1079,(R Z5548 u120 120),Z1079,Z1079⟩,⟨(R u7 Z1990 7),Z6800,(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u57 Z3032 57),Z7793,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨(R u71 Z327 71),Z4950,(R u71 Z327 71),(R u71 Z327 71)⟩,⟨(R u121 Z1276 121),Z5777,(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨Z2224,Z6973,Z2224,Z2224⟩,Z3458⟩,⟨⟨Z602,Z5237,Z602,Z602⟩,⟨(R (R Z1469 u30 30) u61 61),Z5994,(R (R Z1469 u30 30) u61 61),(R (R Z1469 u30 30) u61 61)⟩,⟨Z2404,(R Z7158 u74 74),Z2404,Z2404⟩,Z3715⟩,⟨⟨(R u65 Z843 65),(R Z5417 u127 127),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨(R u100 Z1754 100),Z6542,(R u100 Z1754 100),(R u100 Z1754 100)⟩,⟨Z2665,Z7522,Z2665,Z2665⟩,(R Z4251 u127 127)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4611 u120 120),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R Z1126 u94 94),(R Z5584 u120 120),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨Z2024,Z6841,Z2024,Z2024⟩,(R u126 Z3207 126)⟩,⟨⟨(R u71 Z363 71),(R Z4988 u120 120),(R u71 Z363 71),(R u71 Z363 71)⟩,⟨Z1341,Z5800,Z1341,Z1341⟩,⟨(R u12 Z2246 12),(R Z7040 u74 74),(R u12 Z2246 12),(R u12 Z2246 12)⟩,Z3534⟩,⟨⟨Z649,(R Z5300 u120 120),Z649,Z649⟩,⟨Z1569,Z6098,Z1569,Z1569⟩,⟨(R Z2451 u127 127),Z7222,(R Z2451 u127 127),(R Z2451 u127 127)⟩,Z3783⟩,⟨⟨Z909,(R Z5440 u120 120),Z909,Z909⟩,⟨(R u116 (R u100 Z1847 100) 116),Z6714,(R u116 (R u100 Z1847 100) 116),(R u116 (R u100 Z1847 100) 116)⟩,⟨(R (R u117 Z2770 117) u125 125),Z7578,(R (R u117 Z2770 117) u125 125),(R (R u117 Z2770 117) u125 125)⟩,(R Z4302 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),(R Z4671 u127 127),(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,⟨(R u71 Z1163 71),(R Z5640 u120 120),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u121 Z2112 121),Z6880,(R u121 Z2112 121),(R u121 Z2112 121)⟩,Z3326⟩,⟨⟨(R Z436 u74 74),Z5029,(R Z436 u74 74),(R Z436 u74 74)⟩,⟨Z1381,(R Z5827 u127 127),Z1381,Z1381⟩,⟨(R u100 Z2282 100),(R Z7087 u74 74),(R u100 Z2282 100),(R u100 Z2282 100)⟩,Z3596⟩,⟨⟨(R u7 Z716 7),Z5330,(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1606,Z6214,Z1606,Z1606⟩,⟨(R u57 Z2509 57),Z7260,(R u57 Z2509 57),(R u57 Z2509 57)⟩,Z3864⟩,⟨⟨(R Z966 u84 84),Z5479,(R Z966 u84 84),(R Z966 u84 84)⟩,⟨(R Z1897 u53 53),(R Z6738 u74 74),(R Z1897 u53 53),(R Z1897 u53 53)⟩,⟨(R u117 Z2863 117),Z7639,(R u117 Z2863 117),(R u117 Z2863 117)⟩,Z4344⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z4459 u120 120),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z1047 u53 53),Z5511,(R Z1047 u53 53),(R Z1047 u53 53)⟩,⟨Z1968,Z6766,Z1968,Z1968⟩,⟨(R u121 Z2963 121),Z7743,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R u7 Z304 7),(R Z4731 u127 127),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨(R (R Z1231 u84 84) u120 120),Z5755,(R (R Z1231 u84 84) u120 120),(R (R Z1231 u84 84) u120 120)⟩,⟨Z2189,Z6907,Z2189,Z2189⟩,Z3433⟩,⟨⟨(R u12 Z554 12),Z5211,(R u12 Z554 12),(R u12 Z554 12)⟩,⟨(R u20 (R u12 Z1414 12) 20),(R (R Z5867 u120 120) u127 127),(R u20 (R u12 Z1414 12) 20),(R u20 (R u12 Z1414 12) 20)⟩,⟨(R u126 Z2380 126),(R Z7129 u74 74),(R u126 Z2380 126),(R u126 Z2380 126)⟩,Z3677⟩,⟨⟨(R u80 Z804 80),Z5388,(R u80 Z804 80),(R u80 Z804 80)⟩,⟨Z1712,Z6438,Z1712,Z1712⟩,⟨(R Z2635 u52 52),Z7492,(R Z2635 u52 52),(R Z2635 u52 52)⟩,(R Z4111 u120 120)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R Z4579 u120 120),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R (R Z1101 u30 30) u54 54),Z5557,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1996 7),Z6808,(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z3047 121),Z7823,(R u121 Z3047 121),(R u121 Z3047 121)⟩⟩,⟨⟨(R u71 Z331 71),Z4956,(R u71 Z331 71),(R u71 Z331 71)⟩,⟨Z1282,(R Z5786 u120 120),Z1282,Z1282⟩,⟨Z2232,Z6982,Z2232,Z2232⟩,Z3505⟩,⟨⟨Z620,(R Z5246 u127 127),Z620,Z620⟩,⟨Z1490,Z6010,Z1490,Z1490⟩,⟨Z2413,Z7174,Z2413,Z2413⟩,Z3737⟩,⟨⟨(R u65 Z851 65),Z5424,(R u65 Z851 65),(R u65 Z851 65)⟩,⟨Z1765,Z6566,Z1765,Z1765⟩,⟨(R (R u116 (R Z2714 u84 84) 116) u120 120),Z7535,(R (R u116 (R Z2714 u84 84) 116) u120 120),(R (R u116 (R Z2714 u84 84) 116) u120 120)⟩,Z4271⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4620 u127 127),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u7 Z1132 7),(R Z5605 u120 120),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨(R Z2053 u36 36),Z6845,(R Z2053 u36 36),(R Z2053 u36 36)⟩,Z3231⟩,⟨⟨(R u80 (R u71 Z368 71) 80),Z5013,(R u80 (R u71 Z368 71) 80),(R u80 (R u71 Z368 71) 80)⟩,⟨Z1358,Z5805,Z1358,Z1358⟩,⟨Z2254,(R Z7044 u74 74),Z2254,Z2254⟩,Z3564⟩,⟨⟨Z657,(R Z5310 u120 120),Z657,Z657⟩,⟨Z1578,(R Z6126 u74 74),Z1578,Z1578⟩,⟨Z2459,Z7234,Z2459,Z2459⟩,Z3818⟩,⟨⟨(R Z913 u84 84),(R Z5461 u120 120),(R Z913 u84 84),(R Z913 u84 84)⟩,⟨(R u116 (R u100 Z1854 100) 116),Z6720,(R u116 (R u100 Z1854 100) 116),(R u116 (R u100 Z1854 100) 116)⟩,⟨(R u126 (R u117 Z2807 117) 126),Z7589,(R u126 (R u117 Z2807 117) 126),(R u126 (R u117 Z2807 117) 126)⟩,(R Z4311 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z4688,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,⟨(R u71 Z1171 71),(R Z5650 u120 120),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2121 121),(R Z6888 u74 74),(R u121 Z2121 121),(R u121 Z2121 121)⟩,Z3372⟩,⟨⟨(R u12 Z456 12),Z5045,(R u12 Z456 12),(R u12 Z456 12)⟩,⟨Z1387,(R Z5837 u127 127),Z1387,Z1387⟩,⟨Z2310,(R Z7092 u74 74),Z2310,Z2310⟩,Z3612⟩,⟨⟨(R u7 Z723 7),(R Z5349 u120 120),(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u80 Z1649 80),Z6362,(R u80 Z1649 80),(R u80 Z1649 80)⟩,⟨(R u121 Z2542 121),Z7267,(R u121 Z2542 121),(R u121 Z2542 121)⟩,Z3881⟩,⟨⟨(R u20 Z971 20),(R Z5487 u127 127),(R u20 Z971 20),(R u20 Z971 20)⟩,⟨Z1919,(R Z6744 u74 74),Z1919,Z1919⟩,⟨(R u57 Z2939 57),Z7693,(R u57 Z2939 57),(R u57 Z2939 57)⟩,(R Z4360 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4543 u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1054,Z5516,Z1054,Z1054⟩,⟨Z1973,Z6775,Z1973,Z1973⟩,⟨(R u126 (R u121 Z2997 121) 126),Z7756,(R u126 (R u121 Z2997 121) 126),(R u126 (R u121 Z2997 121) 126)⟩⟩,⟨⟨(R u71 Z318 71),Z4931,(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R u57 Z1239 57),(R Z5760 u127 127),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨Z2207,Z6926,Z2207,Z2207⟩,Z3443⟩,⟨⟨(R u12 Z561 12),(R Z5219 u120 120),(R u12 Z561 12),(R u12 Z561 12)⟩,⟨Z1433,(R Z5958 u74 74),Z1433,Z1433⟩,⟨(R u126 Z2388 126),(R Z7134 u74 74),(R u126 Z2388 126),(R u126 Z2388 126)⟩,Z3691⟩,⟨⟨(R u80 (R Z809 u76 76) 80),(R Z5402 u127 127),(R u80 (R Z809 u76 76) 80),(R u80 (R Z809 u76 76) 80)⟩,⟨(R u100 Z1740 100),Z6502,(R u100 Z1740 100),(R u100 Z1740 100)⟩,⟨(R u116 Z2643 116),Z7506,(R u116 Z2643 116),(R u116 Z2643 116)⟩,Z4211⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z4587 u127 127),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1106,(R Z5569 u120 120),Z1106,Z1106⟩,⟨(R u71 Z2012 71),Z6814,(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u121 Z3060 121),Z7834,(R u121 Z3060 121),(R u121 Z3060 121)⟩⟩,⟨⟨(R u7 Z335 7),Z4964,(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R Z1312 u58 58),Z5790,(R Z1312 u58 58),(R Z1312 u58 58)⟩,⟨Z2237,Z6993,Z2237,Z2237⟩,Z3515⟩,⟨⟨Z628,(R Z5274 u120 120),Z628,Z628⟩,⟨(R (R Z1498 u94 94) u125 125),(R Z6030 u74 74),(R (R Z1498 u94 94) u125 125),(R (R Z1498 u94 94) u125 125)⟩,⟨Z2427,Z7202,Z2427,Z2427⟩,Z3756⟩,⟨⟨(R u20 Z877 20),Z5429,(R u20 Z877 20),(R u20 Z877 20)⟩,⟨(R Z1790 u36 36),Z6602,(R Z1790 u36 36),(R Z1790 u36 36)⟩,⟨(R u117 Z2755 117),Z7547,(R u117 Z2755 117),(R u117 Z2755 117)⟩,Z4280⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z4648 u127 127),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u7 Z1141 7),(R Z5622 u120 120),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u100 Z2067 100),Z6851,(R u100 Z2067 100),(R u100 Z2067 100)⟩,(R u64 (R u62 Z3268 62) 64)⟩,⟨⟨(R u1 Z389 1),(R Z5018 u120 120),(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1369,(R Z5814 u120 120),Z1369,Z1369⟩,⟨Z2269,(R Z7049 u74 74),Z2269,Z2269⟩,Z3570⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z5316,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,⟨Z1582,(R Z6158 u74 74),Z1582,Z1582⟩,⟨(R u80 Z2484 80),Z7244,(R u80 Z2484 80),(R u80 Z2484 80)⟩,Z3824⟩,⟨⟨Z917,Z5468,Z917,Z917⟩,⟨(R u116 (R u100 Z1860 100) 116),Z6726,(R u116 (R u100 Z1860 100) 116),(R u116 (R u100 Z1860 100) 116)⟩,⟨Z2825,Z7593,Z2825,Z2825⟩,Z4332⟩⟩,⟨⟨⟨Z268,(R Z4700 u120 120),Z268,Z268⟩,⟨Z1177,Z5719,Z1177,Z1177⟩,⟨Z2131,(R Z6892 u74 74),Z2131,Z2131⟩,Z3380⟩,⟨⟨(R u12 Z500 12),(R (R Z5055 u120 120) u127 127),(R u12 Z500 12),(R u12 Z500 12)⟩,⟨Z1391,(R Z5842 u127 127),Z1391,Z1391⟩,⟨(R (R Z2320 u46 46) u61 61),(R Z7100 u74 74),(R (R Z2320 u46 46) u61 61),(R (R Z2320 u46 46) u61 61)⟩,Z3635⟩,⟨⟨(R u80 (R u71 Z739 71) 80),(R Z5372 u127 127),(R u80 (R u71 Z739 71) 80),(R u80 (R u71 Z739 71) 80)⟩,⟨(R u1 Z1666 1),Z6378,(R u1 Z1666 1),(R u1 Z1666 1)⟩,⟨Z2560,Z7309,Z2560,Z2560⟩,Z4063⟩,⟨⟨(R u20 Z976 20),Z5492,(R u20 Z976 20),(R u20 Z976 20)⟩,⟨Z1931,Z6751,Z1931,Z1931⟩,⟨(R u57 Z2946 57),Z7701,(R u57 Z2946 57),(R u57 Z2946 57)⟩,(R Z4368 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4556,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u117 Z1067 117),(R Z5539 u120 120),(R u117 Z1067 117),(R u117 Z1067 117)⟩,⟨(R u7 Z1981 7),Z6796,(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z3022 57),Z7778,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨(R u71 Z322 71),Z4944,(R u71 Z322 71),(R u71 Z322 71)⟩,⟨(R u121 Z1268 121),(R Z5771 u120 120),(R u121 Z1268 121),(R u121 Z1268 121)⟩,⟨Z2219,Z6952,Z2219,Z2219⟩,Z3451⟩,⟨⟨(R (R u12 Z569 12) u16 16),Z5224,(R (R u12 Z569 12) u16 16),(R (R u12 Z569 12) u16 16)⟩,⟨(R (R Z1445 u76 76) u84 84),Z5978,(R (R Z1445 u76 76) u84 84),(R (R Z1445 u76 76) u84 84)⟩,⟨(R u126 Z2394 126),(R Z7146 u74 74),(R u126 Z2394 126),(R u126 Z2394 126)⟩,Z3708⟩,⟨⟨(R u1 Z817 1),(R Z5409 u120 120),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u100 Z1750 100),Z6518,(R u100 Z1750 100),(R u100 Z1750 100)⟩,⟨(R u116 Z2647 116),Z7514,(R u116 Z2647 116),(R u116 Z2647 116)⟩,Z4228⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4598,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1118,Z5575,Z1118,Z1118⟩,⟨(R u71 Z2019 71),Z6830,(R u71 Z2019 71),(R u71 Z2019 71)⟩,(R u116 Z3117 116)⟩,⟨⟨(R u7 Z341 7),(R Z4976 u120 120),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R Z1336 u94 94),(R Z5795 u127 127),(R Z1336 u94 94),(R Z1336 u94 94)⟩,⟨Z2241,Z7017,Z2241,Z2241⟩,Z3528⟩,⟨⟨Z641,Z5280,Z641,Z641⟩,⟨Z1560,Z6058,Z1560,Z1560⟩,⟨Z2438,Z7207,Z2438,Z2438⟩,Z3776⟩,⟨⟨Z897,Z5434,Z897,Z897⟩,⟨(R u100 Z1797 100),Z6650,(R u100 Z1797 100),(R u100 Z1797 100)⟩,⟨(R u117 Z2764 117),Z7557,(R u117 Z2764 117),(R u117 Z2764 117)⟩,Z4291⟩⟩,⟨⟨⟨(R u20 (R u12 Z158 12) 20),(R Z4663 u120 120),(R u20 (R u12 Z158 12) 20),(R u20 (R u12 Z158 12) 20)⟩,⟨(R u7 Z1148 7),Z5633,(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨Z2083,Z6859,Z2083,Z2083⟩,(R u64 (R u62 Z3278 62) 64)⟩,⟨⟨(R u65 Z427 65),Z5022,(R u65 Z427 65),(R u65 Z427 65)⟩,⟨Z1375,Z5818,Z1375,Z1375⟩,⟨Z2274,(R Z7082 u74 74),Z2274,Z2274⟩,Z3589⟩,⟨⟨Z687,Z5321,Z687,Z687⟩,⟨(R Z1602 u127 127),Z6190,(R Z1602 u127 127),(R Z1602 u127 127)⟩,⟨(R u80 Z2493 80),Z7253,(R u80 Z2493 80),(R u80 Z2493 80)⟩,Z3835⟩,⟨⟨(R u20 Z926 20),Z5474,(R u20 Z926 20),(R u20 Z926 20)⟩,⟨(R u100 Z1866 100),(R Z6734 u74 74),(R u100 Z1866 100),(R u100 Z1866 100)⟩,⟨(R Z2848 u53 53),Z7602,(R Z2848 u53 53),(R Z2848 u53 53)⟩,Z4339⟩⟩,⟨⟨⟨Z289,(R Z4722 u120 120),Z289,Z289⟩,⟨(R u20 Z1193 20),(R Z5742 u127 127),(R u20 Z1193 20),(R u20 Z1193 20)⟩,⟨(R (R Z2161 u46 46) u58 58),(R Z6896 u74 74),(R (R Z2161 u46 46) u58 58),(R (R Z2161 u46 46) u58 58)⟩,Z3386⟩,⟨⟨(R Z540 u76 76),Z5195,(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R u20 Z1396 20),(R (R Z5851 u120 120) u127 127),(R u20 Z1396 20),(R u20 Z1396 20)⟩,⟨Z2336,(R Z7104 u74 74),Z2336,Z2336⟩,Z3647⟩,⟨⟨(R u71 Z746 71),Z5376,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R u65 Z1692 65),Z6402,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨(R (R Z2585 u54 54) u58 58),Z7337,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,Z4084⟩,⟨⟨(R u20 Z984 20),Z5497,(R u20 Z984 20),(R u20 Z984 20)⟩,⟨(R (R Z1949 u46 46) u54 54),Z6755,(R (R Z1949 u46 46) u54 54),(R (R Z1949 u46 46) u54 54)⟩,⟨(R u121 Z2951 121),Z7723,(R u121 Z2951 121),(R u121 Z2951 121)⟩,Z4388⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z13 1),(R Z4412 u120 120),(R u1 Z13 1),(R u1 Z13 1)⟩,⟨Z1023,(R (R Z5507 u120 120) u127 127),Z1023,Z1023⟩,⟨Z1959,Z6761,Z1959,Z1959⟩,⟨(R u121 Z2957 121),Z7738,(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨Z296,(R (R Z4728 u120 120) u127 127),Z296,Z296⟩,⟨Z1222,(R Z5752 u127 127),Z1222,Z1222⟩,⟨(R Z2186 u74 74),Z6904,(R Z2186 u74 74),(R Z2186 u74 74)⟩,Z3427⟩,⟨⟨(R u12 Z548 12),(R Z5207 u127 127),(R u12 Z548 12),(R u12 Z548 12)⟩,⟨(R u20 (R u12 Z1408 12) 20),(R (R Z5861 u120 120) u127 127),(R u20 (R u12 Z1408 12) 20),(R u20 (R u12 Z1408 12) 20)⟩,⟨(R Z2346 u125 125),(R Z7123 u74 74),(R Z2346 u125 125),(R Z2346 u125 125)⟩,Z3665⟩,⟨⟨(R u80 Z794 80),Z5383,(R u80 Z794 80),(R u80 Z794 80)⟩,⟨(R u65 Z1701 65),Z6422,(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2611,Z7489,Z2611,Z2611⟩,Z4096⟩⟩,⟨⟨⟨(R u65 Z30 65),Z4564,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1082,Z5549,Z1082,Z1082⟩,⟨(R u7 Z1992 7),Z6801,(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u57 Z3033 57),Z7818,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨(R u71 Z328 71),(R Z4951 u127 127),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R u121 Z1277 121),(R Z5778 u127 127),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨Z2225,Z6976,Z2225,Z2225⟩,Z3500⟩,⟨⟨Z605,Z5241,Z605,Z605⟩,⟨(R (R Z1470 u30 30) u61 61),Z5998,(R (R Z1470 u30 30) u61 61),(R (R Z1470 u30 30) u61 61)⟩,⟨Z2407,(R Z7163 u74 74),Z2407,Z2407⟩,Z3716⟩,⟨⟨(R u65 Z845 65),Z5420,(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1757,Z6550,Z1757,Z1757⟩,⟨(R u116 (R u100 Z2695 100) 116),Z7524,(R u116 (R u100 Z2695 100) 116),(R u116 (R u100 Z2695 100) 116)⟩,Z4254⟩⟩,⟨⟨⟨(R Z87 u74 74),(R Z4612 u120 120),(R Z87 u74 74),(R Z87 u74 74)⟩,⟨(R Z1127 u94 94),(R (R Z5585 u120 120) u127 127),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨Z2030,Z6842,Z2030,Z2030⟩,(R (R u126 (R (R Z3210 u94 94) u125 125) 126) u128 128)⟩,⟨⟨(R u71 Z364 71),(R Z4990 u127 127),(R u71 Z364 71),(R u71 Z364 71)⟩,⟨Z1346,(R Z5801 u127 127),Z1346,Z1346⟩,⟨Z2248,(R Z7041 u74 74),Z2248,Z2248⟩,Z3547⟩,⟨⟨Z650,Z5301,Z650,Z650⟩,⟨Z1572,(R Z6102 u74 74),Z1572,Z1572⟩,⟨(R Z2452 u127 127),Z7223,(R Z2452 u127 127),(R Z2452 u127 127)⟩,Z3784⟩,⟨⟨Z910,(R Z5442 u127 127),Z910,Z910⟩,⟨(R u100 Z1849 100),Z6717,(R u100 Z1849 100),(R u100 Z1849 100)⟩,⟨(R (R u117 Z2771 117) u125 125),Z7581,(R (R u117 Z2771 117) u125 125),(R (R u117 Z2771 117) u125 125)⟩,(R Z4303 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z4674,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u71 Z1165 71),(R Z5642 u127 127),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 Z2115 121),(R Z6884 u74 74),(R u121 Z2115 121),(R u121 Z2115 121)⟩,Z3327⟩,⟨⟨(R u12 Z452 12),(R Z5035 u127 127),(R u12 Z452 12),(R u12 Z452 12)⟩,⟨Z1384,(R Z5831 u127 127),Z1384,Z1384⟩,⟨(R u100 Z2285 100),(R Z7088 u74 74),(R u100 Z2285 100),(R u100 Z2285 100)⟩,Z3606⟩,⟨⟨(R u7 Z719 7),(R Z5337 u120 120),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1637,Z6218,Z1637,Z1637⟩,⟨(R u121 Z2535 121),Z7261,(R u121 Z2535 121),(R u121 Z2535 121)⟩,Z3866⟩,⟨⟨(R Z967 u84 84),(R Z5480 u127 127),(R Z967 u84 84),(R Z967 u84 84)⟩,⟨(R u117 Z1900 117),(R Z6739 u74 74),(R u117 Z1900 117),(R u117 Z1900 117)⟩,⟨(R u117 Z2864 117),Z7688,(R u117 Z2864 117),(R u117 Z2864 117)⟩,Z4346⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z4466 u127 127),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z1049 u53 53),Z5512,(R Z1049 u53 53),(R Z1049 u53 53)⟩,⟨Z1969,Z6768,Z1969,Z1969⟩,⟨(R (R u121 Z2964 121) u125 125),Z7745,(R (R u121 Z2964 121) u125 125),(R (R u121 Z2964 121) u125 125)⟩⟩,⟨⟨(R u7 Z306 7),(R Z4732 u127 127),(R u7 Z306 7),(R u7 Z306 7)⟩,⟨(R (R Z1233 u84 84) u120 120),Z5756,(R (R Z1233 u84 84) u120 120),(R (R Z1233 u84 84) u120 120)⟩,⟨Z2194,Z6913,Z2194,Z2194⟩,Z3437⟩,⟨⟨(R u12 Z555 12),Z5212,(R u12 Z555 12),(R u12 Z555 12)⟩,⟨Z1421,(R Z5868 u127 127),Z1421,Z1421⟩,⟨(R u126 Z2382 126),(R Z7130 u74 74),(R u126 Z2382 126),(R u126 Z2382 126)⟩,Z3679⟩,⟨⟨(R u80 (R Z805 u76 76) 80),(R Z5396 u127 127),(R u80 (R Z805 u76 76) 80),(R u80 (R Z805 u76 76) 80)⟩,⟨Z1729,Z6450,Z1729,Z1729⟩,⟨(R Z2637 u52 52),Z7494,(R Z2637 u52 52),(R Z2637 u52 52)⟩,Z4116⟩⟩,⟨⟨⟨(R u65 Z34 65),(R Z4580 u120 120),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R (R Z1102 u30 30) u54 54),(R Z5558 u127 127),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1997 7),Z6809,(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R u121 Z3048 121),Z7824,(R u121 Z3048 121),(R u121 Z3048 121)⟩⟩,⟨⟨(R u71 Z332 71),Z4957,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨Z1288,(R (R Z5787 u120 120) u127 127),Z1288,Z1288⟩,⟨Z2233,Z6983,Z2233,Z2233⟩,Z3506⟩,⟨⟨Z621,(R Z5267 u127 127),Z621,Z621⟩,⟨(R (R Z1495 u94 94) u125 125),Z6014,(R (R Z1495 u94 94) u125 125),(R (R Z1495 u94 94) u125 125)⟩,⟨Z2423,Z7175,Z2423,Z2423⟩,Z3741⟩,⟨⟨(R u65 Z853 65),Z5425,(R u65 Z853 65),(R u65 Z853 65)⟩,⟨Z1779,Z6570,Z1779,Z1779⟩,⟨(R u117 Z2749 117),Z7539,(R u117 Z2749 117),(R u117 Z2749 117)⟩,Z4276⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4623,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u7 Z1135 7),(R Z5607 u127 127),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R Z2055 u36 36),Z6847,(R Z2055 u36 36),(R Z2055 u36 36)⟩,(R u64 (R u62 Z3265 62) 64)⟩,⟨⟨(R u80 (R u71 Z369 71) 80),Z5014,(R u80 (R u71 Z369 71) 80),(R u80 (R u71 Z369 71) 80)⟩,⟨Z1363,(R Z5806 u127 127),Z1363,Z1363⟩,⟨(R u12 Z2255 12),(R Z7046 u74 74),(R u12 Z2255 12),(R u12 Z2255 12)⟩,Z3566⟩,⟨⟨(R (R Z674 u16 16) u46 46),(R (R Z5311 u120 120) u127 127),(R (R Z674 u16 16) u46 46),(R (R Z674 u16 16) u46 46)⟩,⟨Z1579,(R Z6130 u74 74),Z1579,Z1579⟩,⟨(R u64 Z2460 64),Z7238,(R u64 Z2460 64),(R u64 Z2460 64)⟩,Z3821⟩,⟨⟨(R Z914 u84 84),Z5462,(R Z914 u84 84),(R Z914 u84 84)⟩,⟨(R u116 (R u100 Z1856 100) 116),Z6722,(R u116 (R u100 Z1856 100) 116),(R u116 (R u100 Z1856 100) 116)⟩,⟨(R u126 Z2815 126),Z7590,(R u126 Z2815 126),(R u126 Z2815 126)⟩,Z4316⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),(R Z4691 u127 127),(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,⟨(R u71 Z1172 71),(R (R Z5651 u120 120) u127 127),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2123 121),(R Z6889 u74 74),(R u121 Z2123 121),(R u121 Z2123 121)⟩,Z3373⟩,⟨⟨Z459,(R Z5046 u127 127),Z459,Z459⟩,⟨Z1388,Z5838,Z1388,Z1388⟩,⟨(R (R Z2316 u46 46) u61 61),(R Z7096 u74 74),(R (R Z2316 u46 46) u61 61),(R (R Z2316 u46 46) u61 61)⟩,Z3613⟩,⟨⟨(R u7 Z725 7),Z5350,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1654 u94 94) u128 128),Z6366,(R (R Z1654 u94 94) u128 128),(R (R Z1654 u94 94) u128 128)⟩,⟨(R u121 (R u117 Z2544 117) 121),Z7287,(R u121 (R u117 Z2544 117) 121),(R u121 (R u117 Z2544 117) 121)⟩,Z4059⟩,⟨⟨(R u20 Z972 20),Z5488,(R u20 Z972 20),(R u20 Z972 20)⟩,⟨Z1924,(R Z6745 u74 74),Z1924,Z1924⟩,⟨(R u57 Z2940 57),Z7696,(R u57 Z2940 57),(R u57 Z2940 57)⟩,Z4364⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z4547,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u117 Z1056 117),(R Z5518 u120 120),(R u117 Z1056 117),(R u117 Z1056 117)⟩,⟨Z1974,Z6793,Z1974,Z1974⟩,⟨(R u126 (R u121 Z2998 121) 126),Z7759,(R u126 (R u121 Z2998 121) 126),(R u126 (R u121 Z2998 121) 126)⟩⟩,⟨⟨(R u71 Z319 71),Z4937,(R u71 Z319 71),(R u71 Z319 71)⟩,⟨(R u57 Z1242 57),(R Z5767 u127 127),(R u57 Z1242 57),(R u57 Z1242 57)⟩,⟨Z2212,Z6928,Z2212,Z2212⟩,Z3446⟩,⟨⟨(R u12 Z562 12),Z5220,(R u12 Z562 12),(R u12 Z562 12)⟩,⟨(R (R Z1441 u76 76) u84 84),Z5962,(R (R Z1441 u76 76) u84 84),(R (R Z1441 u76 76) u84 84)⟩,⟨(R u126 Z2390 126),(R Z7140 u74 74),(R u126 Z2390 126),(R u126 Z2390 126)⟩,Z3694⟩,⟨⟨(R u80 (R Z810 u76 76) 80),(R Z5405 u120 120),(R u80 (R Z810 u76 76) 80),(R u80 (R Z810 u76 76) 80)⟩,⟨(R u100 Z1741 100),Z6506,(R u100 Z1741 100),(R u100 Z1741 100)⟩,⟨(R u116 Z2644 116),Z7508,(R u116 Z2644 116),(R u116 Z2644 116)⟩,Z4216⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4591,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1108,(R Z5571 u127 127),Z1108,Z1108⟩,⟨(R u71 Z2013 71),Z6818,(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨Z3071,Z7845,Z3071,Z3071⟩⟩,⟨⟨(R u7 Z337 7),(R Z4965 u127 127),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R (R Z1313 u30 30) u58 58),Z5791,(R (R Z1313 u30 30) u58 58),(R (R Z1313 u30 30) u58 58)⟩,⟨Z2238,Z6995,Z2238,Z2238⟩,Z3519⟩,⟨⟨Z631,Z5275,Z631,Z631⟩,⟨Z1553,Z6034,Z1553,Z1553⟩,⟨Z2428,Z7203,Z2428,Z2428⟩,Z3757⟩,⟨⟨(R u20 Z879 20),(R Z5430 u127 127),(R u20 Z879 20),(R u20 Z879 20)⟩,⟨Z1791,Z6610,Z1791,Z1791⟩,⟨(R u117 Z2757 117),Z7548,(R u117 Z2757 117),(R u117 Z2757 117)⟩,Z4283⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4651,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u7 Z1143 7),(R Z5624 u127 127),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u100 Z2069 100),Z6852,(R u100 Z2069 100),(R u100 Z2069 100)⟩,(R u64 (R u62 Z3275 62) 64)⟩,⟨⟨(R u1 Z392 1),Z5019,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1370,(R (R Z5815 u120 120) u127 127),Z1370,Z1370⟩,⟨(R u100 Z2270 100),(R Z7050 u74 74),(R u100 Z2270 100),(R u100 Z2270 100)⟩,Z3572⟩,⟨⟨(R (R (R Z678 u16 16) u30 30) u46 46),Z5317,(R (R (R Z678 u16 16) u30 30) u46 46),(R (R (R Z678 u16 16) u30 30) u46 46)⟩,⟨Z1590,(R Z6166 u74 74),Z1590,Z1590⟩,⟨Z2485,Z7248,Z2485,Z2485⟩,Z3825⟩,⟨⟨(R u20 Z919 20),(R Z5470 u120 120),(R u20 Z919 20),(R u20 Z919 20)⟩,⟨(R u116 (R u100 Z1861 100) 116),Z6727,(R u116 (R u100 Z1861 100) 116),(R u116 (R u100 Z1861 100) 116)⟩,⟨Z2830,Z7594,Z2830,Z2830⟩,Z4334⟩⟩,⟨⟨⟨Z269,(R Z4706 u127 127),Z269,Z269⟩,⟨Z1182,Z5720,Z1182,Z1182⟩,⟨Z2151,(R Z6893 u74 74),Z2151,Z2151⟩,Z3382⟩,⟨⟨(R u12 Z503 12),(R Z5056 u127 127),(R u12 Z503 12),(R u12 Z503 12)⟩,⟨Z1392,(R Z5844 u120 120),Z1392,Z1392⟩,⟨Z2323,(R Z7101 u74 74),Z2323,Z2323⟩,Z3642⟩,⟨⟨(R u80 (R u71 Z740 71) 80),Z5373,(R u80 (R u71 Z740 71) 80),(R u80 (R u71 Z740 71) 80)⟩,⟨(R u1 Z1672 1),Z6382,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z7311,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,Z4064⟩,⟨⟨(R u20 Z978 20),(R Z5493 u127 127),(R u20 Z978 20),(R u20 Z978 20)⟩,⟨Z1937,Z6752,Z1937,Z1937⟩,⟨(R u57 Z2947 57),Z7702,(R u57 Z2947 57),(R u57 Z2947 57)⟩,Z4380⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4559,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z1070,Z5540,Z1070,Z1070⟩,⟨(R u7 Z1984 7),Z6797,(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z3029 57),Z7779,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨(R u71 Z324 71),Z4946,(R u71 Z324 71),(R u71 Z324 71)⟩,⟨(R u121 Z1270 121),Z5772,(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨Z2220,Z6955,Z2220,Z2220⟩,Z3452⟩,⟨⟨(R u12 Z570 12),Z5229,(R u12 Z570 12),(R u12 Z570 12)⟩,⟨(R (R Z1446 u76 76) u84 84),Z5982,(R (R Z1446 u76 76) u84 84),(R (R Z1446 u76 76) u84 84)⟩,⟨Z2396,(R Z7147 u74 74),Z2396,Z2396⟩,Z3710⟩,⟨⟨(R u1 Z823 1),(R Z5411 u127 127),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u100 Z1751 100),Z6530,(R u100 Z1751 100),(R u100 Z1751 100)⟩,⟨(R u116 Z2648 116),Z7515,(R u116 Z2648 116),(R u116 Z2648 116)⟩,(R Z4243 u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4602,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1121,(R Z5576 u127 127),Z1121,Z1121⟩,⟨(R u71 Z2021 71),Z6832,(R u71 Z2021 71),(R u71 Z2021 71)⟩,(R Z3120 u128 128)⟩,⟨⟨(R u7 Z344 7),Z4977,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R (R Z1337 u74 74) u94 94),Z5796,(R (R Z1337 u74 74) u94 94),(R (R Z1337 u74 74) u94 94)⟩,⟨Z2242,Z7026,Z2242,Z2242⟩,Z3530⟩,⟨⟨Z644,Z5283,Z644,Z644⟩,⟨Z1563,Z6062,Z1563,Z1563⟩,⟨(R Z2448 u127 127),Z7211,(R Z2448 u127 127),(R Z2448 u127 127)⟩,Z3778⟩,⟨⟨Z899,Z5436,Z899,Z899⟩,⟨(R u100 Z1799 100),Z6686,(R u100 Z1799 100),(R u100 Z1799 100)⟩,⟨(R (R u117 Z2766 117) u125 125),Z7558,(R (R u117 Z2766 117) u125 125),(R (R u117 Z2766 117) u125 125)⟩,Z4292⟩⟩,⟨⟨⟨(R (R Z188 u76 76) u84 84),Z4667,(R (R Z188 u76 76) u84 84),(R (R Z188 u76 76) u84 84)⟩,⟨(R u7 Z1149 7),(R Z5635 u120 120),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R u57 Z2086 57),Z6865,(R u57 Z2086 57),(R u57 Z2086 57)⟩,(R u64 (R u62 Z3279 62) 64)⟩,⟨⟨(R u65 Z428 65),Z5023,(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1376,(R Z5820 u120 120),Z1376,Z1376⟩,⟨(R u100 Z2276 100),(R Z7084 u74 74),(R u100 Z2276 100),(R u100 Z2276 100)⟩,Z3591⟩,⟨⟨(R u80 Z693 80),(R Z5324 u120 120),(R u80 Z693 80),(R u80 Z693 80)⟩,⟨(R Z1603 u127 127),Z6194,(R Z1603 u127 127),(R Z1603 u127 127)⟩,⟨(R u80 Z2495 80),Z7254,(R u80 Z2495 80),(R u80 Z2495 80)⟩,Z3854⟩,⟨⟨Z943,Z5475,Z943,Z943⟩,⟨Z1871,(R Z6735 u74 74),Z1871,Z1871⟩,⟨(R Z2849 u53 53),Z7605,(R Z2849 u53 53),(R Z2849 u53 53)⟩,Z4340⟩⟩,⟨⟨⟨Z292,(R Z4723 u120 120),Z292,Z292⟩,⟨(R u20 Z1195 20),(R Z5744 u120 120),(R u20 Z1195 20),(R u20 Z1195 20)⟩,⟨(R (R Z2162 u46 46) u58 58),(R Z6897 u74 74),(R (R Z2162 u46 46) u58 58),(R (R Z2162 u46 46) u58 58)⟩,Z3388⟩,⟨⟨(R Z541 u76 76),Z5198,(R Z541 u76 76),(R Z541 u76 76)⟩,⟨(R u12 Z1397 12),(R Z5852 u127 127),(R u12 Z1397 12),(R u12 Z1397 12)⟩,⟨Z2339,(R Z7106 u74 74),Z2339,Z2339⟩,Z3649⟩,⟨⟨(R u71 Z748 71),Z5377,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R u65 Z1694 65),Z6406,(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z7344,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,Z4087⟩,⟨⟨(R u20 Z987 20),(R Z5498 u127 127),(R u20 Z987 20),(R u20 Z987 20)⟩,⟨Z1951,Z6756,Z1951,Z1951⟩,⟨(R u121 Z2952 121),Z7733,(R u121 Z2952 121),(R u121 Z2952 121)⟩,Z4391⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4416,(R u1 Z14 1),(R u1 Z14 1)⟩,⟨Z1044,(R Z5508 u127 127),Z1044,Z1044⟩,⟨Z1960,Z6763,Z1960,Z1960⟩,⟨(R u121 Z2961 121),Z7740,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨Z297,(R Z4729 u127 127),Z297,Z297⟩,⟨(R Z1229 u84 84),Z5753,(R Z1229 u84 84),(R Z1229 u84 84)⟩,⟨(R Z2187 u74 74),Z6905,(R Z2187 u74 74),(R Z2187 u74 74)⟩,Z3428⟩,⟨⟨(R u12 Z549 12),Z5208,(R u12 Z549 12),(R u12 Z549 12)⟩,⟨(R u20 Z1409 20),(R Z5862 u127 127),(R u20 Z1409 20),(R u20 Z1409 20)⟩,⟨(R Z2347 u125 125),(R Z7124 u74 74),(R Z2347 u125 125),(R Z2347 u125 125)⟩,Z3670⟩,⟨⟨(R u80 Z798 80),Z5384,(R u80 Z798 80),(R u80 Z798 80)⟩,⟨(R u65 Z1703 65),Z6430,(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2613,Z7490,Z2613,Z2613⟩,Z4100⟩⟩,⟨⟨⟨(R u65 Z31 65),Z4570,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1088,(R Z5550 u127 127),Z1088,Z1088⟩,⟨(R u7 Z1993 7),Z6802,(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u57 Z3034 57),Z7820,(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨(R u71 Z329 71),Z4952,(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R u121 Z1279 121),(R Z5780 u120 120),(R u121 Z1279 121),(R u121 Z1279 121)⟩,⟨Z2226,Z6978,Z2226,Z2226⟩,Z3501⟩,⟨⟨Z609,Z5242,Z609,Z609⟩,⟨(R (R Z1472 u30 30) u61 61),Z6002,(R (R Z1472 u30 30) u61 61),(R (R Z1472 u30 30) u61 61)⟩,⟨Z2408,(R Z7166 u74 74),Z2408,Z2408⟩,Z3719⟩,⟨⟨(R u65 Z847 65),Z5421,(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1758,Z6554,Z1758,Z1758⟩,⟨(R u116 (R u100 Z2700 100) 116),Z7530,(R u116 (R u100 Z2700 100) 116),(R u116 (R u100 Z2700 100) 116)⟩,Z4256⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4616,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R Z1128 u94 94),(R Z5586 u127 127),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨Z2044,Z6843,Z2044,Z2044⟩,(R u64 Z3220 64)⟩,⟨⟨(R u80 (R u71 Z365 71) 80),Z5010,(R u80 (R u71 Z365 71) 80),(R u80 (R u71 Z365 71) 80)⟩,⟨Z1347,Z5802,Z1347,Z1347⟩,⟨(R u12 Z2249 12),(R Z7042 u74 74),(R u12 Z2249 12),(R u12 Z2249 12)⟩,Z3550⟩,⟨⟨Z651,(R Z5302 u127 127),Z651,Z651⟩,⟨Z1574,(R Z6114 u74 74),Z1574,Z1574⟩,⟨(R Z2453 u127 127),Z7224,(R Z2453 u127 127),(R Z2453 u127 127)⟩,Z3786⟩,⟨⟨(R Z911 u84 84),Z5458,(R Z911 u84 84),(R Z911 u84 84)⟩,⟨(R u116 (R u100 Z1850 100) 116),Z6718,(R u116 (R u100 Z1850 100) 116),(R u116 (R u100 Z1850 100) 116)⟩,⟨(R u126 (R u117 Z2803 117) 126),Z7584,(R u126 (R u117 Z2803 117) 126),(R u126 (R u117 Z2803 117) 126)⟩,(R Z4304 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),(R Z4683 u120 120),(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,⟨(R u71 Z1167 71),(R Z5644 u120 120),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 Z2117 121),(R Z6885 u74 74),(R u121 Z2117 121),(R u121 Z2117 121)⟩,Z3328⟩,⟨⟨(R u12 Z453 12),Z5040,(R u12 Z453 12),(R u12 Z453 12)⟩,⟨Z1385,(R Z5835 u120 120),Z1385,Z1385⟩,⟨(R Z2291 u76 76),(R Z7090 u74 74),(R Z2291 u76 76),(R Z2291 u76 76)⟩,Z3610⟩,⟨⟨(R u7 Z720 7),Z5345,(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u80 Z1638 80),Z6350,(R u80 Z1638 80),(R u80 Z1638 80)⟩,⟨(R u121 (R u117 Z2538 117) 121),Z7262,(R u121 (R u117 Z2538 117) 121),(R u121 (R u117 Z2538 117) 121)⟩,Z3868⟩,⟨⟨(R Z968 u84 84),Z5481,(R Z968 u84 84),(R Z968 u84 84)⟩,⟨(R u117 Z1903 117),(R Z6740 u74 74),(R u117 Z1903 117),(R u117 Z1903 117)⟩,⟨(R (R Z2876 u120 120) u127 127),Z7690,(R (R Z2876 u120 120) u127 127),(R (R Z2876 u120 120) u127 127)⟩,Z4350⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R Z4467 u127 127),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1051,Z5514,Z1051,Z1051⟩,⟨Z1971,Z6769,Z1971,Z1971⟩,⟨(R u126 (R u121 Z2992 121) 126),Z7751,(R u126 (R u121 Z2992 121) 126),(R u126 (R u121 Z2992 121) 126)⟩⟩,⟨⟨(R u7 Z316 7),Z4921,(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1234 u84 84) u120 120),(R Z5758 u120 120),(R (R Z1234 u84 84) u120 120),(R (R Z1234 u84 84) u120 120)⟩,⟨Z2196,Z6918,Z2196,Z2196⟩,Z3439⟩,⟨⟨(R u12 Z556 12),Z5213,(R u12 Z556 12),(R u12 Z556 12)⟩,⟨Z1424,(R (R Z5872 u120 120) u127 127),Z1424,Z1424⟩,⟨(R u126 Z2384 126),(R Z7132 u74 74),(R u126 Z2384 126),(R u126 Z2384 126)⟩,Z3689⟩,⟨⟨(R u80 (R Z806 u76 76) 80),(R Z5400 u120 120),(R u80 (R Z806 u76 76) 80),(R u80 (R Z806 u76 76) 80)⟩,⟨(R Z1734 u36 36),Z6494,(R Z1734 u36 36),(R Z1734 u36 36)⟩,⟨(R u116 Z2640 116),Z7497,(R u116 Z2640 116),(R u116 Z2640 116)⟩,(R Z4119 u127 127)⟩⟩,⟨⟨⟨Z35,Z4584,Z35,Z35⟩,⟨Z1103,(R Z5565 u127 127),Z1103,Z1103⟩,⟨(R u71 Z2007 71),Z6811,(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨(R u121 Z3058 121),Z7826,(R u121 Z3058 121),(R u121 Z3058 121)⟩⟩,⟨⟨(R u71 Z333 71),Z4961,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨(R (R Z1310 u30 30) u58 58),(R Z5788 u127 127),(R (R Z1310 u30 30) u58 58),(R (R Z1310 u30 30) u58 58)⟩,⟨Z2235,Z6988,Z2235,Z2235⟩,Z3509⟩,⟨⟨Z625,Z5268,Z625,Z625⟩,⟨(R (R Z1496 u94 94) u125 125),Z6018,(R (R Z1496 u94 94) u125 125),(R (R Z1496 u94 94) u125 125)⟩,⟨Z2425,Z7179,Z2425,Z2425⟩,Z3752⟩,⟨⟨Z864,Z5426,Z864,Z864⟩,⟨(R Z1787 u36 36),Z6574,(R Z1787 u36 36),(R Z1787 u36 36)⟩,⟨(R u117 Z2751 117),Z7542,(R u117 Z2751 117),(R u117 Z2751 117)⟩,Z4278⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z4639 u120 120),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u7 Z1137 7),(R Z5614 u120 120),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨(R u100 Z2057 100),Z6848,(R u100 Z2057 100),(R u100 Z2057 100)⟩,(R u64 (R u62 Z3266 62) 64)⟩,⟨⟨(R u71 Z370 71),Z5015,(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1364,(R Z5808 u120 120),Z1364,Z1364⟩,⟨(R u12 Z2258 12),(R Z7047 u74 74),(R u12 Z2258 12),(R u12 Z2258 12)⟩,Z3568⟩,⟨⟨(R (R (R Z675 u16 16) u30 30) u46 46),(R Z5312 u127 127),(R (R (R Z675 u16 16) u30 30) u46 46),(R (R (R Z675 u16 16) u30 30) u46 46)⟩,⟨Z1580,(R Z6134 u74 74),Z1580,Z1580⟩,⟨(R u64 Z2462 64),Z7239,(R u64 Z2462 64),(R u64 Z2462 64)⟩,Z3822⟩,⟨⟨Z915,(R Z5463 u127 127),Z915,Z915⟩,⟨(R u116 (R u100 Z1858 100) 116),Z6723,(R u116 (R u100 Z1858 100) 116),(R u116 (R u100 Z1858 100) 116)⟩,⟨(R u126 Z2816 126),Z7591,(R u126 Z2816 126),(R u126 Z2816 126)⟩,Z4330⟩⟩,⟨⟨⟨Z247,(R Z4698 u120 120),Z247,Z247⟩,⟨(R u71 Z1174 71),(R Z5652 u127 127),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u121 Z2125 121),(R Z6890 u74 74),(R u121 Z2125 121),(R u121 Z2125 121)⟩,Z3375⟩,⟨⟨Z493,(R Z5050 u127 127),Z493,Z493⟩,⟨Z1389,(R Z5840 u120 120),Z1389,Z1389⟩,⟨(R (R Z2318 u46 46) u61 61),(R Z7097 u74 74),(R (R Z2318 u46 46) u61 61),(R (R Z2318 u46 46) u61 61)⟩,Z3620⟩,⟨⟨(R u80 (R u71 Z733 71) 80),(R Z5351 u127 127),(R u80 (R u71 Z733 71) 80),(R u80 (R u71 Z733 71) 80)⟩,⟨Z1659,Z6370,Z1659,Z1659⟩,⟨(R u121 (R u117 Z2550 117) 121),Z7307,(R u121 (R u117 Z2550 117) 121),(R u121 (R u117 Z2550 117) 121)⟩,Z4060⟩,⟨⟨(R u20 Z973 20),Z5489,(R u20 Z973 20),(R u20 Z973 20)⟩,⟨Z1925,(R Z6747 u74 74),Z1925,Z1925⟩,⟨(R u57 Z2941 57),Z7698,(R u57 Z2941 57),(R u57 Z2941 57)⟩,(R Z4366 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4554,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u117 Z1058 117),Z5536,(R u117 Z1058 117),(R u117 Z1058 117)⟩,⟨Z1976,Z6794,Z1976,Z1976⟩,⟨(R u57 Z3019 57),Z7760,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨(R u71 Z320 71),Z4942,(R u71 Z320 71),(R u71 Z320 71)⟩,⟨(R u57 Z1248 57),Z5768,(R u57 Z1248 57),(R u57 Z1248 57)⟩,⟨Z2213,Z6948,Z2213,Z2213⟩,Z3447⟩,⟨⟨(R u12 Z566 12),(R Z5221 u127 127),(R u12 Z566 12),(R u12 Z566 12)⟩,⟨(R Z1442 u84 84),Z5966,(R Z1442 u84 84),(R Z1442 u84 84)⟩,⟨(R u126 Z2391 126),(R Z7141 u74 74),(R u126 Z2391 126),(R u126 Z2391 126)⟩,Z3696⟩,⟨⟨Z811,Z5406,Z811,Z811⟩,⟨Z1746,Z6510,Z1746,Z1746⟩,⟨(R u116 Z2645 116),Z7512,(R u116 Z2645 116),(R u116 Z2645 116)⟩,Z4224⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4592,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1114,Z5572,Z1114,Z1114⟩,⟨(R u71 Z2016 71),Z6825,(R u71 Z2016 71),(R u71 Z2016 71)⟩,(R (R Z3095 u52 52) u58 58)⟩,⟨⟨(R u7 Z338 7),Z4966,(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R (R Z1314 u30 30) u58 58),(R Z5793 u120 120),(R (R Z1314 u30 30) u58 58),(R (R Z1314 u30 30) u58 58)⟩,⟨Z2239,Z6996,Z2239,Z2239⟩,Z3524⟩,⟨⟨Z632,(R Z5276 u127 127),Z632,Z632⟩,⟨Z1554,Z6046,Z1554,Z1554⟩,⟨Z2429,Z7204,Z2429,Z2429⟩,Z3763⟩,⟨⟨Z882,Z5432,Z882,Z882⟩,⟨(R u100 Z1793 100),Z6626,(R u100 Z1793 100),(R u100 Z1793 100)⟩,⟨(R u117 Z2758 117),Z7549,(R u117 Z2758 117),(R u117 Z2758 117)⟩,Z4284⟩⟩,⟨⟨⟨Z141,Z4654,Z141,Z141⟩,⟨(R u7 Z1145 7),(R Z5629 u120 120),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R u100 Z2074 100),Z6853,(R u100 Z2074 100),(R u100 Z2074 100)⟩,(R u64 (R u62 Z3276 62) 64)⟩,⟨⟨(R u1 Z398 1),(R Z5020 u127 127),(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1372,(R Z5816 u127 127),Z1372,Z1372⟩,⟨Z2271,(R Z7055 u74 74),Z2271,Z2271⟩,Z3574⟩,⟨⟨(R u80 Z680 80),Z5318,(R u80 Z680 80),(R u80 Z680 80)⟩,⟨Z1600,Z6178,Z1600,Z1600⟩,⟨(R u80 Z2487 80),Z7249,(R u80 Z2487 80),(R u80 Z2487 80)⟩,Z3830⟩,⟨⟨(R u20 Z921 20),Z5471,(R u20 Z921 20),(R u20 Z921 20)⟩,⟨(R u116 (R u100 Z1863 100) 116),(R Z6731 u74 74),(R u116 (R u100 Z1863 100) 116),(R u116 (R u100 Z1863 100) 116)⟩,⟨Z2834,Z7596,Z2834,Z2834⟩,Z4335⟩⟩,⟨⟨⟨Z270,(R Z4707 u127 127),Z270,Z270⟩,⟨(R u20 Z1183 20),Z5723,(R u20 Z1183 20),(R u20 Z1183 20)⟩,⟨(R (R Z2157 u46 46) u58 58),(R Z6894 u74 74),(R (R Z2157 u46 46) u58 58),(R (R Z2157 u46 46) u58 58)⟩,Z3384⟩,⟨⟨Z519,Z5193,Z519,Z519⟩,⟨Z1393,(R Z5846 u127 127),Z1393,Z1393⟩,⟨Z2332,(R Z7102 u74 74),Z2332,Z2332⟩,Z3644⟩,⟨⟨(R u71 Z742 71),Z5374,(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R u1 Z1675 1),Z6386,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z7314,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,Z4068⟩,⟨⟨(R u20 Z981 20),Z5494,(R u20 Z981 20),(R u20 Z981 20)⟩,⟨(R (R Z1945 u46 46) u54 54),Z6753,(R (R Z1945 u46 46) u54 54),(R (R Z1945 u46 46) u54 54)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7705,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩,Z4383⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4560,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1076,(R Z5541 u127 127),Z1076,Z1076⟩,⟨(R u7 Z1986 7),Z6798,(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R u57 Z3030 57),Z7787,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨(R u71 Z325 71),Z4947,(R u71 Z325 71),(R u71 Z325 71)⟩,⟨(R u121 Z1271 121),(R Z5773 u127 127),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨Z2222,Z6956,Z2222,Z2222⟩,Z3454⟩,⟨⟨(R (R u12 Z572 12) u16 16),Z5233,(R (R u12 Z572 12) u16 16),(R (R u12 Z572 12) u16 16)⟩,⟨Z1447,Z5986,Z1447,Z1447⟩,⟨Z2401,(R Z7153 u74 74),Z2401,Z2401⟩,Z3712⟩,⟨⟨(R u1 Z827 1),(R Z5415 u120 120),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u100 Z1752 100),Z6534,(R u100 Z1752 100),(R u100 Z1752 100)⟩,⟨(R u116 Z2649 116),Z7517,(R u116 Z2649 116),(R u116 Z2649 116)⟩,(R Z4244 u120 120)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z4609 u120 120),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R Z1123 u94 94),(R Z5578 u120 120),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2022 71),Z6835,(R u71 Z2022 71),(R u71 Z2022 71)⟩,(R u126 Z3204 126)⟩,⟨⟨(R u71 Z361 71),(R Z4978 u127 127),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R (R Z1339 u74 74) u94 94),Z5797,(R (R Z1339 u74 74) u94 94),(R (R Z1339 u74 74) u94 94)⟩,⟨Z2243,(R Z7037 u74 74),Z2243,Z2243⟩,Z3531⟩,⟨⟨Z646,Z5292,Z646,Z646⟩,⟨Z1564,Z6066,Z1564,Z1564⟩,⟨Z2449,Z7216,Z2449,Z2449⟩,Z3780⟩,⟨⟨Z907,Z5437,Z907,Z907⟩,⟨Z1817,Z6698,Z1817,Z1817⟩,⟨(R (R u117 Z2767 117) u125 125),Z7561,(R (R u117 Z2767 117) u125 125),(R (R u117 Z2767 117) u125 125)⟩,Z4294⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z4668,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,⟨(R u71 Z1158 71),(R Z5637 u127 127),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨(R u57 Z2089 57),Z6874,(R u57 Z2089 57),(R u57 Z2089 57)⟩,(R u64 (R u62 Z3280 62) 64)⟩,⟨⟨(R u65 Z430 65),Z5024,(R u65 Z430 65),(R u65 Z430 65)⟩,⟨Z1377,(R Z5822 u127 127),Z1377,Z1377⟩,⟨(R u100 Z2279 100),(R Z7085 u74 74),(R u100 Z2279 100),(R u100 Z2279 100)⟩,Z3593⟩,⟨⟨(R (R Z703 u74 74) u94 94),(R Z5326 u127 127),(R (R Z703 u74 74) u94 94),(R (R Z703 u74 74) u94 94)⟩,⟨(R Z1604 u127 127),Z6202,(R Z1604 u127 127),(R Z1604 u127 127)⟩,⟨(R Z2501 u128 128),Z7256,(R Z2501 u128 128),(R Z2501 u128 128)⟩,Z3859⟩,⟨⟨Z958,Z5476,Z958,Z958⟩,⟨Z1893,(R Z6736 u74 74),Z1893,Z1893⟩,⟨Z2850,Z7623,Z2850,Z2850⟩,Z4342⟩⟩,⟨⟨⟨Z293,(R Z4724 u120 120),Z293,Z293⟩,⟨(R u20 Z1200 20),(R Z5746 u127 127),(R u20 Z1200 20),(R u20 Z1200 20)⟩,⟨Z2167,(R Z6898 u74 74),Z2167,Z2167⟩,Z3390⟩,⟨⟨(R Z543 u76 76),Z5199,(R Z543 u76 76),(R Z543 u76 76)⟩,⟨(R u20 Z1399 20),(R Z5854 u120 120),(R u20 Z1399 20),(R u20 Z1399 20)⟩,⟨(R Z2342 u125 125),(R Z7113 u74 74),(R Z2342 u125 125),(R Z2342 u125 125)⟩,Z3651⟩,⟨⟨(R u71 Z749 71),(R Z5379 u120 120),(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R u65 Z1695 65),Z6410,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨(R u116 Z2598 116),Z7354,(R u116 Z2598 116),(R u116 Z2598 116)⟩,Z4088⟩,⟨⟨(R (R u20 Z992 20) u52 52),(R Z5500 u120 120),(R (R u20 Z992 20) u52 52),(R (R u20 Z992 20) u52 52)⟩,⟨Z1954,Z6757,Z1954,Z1954⟩,⟨(R u121 Z2953 121),Z7734,(R u121 Z2953 121),(R u121 Z2953 121)⟩,Z4392⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4458 u120 120),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z1046 u53 53),Z5510,(R Z1046 u53 53),(R Z1046 u53 53)⟩,⟨Z1965,Z6765,Z1965,Z1965⟩,⟨(R u121 Z2962 121),Z7742,(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨Z298,(R Z4730 u127 127),Z298,Z298⟩,⟨(R (R Z1230 u84 84) u120 120),Z5754,(R (R Z1230 u84 84) u120 120),(R (R Z1230 u84 84) u120 120)⟩,⟨(R Z2188 u74 74),Z6906,(R Z2188 u74 74),(R Z2188 u74 74)⟩,Z3430⟩,⟨⟨(R u12 Z550 12),Z5209,(R u12 Z550 12),(R u12 Z550 12)⟩,⟨(R u20 (R u12 Z1411 12) 20),(R Z5866 u120 120),(R u20 (R u12 Z1411 12) 20),(R u20 (R u12 Z1411 12) 20)⟩,⟨(R u126 Z2377 126),(R Z7128 u74 74),(R u126 Z2377 126),(R u126 Z2377 126)⟩,Z3675⟩,⟨⟨(R u80 Z800 80),Z5385,(R u80 Z800 80),(R u80 Z800 80)⟩,⟨Z1706,Z6434,Z1706,Z1706⟩,⟨Z2632,Z7491,Z2632,Z2632⟩,Z4104⟩⟩,⟨⟨⟨(R u65 Z32 65),(R Z4578 u120 120),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R (R Z1098 u30 30) u54 54),Z5554,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1995 7),Z6807,(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z3046 121),Z7822,(R u121 Z3046 121),(R u121 Z3046 121)⟩⟩,⟨⟨(R u71 Z330 71),Z4953,(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R u121 Z1280 121),(R Z5782 u127 127),(R u121 Z1280 121),(R u121 Z1280 121)⟩,⟨Z2228,Z6979,Z2228,Z2228⟩,Z3503⟩,⟨⟨Z615,(R Z5244 u120 120),Z615,Z615⟩,⟨Z1487,Z6006,Z1487,Z1487⟩,⟨Z2411,(R Z7167 u74 74),Z2411,Z2411⟩,Z3733⟩,⟨⟨(R u65 Z849 65),Z5422,(R u65 Z849 65),(R u65 Z849 65)⟩,⟨Z1763,Z6558,Z1763,Z1763⟩,⟨(R u116 (R u100 Z2706 100) 116),Z7533,(R u116 (R u100 Z2706 100) 116),(R u116 (R u100 Z2706 100) 116)⟩,Z4260⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z4619 u127 127),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1129,Z5603,Z1129,Z1129⟩,⟨(R Z2052 u36 36),Z6844,(R Z2052 u36 36),(R Z2052 u36 36)⟩,(R u64 Z3221 64)⟩,⟨⟨(R u71 Z366 71),Z5012,(R u71 Z366 71),(R u71 Z366 71)⟩,⟨Z1349,(R Z5804 u120 120),Z1349,Z1349⟩,⟨(R u12 Z2252 12),(R Z7043 u74 74),(R u12 Z2252 12),(R u12 Z2252 12)⟩,Z3563⟩,⟨⟨Z652,(R Z5304 u120 120),Z652,Z652⟩,⟨Z1575,(R Z6118 u74 74),Z1575,Z1575⟩,⟨Z2454,Z7227,Z2454,Z2454⟩,Z3792⟩,⟨⟨(R Z912 u84 84),Z5459,(R Z912 u84 84),(R Z912 u84 84)⟩,⟨(R u116 (R u100 Z1852 100) 116),Z6719,(R u116 (R u100 Z1852 100) 116),(R u116 (R u100 Z1852 100) 116)⟩,⟨(R u126 (R u117 Z2806 117) 126),Z7588,(R u126 (R u117 Z2806 117) 126),(R u126 (R u117 Z2806 117) 126)⟩,(R Z4310 u127 127)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),(R Z4684 u120 120),(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,⟨(R u71 Z1169 71),(R Z5646 u127 127),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 Z2119 121),(R Z6887 u74 74),(R u121 Z2119 121),(R u121 Z2119 121)⟩,Z3337⟩,⟨⟨(R u12 Z454 12),(R Z5041 u127 127),(R u12 Z454 12),(R u12 Z454 12)⟩,⟨Z1386,(R (R Z5836 u120 120) u127 127),Z1386,Z1386⟩,⟨Z2295,(R Z7091 u74 74),Z2295,Z2295⟩,Z3611⟩,⟨⟨(R u7 Z722 7),Z5346,(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u80 Z1640 80),Z6358,(R u80 Z1640 80),(R u80 Z1640 80)⟩,⟨(R u121 Z2541 121),Z7264,(R u121 Z2541 121),(R u121 Z2541 121)⟩,Z3875⟩,⟨⟨Z969,Z5483,Z969,Z969⟩,⟨(R u117 Z1905 117),(R Z6743 u74 74),(R u117 Z1905 117),(R u117 Z1905 117)⟩,⟨Z2888,Z7692,Z2888,Z2888⟩,(R Z4358 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z4531,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u117 Z1053 117),Z5515,(R u117 Z1053 117),(R u117 Z1053 117)⟩,⟨Z1972,Z6770,Z1972,Z1972⟩,⟨(R u126 (R u121 Z2996 121) 126),Z7754,(R u126 (R u121 Z2996 121) 126),(R u126 (R u121 Z2996 121) 126)⟩⟩,⟨⟨(R u7 Z317 7),Z4927,(R u7 Z317 7),(R u7 Z317 7)⟩,⟨Z1235,Z5759,Z1235,Z1235⟩,⟨Z2198,Z6920,Z2198,Z2198⟩,Z3441⟩,⟨⟨(R u12 Z560 12),Z5216,(R u12 Z560 12),(R u12 Z560 12)⟩,⟨Z1427,Z5954,Z1427,Z1427⟩,⟨(R u126 Z2386 126),(R Z7133 u74 74),(R u126 Z2386 126),(R u126 Z2386 126)⟩,Z3690⟩,⟨⟨(R u80 (R Z807 u76 76) 80),Z5401,(R u80 (R Z807 u76 76) 80),(R u80 (R Z807 u76 76) 80)⟩,⟨(R Z1735 u36 36),Z6498,(R Z1735 u36 36),(R Z1735 u36 36)⟩,⟨(R u116 Z2642 116),Z7503,(R u116 Z2642 116),(R u116 Z2642 116)⟩,Z4192⟩⟩,⟨⟨⟨(R u1 Z36 1),(R Z4586 u127 127),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1105,Z5566,Z1105,Z1105⟩,⟨(R u71 Z2010 71),Z6813,(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u121 Z3059 121),Z7831,(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨Z334,(R Z4963 u120 120),Z334,Z334⟩,⟨(R (R Z1311 u30 30) u58 58),Z5789,(R (R Z1311 u30 30) u58 58),(R (R Z1311 u30 30) u58 58)⟩,⟨Z2236,Z6992,Z2236,Z2236⟩,Z3512⟩,⟨⟨Z626,Z5271,Z626,Z626⟩,⟨(R (R Z1497 u94 94) u125 125),Z6026,(R (R Z1497 u94 94) u125 125),(R (R Z1497 u94 94) u125 125)⟩,⟨Z2426,Z7185,Z2426,Z2426⟩,Z3754⟩,⟨⟨(R u20 Z875 20),(R Z5428 u120 120),(R u20 Z875 20),(R u20 Z875 20)⟩,⟨(R Z1788 u36 36),Z6582,(R Z1788 u36 36),(R Z1788 u36 36)⟩,⟨(R u117 Z2752 117),Z7543,(R u117 Z2752 117),(R u117 Z2752 117)⟩,Z4279⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4644,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u7 Z1139 7),(R Z5616 u127 127),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u100 Z2061 100),Z6850,(R u100 Z2061 100),(R u100 Z2061 100)⟩,(R u64 (R u62 Z3267 62) 64)⟩,⟨⟨Z387,Z5016,Z387,Z387⟩,⟨Z1365,(R Z5810 u127 127),Z1365,Z1365⟩,⟨(R u12 Z2261 12),(R Z7048 u74 74),(R u12 Z2261 12),(R u12 Z2261 12)⟩,Z3569⟩,⟨⟨(R (R (R Z676 u16 16) u30 30) u46 46),Z5314,(R (R (R Z676 u16 16) u30 30) u46 46),(R (R (R Z676 u16 16) u30 30) u46 46)⟩,⟨Z1581,(R Z6154 u74 74),Z1581,Z1581⟩,⟨Z2482,Z7243,Z2482,Z2482⟩,Z3823⟩,⟨⟨(R Z916 u84 84),Z5465,(R Z916 u84 84),(R Z916 u84 84)⟩,⟨(R u100 Z1859 100),Z6725,(R u100 Z1859 100),(R u100 Z1859 100)⟩,⟨(R u126 Z2818 126),Z7592,(R u126 Z2818 126),(R u126 Z2818 126)⟩,Z4331⟩⟩,⟨⟨⟨Z267,(R Z4699 u120 120),Z267,Z267⟩,⟨(R u71 Z1175 71),Z5715,(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u121 Z2128 121),(R Z6891 u74 74),(R u121 Z2128 121),(R u121 Z2128 121)⟩,Z3378⟩,⟨⟨(R u12 Z499 12),(R Z5054 u120 120),(R u12 Z499 12),(R u12 Z499 12)⟩,⟨Z1390,Z5841,Z1390,Z1390⟩,⟨(R (R Z2319 u46 46) u61 61),(R Z7099 u74 74),(R (R Z2319 u46 46) u61 61),(R (R Z2319 u46 46) u61 61)⟩,Z3633⟩,⟨⟨(R u80 (R u71 Z736 71) 80),Z5364,(R u80 (R u71 Z736 71) 80),(R u80 (R u71 Z736 71) 80)⟩,⟨(R u1 Z1663 1),Z6374,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u121 (R u117 Z2551 117) 121),Z7308,(R u121 (R u117 Z2551 117) 121),(R u121 (R u117 Z2551 117) 121)⟩,Z4062⟩,⟨⟨(R u20 Z975 20),(R Z5491 u120 120),(R u20 Z975 20),(R u20 Z975 20)⟩,⟨Z1928,Z6750,Z1928,Z1928⟩,⟨(R u57 Z2945 57),Z7699,(R u57 Z2945 57),(R u57 Z2945 57)⟩,(R Z4367 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4555,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u117 Z1064 117),Z5537,(R u117 Z1064 117),(R u117 Z1064 117)⟩,⟨Z1977,Z6795,Z1977,Z1977⟩,⟨(R u57 Z3021 57),Z7763,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨(R u71 Z321 71),Z4943,(R u71 Z321 71),(R u71 Z321 71)⟩,⟨(R u121 Z1265 121),Z5769,(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨Z2217,Z6950,Z2217,Z2217⟩,Z3449⟩,⟨⟨(R (R u12 Z567 12) u16 16),Z5222,(R (R u12 Z567 12) u16 16),(R (R u12 Z567 12) u16 16)⟩,⟨(R (R Z1444 u76 76) u84 84),Z5974,(R (R Z1444 u76 76) u84 84),(R (R Z1444 u76 76) u84 84)⟩,⟨(R u126 Z2393 126),(R Z7144 u74 74),(R u126 Z2393 126),(R u126 Z2393 126)⟩,Z3707⟩,⟨⟨(R u1 Z814 1),(R Z5407 u127 127),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u100 Z1749 100),Z6514,(R u100 Z1749 100),(R u100 Z1749 100)⟩,⟨(R u116 Z2646 116),Z7513,(R u116 Z2646 116),(R u116 Z2646 116)⟩,Z4227⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4595,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1115,(R Z5574 u120 120),Z1115,Z1115⟩,⟨(R u71 Z2018 71),Z6829,(R u71 Z2018 71),(R u71 Z2018 71)⟩,(R u116 Z3106 116)⟩,⟨⟨(R u7 Z340 7),Z4974,(R u7 Z340 7),(R u7 Z340 7)⟩,⟨Z1316,Z5794,Z1316,Z1316⟩,⟨Z2240,Z7003,Z2240,Z2240⟩,Z3527⟩,⟨⟨Z635,Z5279,Z635,Z635⟩,⟨Z1557,Z6050,Z1557,Z1557⟩,⟨Z2432,Z7206,Z2432,Z2432⟩,Z3775⟩,⟨⟨Z895,Z5433,Z895,Z895⟩,⟨(R u100 Z1796 100),Z6634,(R u100 Z1796 100),(R u100 Z1796 100)⟩,⟨(R u117 Z2761 117),Z7556,(R u117 Z2761 117),(R u117 Z2761 117)⟩,Z4286⟩⟩,⟨⟨⟨(R u20 (R u12 Z155 12) 20),(R Z4662 u120 120),(R u20 (R u12 Z155 12) 20),(R u20 (R u12 Z155 12) 20)⟩,⟨(R u7 Z1146 7),(R Z5631 u127 127),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R Z2080 u120 120),Z6855,(R Z2080 u120 120),(R Z2080 u120 120)⟩,(R u64 (R u62 Z3277 62) 64)⟩,⟨⟨(R u65 Z424 65),Z5021,(R u65 Z424 65),(R u65 Z424 65)⟩,⟨Z1373,Z5817,Z1373,Z1373⟩,⟨(R u100 Z2273 100),(R Z7057 u74 74),(R u100 Z2273 100),(R u100 Z2273 100)⟩,Z3575⟩,⟨⟨(R u80 Z682 80),Z5320,(R u80 Z682 80),(R u80 Z682 80)⟩,⟨(R Z1601 u127 127),Z6182,(R Z1601 u127 127),(R Z1601 u127 127)⟩,⟨(R u80 Z2489 80),Z7252,(R u80 Z2489 80),(R u80 Z2489 80)⟩,Z3833⟩,⟨⟨(R u20 Z922 20),(R Z5472 u127 127),(R u20 Z922 20),(R u20 Z922 20)⟩,⟨(R u116 (R u100 Z1864 100) 116),(R Z6732 u74 74),(R u116 (R u100 Z1864 100) 116),(R u116 (R u100 Z1864 100) 116)⟩,⟨Z2842,Z7601,Z2842,Z2842⟩,Z4336⟩⟩,⟨⟨⟨Z287,(R Z4708 u127 127),Z287,Z287⟩,⟨(R u20 Z1189 20),Z5733,(R u20 Z1189 20),(R u20 Z1189 20)⟩,⟨(R (R Z2159 u46 46) u58 58),(R Z6895 u74 74),(R (R Z2159 u46 46) u58 58),(R (R Z2159 u46 46) u58 58)⟩,Z3385⟩,⟨⟨Z538,Z5194,Z538,Z538⟩,⟨Z1394,(R Z5850 u120 120),Z1394,Z1394⟩,⟨Z2334,(R Z7103 u74 74),Z2334,Z2334⟩,Z3645⟩,⟨⟨(R u71 Z745 71),Z5375,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R u65 Z1689 65),Z6398,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨(R (R Z2584 u52 52) u58 58),Z7322,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,Z4083⟩,⟨⟨(R u20 Z982 20),(R Z5496 u120 120),(R u20 Z982 20),(R u20 Z982 20)⟩,⟨(R (R Z1948 u46 46) u54 54),Z6754,(R (R Z1948 u46 46) u54 54),(R (R Z1948 u46 46) u54 54)⟩,⟨(R u121 Z2949 121),Z7717,(R u121 Z2949 121),(R u121 Z2949 121)⟩,Z4384⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4562,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1077,Z5546,Z1077,Z1077⟩,⟨(R u7 Z1987 7),Z6799,(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u57 Z3031 57),Z7791,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨(R u71 Z326 71),(R Z4949 u120 120),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨(R u121 Z1274 121),(R Z5776 u120 120),(R u121 Z1274 121),(R u121 Z1274 121)⟩,⟨Z2223,Z6961,Z2223,Z2223⟩,Z3456⟩,⟨⟨Z599,(R Z5234 u127 127),Z599,Z599⟩,⟨Z1461,Z5990,Z1461,Z1461⟩,⟨Z2402,(R Z7155 u74 74),Z2402,Z2402⟩,Z3713⟩,⟨⟨(R u65 Z840 65),(R (R Z5416 u120 120) u127 127),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨(R u100 Z1753 100),Z6538,(R u100 Z1753 100),(R u100 Z1753 100)⟩,⟨Z2658,Z7518,Z2658,Z2658⟩,Z4248⟩⟩,⟨⟨⟨(R u65 Z68 65),(R Z4610 u120 120),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R Z1124 u94 94),(R Z5580 u127 127),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2023 71),Z6839,(R u71 Z2023 71),(R u71 Z2023 71)⟩,(R u126 Z3205 126)⟩,⟨⟨(R u80 (R u71 Z362 71) 80),Z4986,(R u80 (R u71 Z362 71) 80),(R u80 (R u71 Z362 71) 80)⟩,⟨(R (R Z1340 u74 74) u94 94),(R Z5799 u120 120),(R (R Z1340 u74 74) u94 94),(R (R Z1340 u74 74) u94 94)⟩,⟨Z2245,(R Z7039 u74 74),Z2245,Z2245⟩,Z3533⟩,⟨⟨Z647,Z5296,Z647,Z647⟩,⟨Z1566,Z6074,Z1566,Z1566⟩,⟨(R Z2450 u127 127),Z7217,(R Z2450 u127 127),(R Z2450 u127 127)⟩,Z3782⟩,⟨⟨Z908,Z5438,Z908,Z908⟩,⟨(R u100 Z1846 100),(R Z6713 u74 74),(R u100 Z1846 100),(R u100 Z1846 100)⟩,⟨(R (R u117 Z2769 117) u125 125),Z7568,(R (R u117 Z2769 117) u125 125),(R (R u117 Z2769 117) u125 125)⟩,Z4296⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),(R Z4670 u127 127),(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u71 Z1161 71),Z5638,(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2095 57),Z6878,(R u57 Z2095 57),(R u57 Z2095 57)⟩,Z3319⟩,⟨⟨(R u65 Z431 65),Z5027,(R u65 Z431 65),(R u65 Z431 65)⟩,⟨Z1378,(R Z5825 u120 120),Z1378,Z1378⟩,⟨Z2280,(R Z7086 u74 74),Z2280,Z2280⟩,Z3595⟩,⟨⟨Z705,Z5327,Z705,Z705⟩,⟨(R Z1605 u127 127),Z6206,(R Z1605 u127 127),(R Z1605 u127 127)⟩,⟨Z2507,Z7258,Z2507,Z2507⟩,Z3861⟩,⟨⟨(R Z964 u84 84),(R Z5478 u120 120),(R Z964 u84 84),(R Z964 u84 84)⟩,⟨(R Z1894 u53 53),(R Z6737 u74 74),(R Z1894 u53 53),(R Z1894 u53 53)⟩,⟨(R Z2851 u53 53),Z7634,(R Z2851 u53 53),(R Z2851 u53 53)⟩,Z4343⟩⟩,⟨⟨⟨Z294,(R (R Z4726 u120 120) u127 127),Z294,Z294⟩,⟨Z1206,(R Z5750 u120 120),Z1206,Z1206⟩,⟨Z2183,(R Z6900 u74 74),Z2183,Z2183⟩,Z3422⟩,⟨⟨(R Z544 u76 76),(R Z5205 u120 120),(R Z544 u76 76),(R Z544 u76 76)⟩,⟨(R u20 (R u12 Z1402 12) 20),(R Z5856 u127 127),(R u20 (R u12 Z1402 12) 20),(R u20 (R u12 Z1402 12) 20)⟩,⟨(R Z2344 u125 125),(R Z7114 u74 74),(R Z2344 u125 125),(R Z2344 u125 125)⟩,Z3661⟩,⟨⟨(R u71 Z751 71),Z5380,(R u71 Z751 71),(R u71 Z751 71)⟩,⟨(R u65 Z1698 65),Z6414,(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨(R u116 Z2599 116),Z7357,(R u116 Z2599 116),(R u116 Z2599 116)⟩,Z4092⟩,⟨⟨(R (R u20 Z994 20) u52 52),(R Z5502 u127 127),(R (R u20 Z994 20) u52 52),(R (R u20 Z994 20) u52 52)⟩,⟨Z1955,Z6759,Z1955,Z1955⟩,⟨(R u121 Z2955 121),Z7736,(R u121 Z2955 121),(R u121 Z2955 121)⟩,Z4396⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p24086 ok24086)
