import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1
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
private def s39997 : Store4 := (node (node (node (node (node (node (lf 90117) (lf 3342687) (lf 8191291208715307974694) (lf 90117)) (node (lf 1351717) (lf 98961818288152) (lf 1351717) (lf 1351717)) (node (lf 106115691389105) (lf 1026920777310191670) (lf 106115691389105) (lf 106115691389105)) (node (lf 131407411962027) (lf 1071984263790706696) (lf 131407411962027) (lf 131407411962027))) (node (node (lf 106507) (lf 98959536357383) (lf 8781541999571487998020) (lf 106507)) (node (lf 1044936280432230564) (lf 119858848301108) (lf 1044936280432230564) (lf 1044936280432230564)) (node (lf 120410416439491) (lf 139646433149000) (lf 120410416439491) (lf 120410416439491)) (node (lf 132507192107217) (lf 7305793435686459179020) (lf 132507192107217) (lf 132507192107217))) (node (node (lf 1204243) (lf 1026919677798285323) (lf 1204243) (lf 1204243)) (node (lf 62125695688749) (lf 810742496698466348) (lf 62125695688749) (lf 62125695688749)) (node (lf 14094467220) (lf 9371999957110039068772) (lf 14094467220) (lf 14094467220)) (node (lf 1153061708850118878) (lf 1044949472692011028) (lf 1153061708850118878) (lf 1153061708850118878))) (node (node (lf 14698143899) (lf 126450683002891) (lf 14698143899) (lf 14698143899)) (node (lf 105015777091751) (lf 9371765743541136310324) (lf 105015777091751) (lf 105015777091751)) (node (lf 195719848296484) (lf 6051252706886319079432) (lf 195719848296484) (lf 195719848296484)) (node (lf 3227943) (lf 7231871362397781671968) (lf 3227943) (lf 3227943)))) (node (node (node (lf 1138823) (lf 3539307) (lf 891813893100847152) (lf 1138823)) (node (lf 125906229436579) (lf 1035933474257109016) (lf 125906229436579) (lf 125906229436579)) (node (lf 5570617411) (lf 8634112154473037873206) (lf 5570617411) (lf 5570617411)) (node (lf 62129856929895) (lf 8781316788803793485836) (lf 62129856929895) (lf 62129856929895))) (node (node (lf 774698310208405636) (lf 139647037456408) (lf 1044949476315889738) (lf 774698310208405636)) (node (lf 15771984035) (lf 1144014371380248630) (lf 15771984035) (lf 15771984035)) (node (lf 5436383245) (lf 1080992560946430024) (lf 5436383245) (lf 5436383245)) (node (lf 9445818464106941382832) (lf 7305586274501646270484) (lf 9445818464106941382832) (lf 9445818464106941382832))) (node (node (lf 14161240211) (lf 100064618528822) (lf 14161240211) (lf 14161240211)) (node (lf 11879686289) (lf 9371765739143089799212) (lf 11879686289) (lf 11879686289)) (node (lf 999919527894007962) (lf 6272523563778688778248) (lf 999919527894007962) (lf 999919527894007962)) (node (lf 3318163) (lf 1044925283570057238) (lf 3318163) (lf 3318163))) (node (node (lf 6375612447) (lf 131956026204272) (lf 6375612447) (lf 6375612447)) (node (lf 9076653869361651826838) (lf 98964100153396) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 56631493189671) (lf 8781388844198808289288) (lf 56631493189671) (lf 56631493189671)) (node (lf 3244337) (lf 1044939577892519968) (lf 3244337) (lf 3244337)))) (node (node (node (lf 2483134469) (lf 3252619) (lf 127556101013566) (lf 2483134469)) (node (lf 10846928735012479320070) (lf 14630715416) (lf 10846928735012479320070) (lf 10846928735012479320070)) (node (lf 6778593349) (lf 105561169920064) (lf 6778593349) (lf 6778593349)) (node (lf 110620845065368920025317422) (lf 6272631652368769122316) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 1302667) (lf 128653330300939) (lf 1302667) (lf 1302667)) (node (lf 130303739125925) (lf 10469965896) (lf 130303739125925) (lf 130303739125925)) (node (lf 14027448519) (lf 1144039658134208598) (lf 14027448519) (lf 14027448519)) (node (lf 8523817079) (lf 8191075026037589147668) (lf 8523817079) (lf 8523817079))) (node (node (lf 47830433718291) (lf 105557948629003) (lf 47830433718291) (lf 47830433718291)) (node (lf 1482931) (lf 1053936877918928940) (lf 1482931) (lf 1482931)) (node (lf 2105567) (lf 7010429355525432049672) (lf 2105567) (lf 2105567)) (node (lf 3162383) (lf 882806692101259286) (lf 3162383) (lf 3162383))) (node (node (lf 14966841503) (lf 126451891093515) (lf 14966841503) (lf 14966841503)) (node (lf 1564735) (lf 8634103146174271488052) (lf 1564735) (lf 1564735)) (node (lf 131407143526599) (lf 1044931879700398088) (lf 131407143526599) (lf 131407143526599)) (node (lf 3350935) (lf 828759099465662500) (lf 3350935) (lf 3350935)))) (node (node (node (lf 188423) (lf 3506559) (lf 999913478834339920) (lf 188423)) (node (lf 12416589991) (lf 810742501396086828) (lf 12416589991) (lf 12416589991)) (node (lf 113263053914246) (lf 8634103152771341254720) (lf 113263053914246) (lf 113263053914246)) (node (lf 140203773485231) (lf 7674611223571009454092) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 3288473609) (lf 119858310512647) (lf 3288473609) (lf 3288473609)) (node (lf 7449468971) (lf 1053967667600113764) (lf 7449468971) (lf 7449468971)) (node (lf 12396716465226540187664) (lf 1053968771272491110) (lf 12396716465226540187664) (lf 12396716465226540187664)) (node (lf 25233924214) (lf 7305703368091958116372) (lf 25233924214) (lf 25233924214))) (node (node (lf 13745439023113) (lf 125353654517832) (lf 13745439023113) (lf 13745439023113)) (node (lf 99517816152213) (lf 8855473077860397006892) (lf 99517816152213) (lf 99517816152213)) (node (lf 15504023779) (lf 7231799291609604079624) (lf 15504023779) (lf 15504023779)) (node (lf 3490073) (lf 8191246163922941165590) (lf 3490073) (lf 3490073))) (node (node (lf 864779649745649808) (lf 128653330300952) (lf 864779649745649808) (lf 864779649745649808)) (node (lf 140200686117039) (lf 981890284097372214) (lf 140200686117039) (lf 140200686117039)) (node (lf 16175145189) (lf 7453367386077380771848) (lf 16175145189) (lf 16175145189)) (node (lf 3490121) (lf 828759099599880230) (lf 3490121) (lf 3490121))))) (node (node (node (node (lf 155659) (lf 3424613) (lf 891813892698193962) (lf 155659)) (node (lf 29140078338053) (lf 1053941275965161496) (lf 29140078338053) (lf 29140078338053)) (node (lf 106115288670369) (lf 100063611895862) (lf 106115288670369) (lf 106115288670369)) (node (lf 1071986469458690218) (lf 6051198665889813790732) (lf 1071986469458690218) (lf 1071986469458690218))) (node (node (lf 1155211) (lf 9060286488) (lf 8781587035567761784900) (lf 1155211)) (node (lf 1044936280432214152) (lf 1080962877085319220) (lf 1044936280432214152) (lf 1044936280432214152)) (node (lf 981897982089117834) (lf 131956025983048) (lf 981897982089117834) (lf 981897982089117834)) (node (lf 132507192074417) (lf 7674755338759085572108) (lf 132507192074417) (lf 132507192074417))) (node (node (lf 5570207763) (lf 1080962874132037643) (lf 5570207763) (lf 5570207763)) (node (lf 62125695672337) (lf 8855247897879028072492) (lf 62125695672337) (lf 62125695672337)) (node (lf 12618104422856248672326) (lf 8855491124144743727206) (lf 12618104422856248672326) (lf 12618104422856248672326)) (node (lf 1148553160883421374) (lf 6493974572352735019030) (lf 1148553160883421374) (lf 1148553160883421374))) (node (node (lf 88521223397517) (lf 9060679766) (lf 88521223397517) (lf 88521223397517)) (node (lf 135802102669479) (lf 8412580087702768582708) (lf 135802102669479) (lf 135802102669479)) (node (lf 130307766132933) (lf 7231844327605877866504) (lf 130307766132933) (lf 130307766132933)) (node (lf 3162411) (lf 828759099197227040) (lf 3162411) (lf 3162411)))) (node (node (node (lf 1204363) (lf 3285391) (lf 1071957878195994672) (lf 1204363)) (node (lf 12148056197) (lf 14630322200) (lf 12148056197) (lf 12148056197)) (node (lf 13624713411) (lf 8855491097756464660534) (lf 13624713411) (lf 13624713411)) (node (lf 69826572574823) (lf 828744804203675660) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 385041) (lf 100066028249142) (lf 385041) (lf 385041)) (node (lf 26941055131661) (lf 1026926278626541632) (lf 26941055131661) (lf 26941055131661)) (node (lf 1695823) (lf 1144046255204073544) (lf 1695823) (lf 1695823)) (node (lf 811091) (lf 8781325800401094754324) (lf 811091) (lf 811091))) (node (node (lf 29138736029701) (lf 1026920777309929483) (lf 29138736029701) (lf 29138736029701)) (node (lf 132503030833297) (lf 864785694508711980) (lf 132503030833297) (lf 132503030833297)) (node (lf 1576312102153994270) (lf 7305541231908302716936) (lf 1576312102153994270) (lf 1576312102153994270)) (node (lf 3514795) (lf 7305658333195195957270) (lf 3514795) (lf 3514795))) (node (node (lf 4228112407) (lf 139652607492103) (lf 4228112407) (lf 4228112407)) (node (lf 12953526455) (lf 1035926877187522612) (lf 12953526455) (lf 12953526455)) (node (lf 13208400242012121219110) (lf 7674593206973476683784) (lf 13208400242012121219110) (lf 13208400242012121219110)) (node (lf 3391797) (lf 1044942876427452448) (lf 3391797) (lf 3391797)))) (node (node (node (lf 9463472261) (lf 3449251) (lf 936856486981271620) (lf 9463472261)) (node (lf 11745419427) (lf 1080989262411497496) (lf 11745419427) (lf 11745419427)) (node (lf 1630279) (lf 1035933474257289280) (lf 1630279) (lf 1630279)) (node (lf 140203907735787) (lf 7674584201973245181964) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 1433735) (lf 10470088824) (lf 1433735) (lf 1433735)) (node (lf 792728653582860428) (lf 126454307012694) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 14966972619) (lf 1144040757645852758) (lf 14966972619) (lf 14966972619)) (node (lf 8523800679) (lf 6493992585651732906004) (lf 8523800679) (lf 8523800679))) (node (node (lf 47832446984211) (lf 1026926274868150283) (lf 47832446984211) (lf 47832446984211)) (node (lf 12282388643) (lf 1026940573351444524) (lf 12282388643) (lf 12282388643)) (node (lf 2105553) (lf 7674512142180183867400) (lf 2105553) (lf 2105553)) (node (lf 3293455) (lf 999900282413105174) (lf 3293455) (lf 3293455))) (node (node (lf 10625612834976808763408) (lf 128650914381835) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823350956079) (lf 8634112153373526245428) (lf 69823350956079) (lf 69823350956079)) (node (lf 135805726941351) (lf 891813890416492552) (lf 135805726941351) (lf 135805726941351)) (node (lf 3473729) (lf 891813892295540772) (lf 3473729) (lf 3473729)))) (node (node (node (lf 1237127) (lf 100064618266635) (lf 130857454469230) (lf 1237127)) (node (lf 15637733513) (lf 94568469676076) (lf 15637733513) (lf 15637733513)) (node (lf 1035941177349128326) (lf 8634112159970596012096) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 9372026984762366017710) (lf 7305703363693911605260) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 5436219409) (lf 1053936877918584843) (lf 5436219409) (lf 5436219409)) (node (lf 11879702699) (lf 1053968767111741542) (lf 11879702699) (lf 11879702699)) (node (lf 1728595) (lf 1080992568060018794) (lf 1728595) (lf 1728595)) (node (lf 2089087) (lf 127555698065428) (lf 2089087) (lf 2089087))) (node (node (lf 1261021641035644936) (lf 128651921014856) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 99517749035156) (lf 9371999926323713490988) (lf 99517749035156) (lf 99517749035156)) (node (lf 15772475619) (lf 8191029983444245594120) (lf 15772475619) (lf 15772475619)) (node (lf 3244315) (lf 1044946174291296278) (lf 3244315) (lf 3244315))) (node (node (lf 2886000675) (lf 810742494416699416) (lf 2886000675) (lf 2886000675)) (node (lf 17114325175) (lf 8855301946572114755638) (lf 17114325175) (lf 17114325175)) (node (lf 1630363545429098570) (lf 8781532959386884407304) (lf 1630363545429098570) (lf 1630363545429098570)) (node (lf 3391821) (lf 882806693175001126) (lf 3391821) (lf 3391821))))) (node (node (node (node (lf 548883) (lf 3359079) (lf 1071957877793341482) (lf 548883)) (node (lf 10773348927599370608674) (lf 100060390408216) (lf 10773348927599370608674) (lf 10773348927599370608674)) (node (lf 1153027620231119024) (lf 1080983769551077430) (lf 1153027620231119024) (lf 1153027620231119024)) (node (lf 16175177963) (lf 828743704692031500) (lf 16175177963) (lf 16175177963))) (node (node (lf 1155085) (lf 14630838296) (lf 8191264204709729747014) (lf 1155085)) (node (lf 10994736873683535806474) (lf 100066027700278) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 8634058124478159274122) (lf 1053967664244621384) (lf 8634058124478159274122) (lf 8634058124478159274122)) (node (lf 132507057660081) (lf 8781587004781436207116) (lf 132507057660081) (lf 132507057660081))) (node (node (lf 10134659219) (lf 98965375615028) (lf 10134659219) (lf 10134659219)) (node (lf 11216124835161333678096) (lf 819749695013699628) (lf 11216124835161333678096) (lf 11216124835161333678096)) (node (lf 122610245066955) (lf 1144040757646000230) (lf 122610245066955) (lf 122610245066955)) (node (lf 2105585) (lf 7674566193072293806102) (lf 2105585) (lf 2105585))) (node (node (lf 87971467575444) (lf 125358956118023) (lf 87971467575444) (lf 87971467575444)) (node (lf 105015642742935) (lf 864790092555223092) (lf 105015642742935) (lf 105015642742935)) (node (lf 1062977070778040516) (lf 1044923083607244808) (lf 1062977070778040516) (lf 1062977070778040516)) (node (lf 3309867) (lf 855785095008075808) (lf 3309867) (lf 3309867)))) (node (node (node (lf 1597587) (lf 3408241) (lf 8191237171017337569328) (lf 1597587)) (node (lf 125906229502117) (lf 131948912115736) (lf 125906229502117) (lf 125906229502117)) (node (lf 14161600707) (lf 9372026953419035902006) (lf 14161600707) (lf 14161600707)) (node (lf 69826438324327) (lf 1044917586317459468) (lf 69826438324327) (lf 69826438324327))) (node (node (lf 647199) (lf 10470121544) (lf 647199) (lf 647199)) (node (lf 1351106279510458404) (lf 105563586232384) (lf 1351106279510458404) (lf 1351106279510458404)) (node (lf 7449747535) (lf 128657491050582) (lf 7449747535) (lf 7449747535)) (node (lf 2023651) (lf 7674539170375017906196) (lf 2023651) (lf 2023651))) (node (node (lf 12147925139) (lf 1053942377423388726) (lf 12147925139) (lf 12147925139)) (node (lf 132504104607889) (lf 1035922479140896812) (lf 132504104607889) (lf 132504104607889)) (node (lf 17114587355) (lf 8781280757807751200776) (lf 17114587355) (lf 17114587355)) (node (lf 3211529) (lf 6494019608349008805910) (lf 3211529) (lf 3211529))) (node (node (lf 10805829783) (lf 1080989262411497483) (lf 10805829783) (lf 10805829783)) (node (lf 12819259547) (lf 1144013269855027252) (lf 12819259547) (lf 12819259547)) (node (lf 128108608643271) (lf 7305676339897124077576) (lf 128108608643271) (lf 128108608643271)) (node (lf 3522869) (lf 8781541979780278698016) (lf 3522869) (lf 3522869)))) (node (node (node (lf 10000375941) (lf 3187075) (lf 909835988728627270) (lf 10000375941)) (node (lf 15503581351) (lf 1080990361923141656) (lf 15503581351) (lf 15503581351)) (node (lf 56630687899719) (lf 1144019866924793920) (lf 56630687899719) (lf 56630687899719)) (node (lf 132507192058063) (lf 6494001588452941152268) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1695919) (lf 810742494416699403) (lf 1695919) (lf 1695919)) (node (lf 1062946280693858444) (lf 139648446742614) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 16040845519) (lf 131949449314390) (lf 16040845519) (lf 16040845519)) (node (lf 7986798647) (lf 8781388850795878055956) (lf 7986798647) (lf 7986798647))) (node (node (lf 84023517546408279781031942) (lf 105561169854475) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 1482805) (lf 119858311135276) (lf 1482805) (lf 1482805)) (node (lf 1859683) (lf 5682272789415183171592) (lf 1859683) (lf 1859683)) (node (lf 3227925) (lf 7305766419586253045782) (lf 3227925) (lf 3227925))) (node (node (lf 1297071879269580816) (lf 139646433427467) (lf 1297071879269580816) (lf 1297071879269580816)) (node (lf 11732417495893667069982) (lf 8855491096656953032756) (lf 11732417495893667069982) (lf 11732417495893667069982)) (node (lf 9076870068535266394278) (lf 127555697967112) (lf 9076870068535266394278) (lf 9076870068535266394278)) (node (lf 3162439) (lf 1071957877390688292) (lf 3162439) (lf 3162439)))) (node (node (node (lf 40133852209157) (lf 125353386082315) (lf 7674737351848366751806) (lf 40133852209157)) (node (lf 12416491657) (lf 1053936881274535980) (lf 12416491657) (lf 12416491657)) (node (lf 44535120437257) (lf 1053947873974894656) (lf 44535120437257) (lf 44535120437257)) (node (lf 9372022478413690945710) (lf 855785093665898508) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 14026940557) (lf 819754091852234763) (lf 14026940557) (lf 14026940557)) (node (lf 11745452199) (lf 1080992563899269226) (lf 11745452199) (lf 11745452199)) (node (lf 1728707) (lf 1144046261378203760) (lf 1728707) (lf 1728707)) (node (lf 1720444884563509310) (lf 1044939577087213588) (lf 1720444884563509310) (lf 1720444884563509310))) (node (node (lf 155033153003530) (lf 131950724382792) (lf 155033153003530) (lf 155033153003530)) (node (lf 34638307581975) (lf 819754093060210740) (lf 34638307581975) (lf 34638307581975)) (node (lf 15772442787) (lf 6051225685288554807304) (lf 15772442787) (lf 15772442787)) (node (lf 3211553) (lf 828753601236353050) (lf 3211553) (lf 3211553))) (node (node (lf 11208532131) (lf 1035922479140667416) (lf 11208532131) (lf 11208532131)) (node (lf 140200551833759) (lf 119858981830710) (lf 140200551833759) (lf 140200551833759)) (node (lf 13355938164155175485482) (lf 1044943974328483848) (lf 13355938164155175485482) (lf 13355938164155175485482)) (node (lf 3359063) (lf 999900283486847014) (lf 3359063) (lf 3359063))))) (node (node (node (node (lf 1138821) (lf 3359083) (lf 7674737340853250474026) (lf 1138821)) (node (lf 12148056227) (lf 1080963973643681816) (lf 12148056227) (lf 12148056227)) (node (lf 1597507) (lf 8634103147273783115830) (lf 1597507) (lf 1597507)) (node (lf 16175177901) (lf 7453151215494289850380) (lf 16175177901) (lf 16175177901))) (node (node (lf 95118293082253) (lf 131950455947288) (lf 8781587036667273412678) (lf 95118293082253)) (node (lf 129204227498147) (lf 1035927980323160118) (lf 129204227498147) (lf 129204227498147)) (node (lf 614469) (lf 1053968763756265544) (lf 614469) (lf 614469)) (node (lf 9445818464107210014928) (lf 6272568606372032331796) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 10403111059) (lf 100060390408199) (lf 10403111059) (lf 10403111059)) (node (lf 12953460911) (lf 8486322023603420708908) (lf 12953460911) (lf 12953460911)) (node (lf 122060489244874) (lf 1144046255204139120) (lf 122060489244874) (lf 122060489244874)) (node (lf 3187075) (lf 828752501456273430) (lf 3187075) (lf 3187075))) (node (node (lf 1302559) (lf 126458467762187) (lf 1302559) (lf 1302559)) (node (lf 7010591510958326464662) (lf 1026919677798449204) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 1062977070777794724) (lf 828752500516749320) (lf 1062977070777794724) (lf 1062977070777794724)) (node (lf 3457325) (lf 936849888300892192) (lf 3457325) (lf 3457325)))) (node (node (node (lf 1409359877) (lf 3539313) (lf 1071984266475061296) (lf 1409359877)) (node (lf 1368103) (lf 8053768216) (lf 1368103) (lf 1368103)) (node (lf 8338874188302428700867) (lf 1026926274868215872) (lf 8338874188302428700867) (lf 8338874188302428700867)) (node (lf 69826438324271) (lf 7453178237092054122508) (lf 69826438324271) (lf 69826438324271))) (node (node (lf 1187975) (lf 125354795368455) (lf 1187975) (lf 1187975)) (node (lf 97318390292645) (lf 125354795368520) (lf 97318390292645) (lf 97318390292645)) (node (lf 6375989319) (lf 1035953265466703958) (lf 6375989319) (lf 6375989319)) (node (lf 1859763) (lf 828750302298767380) (lf 1859763) (lf 1859763))) (node (node (lf 12147925125) (lf 100063611633675) (lf 12147925125) (lf 12147925125)) (node (lf 3557187619) (lf 1144008871808401452) (lf 3557187619) (lf 3557187619)) (node (lf 140202699612367) (lf 6051198663690790535176) (lf 140202699612367) (lf 140202699612367)) (node (lf 3326217) (lf 7305703369191469744150) (lf 3326217) (lf 3326217))) (node (node (lf 12819095707) (lf 1144039658134208523) (lf 12819095707) (lf 12819095707)) (node (lf 12752142490) (lf 1080983769416859700) (lf 12752142490) (lf 12752142490)) (node (lf 131407277777063) (lf 7010555456314998652936) (lf 131407277777063) (lf 131407277777063)) (node (lf 3522871) (lf 828753601907441700) (lf 3522871) (lf 3522871)))) (node (node (node (lf 13221666949) (lf 3383707) (lf 1071965575314260038) (lf 13221666949)) (node (lf 11879637157) (lf 128650914381848) (lf 11879637157) (lf 11879637157)) (node (lf 98531217785703672605851654) (lf 1080983770222166080) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 140203773485287) (lf 828755799320117260) (lf 140203773485287) (lf 140203773485287))) (node (node (lf 2214731789) (lf 94567060275244) (lf 2214731789) (lf 2214731789)) (node (lf 4228259887) (lf 131956026343536) (lf 4228259887) (lf 4228259887)) (node (lf 62127843434569) (lf 1053967671760863332) (lf 62127843434569) (lf 62127843434569)) (node (lf 16577781943) (lf 1044926382947483668) (lf 16577781943) (lf 16577781943))) (node (node (lf 100065692762246) (lf 14630838344) (lf 100065692762246) (lf 100065692762246)) (node (lf 1387137825643986964) (lf 8855464070661142249516) (lf 1387137825643986964) (lf 1387137825643986964)) (node (lf 6778806307) (lf 6272568599774962565128) (lf 6778806307) (lf 6778806307)) (node (lf 3211543) (lf 8191237156723686408214) (lf 3211543) (lf 3211543))) (node (node (lf 106113677893777) (lf 10469572632) (lf 106113677893777) (lf 106113677893777)) (node (lf 12953575599) (lf 9372026952319524274228) (lf 12953575599) (lf 12953575599)) (node (lf 9076870067985174806694) (lf 7674701293364533772296) (lf 9076870067985174806694) (lf 9076870067985174806694)) (node (lf 3293511) (lf 1044943976207532068) (lf 3293511) (lf 3293511)))) (node (node (node (lf 9740205138888510980100) (lf 139647037456395) (lf 7453376426261984362564) (lf 9740205138888510980100)) (node (lf 15637881009) (lf 819754098697355316) (lf 15637881009) (lf 15637881009)) (node (lf 1477224663142137864) (lf 126450683002952) (lf 1477224663142137864) (lf 1477224663142137864)) (node (lf 202317723713584) (lf 936849886958714892) (lf 202317723713584) (lf 202317723713584))) (node (node (lf 11879587985) (lf 98965375221812) (lf 11879587985) (lf 11879587985)) (node (lf 16040452263) (lf 1144046257217454192) (lf 16040452263) (lf 16040452263)) (node (lf 1728709) (lf 1035953266674679908) (lf 1728709) (lf 1728709)) (node (lf 140204310388959) (lf 8191246162823429537812) (lf 140204310388959) (lf 140204310388959))) (node (node (lf 120407194837147) (lf 139647305891912) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437512784544503578646) (lf 8486322028001467220020) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 195719848542276) (lf 7305604282303086018568) (lf 195719848542276) (lf 195719848542276)) (node (lf 3195173) (lf 8781587012478017601562) (lf 3195173) (lf 3195173))) (node (node (lf 11476983971) (lf 1144008871808172056) (lf 11476983971) (lf 11476983971)) (node (lf 175926223028272) (lf 1080963973643829302) (lf 175926223028272) (lf 175926223028272)) (node (lf 130307900334283) (lf 8191291192222633558024) (lf 130307900334283) (lf 130307900334283)) (node (lf 3211615) (lf 7674728331454972461094) (lf 3211615) (lf 3211615)))))) (node (node (node (node (node (lf 155653) (lf 3514795) (lf 1071984265803972646) (lf 155653)) (node (lf 29140078338083) (lf 119858847449112) (lf 29140078338083) (lf 29140078338083)) (node (lf 106115691389089) (lf 1035927976699150390) (lf 106115691389089) (lf 106115691389089)) (node (lf 131407411765419) (lf 5534689831825006821388) (lf 131407411765419) (lf 131407411765419))) (node (node (lf 221195) (lf 98959536357387) (lf 1044946177378304068) (lf 221195)) (node (lf 1044931881714614408) (lf 1026919681556774964) (lf 1044931881714614408) (lf 1044931881714614408)) (node (lf 129206509461699) (lf 125358956118088) (lf 129206509461699) (lf 129206509461699)) (node (lf 132507192107185) (lf 7674728317161321299980) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 1543675923) (lf 1035926877187244043) (lf 1543675923) (lf 1543675923)) (node (lf 62126769446959) (lf 981883686356418604) (lf 62126769446959) (lf 62126769446959)) (node (lf 47834326425623) (lf 1080989262948466788) (lf 47834326425623) (lf 47834326425623)) (node (lf 1153061708850118846) (lf 8781587009179482718228) (lf 1153061708850118846) (lf 1153061708850118846))) (node (node (lf 14698111123) (lf 131948912230407) (lf 14698111123) (lf 14698111123)) (node (lf 105015777091735) (lf 864790089333997620) (lf 105015777091735) (lf 105015777091735)) (node (lf 128108474425541) (lf 6125039683181291503624) (lf 128108474425541) (lf 128108474425541)) (node (lf 3260711) (lf 7305658338692754096160) (lf 3260711) (lf 3260711)))) (node (node (node (lf 1204359) (lf 3162479) (lf 909828291610361904) (lf 1204359)) (node (lf 12148121765) (lf 1053947873035026456) (lf 12148121765) (lf 12148121765)) (node (lf 6644359235) (lf 8855473083357955145782) (lf 6644359235) (lf 6644359235)) (node (lf 69826572574827) (lf 6051207673089068548108) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 774704907479523466) (lf 94568469331975) (lf 1044957173300052048) (lf 774704907479523466)) (node (lf 8633859947400709554314) (lf 105563585839168) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 663565) (lf 128650914381896) (lf 663565) (lf 663565)) (node (lf 9445818463007429755056) (lf 7674521155976508391444) (lf 9445818463007429755056) (lf 9445818463007429755056))) (node (node (lf 7748434236364146507923) (lf 100061329932299) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16174686381) (lf 864785691287486508) (lf 16174686381) (lf 16174686381)) (node (lf 1826911) (lf 6493884492663606050824) (lf 1826911) (lf 1826911)) (node (lf 3350935) (lf 8781388851895389683734) (lf 3350935) (lf 3350935))) (node (node (lf 2080595991) (lf 14630715399) (lf 2080595991) (lf 2080595991)) (node (lf 9076653868811560468630) (lf 1144013269854912564) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 61029808136231) (lf 828753600028393480) (lf 61029808136231) (lf 61029808136231)) (node (lf 3260721) (lf 7305793446681575456800) (lf 3260721) (lf 3260721)))) (node (node (node (lf 4630618117) (lf 3375481) (lf 1071961177267748926) (lf 4630618117)) (node (lf 10847144907794593103878) (lf 139652607492120) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 15369543875) (lf 1144019866924679232) (lf 15369543875) (lf 15369543875)) (node (lf 110621361578709332299202606) (lf 6493992581253686394892) (lf 110621361578709332299202606) (lf 110621361578709332299202606))) (node (node (lf 1433739) (lf 131951865233415) (lf 1433739) (lf 1433739)) (node (lf 130303739125901) (lf 139648446742600) (lf 130303739125901) (lf 130303739125901)) (node (lf 14966989007) (lf 1053968763756265558) (lf 14966989007) (lf 14966989007)) (node (lf 8121147495) (lf 1044923084412551188) (lf 8121147495) (lf 8121147495))) (node (node (lf 30238650343447) (lf 105562176667712) (lf 30238650343447) (lf 30238650343447)) (node (lf 12148170915) (lf 1080958476085805100) (lf 12148170915) (lf 12148170915)) (node (lf 1826977) (lf 7231790284410349322248) (lf 1826977) (lf 1826977)) (node (lf 3211535) (lf 891813891356016662) (lf 3211535) (lf 3211535))) (node (node (lf 1318945) (lf 1144040758250029158) (lf 1318945) (lf 1318945)) (node (lf 35738356211759) (lf 8855464075059188760628) (lf 35738356211759) (lf 35738356211759)) (node (lf 131407143526567) (lf 8781442887394336833544) (lf 131407143526567) (lf 131407143526567)) (node (lf 3375425) (lf 1044931881579446308) (lf 3375425) (lf 3375425)))) (node (node (node (lf 319495) (lf 3539327) (lf 127557308973136) (lf 319495)) (node (lf 15637815463) (lf 819749700650844204) (lf 15637815463) (lf 15637815463)) (node (lf 1035941177349128326) (lf 8855464081656258527296) (lf 1035941177349128326) (lf 1035941177349128326)) (node (lf 140203773452495) (lf 1044928581433901068) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 5435957257) (lf 119858310512651) (lf 5435957257) (lf 5435957257)) (node (lf 4228243495) (lf 1080989265364385892) (lf 4228243495) (lf 4228243495)) (node (lf 16174948559) (lf 1080990369036763238) (lf 16174948559) (lf 16174948559)) (node (lf 3080313) (lf 1044931880505704468) (lf 3080313) (lf 3080313))) (node (node (lf 18143619768329) (lf 126452897726536) (lf 18143619768329) (lf 18143619768329)) (node (lf 101716973625493) (lf 1035922480349102124) (lf 101716973625493) (lf 101716973625493)) (node (lf 15772459235) (lf 7305586267904576503816) (lf 15772459235) (lf 15772459235)) (node (lf 3522841) (lf 1044943975268007958) (lf 3522841) (lf 3522841))) (node (node (lf 1335331) (lf 131951865233432) (lf 1335331) (lf 1335331)) (node (lf 140200686117023) (lf 8412580088802280210486) (lf 140200686117023) (lf 140200686117023)) (node (lf 131957033582820) (lf 7674728314962298044424) (lf 131957033582820) (lf 131957033582820)) (node (lf 3195211) (lf 8191147093527231856678) (lf 3195211) (lf 3195211))))) (node (node (node (node (lf 286731) (lf 3457381) (lf 909828291207708714) (lf 286731)) (node (lf 55528894341157) (lf 1080962874132037656) (lf 55528894341157) (lf 55528894341157)) (node (lf 141300197695665) (lf 1144014369366655030) (lf 141300197695665) (lf 141300197695665)) (node (lf 1071986469458493610) (lf 6124985642184786214924) (lf 1071986469458493610) (lf 1071986469458493610))) (node (node (lf 1269899) (lf 4832034827) (lf 1044957172494745668) (lf 1269899)) (node (lf 1400875) (lf 98966516465716) (lf 1400875) (lf 1400875)) (node (lf 1053955576127045770) (lf 14630715464) (lf 1053955576127045770) (lf 1053955576127045770)) (node (lf 132507191877809) (lf 1044946173620207628) (lf 132507191877809) (lf 132507191877809))) (node (node (lf 1812127763) (lf 1080962875944468532) (lf 1812127763) (lf 1812127763)) (node (lf 62126769446929) (lf 810742498980167724) (lf 62126769446929) (lf 62126769446929)) (node (lf 12618104422856248672278) (lf 1053968764695822438) (lf 12618104422856248672278) (lf 12618104422856248672278)) (node (lf 17249067249) (lf 828750302432985110) (lf 17249067249) (lf 17249067249))) (node (node (lf 86322065875085) (lf 8053768203) (lf 86322065875085) (lf 86322065875085)) (node (lf 135802102669463) (lf 8486367063997741006900) (lf 135802102669463) (lf 135802102669463)) (node (lf 130307766132901) (lf 7305631303900850290696) (lf 130307766132901) (lf 130307766132901)) (node (lf 3195179) (lf 7231916398394055458848) (lf 3195179) (lf 3195179)))) (node (node (node (lf 1335435) (lf 3309935) (lf 7305766433879904206896) (lf 1335435)) (node (lf 15369412773) (lf 125351037042712) (lf 15369412773) (lf 15369412773)) (node (lf 14161584323) (lf 1053942376416755766) (lf 14161584323) (lf 14161584323)) (node (lf 62129856897071) (lf 7231799293808627335180) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 385035) (lf 105563585773575) (lf 385035) (lf 385035)) (node (lf 24741897609229) (lf 1035933477881299008) (lf 24741897609229) (lf 24741897609229)) (node (lf 5436465227) (lf 139646433427528) (lf 5436465227) (lf 5436465227)) (node (lf 811059) (lf 6493947549655459119124) (lf 811059) (lf 811059))) (node (node (lf 1243006692703223812) (lf 1026920779927552054) (lf 1243006692703223812) (lf 1243006692703223812)) (node (lf 12953460881) (lf 94563771940908) (lf 12953460881) (lf 12953460881)) (node (lf 1576329145188204574) (lf 7453115184498247565320) (lf 1576329145188204574) (lf 1576329145188204574)) (node (lf 3547567) (lf 7674593214670058078230) (lf 3547567) (lf 3547567))) (node (node (lf 6375596055) (lf 1035953265466703883) (lf 6375596055) (lf 6375596055)) (node (lf 12953526453) (lf 1053941275965440052) (lf 12953526453) (lf 12953526453)) (node (lf 13208400238163494748198) (lf 1044926382142177288) (lf 13208400238163494748198) (lf 13208400238163494748198)) (node (lf 3424565) (lf 8781532972581023940640) (lf 3424565) (lf 3424565)))) (node (node (node (lf 10000343173) (lf 3473785) (lf 999906881764573252) (lf 10000343173)) (node (lf 12282290339) (lf 125352379449368) (lf 12282290339) (lf 12282290339)) (node (lf 47833655337027) (lf 1053947873035206720) (lf 47833655337027) (lf 47833655337027)) (node (lf 132507192090831) (lf 1044925282898968588) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1695879) (lf 10469965835) (lf 1695879) (lf 1695879)) (node (lf 1062946280693907620) (lf 128653330301014) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 16040714443) (lf 1080992560946430038) (lf 16040714443) (lf 16040714443)) (node (lf 8523800663) (lf 7305649324896429572116) (lf 8523800663) (lf 8523800663))) (node (node (lf 47832447049751) (lf 1053947873035026439) (lf 47832447049751) (lf 47832447049751)) (node (lf 12282388627) (lf 1035947772606201900) (lf 12282388627) (lf 12282388627)) (node (lf 1712289) (lf 8191020976244990836744) (lf 1712289) (lf 1712289)) (node (lf 3326223) (lf 127555698081814) (lf 3326223) (lf 3326223))) (node (node (lf 1297054836638023696) (lf 1144042956669141003) (lf 1297054836638023696) (lf 1297054836638023696)) (node (lf 69823350956063) (lf 8855473082258443518004) (lf 69823350956063) (lf 69823350956063)) (node (lf 131407143297191) (lf 909828288926007304) (lf 131407143297191) (lf 131407143297191)) (node (lf 3522881) (lf 909828290805055524) (lf 3522881) (lf 3522881)))) (node (node (node (lf 1368199) (lf 105562176487435) (lf 7305793463174249873470) (lf 1368199)) (node (lf 12416589989) (lf 119858311430188) (lf 12416589989) (lf 12416589989)) (node (lf 44535120453701) (lf 1035933475465379904) (lf 44535120453701) (lf 44535120453701)) (node (lf 8855513644349823500462) (lf 7453277316283856453644) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 9731940489) (lf 94566053412875) (lf 9731940489) (lf 9731940489)) (node (lf 11879702695) (lf 1080990364876013670) (lf 11879702695) (lf 11879702695)) (node (lf 5839151171) (lf 128657491165290) (lf 5839151171) (lf 5839151171)) (node (lf 69826438225983) (lf 1071957876316946452) (lf 69826438225983) (lf 69826438225983))) (node (node (lf 1261025489527668744) (lf 128649974579211) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 101167217803412) (lf 1080958476622889004) (lf 101167217803412) (lf 101167217803412)) (node (lf 15504007363) (lf 1044917586049024008) (lf 15504007363) (lf 15504007363)) (node (lf 3277083) (lf 1044949472826228758) (lf 3277083) (lf 3277083))) (node (node (lf 3422871587) (lf 94562832187416) (lf 3422871587) (lf 3422871587)) (node (lf 17114325167) (lf 864791192066850870) (lf 17114325167) (lf 17114325167)) (node (lf 1630363545429098538) (lf 7453376393276635529224) (lf 1630363545429098538) (lf 1630363545429098538)) (node (lf 3178833) (lf 891813892429758502) (lf 3178833) (lf 3178833))))) (node (node (node (node (lf 548899) (lf 3408231) (lf 7305793452179133595690) (lf 548899)) (node (lf 10773348923200854310916) (lf 119858981683224) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 1153027620231119008) (lf 119858982223926) (lf 1153027620231119008) (lf 1153027620231119008)) (node (lf 15906726117) (lf 7010429357724455305228) (lf 15906726117) (lf 15906726117))) (node (node (lf 3020038157) (lf 125353386082328) (lf 1044946177512521798) (lf 3020038157)) (node (lf 10994736874783047434250) (lf 100066027814966) (lf 10994736874783047434250) (lf 10994736874783047434250)) (node (lf 5436432453) (lf 1080989262411497544) (lf 5436432453) (lf 5436432453)) (node (lf 141303419314385) (lf 1071984264059142156) (lf 141303419314385) (lf 141303419314385))) (node (node (lf 10403094675) (lf 1144013270459334708) (lf 10403094675) (lf 10403094675)) (node (lf 11879702701) (lf 819749695953223724) (lf 11879702701) (lf 11879702701)) (node (lf 122610245066907) (lf 1080992561483350122) (lf 122610245066907) (lf 122610245066907)) (node (lf 17248952513) (lf 1044923084546768918) (lf 17248952513) (lf 17248952513))) (node (node (lf 87971467575436) (lf 125358956404836) (lf 87971467575436) (lf 87971467575436)) (node (lf 135802505322663) (lf 9371810779537410097204) (lf 135802505322663) (lf 135802505322663)) (node (lf 1062977070778040484) (lf 8781370829800298774536) (lf 1062977070778040484) (lf 1062977070778040484)) (node (lf 3375405) (lf 882806692772347936) (lf 3375405) (lf 3375405)))) (node (node (node (lf 1597603) (lf 3441009) (lf 7674737344151785357360) (lf 1597603)) (node (lf 125905692565637) (lf 8053653528) (lf 125905692565637) (lf 125905692565637)) (node (lf 15235342531) (lf 1144014369366933558) (lf 15235342531) (lf 15235342531)) (node (lf 61030076833871) (lf 6125012663782550487052) (lf 61030076833871) (lf 61030076833871))) (node (node (lf 647215) (lf 10470088790) (lf 647215) (lf 647215)) (node (lf 1351106279510458380) (lf 1144019868938387520) (lf 1351106279510458380) (lf 1351106279510458380)) (node (lf 5302214727) (lf 131956025983062) (lf 5302214727) (lf 5302214727)) (node (lf 2023635) (lf 8191048004439824875540) (lf 2023635) (lf 2023635))) (node (node (lf 99516339626117) (lf 1053942375476805643) (lf 99516339626117) (lf 99516339626117)) (node (lf 8855301943827497320592) (lf 1053936877918814252) (lf 8855301943827497320592) (lf 8855301943827497320592)) (node (lf 14967070879) (lf 5534689829625983565832) (lf 14967070879) (lf 14967070879)) (node (lf 3227913) (lf 7231889371298733047830) (lf 3227913) (lf 3227913))) (node (node (lf 12819112095) (lf 125353386246244) (lf 12819112095) (lf 12819112095)) (node (lf 12819194011) (lf 1026940573888315444) (lf 12819194011) (lf 12819194011)) (node (lf 128108608643239) (lf 7674611221371986198536) (lf 128108608643239) (lf 128108608643239)) (node (lf 3359031) (lf 1044946174962384928) (lf 3359031) (lf 3359031)))) (node (node (node (lf 11074117765) (lf 3219847) (lf 936857586492899398) (lf 11074117765)) (node (lf 15503646887) (lf 126451891093528) (lf 15503646887) (lf 15503646887)) (node (lf 56630687883331) (lf 1026940574693621824) (lf 56630687883331) (lf 56630687883331)) (node (lf 132507192058031) (lf 828753600296828940) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 7600842271574581133446) (lf 819749693805658123) (lf 7600842271574581133446) (lf 7600842271574581133446)) (node (lf 1433647) (lf 125358956576868) (lf 1433647) (lf 1433647)) (node (lf 8781650092566125297862) (lf 1144046255204073558) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 7986667575) (lf 828753600833699860) (lf 7986667575) (lf 7986667575))) (node (node (lf 100615985488019) (lf 1144019866924613643) (lf 100615985488019) (lf 100615985488019)) (node (lf 29140480991253) (lf 1144034163663290412) (lf 29140480991253) (lf 29140480991253)) (node (lf 6913040483) (lf 5903633718300100444168) (lf 6913040483) (lf 6913040483)) (node (lf 3277077) (lf 7305793441184017317910) (lf 3277077) (lf 3277077))) (node (node (lf 106113677910173) (lf 94568469331992) (lf 106113677910173) (lf 106113677910173)) (node (lf 96114251527134608588390430) (lf 1053941276905127988) (lf 96114251527134608588390430) (lf 96114251527134608588390430)) (node (lf 8781695141208057757862) (lf 1071957875511640072) (lf 8781695141208057757862) (lf 8781695141208057757862)) (node (lf 3211591) (lf 7305793448880598712356) (lf 3211591) (lf 3211591)))) (node (node (node (lf 40133852274697) (lf 126452897726475) (lf 1044943977952362558) (lf 40133852274697)) (node (lf 15637880997) (lf 1080958479038808108) (lf 15637880997) (lf 15637880997)) (node (lf 1477224663142154308) (lf 9371999937318829768768) (lf 1477224663142154308) (lf 1477224663142154308)) (node (lf 1974385) (lf 882806691430170636) (lf 1974385) (lf 1974385))) (node (node (lf 10805715081) (lf 864790088797028363) (lf 10805715081) (lf 10805715081)) (node (lf 12819226795) (lf 128653330415722) (lf 12819226795) (lf 12819226795)) (node (lf 1728659) (lf 139652607492216) (lf 1728659) (lf 1728659)) (node (lf 141304358953199) (lf 7305793440084505690132) (lf 141304358953199) (lf 141304358953199))) (node (node (lf 1270031589404983306) (lf 9060679752) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 65424633159703) (lf 819754093999734836) (lf 65424633159703) (lf 65424633159703)) (node (lf 8634112179769926238370) (lf 6125012661583527231496) (lf 8634112179769926238370) (lf 8634112179769926238370)) (node (lf 3244321) (lf 7231889373497756303386) (lf 3244321) (lf 3244321))) (node (node (lf 11476967587) (lf 1053936877918584856) (lf 11476967587) (lf 11476967587)) (node (lf 9371810785588483047582) (lf 1026920777310076982) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 131407546245347) (lf 8781541966586139164680) (lf 131407546245347) (lf 131407546245347)) (node (lf 3408215) (lf 127555698212902) (lf 3408215) (lf 3408215))))) (node (node (node (node (lf 1204357) (lf 3391851) (lf 1044943976610185258) (lf 1204357)) (node (lf 15369281699) (lf 100063611633688) (lf 15369281699) (lf 15369281699)) (node (lf 4765294659) (lf 8855464076158700388406) (lf 4765294659) (lf 4765294659)) (node (lf 15906676909) (lf 7674512144379207122956) (lf 15906676909) (lf 15906676909))) (node (node (lf 95118293049477) (lf 131948911722507) (lf 1044957172628963398) (lf 95118293049477)) (node (lf 15772000427) (lf 1053942378832674870) (lf 15772000427) (lf 15772000427)) (node (lf 5033730061) (lf 1080990361923141704) (lf 5033730061) (lf 5033730061)) (node (lf 9445818464107210014896) (lf 6493929535256949604372) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 12013723795) (lf 100064618414134) (lf 12013723795) (lf 12013723795)) (node (lf 16174686383) (lf 8633895976193365557292) (lf 16174686383) (lf 16174686383)) (node (lf 122060489244826) (lf 5460866824533992112136) (lf 122060489244826) (lf 122060489244826)) (node (lf 3195139) (lf 7231862349700968775702) (lf 3195139) (lf 3195139))) (node (node (lf 2214846491) (lf 128657491050503) (lf 2214846491) (lf 2214846491)) (node (lf 9076653869361651925158) (lf 1035926877187407924) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 1892455) (lf 7231862342004387381256) (lf 1892455) (lf 1892455)) (node (lf 3522861) (lf 999900283084193824) (lf 3522861) (lf 3522861)))) (node (node (node (lf 2483101701) (lf 3359091) (lf 882809992917844030) (lf 2483101701)) (node (lf 30239724199971) (lf 125358956118040) (lf 30239724199971) (lf 30239724199971)) (node (lf 1613893) (lf 1035933474257174592) (lf 1613893) (lf 1613893)) (node (lf 69826438291535) (lf 8781343810401557757964) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1302673) (lf 125354795368459) (lf 1302673) (lf 1302673)) (node (lf 97318390292621) (lf 126454307012680) (lf 97318390292621) (lf 97318390292621)) (node (lf 7449731143) (lf 1053967664244621398) (lf 7449731143) (lf 7449731143)) (node (lf 1728691) (lf 7231844334202947633172) (lf 1728691) (lf 1728691))) (node (node (lf 810733704834072708) (lf 1144014369366392839) (lf 810733704834072708) (lf 810733704834072708)) (node (lf 3557187603) (lf 119858310856748) (lf 3557187603) (lf 3557187603)) (node (lf 140202699612319) (lf 6124985639985762959368) (lf 140202699612319) (lf 140202699612319)) (node (lf 3178765) (lf 7674638250666331865110) (lf 3178765) (lf 3178765))) (node (node (lf 14966579355) (lf 1053968763756265483) (lf 14966579355) (lf 14966579355)) (node (lf 12752076954) (lf 119858848006196) (lf 12752076954) (lf 12752076954)) (node (lf 135805324288199) (lf 7231916385199915925512) (lf 135805324288199) (lf 135805324288199)) (node (lf 3244351) (lf 7674593222366639472676) (lf 3244351) (lf 3244351)))) (node (node (node (lf 13221798021) (lf 3408255) (lf 936859785516154954) (lf 13221798021)) (node (lf 12416508069) (lf 131949449314328) (lf 12416508069) (lf 12416508069)) (node (lf 98531217821735768226848774) (lf 119859653312576) (lf 98531217821735768226848774) (lf 98531217821735768226848774)) (node (lf 131407411994831) (lf 7231889365801174908940) (lf 131407411994831) (lf 131407411994831))) (node (node (lf 3288473613) (lf 94562832187403) (lf 3288473613) (lf 3288473613)) (node (lf 7449485359) (lf 14631010424) (lf 7449485359) (lf 7449485359)) (node (lf 7583965257) (lf 1080989269525135460) (lf 7583965257) (lf 7583965257)) (node (lf 139654554501302) (lf 8781397857995132813332) (lf 139654554501302) (lf 139654554501302))) (node (node (lf 100066162565254) (lf 14630871112) (lf 100066162565254) (lf 100066162565254)) (node (lf 169328347742228) (lf 1026915281094344748) (lf 169328347742228) (lf 169328347742228)) (node (lf 7181492323) (lf 6493929528659879837704) (lf 7181492323) (lf 7181492323)) (node (lf 3227927) (lf 1044942875756363798) (lf 3227927) (lf 3227927))) (node (node (lf 10805813393) (lf 10469687320) (lf 10805813393) (lf 10805813393)) (node (lf 12953575583) (lf 1144013269855305780) (lf 12953575583) (lf 12953575583)) (node (lf 132506789404901) (lf 1044939576281907208) (lf 132506789404901) (lf 132506789404901)) (node (lf 3342663) (lf 8191291207615796346916) (lf 3342663) (lf 3342663)))) (node (node (node (lf 9740205143287027277830) (lf 10470088728) (lf 7674737355146901635140) (lf 9740205143287027277830)) (node (lf 15637815433) (lf 864790094971142196) (lf 15637815433) (lf 15637815433)) (node (lf 1663051) (lf 128649974693960) (lf 1663051) (lf 1663051)) (node (lf 1657386792661942320) (lf 127555697999884) (lf 1657386792661942320) (lf 1657386792661942320))) (node (node (lf 14027071633) (lf 98961818288139) (lf 14027071633) (lf 14027071633)) (node (lf 16040583343) (lf 139648446742648) (lf 16040583343) (lf 16040583343)) (node (lf 1728661) (lf 9371981942711529554020) (lf 1728661) (lf 1728661)) (node (lf 140204310388927) (lf 1044943975133790228) (lf 140204310388927) (lf 140204310388927))) (node (node (lf 10537361555) (lf 14630838358) (lf 10537361555) (lf 10537361555)) (node (lf 11437512780695877238806) (lf 8633895980591412068404) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 195719848542244) (lf 7453178234893030866952) (lf 195719848542244) (lf 195719848542244)) (node (lf 3309861) (lf 828752502127362080) (lf 3309861) (lf 3309861))) (node (node (lf 12013887651) (lf 819754091852234776) (lf 12013887651) (lf 12013887651)) (node (lf 175926223028256) (lf 100063611781174) (lf 175926223028256) (lf 175926223028256)) (node (lf 130307900334251) (lf 1044949471886704648) (lf 130307900334251) (lf 130307900334251)) (node (lf 3244383) (lf 8191237165519779430438) (lf 3244383) (lf 3244383)))))) (node (node (node (node (node (lf 286725) (lf 3375461) (lf 1044931881982099498) (lf 286725)) (node (lf 55528357404707) (lf 1026919677798285336) (lf 55528357404707) (lf 55528357404707)) (node (lf 141300197744825) (lf 1053942375477067830) (lf 141300197744825) (lf 141300197744825)) (node (lf 129207851638955) (lf 5682263784414951669772) (lf 129207851638955) (lf 129207851638955))) (node (node (lf 352267) (lf 98965375057944) (lf 8191291225207982391364) (lf 352267)) (node (lf 1044936279761125512) (lf 1035926880811532340) (lf 1044936279761125512) (lf 1044936279761125512)) (node (lf 129207314800843) (lf 126458467762248) (lf 129207314800843) (lf 129207314800843)) (node (lf 141303419363561) (lf 7674737324360576057356) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 1812111379) (lf 1053941275965161483) (lf 1812111379) (lf 1812111379)) (node (lf 35737416605713) (lf 8412526040109193527340) (lf 35737416605713) (lf 35737416605713)) (node (lf 52232641372183) (lf 9372026978707803340900) (lf 52232641372183) (lf 52232641372183)) (node (lf 1153061708849987774) (lf 1044957169273520148) (lf 1153061708849987774) (lf 1153061708849987774))) (node (node (lf 8043492070650799079562) (lf 131950455947350) (lf 8043492070650799079562) (lf 8043492070650799079562)) (node (lf 135802505339063) (lf 864790090273521716) (lf 135802505339063) (lf 135802505339063)) (node (lf 128108474425509) (lf 6493974564656153624584) (lf 128108474425509) (lf 128108474425509)) (node (lf 3309863) (lf 7674593220167616217120) (lf 3309863) (lf 3309863)))) (node (node (node (lf 1335431) (lf 3211631) (lf 936849889374634032) (lf 1335431)) (node (lf 11611185285) (lf 1080969471201902616) (lf 11611185285) (lf 11611185285)) (node (lf 97322144410151951708749891) (lf 1035927977907241014) (lf 97322144410151951708749891) (lf 97322144410151951708749891)) (node (lf 62129856929871) (lf 6272568601973985820684) (lf 62129856929871) (lf 62129856929871))) (node (node (lf 774704907278172292) (lf 94568469331979) (lf 1071984268622544976) (lf 774704907278172292)) (node (lf 1417261) (lf 105563585953856) (lf 1417261) (lf 1417261)) (node (lf 565261) (lf 1144042956669141064) (lf 565261) (lf 565261)) (node (lf 974947) (lf 8191029990041315360788) (lf 974947) (lf 974947))) (node (node (lf 1220629) (lf 119858982346806) (lf 1220629) (lf 1220629)) (node (lf 106114751766673) (lf 981890283426283564) (lf 106114751766673) (lf 106114751766673)) (node (lf 69825364418639) (lf 828739306377019400) (lf 69825364418639) (lf 69825364418639)) (node (lf 3449251) (lf 6272640665065582018582) (lf 3449251) (lf 3449251))) (node (node (lf 4228112411) (lf 14630715403) (lf 4228112411) (lf 4228112411)) (node (lf 106115288719541) (lf 119858847727668) (lf 106115288719541) (lf 106115288719541)) (node (lf 65427854647335) (lf 7231871349203642138632) (lf 65427854647335) (lf 65427854647335)) (node (lf 3309873) (lf 7674728328156437577760) (lf 3309873) (lf 3309873)))) (node (node (node (lf 2483200005) (lf 3408249) (lf 891820490707484740) (lf 2483200005)) (node (lf 10847144912193109417990) (lf 1035953265466703896) (lf 10847144912193109417990) (lf 10847144912193109417990)) (node (lf 15369543813) (lf 119859653034048) (lf 15369543813) (lf 15369543813)) (node (lf 110621361574202983892762670) (lf 828752500785184780) (lf 110621361574202983892762670) (lf 110621361574202983892762670))) (node (node (lf 1695883) (lf 131951865233419) (lf 1695883) (lf 1695883)) (node (lf 130304007577741) (lf 14631010390) (lf 130304007577741) (lf 130304007577741)) (node (lf 16040730831) (lf 1080990361923141718) (lf 16040730831) (lf 16040730831)) (node (lf 8121147479) (lf 6125057704176870785044) (lf 8121147479) (lf 8121147479))) (node (node (lf 47830836387863) (lf 119859652853771) (lf 47830836387863) (lf 47830836387863)) (node (lf 12148170899) (lf 94566053756972) (lf 12148170899) (lf 12148170899)) (node (lf 14966988961) (lf 7305577260705321746440) (lf 14966988961) (lf 14966988961)) (node (lf 3244303) (lf 909828289865531414) (lf 3244303) (lf 3244303))) (node (node (lf 35736342749209) (lf 1144040757645852683) (lf 35736342749209) (lf 35736342749209)) (node (lf 35738356211743) (lf 1026919679140855860) (lf 35738356211743) (lf 35738356211743)) (node (lf 127008828350631) (lf 855785093397463048) (lf 127008828350631) (lf 127008828350631)) (node (lf 3408193) (lf 855785095276511268) (lf 3408193) (lf 3408193)))) (node (node (node (lf 581639) (lf 9059893259) (lf 1071971072872398928) (lf 581639)) (node (lf 12416508041) (lf 864785696924631084) (lf 12416508041) (lf 12416508041)) (node (lf 126457193447558) (lf 1026926276210622528) (lf 126457193447558) (lf 126457193447558)) (node (lf 140203773452463) (lf 828759097855049740) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 3288604689) (lf 119858311290924) (lf 3288604689) (lf 3288604689)) (node (lf 7449468967) (lf 125354795532388) (lf 7449468967) (lf 7449468967)) (node (lf 16174948497) (lf 126458467909734) (lf 16174948497) (lf 16174948497)) (node (lf 2105581) (lf 891813891221798932) (lf 2105581) (lf 2105581))) (node (node (lf 18143619751945) (lf 126450682888203) (lf 18143619751945) (lf 18143619751945)) (node (lf 101167217918116) (lf 9371981911925203976236) (lf 101167217918116) (lf 101167217918116)) (node (lf 15369789635) (lf 7453160220494521352200) (lf 15369789635) (lf 15369789635)) (node (lf 3162395) (lf 8781541974282720559126) (lf 3162395) (lf 3162395))) (node (node (lf 2617548835) (lf 10469965848) (lf 2617548835) (lf 2617548835)) (node (lf 12819292335) (lf 8486367065097252634678) (lf 12819292335) (lf 12819292335)) (node (lf 1925227) (lf 8191237149027105013768) (lf 1925227) (lf 1925227)) (node (lf 3342667) (lf 1044931881713664038) (lf 3342667) (lf 3342667))))) (node (node (node (node (lf 548875) (lf 3506533) (lf 936849888971980842) (lf 548875)) (node (lf 55528357404677) (lf 98964099989528) (lf 55528357404677) (lf 55528357404677)) (node (lf 141300197630113) (lf 1026940574022533174) (lf 141300197630113) (lf 141300197630113)) (node (lf 1062978719843958954) (lf 6272559594774731063308) (lf 1062978719843958954) (lf 1062978719843958954))) (node (node (lf 1400971) (lf 9328721944) (lf 1071984267817238596) (lf 1400971)) (node (lf 10994466657705893576714) (lf 1144013271868620852) (lf 10994466657705893576714) (lf 10994466657705893576714)) (node (lf 1053962173398212746) (lf 139652607492168) (lf 1053962173398212746) (lf 1053962173398212746)) (node (lf 132507057856721) (lf 8781559983183671934988) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 3422740499) (lf 98965107179572) (lf 3422740499) (lf 3422740499)) (node (lf 11215908654132681342992) (lf 9371756731943835041836) (lf 11215908654132681342992) (lf 11215908654132681342992)) (node (lf 12618104419007622332438) (lf 9371999958209550696550) (lf 12618104419007622332438) (lf 12618104419007622332438)) (node (lf 2105599) (lf 7231844335302459260950) (lf 2105599) (lf 2105599))) (node (node (lf 88521223348365) (lf 139647037456470) (lf 88521223348365) (lf 88521223348365)) (node (lf 105015642841255) (lf 8633941016587685855284) (lf 105015642841255) (lf 105015642841255)) (node (lf 128108474179749) (lf 7674566185375712411656) (lf 128108474179749) (lf 128108474179749)) (node (lf 3244331) (lf 7305703374689027883040) (lf 3244331) (lf 3244331)))) (node (node (node (lf 1597579) (lf 3342703) (lf 7305793455477668479024) (lf 1597579)) (node (lf 15369281669) (lf 126450682888216) (lf 15369281669) (lf 15369281669)) (node (lf 15235326147) (lf 9371999931821271629878) (lf 15235326147) (lf 15235326147)) (node (lf 69826572574799) (lf 7453160222693544607756) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 385031) (lf 105563585773579) (lf 385031) (lf 385031)) (node (lf 26941055082509) (lf 1053947876390813760) (lf 26941055082509) (lf 26941055082509)) (node (lf 5436465223) (lf 125358956118102) (lf 5436465223) (lf 5436465223)) (node (lf 679987) (lf 7010456383720266088468) (lf 679987) (lf 679987))) (node (node (lf 1243022085866012676) (lf 1035927976698888199) (lf 1243022085866012676) (lf 1243022085866012676)) (node (lf 16174817457) (lf 119858310742060) (lf 16174817457) (lf 16174817457)) (node (lf 12913288357382309134366) (lf 7674476113383164837896) (lf 12913288357382309134366) (lf 12913288357382309134366)) (node (lf 3383707) (lf 1044926383081701398) (lf 3383707) (lf 3383707))) (node (node (lf 6375858207) (lf 1053967664244621323) (lf 6375858207) (lf 6375858207)) (node (lf 105565532897460) (lf 1080962874132316212) (lf 105565532897460) (lf 105565532897460)) (node (lf 13208400242012120989734) (lf 6494019600652427411464) (lf 13208400242012120989734) (lf 13208400242012120989734)) (node (lf 3473717) (lf 7674737335355692335136) (lf 3473717) (lf 3473717)))) (node (node (node (lf 11074084997) (lf 3506553) (lf 127556503666756) (lf 11074084997)) (node (lf 15503515811) (lf 1144039658134208536) (lf 15503515811) (lf 15503515811)) (node (lf 56629748359235) (lf 1080969471202082880) (lf 56629748359235) (lf 56629748359235)) (node (lf 132507192090799) (lf 8781388846397831544844) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 1433759) (lf 10470121592) (lf 1433759) (lf 1433759)) (node (lf 1062946280693907596) (lf 131951865233494) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 14966972615) (lf 128650914381910) (lf 14966972615) (lf 14966972615)) (node (lf 8523800631) (lf 7453223277486374420500) (lf 8523800631) (lf 8523800631))) (node (node (lf 84022336846697872777953286) (lf 1053947873035026443) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 1466531) (lf 1053962171115716652) (lf 1466531) (lf 1466531)) (node (lf 2105505) (lf 1044916486537379848) (lf 2105505) (lf 2105505)) (node (lf 3178773) (lf 1071957876451164182) (lf 3178773) (lf 3178773))) (node (node (lf 1297071879269629968) (lf 131949449314315) (lf 1297071879269629968) (lf 1297071879269629968)) (node (lf 69823216672815) (lf 1035926878395613236) (lf 69823216672815) (lf 69823216672815)) (node (lf 135805189808295) (lf 936849886690279432) (lf 135805189808295) (lf 135805189808295)) (node (lf 3547567) (lf 936849888569327652) (lf 3547567) (lf 3547567)))) (node (node (node (lf 1630343) (lf 9060286475) (lf 7674728344649111994430) (lf 1630343)) (node (lf 11879620745) (lf 1026915283510263852) (lf 11879620745) (lf 11879620745)) (node (lf 40136939708425) (lf 9371981922920320254016) (lf 40136939708425) (lf 40136939708425)) (node (lf 9372026984762365821102) (lf 7674638245168773726220) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 10805715085) (lf 94567329103916) (lf 10805715085) (lf 10805715085)) (node (lf 12819243183) (lf 126454307160166) (lf 12819243183) (lf 12819243183)) (node (lf 5839151123) (lf 1144042962843320426) (lf 5839151123) (lf 5839151123)) (node (lf 1720444884563640414) (lf 7674701299961603538964) (lf 1720444884563640414) (lf 1720444884563640414))) (node (node (lf 1269787) (lf 131948912115719) (lf 1269787) (lf 1269787)) (node (lf 1499191) (lf 1144008871808794668) (lf 1499191) (lf 1499191)) (node (lf 15504007331) (lf 8781325793804024987656) (lf 15504007331) (lf 15504007331)) (node (lf 3326235) (lf 8781587010278994346006) (lf 3326235) (lf 3326235))) (node (node (lf 6644097059) (lf 119858310512664) (lf 6644097059) (lf 6644097059)) (node (lf 17114325151) (lf 9371810780636921724982) (lf 17114325151) (lf 17114325151)) (node (lf 1630363545428901930) (lf 7674737322161552801800) (lf 1630363545428901930) (lf 1630363545428901930)) (node (lf 3244369) (lf 909828290939273254) (lf 3244369) (lf 3244369))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3424615) (lf 7674728333653995716650) (lf 77978150488493595035746308)) (node (lf 10773348927599370608644) (lf 1026920777309929496) (lf 10773348927599370608644) (lf 10773348927599370608644)) (node (lf 1153027620231053472) (lf 1144034164334379062) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 15906726061) (lf 7231790286609372577804) (lf 15906726061) (lf 15906726061))) (node (node (lf 9887652990688889487364) (lf 126452897726488) (lf 8191291226307494019142) (lf 9887652990688889487364)) (node (lf 11745468587) (lf 119858982518838) (lf 11745468587) (lf 11745468587)) (node (lf 663627) (lf 125352379449416) (lf 663627) (lf 663627)) (node (lf 132506789224625) (lf 5682272796012252938260) (lf 132506789224625) (lf 132506789224625))) (node (node (lf 12013707411) (lf 1144013269854748683) (lf 12013707411) (lf 12013707411)) (node (lf 106114751783085) (lf 981884785868062764) (lf 106114751783085) (lf 106114751783085)) (node (lf 122610245001371) (lf 9372026982006338224234) (lf 122610245001371) (lf 122610245001371)) (node (lf 2105537) (lf 6272631657866327261206) (lf 2105537) (lf 2105537))) (node (node (lf 86321998758028) (lf 125358956118027) (lf 86321998758028) (lf 86321998758028)) (node (lf 135802505322647) (lf 98961818452020) (lf 135802505322647) (lf 135802505322647)) (node (lf 1044961022799544484) (lf 6272631650169745866760) (lf 1044961022799544484) (lf 1044961022799544484)) (node (lf 3391789) (lf 891813892027105312) (lf 3391789) (lf 3391789)))) (node (node (node (lf 7158066364012550996100) (lf 3457393) (lf 1044943977012838448) (lf 7158066364012550996100)) (node (lf 125906229436549) (lf 139646433034264) (lf 125906229436549) (lf 125906229436549)) (node (lf 14161633475) (lf 105558888218688) (lf 14161633475) (lf 14161633475)) (node (lf 61030076833839) (lf 6272586616372495335436) (lf 61030076833839) (lf 61030076833839))) (node (node (lf 81605370723245044590002182) (lf 10470121558) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (node (lf 1351104630041640972) (lf 10469687368) (lf 1351104630041640972) (lf 1351104630041640972)) (node (lf 6375989323) (lf 14630715478) (lf 6375989323) (lf 6375989323)) (node (lf 2023603) (lf 1044919785877618708) (lf 2023603) (lf 2023603))) (node (node (lf 10537312389) (lf 1053942377691824182) (lf 10537312389) (lf 10537312389)) (node (lf 1466419) (lf 1080958476085690412) (lf 1466419) (lf 1466419)) (node (lf 17114587343) (lf 5682263782215928414216) (lf 17114587343) (lf 17114587343)) (node (lf 3260681) (lf 828759098526138390) (lf 3260681) (lf 3260681))) (node (node (lf 14966595743) (lf 125352379449355) (lf 14966595743) (lf 14966595743)) (node (lf 12013887643) (lf 1035947773143072820) (lf 12013887643) (lf 12013887643)) (node (lf 135805726957799) (lf 1044928581165465608) (lf 135805726957799) (lf 135805726957799)) (node (lf 3408183) (lf 1044949473497317408) (lf 3408183) (lf 3408183)))) (node (node (node (lf 13221601413) (lf 3416479) (lf 999907981276201030) (lf 13221601413)) (node (lf 127005875364007) (lf 1144040757645852696) (lf 127005875364007) (lf 127005875364007)) (node (lf 56630687948871) (lf 1035947773948379200) (lf 56630687948871) (lf 56630687948871)) (node (lf 140203907735759) (lf 1044926382410612748) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 1187857) (lf 864785690750451723) (lf 1187857) (lf 1187857)) (node (lf 3288719403) (lf 126458468204646) (lf 3288719403) (lf 3288719403)) (node (lf 1712209) (lf 139646433427542) (lf 1712209) (lf 1712209)) (node (lf 17114783975) (lf 7305658332095684329492) (lf 17114783975) (lf 17114783975))) (node (node (lf 819742003734659206) (lf 9060401224) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 169328347856932) (lf 8486529189186280128556) (lf 169328347856932) (lf 169328347856932)) (node (lf 7181475939) (lf 6051207670890045292552) (lf 7181475939) (lf 7181475939)) (node (lf 3293461) (lf 7453367393773962166294) (lf 3293461) (lf 3293461))) (node (node (lf 10805829789) (lf 98966515908632) (lf 10805829789) (lf 10805829789)) (node (lf 11732696719070564040734) (lf 9371999930721760002100) (lf 11732696719070564040734) (lf 11732696719070564040734)) (node (lf 9076843046387410583718) (lf 7231979435594699227144) (lf 9076843046387410583718) (lf 9076843046387410583718)) (node (lf 3227975) (lf 7674728330355460833316) (lf 3227975) (lf 3227975)))) (node (node (node (lf 9739988966106397196292) (lf 131950455947275) (lf 1044949475510583358) (lf 9739988966106397196292)) (node (lf 15637717129) (lf 94568469954604) (lf 15637717129) (lf 15637717129)) (node (lf 1477220814650114056) (lf 1080969471739166784) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 62129856716849) (lf 891813890684928012) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 11879456905) (lf 98965106786356) (lf 11879456905) (lf 11879456905)) (node (lf 16040452267) (lf 1144042958682570858) (lf 16040452267) (lf 16040452267)) (node (lf 14698569923) (lf 8634112179761805312100) (lf 14698569923) (lf 14698569923)) (node (lf 141304358953151) (lf 8191237155624174780436) (lf 141304358953151) (lf 141304358953151))) (node (node (lf 87421711769747) (lf 9329115208) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437260579116744491030) (lf 981884786404933684) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1876069) (lf 828747002958528520) (lf 1876069) (lf 1876069)) (node (lf 3277089) (lf 7674611231267590848538) (lf 3277089) (lf 3277089))) (node (node (lf 12013838499) (lf 1080958476085461016) (lf 12013838499) (lf 12013838499)) (node (lf 1581121) (lf 1035927976699035702) (lf 1581121) (lf 1581121)) (node (lf 131407546245323) (lf 7674755336560062316552) (lf 131407546245323) (lf 131407546245323)) (node (lf 3490135) (lf 1071957877524906022) (lf 3490135) (lf 3490135))))) (node (node (node (node (lf 1335429) (lf 3441003) (lf 1044946175633473578) (lf 1335429)) (node (lf 99517413499043) (lf 105557948629016) (lf 99517413499043) (lf 99517413499043)) (node (lf 5570601027) (lf 1026920778652483638) (lf 5570601027) (lf 5570601027)) (node (lf 1080994218402152620) (lf 8191020978444014092300) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 6346382602072256233604) (lf 9060679704) (lf 1071984267951456326) (lf 6346382602072256233604)) (node (lf 11745452195) (lf 1080963976596946998) (lf 11745452195) (lf 11745452195)) (node (lf 614413) (lf 126451891093576) (lf 614413) (lf 614413)) (node (lf 8892402629997261095088) (lf 828744804740546580) (lf 8892402629997261095088) (lf 8892402629997261095088))) (node (node (lf 14161207443) (lf 100060390408203) (lf 14161207443) (lf 14161207443)) (node (lf 132504104607919) (lf 8855256905078282829868) (lf 132504104607919) (lf 132504104607919)) (node (lf 122060489179290) (lf 5903588682303826657288) (lf 122060489179290) (lf 122060489179290)) (node (lf 3227907) (lf 7305649325995941199894) (lf 3227907) (lf 3227907))) (node (node (lf 2214846487) (lf 131956025982983) (lf 2214846487) (lf 2214846487)) (node (lf 9076653869361651925142) (lf 1053941275965325364) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 61029808365639) (lf 7305649318299359805448) (lf 61029808365639) (lf 61029808365639)) (node (lf 3178801) (lf 127555698163744) (lf 3178801) (lf 3178801)))) (node (node (node (lf 4630585349) (lf 3391859) (lf 891817192172601406) (lf 4630585349)) (node (lf 56628540137507) (lf 128657491050520) (lf 56628540137507) (lf 56628540137507)) (node (lf 55530236715075) (lf 1053947873035092032) (lf 55530236715075) (lf 55530236715075)) (node (lf 69826438291503) (lf 7674566187574735667212) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1433745) (lf 126454307012619) (lf 1433745) (lf 1433745)) (node (lf 130304007577771) (lf 128653330301000) (lf 130304007577771) (lf 130304007577771)) (node (lf 7449862223) (lf 1080989262411497558) (lf 7449862223) (lf 7449862223)) (node (lf 135255098540210) (lf 7305631310497920057364) (lf 135255098540210) (lf 135255098540210))) (node (node (lf 1237015) (lf 1144014369366392843) (lf 1237015) (lf 1237015)) (node (lf 3691405347) (lf 1026915279752052780) (lf 3691405347) (lf 3691405347)) (node (lf 1144036915530023070) (lf 6493920521460625080328) (lf 1144036915530023070) (lf 1144036915530023070)) (node (lf 3195149) (lf 1044931880639922198) (lf 3195149) (lf 3195149))) (node (node (lf 12819095703) (lf 1080990363466727526) (lf 12819095703) (lf 12819095703)) (node (lf 11946770586) (lf 1144034164200161332) (lf 11946770586) (lf 11946770586)) (node (lf 135805324288167) (lf 7305703361494888349704) (lf 135805324288167) (lf 135805324288167)) (node (lf 3277119) (lf 828755800930730020) (lf 3277119) (lf 3277119)))) (node (node (node (lf 1105927) (lf 3441023) (lf 127556906319946) (lf 1105927)) (node (lf 11208532105) (lf 1144046255204073496) (lf 11208532105) (lf 11208532105)) (node (lf 98531217821735768159698950) (lf 1144034165005467712) (lf 98531217821735768159698950) (lf 98531217821735768159698950)) (node (lf 131407411994799) (lf 7305676342096147333132) (lf 131407411994799) (lf 131407411994799))) (node (node (lf 5435957261) (lf 94567060389932) (lf 5435957261) (lf 5435957261)) (node (lf 3154468903) (lf 139652607737982) (lf 3154468903) (lf 3154468903)) (node (lf 5436416017) (lf 125358956281956) (lf 5436416017) (lf 5436416017)) (node (lf 25233924214) (lf 6494019607249497178132) (lf 25233924214) (lf 25233924214))) (node (node (lf 819742003734659206) (lf 125353386082376) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 101716973740197) (lf 9371972904725949218860) (lf 101716973740197) (lf 101716973740197)) (node (lf 6913024067) (lf 828744803935240200) (lf 6913024067) (lf 6913024067)) (node (lf 3277079) (lf 8781532967083465801750) (lf 3277079) (lf 3277079))) (node (node (lf 12953329821) (lf 125354795368472) (lf 12953329821) (lf 12953329821)) (node (lf 17114341567) (lf 864791188845625398) (lf 17114341567) (lf 17114341567)) (node (lf 15638257893) (lf 8781505937789120135176) (lf 15638257893) (lf 15638257893)) (node (lf 3424585) (lf 1071984265669754916) (lf 3424585) (lf 3424585)))) (node (node (node (lf 79174032212100) (lf 10470121496) (lf 8191246189211708604484) (lf 79174032212100)) (node (lf 15637880969) (lf 98966516072500) (lf 15637880969) (lf 15637880969)) (node (lf 7181262915) (lf 131948912230472) (lf 7181262915) (lf 7181262915)) (node (lf 202317723467824) (lf 1071957875780075532) (lf 202317723467824) (lf 202317723467824))) (node (node (lf 14027202705) (lf 119858847449099) (lf 14027202705) (lf 14027202705)) (node (lf 8781505959783715651750) (lf 6715425585324827770924) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 14161584277) (lf 8855491123045232099428) (lf 14161584277) (lf 14161584277)) (node (lf 140204310257855) (lf 8781541973183208931348) (lf 140204310257855) (lf 140204310257855))) (node (node (lf 120407060603027) (lf 125351037157387) (lf 120407060603027) (lf 120407060603027)) (node (lf 11437512784544503480342) (lf 8855256909476329340980) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 1603336999258325028) (lf 7674539163777948139528) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3162407) (lf 7674584212968361459744) (lf 3162407) (lf 3162407))) (node (node (lf 15235113123) (lf 864790088797028376) (lf 15235113123) (lf 15235113123)) (node (lf 1441187619047604256) (lf 1144014369366540342) (lf 1441187619047604256) (lf 1441187619047604256)) (node (lf 130307900137643) (lf 8781587002582412951560) (lf 130307900137643) (lf 130307900137643)) (node (lf 3277151) (lf 7674737338654227218470) (lf 3277151) (lf 3277151)))))) (node (node (node (node (node (lf 548869) (lf 3391845) (lf 882806693443436586) (lf 548869)) (node (lf 55528894275619) (lf 1035926877187244056) (lf 55528894275619) (lf 55528894275619)) (node (lf 106115691323553) (lf 1080963973643943990) (lf 106115691323553) (lf 106115691323553)) (node (lf 1071986469458690250) (lf 5903624713299868942348) (lf 1071986469458690250) (lf 1071986469458690250))) (node (node (lf 614411) (lf 105562176487448) (lf 1044949475913236548) (lf 614411)) (node (lf 1044936280432230536) (lf 1053941279321047092) (lf 1044936280432230536) (lf 1044936280432230536)) (node (lf 129207314768067) (lf 128657491050568) (lf 129207314768067) (lf 129207314768067)) (node (lf 132507192074449) (lf 1044943974596919308) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 3422724115) (lf 1080962874132037639) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446957) (lf 8486313016404165951532) (lf 62126769446957) (lf 62126769446957)) (node (lf 65426780905495) (lf 1144039658134372452) (lf 65426780905495) (lf 65426780905495)) (node (lf 1153061708313116862) (lf 1071984264596013076) (lf 1153061708313116862) (lf 1153061708313116862))) (node (node (lf 88521223397525) (lf 131948912230411) (lf 88521223397525) (lf 88521223397525)) (node (lf 101717107859607) (lf 981890283963154484) (lf 101717107859607) (lf 101717107859607)) (node (lf 125909316706469) (lf 828750301493461000) (lf 125909316706469) (lf 125909316706469)) (node (lf 3326247) (lf 1044926383752790048) (lf 3326247) (lf 3326247)))) (node (node (node (lf 1597575) (lf 3244399) (lf 127555698294832) (lf 1597575)) (node (lf 15369347237) (lf 105561169854488) (lf 15369347237) (lf 15369347237)) (node (lf 13356277955) (lf 9371981917422762115126) (lf 13356277955) (lf 13356277955)) (node (lf 62129856929839) (lf 6493929530858903093260) (lf 62129856929839) (lf 62129856929839))) (node (node (lf 253969) (lf 98966515908619) (lf 253969) (lf 253969)) (node (lf 26941055131685) (lf 119859653607488) (lf 26941055131685) (lf 26941055131685)) (node (lf 1495239061718728716) (lf 131949449314376) (lf 1495239061718728716) (lf 1495239061718728716)) (node (lf 974899) (lf 1044917586854330388) (lf 974899) (lf 974899))) (node (node (lf 29138736029715) (lf 1026920777309929479) (lf 29138736029715) (lf 29138736029715)) (node (lf 132504104607917) (lf 8855301941074556616748) (lf 132504104607917) (lf 132504104607917)) (node (lf 69825364418591) (lf 7231754255613330292744) (lf 69825364418591) (lf 69825364418591)) (node (lf 3482023) (lf 828753600967917590) (lf 3482023) (lf 3482023))) (node (node (lf 6375596059) (lf 14630871160) (lf 6375596059) (lf 6375596059)) (node (lf 12416639157) (lf 1026919677798563892) (lf 12416639157) (lf 12416639157)) (node (lf 13208400242012121219142) (lf 7305658325498614562824) (lf 13208400242012121219142) (lf 13208400242012121219142)) (node (lf 3375413) (lf 8191237162221244547104) (lf 3375413) (lf 3375413)))) (node (node (node (lf 4630814725) (lf 3424633) (lf 909834889216999492) (lf 4630814725)) (node (lf 88859811120685952352403462) (lf 1053967664244621336) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 125357547602052) (lf 1026926274868330560) (lf 125357547602052) (lf 125357547602052)) (node (lf 132507192090855) (lf 7453223273088327909388) (lf 132507192090855) (lf 132507192090855))) (node (node (lf 1302663) (lf 10469965831) (lf 1302663) (lf 1302663)) (node (lf 130303739076749) (lf 125354795368534) (lf 130303739076749) (lf 130303739076749)) (node (lf 13893198023) (lf 126451891093590) (lf 13893198023) (lf 13893198023)) (node (lf 8121147447) (lf 6272631656766815633428) (lf 8121147447) (lf 8121147447))) (node (node (lf 47832447000599) (lf 119859653468224) (lf 47832447000599) (lf 47832447000599)) (node (lf 1499315) (lf 1144008871808516140) (lf 1499315) (lf 1499315)) (node (lf 17248805025) (lf 7453151213295266594824) (lf 17248805025) (lf 17248805025)) (node (lf 3260687) (lf 936849887629803542) (lf 3260687) (lf 3260687))) (node (node (lf 35736342700049) (lf 1080992560946429963) (lf 35736342700049) (lf 35736342700049)) (node (lf 69823350956087) (lf 9371972909123995729972) (lf 69823350956087) (lf 69823350956087)) (node (lf 135805726941383) (lf 882806691161735176) (lf 135805726941383) (lf 135805726941383)) (node (lf 3440961) (lf 882806693040783396) (lf 3440961) (lf 3440961)))) (node (node (node (lf 1122439) (lf 98965106622475) (lf 127558248497246) (lf 1122439)) (node (lf 15637880999) (lf 94568469561388) (lf 15637880999) (lf 15637880999)) (node (lf 126457663250566) (lf 9371972915721065496640) (lf 126457663250566) (lf 126457663250566)) (node (lf 9372026984762366017742) (lf 7010555458514021908492) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 5436088337) (lf 1026915279751708683) (lf 5436088337) (lf 5436088337)) (node (lf 7449600047) (lf 1144039660147687524) (lf 7449600047) (lf 7449600047)) (node (lf 131955422773392) (lf 1144040763820064870) (lf 131955422773392) (lf 131955422773392)) (node (lf 2097388) (lf 936849887495585812) (lf 2097388) (lf 2097388))) (node (node (lf 1261025489527685140) (lf 126453166161992) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 101167217918100) (lf 1053936878858616876) (lf 101167217918100) (lf 101167217918100)) (node (lf 15369789603) (lf 7674521149379438624776) (lf 15369789603) (lf 15369789603)) (node (lf 3195163) (lf 7674755344256643710998) (lf 3195163) (lf 3195163))) (node (node (lf 2885984291) (lf 139648446742552) (lf 2885984291) (lf 2885984291)) (node (lf 12819292319) (lf 8633941017687197483062) (lf 12819292319) (lf 12819292319)) (node (lf 61030076604459) (lf 1044942874816839688) (lf 61030076604459) (lf 61030076604459)) (node (lf 3375437) (lf 855785095410728998) (lf 3375437) (lf 3375437))))) (node (node (node (node (lf 286739) (lf 3539301) (lf 127555698245674) (lf 286739)) (node (lf 55528894275589) (lf 1144013269854748696) (lf 55528894275589) (lf 55528894275589)) (node (lf 869299194036617376) (lf 1053962171786805302) (lf 869299194036617376) (lf 869299194036617376)) (node (lf 1071985919098699946) (lf 6493920523659648335884) (lf 1071985919098699946) (lf 1071985919098699946))) (node (node (lf 1663115) (lf 9060401176) (lf 7674755370644922777670) (lf 1663115)) (node (lf 90068884478223274941366282) (lf 864791194482769974) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 1053962173196812426) (lf 1035953265466703944) (lf 1053962173196812426) (lf 1053962173196812426)) (node (lf 132507057856689) (lf 1044949472155140108) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 5570224147) (lf 98964099989515) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 7084369473998944649260) (lf 11216124826914795126800) (lf 11216124826914795126800)) (node (lf 12618104422856248573974) (lf 1080990362460094566) (lf 12618104422856248573974) (lf 12618104422856248573974)) (node (lf 17249067201) (lf 7305631311597431685142) (lf 17249067201) (lf 17249067201))) (node (node (lf 720662262378037388) (lf 139646433148939) (lf 720662262378037388) (lf 720662262378037388)) (node (lf 105015642841239) (lf 8855301945472603127860) (lf 105015642841239) (lf 105015642841239)) (node (lf 130307497435301) (lf 8191075019440519381000) (lf 130307497435301) (lf 130307497435301)) (node (lf 3260715) (lf 7674638256163890004000) (lf 3260715) (lf 3260715)))) (node (node (node (lf 1335443) (lf 3375473) (lf 7674728336952530599984) (lf 1335443)) (node (lf 99517413499013) (lf 128649974579224) (lf 99517413499013) (lf 99517413499013)) (node (lf 13624729795) (lf 1080963974181027894) (lf 13624729795) (lf 13624729795)) (node (lf 69826572574767) (lf 7674521151578461880332) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 385055) (lf 10470088776) (lf 385055) (lf 385055)) (node (lf 11068262641749675245580) (lf 1080969474155085888) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 6376005711) (lf 126458467762262) (lf 6376005711) (lf 6376005711)) (node (lf 1666396739890462770) (lf 7305604288900155785236) (lf 1666396739890462770) (lf 1666396739890462770))) (node (node (lf 10537312403) (lf 1053942375476805639) (lf 10537312403) (lf 10537312403)) (node (lf 16174686353) (lf 1026915279751938092) (lf 16174686353) (lf 16174686353)) (node (lf 14967070927) (lf 1044912088490803208) (lf 14967070927) (lf 14967070927)) (node (lf 3178761) (lf 8781397859094644441110) (lf 3178761) (lf 3178761))) (node (node (lf 10805829787) (lf 1080989262411497479) (lf 10805829787) (lf 10805829787)) (node (lf 12819259563) (lf 98964100268084) (lf 12819259563) (lf 12819259563)) (node (lf 131407277777123) (lf 7231889363602151653384) (lf 131407277777123) (lf 131407277777123)) (node (lf 3506485) (lf 1044943975939096608) (lf 3506485) (lf 3506485)))) (node (node (node (lf 13221568645) (lf 3539321) (lf 1071964475802632260) (lf 13221568645)) (node (lf 12282355879) (lf 1053968763756265496) (lf 12282355879) (lf 12282355879)) (node (lf 47834058006599) (lf 105561170034752) (lf 47834058006599) (lf 47834058006599)) (node (lf 140203907735783) (lf 6272640659568023879692) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 1695903) (lf 139648446816382) (lf 1695903) (lf 1695903)) (node (lf 1062944631225090188) (lf 10469965910) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 16040714439) (lf 1144042956669141078) (lf 16040714439) (lf 16040714439)) (node (lf 7986798679) (lf 7674584206371291693076) (lf 7986798679) (lf 7986798679))) (node (node (lf 84023517438318590189256710) (lf 1080969471201902603) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 1466515) (lf 1080983768879988780) (lf 1466515) (lf 1466515)) (node (lf 140752388227232) (lf 8781316786604770230280) (lf 140752388227232) (lf 140752388227232)) (node (lf 3195157) (lf 7231979443291280621590) (lf 3195157) (lf 3195157))) (node (node (lf 10625612834976808763408) (lf 1144046255808168048) (lf 10625612834976808763408) (lf 10625612834976808763408)) (node (lf 69823216672799) (lf 9371981916323250487348) (lf 69823216672799) (lf 69823216672799)) (node (lf 9076870068535266394310) (lf 999900281473581064) (lf 9076870068535266394310) (lf 9076870068535266394310)) (node (lf 3490115) (lf 127555698196516) (lf 3490115) (lf 3490115)))) (node (node (node (lf 1122313) (lf 9060401163) (lf 1044942878440718398) (lf 1122313)) (node (lf 15637815461) (lf 1035922482765021228) (lf 15637815461) (lf 15637815461)) (node (lf 44535120453641) (lf 8855491103254022799424) (lf 44535120453641) (lf 44535120453641)) (node (lf 9372026984762097385646) (lf 1044931879968833548) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 11879456909) (lf 1144008871808172043) (lf 11879456909) (lf 11879456909)) (node (lf 16040468655) (lf 1144040759659315302) (lf 16040468655) (lf 16040468655)) (node (lf 1794259) (lf 131956026048624) (lf 1794259) (lf 1794259)) (node (lf 1720444884563640382) (lf 8191210134026410508308) (lf 1720444884563640382) (lf 1720444884563640382))) (node (node (lf 1270031589404983306) (lf 131950455947336) (lf 1270031589404983306) (lf 1270031589404983306)) (node (lf 30239992635415) (lf 7084369478396991160372) (lf 30239992635415) (lf 30239992635415)) (node (lf 15772442819) (lf 5903651732698609958920) (lf 15772442819) (lf 15772442819)) (node (lf 3178785) (lf 1071984264730230806) (lf 3178785) (lf 3178785))) (node (node (lf 6644129827) (lf 1026915279751708696) (lf 6644129827) (lf 6644129827)) (node (lf 140200551833775) (lf 100061330079798) (lf 140200551833775) (lf 140200551833775)) (node (lf 1630361895557480490) (lf 8191246156226359771144) (lf 1630361895557480490) (lf 1630361895557480490)) (node (lf 3342673) (lf 936849888703545382) (lf 3342673) (lf 3342673))))) (node (node (node (node (lf 1106053) (lf 3457383) (lf 1044942877098541098) (lf 1106053)) (node (lf 11611185315) (lf 1053942375476805656) (lf 11611185315) (lf 11611185315)) (node (lf 1153027619828400288) (lf 8486529194683838267446) (lf 1153027619828400288) (lf 1153027619828400288)) (node (lf 16175177957) (lf 7305577262904345001996) (lf 16175177957) (lf 16175177957))) (node (node (lf 86321394720901) (lf 128651921014808) (lf 1044949476047454278) (lf 86321394720901)) (node (lf 11611234467) (lf 1026920781068402742) (lf 11611234467) (lf 11611234467)) (node (lf 5436432397) (lf 1144039658134208584) (lf 5436432397) (lf 5436432397)) (node (lf 141303419117745) (lf 6051207677487115059220) (lf 141303419117745) (lf 141303419117745))) (node (node (lf 14161191059) (lf 864791188308672523) (lf 14161191059) (lf 14161191059)) (node (lf 132503030849709) (lf 8412535047308448284716) (lf 132503030849709) (lf 132503030849709)) (node (lf 120410684874907) (lf 1144042956669255786) (lf 120410684874907) (lf 120410684874907)) (node (lf 3162371) (lf 6493992586751244533782) (lf 3162371) (lf 3162371))) (node (node (lf 87971467526284) (lf 125358956437604) (lf 87971467526284) (lf 87971467526284)) (node (lf 135801968320663) (lf 119858847612980) (lf 135801968320663) (lf 135801968320663)) (node (lf 1062975421309026468) (lf 6493992579054663139336) (lf 1062975421309026468) (lf 1062975421309026468)) (node (lf 3440941) (lf 909828290536620064) (lf 3440941) (lf 3440941)))) (node (node (node (lf 872488965) (lf 3482023) (lf 8191291214212866113584) (lf 872488965)) (node (lf 8412526040113556504708) (lf 125351037157400) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 15235375299) (lf 119859652919360) (lf 15235375299) (lf 15235375299)) (node (lf 69826438324303) (lf 7305604284502109274124) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 1187979) (lf 14631010443) (lf 1187979) (lf 1187979)) (node (lf 1351106279510409228) (lf 14631010376) (lf 1351106279510409228) (lf 1351106279510409228)) (node (lf 7449731147) (lf 139652607492182) (lf 7449731147) (lf 7449731147)) (node (lf 1859795) (lf 6493974571253223391252) (lf 1859795) (lf 1859795))) (node (node (lf 12147990677) (lf 1080963973643681803) (lf 12147990677) (lf 12147990677)) (node (lf 3691421747) (lf 94566053642284) (lf 3691421747) (lf 3691421747)) (node (lf 17114587295) (lf 5903624711100845686792) (lf 17114587295) (lf 17114587295)) (node (lf 3293449) (lf 7231916392896497319958) (lf 3293449) (lf 3293449))) (node (node (lf 10671579287) (lf 125353654681700) (lf 10671579287) (lf 10671579287)) (node (lf 12752142506) (lf 1053962171652587572) (lf 12752142506) (lf 12752142506)) (node (lf 131407277777095) (lf 828759097586614280) (lf 131407277777095) (lf 131407277777095)) (node (lf 3424567) (lf 8781587015776552484896) (lf 3424567) (lf 3424567)))) (node (node (node (lf 11074183301) (lf 3359103) (lf 127556637884486) (lf 11074183301)) (node (lf 8486322024707295297670) (lf 1080992560946429976) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 98530627489893313900199942) (lf 1053962172457893952) (lf 98530627489893313900199942) (lf 98530627489893313900199942)) (node (lf 140203907735727) (lf 6494019602851450667020) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 1140957193) (lf 94562832187399) (lf 1140957193) (lf 1140957193)) (node (lf 3288719399) (lf 128657491460202) (lf 3288719399) (lf 3288719399)) (node (lf 7583965263) (lf 1035953273251348580) (lf 7583965263) (lf 7583965263)) (node (lf 17114783927) (lf 7674593213570546450452) (lf 17114783927) (lf 17114783927))) (node (node (lf 86871553228934) (lf 9328836680) (lf 86871553228934) (lf 86871553228934)) (node (lf 169328347856916) (lf 8634103141776224976940) (lf 169328347856916) (lf 169328347856916)) (node (lf 6778806339) (lf 6124994647185017716744) (lf 6778806339) (lf 6778806339)) (node (lf 3162391) (lf 7674728322658879438870) (lf 3162391) (lf 3162391))) (node (node (lf 12953329823) (lf 105563585773592) (lf 12953329823) (lf 12953329823)) (node (lf 12953575607) (lf 1080962874669400116) (lf 12953575607) (lf 12953575607)) (node (lf 9076870068535266164902) (lf 7305766411889671651336) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3260743) (lf 7674737337554715590692) (lf 3260743) (lf 3260743)))) (node (node (node (lf 79791760533807327459983364) (lf 9060679691) (lf 1071984267414585406) (lf 79791760533807327459983364)) (node (lf 12416589961) (lf 1144008873822109740) (lf 12416589961) (lf 12416589961)) (node (lf 1477224663142154248) (lf 125351037157448) (lf 1477224663142154248) (lf 1477224663142154248)) (node (lf 202317723713616) (lf 909828289194442764) (lf 202317723713616) (lf 202317723713616))) (node (node (lf 14026940553) (lf 98960878764043) (lf 14026940553) (lf 14026940553)) (node (lf 12819226791) (lf 131951865299056) (lf 12819226791) (lf 12819226791)) (node (lf 14698569875) (lf 8855473108646722584676) (lf 14698569875) (lf 14698569875)) (node (lf 141304358887615) (lf 7674737328758622568468) (lf 141304358887615) (lf 141304358887615))) (node (node (lf 10671595675) (lf 139647037456456) (lf 10671595675) (lf 10671595675)) (node (lf 11437512784544503578662) (lf 8412535051706494795828) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 55531981545509) (lf 7010456377123196321800) (lf 55531981545509) (lf 55531981545509)) (node (lf 3326241) (lf 891813891624452122) (lf 3326241) (lf 3326241))) (node (node (lf 15235063971) (lf 94566053412888) (lf 15235063971) (lf 15235063971)) (node (lf 35738356162593) (lf 1053942375476953142) (lf 35738356162593) (lf 35738356162593)) (node (lf 131407546245291) (lf 1044946173351772168) (lf 131407546245291) (lf 131407546245291)) (node (lf 3162463) (lf 7305793449980110340134) (lf 3162463) (lf 3162463))))) (node (node (node (node (lf 1597573) (lf 3457387) (lf 882806693846089776) (lf 1597573)) (node (lf 125905692565667) (lf 1026926274868150296) (lf 125905692565667) (lf 125905692565667)) (node (lf 5033746499) (lf 9371972910223507357750) (lf 5033746499) (lf 5033746499)) (node (lf 1957999) (lf 1044916486805815308) (lf 1957999) (lf 1957999))) (node (node (lf 702640716170477700) (lf 9329115160) (lf 8191291228506517274698) (lf 702640716170477700)) (node (lf 15772016811) (lf 100066028093494) (lf 15772016811) (lf 15772016811)) (node (lf 663621) (lf 1144040757645852744) (lf 663621) (lf 663621)) (node (lf 9445818464107209818288) (lf 7010438369321756573716) (lf 9445818464107209818288) (lf 9445818464107209818288))) (node (node (lf 12013756563) (lf 100064886849590) (lf 12013756563) (lf 12013756563)) (node (lf 12953460909) (lf 819749698234925100) (lf 12953460909) (lf 12953460909)) (node (lf 120410617757850) (lf 6051162634893771505672) (lf 120410617757850) (lf 120410617757850)) (node (lf 3293443) (lf 7674584207470803320854) (lf 3293443) (lf 3293443))) (node (node (lf 4228128799) (lf 131956025982987) (lf 4228128799) (lf 4228128799)) (node (lf 9076626847213796245654) (lf 1080962874132201524) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 61029808365607) (lf 7674584199774221926408) (lf 61029808365607) (lf 61029808365607)) (node (lf 3211569) (lf 1071957877122252832) (lf 3211569) (lf 3211569)))) (node (node (node (lf 1409392645) (lf 3506547) (lf 909831590682116158) (lf 1409392645)) (node (lf 56628540203047) (lf 131956025983000) (lf 56628540203047) (lf 56628540203047)) (node (lf 6778560579) (lf 1080969471201968192) (lf 6778560579) (lf 6778560579)) (node (lf 110621361578709332567834670) (lf 6125057699778824273932) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 1695889) (lf 126454307315814) (lf 1695889) (lf 1695889)) (node (lf 95119232770189) (lf 131951865233480) (lf 95119232770189) (lf 95119232770189)) (node (lf 14027448523) (lf 125352379449430) (lf 14027448523) (lf 14027448523)) (node (lf 2023543) (lf 7674566191972782178324) (lf 2023543) (lf 2023543))) (node (node (lf 30238247673875) (lf 105562176553024) (lf 30238247673875) (lf 30238247673875)) (node (lf 12282405043) (lf 1035922479141011500) (lf 12282405043) (lf 12282405043)) (node (lf 1827025) (lf 828743704423596040) (lf 1827025) (lf 1827025)) (node (lf 3293453) (lf 855785094336987158) (lf 3293453) (lf 3293453))) (node (node (lf 14966579351) (lf 1080990361923141643) (lf 14966579351) (lf 14966579351)) (node (lf 104465551409306) (lf 8486529193584326639668) (lf 104465551409306) (lf 104465551409306)) (node (lf 128108608413863) (lf 7674638242969750470664) (lf 128108608413863) (lf 128108608413863)) (node (lf 3309887) (lf 1044928583044513828) (lf 3309887) (lf 3309887)))) (node (node (node (lf 73735) (lf 3473791) (lf 1071967774337515594) (lf 73735)) (node (lf 15637733541) (lf 139646433427480) (lf 15637733541) (lf 15637733541)) (node (lf 127007486173379) (lf 8486529200181396406336) (lf 127007486173379) (lf 127007486173379)) (node (lf 140203773485263) (lf 7453250294686092181516) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 2214731785) (lf 94563771711499) (lf 2214731785) (lf 2214731785)) (node (lf 4228243499) (lf 1035953269090599012) (lf 4228243499) (lf 4228243499)) (node (lf 7583965201) (lf 1144039664308437092) (lf 7583965201) (lf 7583965201)) (node (lf 25233924214) (lf 1044928581970771988) (lf 25233924214) (lf 25233924214))) (node (node (lf 18143619768341) (lf 125351037042699) (lf 18143619768341) (lf 18143619768341)) (node (lf 101716973740181) (lf 8634112148975479734316) (lf 101716973740181) (lf 101716973740181)) (node (lf 7181459523) (lf 7010438362724686807048) (lf 7181459523) (lf 7181459523)) (node (lf 3293463) (lf 7674737329858134196246) (lf 3293463) (lf 3293463))) (node (node (lf 12953329809) (lf 126454307012632) (lf 12953329809) (lf 12953329809)) (node (lf 140200686117047) (lf 864791189785149494) (lf 140200686117047) (lf 140200686117047)) (node (lf 16175145191) (lf 7305793433487435923464) (lf 16175145191) (lf 16175145191)) (node (lf 3457353) (lf 828755801064947750) (lf 3457353) (lf 3457353)))) (node (node (node (lf 1138699) (lf 94567060045848) (lf 1044943978355015748) (lf 1138699)) (node (lf 828759099600830600) (lf 98966516187188) (lf 828759099600830600) (lf 828759099600830600)) (node (lf 12175328513094792527882) (lf 8053768264) (lf 12175328513094792527882) (lf 12175328513094792527882)) (node (lf 132507192107241) (lf 1044939576550342668) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 7674638256168252833928) (lf 119858848161844) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 1450033) (lf 810742495758942252) (lf 1450033) (lf 1450033)) (node (lf 1613973) (lf 1053967665184194660) (lf 1613973) (lf 1613973)) (node (lf 140203773386943) (lf 8191291198819703324692) (lf 140203773386943) (lf 140203773386943))) (node (node (lf 14698127515) (lf 126452897726550) (lf 14698127515) (lf 14698127515)) (node (lf 105015777091763) (lf 819754096281436212) (lf 105015777091763) (lf 105015777091763)) (node (lf 1603336999258325028) (lf 8191047997842755108872) (lf 1603336999258325028) (lf 1603336999258325028)) (node (lf 3211559) (lf 828753601639006240) (lf 3211559) (lf 3211559))) (node (node (lf 8338730055520019054755) (lf 98960878764056) (lf 8338730055520019054755) (lf 8338730055520019054755)) (node (lf 175926222913568) (lf 119858981945398) (lf 175926222913568) (lf 175926222913568)) (node (lf 131407411962059) (lf 1044957168468213768) (lf 131407411962059) (lf 131407411962059)) (node (lf 3318163) (lf 1044943976341749798) (lf 3318163) (lf 3318163)))))))
set_option maxRecDepth 524288 in
private def p39997 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23c24440a581120292245c08f0915123e047848e84af01ac12b42a3811a0a8a0adc06902b50576034815c81470224051415980d205620abc06902ad04860458120830b022c0c2446580da1192233c06d08cd435e21790d6a3e3013c86950ab80d642aa04fc18d013d47be38686e68e9f1cc4429874f025507260e4807482df020c082816ea3db15bc01a51eb856a47a63d68799906e1e628f3c051228945ce0709172a2af0b6407283f706191e4608d83be8e7f0a3c3c887ff0e7e02523c4c78905251e2e8ab878aa3cb01240759144813f0224076809ea32f163422343d5a32e0f52234c06d08d11eee3ad87baa3c719248f0c70b0e0d1efe3ff87be9e8b3fb41b88f44a3bf18a467047e58f821f923b2c8510ec9477604080db055a010404a51db8206057c0a651d9811606ec8e850c7809e431a88fc2f50ce102d605a8675223d475e15680db2245090e03182428e8f1d1c05a51d5809203ac8a451d381fa130406951d181fa473e26180d2a39b0c6406951cb8636034a3a9c8290ea547260788196a38f02148bc51c58fa21cba390c05f010e1c848d751c38bbe139a3e9c7670fa5470603585bf08cd46fe33984e6a34f107c8d3514fa29e02d2892c2dd224946f607e9150a3731f4c3f1c8530fc5454604682e901a51d0602f80b50e8221443978079000a4682194c32901a51f5605a9151029d1d1605a87410e8a2144420872f0faa46e422b4491811e12428ddc06b05d6034a8dac1a5010646d28dcc00700f1123604784c9091946de1fb8aa28f0b0dc43c251b5821646ce1b89178a35f12ac02f841f235d46c602f91af88de11623a5c74b016946b637583d4a35702d43a088510e5e01e28d4c05f02c6053a8d3c5e708fd46963a080b4a23f447c18851a3865a10528d0d1270485465e8cb80b4a33f04dc280483d90aa20f4357519980be46628cec7330f41466e06f807b80be01ea8ccc03b00e9456e0b180df05ae1e1289bc05f22391e1602f915b0ffe1e14120800f000a44da8adc05f0e6e1d7c8ad514fa29e09128cbc7470f7b20a43de513d802a02d489e871aa32b1ffc3c8519380d206fc0ab5191822205523edc7c10fb51d0e3a180b4a27f02d489f816ea19f02d427090cf0e81463e1778698a31b46241ff41c9a2f60722146c0850519462e3c887ff0e7d462642387c6a27344e40e648479092211a3a4c749016921863fa880310c1438e0af83568f131e24871830ca30f09641cd5185a2260d528c1c1dd082946063d887cd109e42ca41ac0ed1069215e42c8857222d45fe26280d2813b03ac04e415580d206f41c18154a2fb21443c4478190821e028bdc7730e672104399517380c645ca8bcc061016a45440a85177a2261b7a8bac04b21a545ce01c80748e7b214c39e5121a2420c3a050c089014145c685b8804a2bf021403181e922be0a3c8b7c77f22db214c3c5514fa29e1e028b5c1dd082d45a60448053014303c4050516780c6457a8b2c08f0919027604480490139452e5378a8504162b7a3bec62315dd1c8e04784bf09191c863ed80b50e461d2a38cc77d0f0a1c64390872f0fb2452a8b1c7450169452e8a58078a2c321043ea515f83d2090a8aec41f0a0a11728adc075000605328acc095061a1cf48abc8530f3d45560479153897e034a8a6d14d01691d6e420875aa2a31d6c8a7c8410e8945363a390dd02991e9639087a4a297001c22c51498112028241ac089031a20d23abc8510ead451e030803b01be058c88ec075016a4474397476b90521daa8a2c089013d44ce899877ca287068c0a6514190a21df23b3c8530ecd1f4642887d0a27f1d9c89ec8530e8544ee3b781caa27302d488e876e8ebb1d744148782a26f053403a91358eae44ce428872ea2631dc4897c8530e9d44b63908784a25707742a7512990b6206e42a881aa24f1e1405a87210e9144960f48240a2470c34890c0b5223f1e7488ec8510e8120d6028809c8e4f1c9c41a511b899a14f285cc6c121711ee6385864f0e051cae39587b88e5b1cb442b51198d861b7288bc6c10de144563708357222721143d4c8550f511c9642387250f8e0fe2396c72d10861b82888c2ff07f1443e36784510a11443619f8366a21704941ab51098d821b82883c6cd0de144163e187b390b21eca881c85710b21e9a880c33706ad43fe0a383788ec314d487c47298e521d8287ec7250f6e0de23f8c8590fe143ee1dc83bb069a0a8a3d5c8490f5543e6198831d01a543de0fe82f5054543d618581c707fd43ce17882a2a1e31bb433b885710b220ba877c6cd078e0dda876c3b9077a43ae04681f305e60a8a874c361022a04ea873c3ab06c943963be90e390a21e72870c70f0dcd11860368460a1bf1f5c86ec8290eb916c62d885bb0d79436e1a08364a1b30314065803483eb07d40fb86bca1af01b42638460a1ab134406950d381e601f6033807c8fef21443fb50d181f20cca867c8510fd5433636a85e2a1970bbc33750c98e2a1b9a862c08f08524312231c06d084e118a863c06701ee01f2862c4bf0911430e2608460a18308d41108034a17f1b7c2bd90bd908a201e42a8806a1771b042ec861f21731b7c3778843216f216442b50b58d8a1b82090c121030942ce36386e0a16313c42798034a15f1b843538354a15b0c1c33e50ab83f20bc412b50a9860e0ac2853c45108e5) (ReplayFast.packedGroup 6 0xdf607d80ed1c350dd61ba86a706f93a267468e91096e3a2297bc2a705194bce15492f2a5eb0b5416b8e4e9d1b12ac74652f3812a462c146522b834648aa978c08d05e6034a977c10302163812976c71b0e611f5603087d4a5d7016c01a52e98e1a1c02973c56b25cb1b6435e52e3817e02f437f866c8f170b54186878b05194b8616a81e7054e0a3a96fc1b702320572946c4c725194b762f592db87820a2c1db52d9876248a296bc2c501de452296ac1910a86146a969c3d725a30d1c1db52cf8aa615ea966c5a92597200440252c9863e105a963c22306c94b1631186eea5870bcc1f949c18a5e122a45ec8bd13814b0630886e6a51b10bc23449c58af226fe404881c9357185c35147e7a4f61f9c25349998f620d5245ed28d138a22f44229108917b22f4388881b13561b9a4b2c341077922f64df88bd0fd2021c04089990a0210ec25384db12c926662778998a57f13bc28052bd8102021494752bb86820da295cc17f03294ade389832d0d354ab6196840e93031c443734903866e0f1c1bc48bd917a26642778125251a2714360817f0a36148c4c090b5108a210c3d490b712064ab437852b585360ef2959c6230bd94ac62b18606a55f07742094903866a0d0448152ad87820ee23f3c8110fcd4aae389832d082d4aa642286e092070d5c48152a78ace159401a52a589de1462951c6b30a310ca604380850bd90c5e18b8328a5434a4c2a7529f8e0e4a7632b865501a64a4c272854ea537195c06952998d8a4a5e3709295a3120fea949c1db03aa034a948c13706d14a3e18382b2a51b266445e928b8a624a26277928782fe146a942c79b05694a0e1e083faa5030a6c304527f85360eda93ec1f3054549ee043808524e549e6423881ca4ef0c7c20852758dfa0ee24ddc4c309ca034a4d5c087010a185c30889ab137649ce2aa85eea4e3018c3ec9161225a49be8b1800b048549b604480ed01a549ae2138460a38b01548a24e6788b2471403c4ddd85b60b9c7334db99bba36e41738dc2a4d306d407d91cea1bf0184282883b21be0542933c5690c0d499616c83f724c71d243df83d09bbb0b6c16c8ddca4c300f4236845924bf471403b525d898a19aa92dc5130241487604a921d0395496635e81f5006a159411b525783520dc40a65255884e485290cc6132431494e06884e6a3db01548a4509f8ae247b2848d091095e12e48475091a13e12b484845c18b82171c35e525189de147a927c6830665493618f9148a4970bb41995249886610c435e5247810a0b7c89f5133a266090a7a2cf45207d103620686e6a48b1954380524383ca4664920d133048148fe19f83649d1b12c4746523d8e5e48ee2578802a473109c861523780d206f4069523580a24522882d10507f144ee3ab913aa467158c2c852318c92182a914d22907e51a5e34b86910dcd48be06b803700e948b61709162a457042c0b95229868e0ef2913c619059d48961ed80d2a3a30bb40e091d0a1ab070486a52238cde19b4910c5690c19192e32580d2a43f00c4230521d8e7a1dc2901c4d12405435617d90d4a437133423352198ac6183290bc6110c1945ee8bd81caa42b133423052038dfe480a909c3550f521f141fc52118d2603b427346938d261a34373520f8a3e14f2906c2c70dcd482e20286e6a41300cc22352078a0a0542902c8032275480e17d866ea40300bc11b51ffa32a0a4a39fc0e105aa021415480370e7d47f60ca81e0a3f707d411b51f98e6601e28fbc4cf08c5476e2c68286a3af1534373474fa2e600e43a751d3837a46d6088815ca3631bfc17d83f28feb03b48a446af8fea1aba8d4c73300e9469e2138446a28f0144052478985520b540429147000a1e228d2c6150599468604282a703ce1e22215c42d08561af28afc1a71005457602982c722911bde17d86f707e5456e3d987a6a2b30b5c8a7c0db00820ab48a343a182c6450a04fc051013d0e661cc86b507411e2616a8788a28f02048ac48598102475a42ac0632341214e031914e8e4312cc390471980ca1c62428c19d228d212625784e09083021c8d3483f85c646d241dc4b522b920de0ce91da905b01b48e9482b833a46a2414c19d22b5208e25691b0903f0b748af407980be01e203ac05f00e901de02f80768483018c1204291810a0a42147c085051d05ce041817288b3019422c40958102025222bc06508ad1176032845c88b7019422d4171810605c2123c063048d0916031824482a301840a8414f80c2053a0a6c06102990a4e042829288ff021c23f4815909220523eec8490fb91ede42487b69013212440447e990aa1fa23cac8550f291c76420871c8ea321043a8480390a2469238bc8510e2d1f3642888228f971f343e547b18f9a1ec23cdc7cd0f351d8e3e68762884b200c21247f590061fd23f0c8030fc1206641b881e902f20dc40b47df906e1f7a405c83710151c7e42c871e9023216440c480190b220423e0c7c110591ffe3e088008fdf1f043f747fd8ffe20aa3bdc7ff0ef51f3e41487fc8eeb20a43ba471b90a61c6a3bcc8530ef11abe41f86ae8e3f20ec35744258f9e109200ac71f00291c7638e80148e371c6c00a47178e2e00528fac0df0393017c0e4512580c644928a1c10b00c2450a8f9c19b02dd470626091c0a1ef023487b50f3811a43ca874c05721d1430e03690c28913)) (q (ReplayFast.packedGroup 6 0x1ea488041ed83da01b40338d451a6e3bdc77c80691d42150c75ecebd02c63bb60368efb27ea009c00b844709b6178444c4d3780da07b429f8ef883db07b42378d371e0214fc7824d3783da11b423780691a6e14fc2a18ebf01be4f440358ed700d23a8c4478865113a11442818507089e1b7442185a51a820b941718f031dda42e4a194ec18d26139a69bc0691dfe3a9477a854b1d8226ce06580b9004e005c27384470bb62252211d135105507b60338d4b00ce01ac69d80691a6634fc06585431a6e067429f8d4927ea500c256846b01ce108c22885030a0e07b44d98d41010e020c6a38d351a7314549d449b380ce01ac69d82d704f234f20f6c06700d634ec0f281ed0b4a34e440288430b1a15f436e89b29a83067442a45a583da07ac38f442380ce01ac69d80691a66017443789890842108c171837122c645e48b08011021a043c22e85a50b425112211c0671a82353a210c5a305ca458c8b0845d0022108c210917906e60dbca22c6dd0e3e210a6a0cd4121721bfc4c6544389fe371aa20c06b00ce13fc6d2543f8dc650f623c943b8fc22132a1cc2d700ba1d0c3a493bf0e3644b42d285a1021a043c120871f027e210c36e889ca86f0b8c3c254358e261b9aa19c6ff1141175e3d4835a8ba7175c35885d2a8633d040b18f92a85f41342369056a85b414ca15c46d209150a635686a70a11509e0b18fa2a84b01b40348f0f02c23af2a11d38d0dc5508636086eca83f01ac03680671b4e0b941718df30dfe375aa0ec5e304f209cc2cd8dbb1b36506e0f293bea833009c00b8617088d4f3e36a93cea82f0f74381540b8196009ca05532783464c9aa0ac7a906a9504e2a98578a823201ca07c20b0b0150362c48446a8171844245540985ca0b5c6e986891b6d501e9f88dc8a80b019c6e8540380ce3532733c013000a399aa00c06900ce35aa9ffcf6302c63eba9fec0671b214fee30b8590a7f311c47a953f780ce371a9fac06d27ea11bc2388ef2a7eb01b40338d4508d6350a9f2c06900ce4f929f9c4470a0104fe0a1813f22794fc6237847120894fbe2378dfea7db186c373423fa3321cbc11f8802a4270cdc9095261883649829f5d3530af14fa631490f0a7cb4f8c9f28d3f00d2019c9f3c15f1ab94f9603493e300ce361a9f1d3e302c6059474e53e39d72058478553e1848e1d740a853df9ace057c6a453dd82c23d1a760c16102c63b029edc3c7220e4f661fc87cb10c54f5e0bf8190a7ab1ea41ab53d386e23e829e8c16302ca3a8a9e7c06d00d6193c2eb53cd87ba10529e5c06b00d20fa41a383a2a79325540a3891aa78f01b403480671e8637240b18f94912b22544448451111d4f1630d8598a78701b403593c18ac217523ebc7350fae11bc22b800700ed4efe16b8854a77b1c6412153bb8d6e1aec0ff53b9868e0ee29dbc1b702ad4ed60f293b385ca090a9d8c04901d601f29d7c4cf08d14eb62b4860ea48b1c2c92253ab817e02f437f8670a75310a424453a78dae1c0a9d2c04105c2079c155871d0f1a0a3a8d6c1ad05ce46b2979c2d525e54e8e0d1810b02a14e8603081ab0e914e7e21b86bca73b02e405b842900b200d2350c2dd048d1a7634e86e50d41207e2d180870bce07a442a8243103e1e1c18487c10c814e6e94a86e2a7331af49cbc4cb0bfe10dc24553958e1a1b1436386bf180e32cc29883e90e094e4e1d48412a723055c1d1538f80d2055c01480d2a71b21144038578a717193c9c4c6d50e014e1e3558358a70b15542bc533f8dae0f7c99f5383888215e29c0c6e523054dfe2f491290dd948d60c9923503214df631189c58aaa27142f4537b868a04c41b453798c42156c2f45377878e0fea9bac05501494886047808d244141668278dd308da41629b9cda31fd211b47f553719fbe3fb42f38ff4a6df2024419536d8aaa15ec4ccc999101d4dae044808d0c3608c4167536984460b22899d13300f14d9e3f8850a8f731b543dc536587821c0a9b1c49720914d8626d86769c5f023c045851c9c574d8471784931c554d8624b849b1ead22de9a088b6a6bf42dc37752318c2248c29aec6170dcd4d6e306860f0c2219ba9acc6470d354d5e36390bea6ab15ec9a9c80b0f594d4611382c8a69f0224046832726754d361d5813aa3030cdc8c08358a69702240458194a68b022404593448c8712dc32187fd0e914d262aa857aa68f023c04585310a394d160ee8192a6871b4c87f5341811e022c928533f8e1e1c122d7c5af0d794cf63938676a67718641665231811e023491853398d8e4ce287ed0fd10b94cde99b8378a6730de437093378e56213a8add15b06f14cd6044808b03254cce35286a90a114cc60fd81fd0d794cbe35e81fd07794cb604282d50e9146e6259841f08ba46e423f532b80c6079438b5329896e107c2d1845ca64f042c3ea5325810e12d4401532385c606b48b142bb81de0aec8a453218d921bba98fc0f9263b06cc069531b8a36431298cc0f9262f06d40695315899e119a989c69526231304273502b8812100c815530f8216068c030874322c645e438d878108a6091a986c847215d4c2e026807ca61318a4653485790ae210a983c555217d4c162c09303a17a1b7a980c5550afd4bfe97880d301160ef297ec4970926385297dc67925f31c9c425525fa52a42ca748c5530ab63062746d25f08ad) (q (ReplayFast.packedGroup 6 0x21bc4c4827304f237d47fc8fd5205e07946f44df5819602e4035805d09ce1a1c2a58f8108423eaa6a7c46f08da1d8c0368069285a3d046a781630a963e4a6a7c97f08de11b43b18047019602e4036806b00d250b47a08fe909ce353c34a901e9bd33b8422693be92ff11bc23680470ec601a48438f5b0a0a152c6fa8fa88ec7011c0348de909fe1d8c4bf846f1d4e3c04282854b111e058c761497f80ce13fc6a64763804e005c27f8447008e37a425c80cb017201ac034805d0ec611bc2f084e71d463b5c0d5850510de262444789850dc601cc425842126791d8e03384ff1bd2011c29180691a66141477f871112fe1d8c2a74eff819602e403384e7130a136c6a4487385ae168c43988549ddb01a403381a10356354a770c2d701c2017469d916300e24584a1c8ebd88ba003c11e91788817102c37347638386223c4c4816b0ec6213c3714de99bd2011c0368eb909fe3bdc03680671a8a01a47508ebd00da019c6a28efb1dc201a475081ab095e038c02e8eff22c61d2c3c087ff0a5201b477d80691d4201ac76a8027002e3bb48cb81471d9640560f282409dff02e403680170102020c70b8eaf1deb06248a24ee180d601b476a82d704f23b82773c6290b4d3b9631483c726413ae64e18e9d8a921b9a741d43b08e537a66f4804700da01a427f8ee51d3a1414741854b1d713a0e0348e9d00ce34fc6fac163111d37a6036806709fe34fc772846f1dcd378606480c70e2a1c341f94d4f897201740d5850510de34ee07082d710061f54397800300e925fe033806b1a7601b46a28027002e1a1c2238d4f0bb6168c4bf4db38d2e139a6d7c1e910a935069a98580939f0b748b349c3819602e4a0c84e693270b5c0ce805d06e20fdc120886b224d249642b91089243005c050881f8c321b9a2d2c6c7083b45dc88041ed930a250c18388dc808f019c2d280470a7e37fc085c0cb01723b02023c5a503da019c023810b1bf211ac27f8de4821707b42d280470a861504085846b00ce5104a21806900ce1b9c27f8de71ac236240ce80e7021f12b4033810f1b5e021416e841d1242507433f940b0d1e37a46f0881f1b75248606580b900ce009c00b861b2292122c693859f892e378220ec6110c265072087c0c900ce009408782a30c22184c2fe941d010e3782087c61b0c320b0ca0e80811a4d042e2a086e7008e169403381ed1b9a13fc6f1841b09f601a46b38543019602e402e8027002e043c20e813706c645146cf8d2d0102126c6fa8515091635f42f285f50bfa042c6fe93a51b6510760338023002e04ec20e8515031604360868df4883b032c05c80270a3e48d430a848a86e705fc9dc410f8b4a019c0f684ff1bc6019c0658027091237d405c80170882126c69691490c36264a086c49b1a59011e2d2806d00ce37b4023810d0b4a019c0368def00d2358c06580c70a7a22440a389131249011e4c4810d0b4a019c0368dc91bde150c6c580e703da01ac6d380691ac6032c063805d021e0db41b9836f06e21b746eb884510961f7c23a853d10de223ca0f86ff0dfa37cc258859f107a107449083631b3a011c0f2813e92430f741d6459f80da01ac2a8859f0bb225fa087c10f1242244e36b93ca821f032c063853c821b1694033806d1bde150c6c580e700d2358c0ce806b1b4e01742988ef5122626244c686c12212211442190b70de21bb41718371096245e48b1800f021a043c3c0883d0b3e091a489c0670b4a01b40348d6300d6369c6e48def0a86362c0ce80e71be214c46a08141028e244c464827904e636f46ce82d703ca09043bf817f0ece05cc6bc491380ce169403680691ac601ac6d381ed1bde150c6c5819d01ce14c46a084ff1bbe1b1436e88451096210c3d48817216e1fc499994290a1213ac033806d1be201ac6d38dc912260b5c13c8dbc9227019c03680691ac637bc29881ed13861bc44e790e31225273e09b88ce9387019c03680691ac6051c0a08def1dea14c4073819d03da017474183d500da019c6f884b109b2169c4e785df13853a0e033806d1bde3bd407386ed09623a0a77ac06d00ce021c0418deb0a2a35e2741c06700da01a46b1819d00d6369c6e4805d22c61d1c3b58e8306c6367402381e50e393a0e033806d00d2358c0ce8023002e04ec0b9817f1af1350602e8865113a223c45086c52212210c85b87f10de21bb428482e306e212c4276914c8b4b01b403580690b4a11c42368d41212a3ff47af85431f5a037c0b1819d113a223c36286dd108642dc4488531114250dc3784d4180da14fc2a4909b0dce21fe06580b90cf71a3427345a583da3bfc29f85430a8240c477a84ff111e1b9c44e86c510ca037c036806b00d221fc83d8f571ff211442278503210e1b7442588430e4e16946a082e505ae422433d867f113121fe362806d08de41fc36e88451086201c3f893330af2224c2c580c90172005c01286170c36184c44c914910fe0a8c26d8e83202a0aac7ea503180da13fc7d2cfa308de3e9277fceff206211bc27f907da10a152c7d3503180da40c277fc06d1dfe40c627f907c9dff037c77a806b00d213fc4478865113a422c7ac904b1ff6114422786c50a061b7442185a51a820b5c77cc27920613bd627f806d00d23bd4237907d1ea6150ca134ef59dea42147ab854302c63e9277ac53f0a963d640b18fa69a6f) (ReplayFast.packedGroup 6 0x57c0a7875b0ee6039c0e5497f810a07a438d47ff80ce01b40348d63020625fc0ee854b0a8637b46f7886f0ffe36f413c8df08fff019c03680691ac606ac257806b1b4e0324063805d05ae03a48bc874b06da0dc43ff8dd70a5a1ba41f9497f80d601b40338da700d2358c06380b90a8607846f784090806152c0d58dbd1bae37b416b80e906e212bc4379178912300fc095410b80ce01b40858ded008e01a46b181031b92032c01380171122051c0af81451b1615342a18def0dce264c30d8615088e122c4bf4993895e01ac03680671b4e032405c89931a4a0b5c17182e51b7a40ac9278df29a4b3494035806d00ce369c064805d004a1d1c8b1876b0f7a1e048928db1054617dc6f98173235a35e41d98dd69a4b03240368067004a02140438db11bd617f41514993817201b4033801701ba45246944891808e049444e86c50e7e224421d92be92ff377c2498dea8217042c03680671be123763b981ca8ec71adc280473f8dba50ec23a468f80da019c6c48d8d08d6362a087c46b1b51011e3478763008e01b4033873f11ba264c0878ddf1b1635142a58ded013e1284694410f80d2019c4bf8d431ac236240d5854b23ae378c04f8de71a4e0374087497f80ce34942a58d910a921b9c291897e9a4b106c23584b901960324033805d1b7636cc6c68dfb035614148eb809f1a5a09e46df8d250fb61ffc22e852d0b36168c3748dfd0cfe19ba692c08105ae036c3a5499391ba1a3c3b1806d00ce37246e38d87128711ac2a58dcc91bb1cfc3478763008e01b403381a111ba37246e384b91ba211ac20d8dcd1286264c4908d249327032c05c806700ba020406c874b2812139a4a1c06700da37240348d5d0a0a12e406580c90fb61ffc22e852d0b36168c3748ef31ba5237639f868f0ec6011c036806711ba35146f889430216019c0368d291bbe12846f6494380ce01b40348d630386148c490854f1bda1c5425780e704e609e46ce8dbd03ca0b5c4c98dd71bc20db41d382411dae1dfc3b3818b245635e2490c5491241237602389430a46070c372854f11ba1b94490c0cb0172248427348dd9d7a1a3c03388dd1a5d3af60238523038625fc4a1c0470ec61a3c37385491b6614144a14db380d2019c6b0898d88d6359a4a1c73f0dce1c443868715131a26244a186c10dc2212c3938db29b77019c9fa8d489b67261443780470972068402e84db111e19dc0e3842091bb036404087630d1e1cfc02381a10f0a12e403388dd1bce09cc13c8d9b1b76079402093bf089a50e246ec0d90102011c3b1868f0e7e06843c285050972019c02e841b0086237413582731b820b5c3a594390fb63af246ec46b019602e4035806711ba37ec6d9828291bb11ac3c28505019602e4033827911ba3b046df48dd883611ac06c8081097206840e1852301960324033805d05ae1d2c3ed87ff08ba14b42cd85a30dd225fc16888dd055a367c6d08ef38d0e19ba4bfc0cb01721b94760854e8f0b032c05c806900ce35842358d671d8235aa39fc68f0ec601b403580671b4e36942358da9021636aa347c0cb017201b4035897f0d1e11c439f8ffd1d823ffa39fc73f1d3a1e1276bc023002e04ea3c2c73f0d1e11c44bf80470a4601b403490531ebe425c0d582790f0a40ca43fc37110511e1616b80e100d201b47af80c9018e475c7d6854f02c620a438a870d0f0a0db41f990708e7f1a3c238897f00da3b5c779873f03d2079477f887f04e63f5a77fc0c900da005c012901b1fb20b041b182a30c2608da779c06d1dee21fc77d4ed78d1e11c43b180cb017201b4a16867b285d3a0639780748e7f1a3c01e847112fe011c03680690e7e3d8c84b81ab0a963ebc44bc0df110f058c438d17b00e920d63ba81ca8e7f011c06580b904f21cfc33d86e50a46153a39fc68f08e225fc036854b20661a3c238806912fe01b42a58f5f008e148c065802701c20b5c39f88350b361774121912d10e24e8425a84bd212242642fa848a90e31104438473f819202e40368017004a1a3430886190cfe502c39f48358196032405c806d004e005c01285e30c26186c273848b0cd61cfe1519149211e426480c873f1d091a3e4bf8763008e01b40358069208a3bcc7a98ff703563b5c83d80e3095e41fc4438fa30a9a1b9c44b8e8104f21a3c81682d7106a090412183710b3641ac2f184030c3607b2740c06d00d63a047fb4897808e1d8c4bf806d208a3bcc76b907b110e3e8c2a686e720fe12bc07180691ea606ac0358ff7112e051c13c902d05ae20d41208e8183ca09cc7e9483580da01ac7fb82d700ba1e048969163265a02048098e81058620d2347c06d00d63fdc06480b9002e009434786110c3219fca05902d05464524840907920263a040f4873f8bce1cfa44bc76312fe01b40238ed720f6221c7d1854d0dce41fc06480251dfe184430c867f2816225c151908120f2179c8094eff89b62262443c06d208a41fc83d80691ea6148c0e18163113a153c38a870d0e2209e444388a1113240b4770c67507ee42e276bc76312fe01b40348f530a963e8c0b184d508e637d63ef889d1bd3212c3714d4f84f240ba4bfc46f08da1d8c02380cb017201a44bf8d4f111e225428291c31ead353e3b1846d08de25fc06580b900d2353c7608f569a9f01cc4bf8d4f08de11b402384b90ec601ac0d5850502c6)))) (q (q (ReplayFast.packedGroup 6 0x212c42185d90e4e42dc30f86ed1142193c44c86770cf21354235810f1bca08ec2a18d8883db011c21d81ed0e9a057c44e943f0e9a037c023803910de057c44e88650876040c085805d111e225422585070dba211440380750bba1cbc44987170ab215e23a6c04703da233c464843b0e9a37d423c474d808e042c0a681ed10de233c46489b30e99233e0a6886f03da042c023854b04e6233c0b088650072040c0358543111e112c28290011fb64cac397917304f240da467c54b03da10ec085806708f21f7c42585431bf2141437189889193019c0b08eb91b1921be0f68047119221bc0b088ce91bb146c24848cf80ce37ec2a58d909193011c0af886f821601b40358027002e111c4478895113a141428385d32786187c36a88a10e5b1cb437641ed808e07b40af84db11321deea0c89808477057c16b88dc83db07b4085814d008e1dec2a6810b08de019c0138017088e21bc11d8d2e90df02e400b91490c36475a3bdc4ad08de02e40358067004e005c6c193fd1a3a09e46c280e905ae111c8a485750b1216341528d810dce01140f285410426363c3bd850510de4e82210c77f048507b608581ed004e005c22384210bc2177426d898508a226f2210c46f00ce125c6fb41ed8216037404084ad08de032c035806700ba009c0f693fd1b56150c9f781ab0a0a26242108e010916180c2948db50f9e0b743a341ed9a86042c0a68027019602442378067002e111c24485890b1a360446487150a821c4413c81ed1b1d2326085846f00ce01ac6c181e501ba011c01f8091010212b426a814d024a153c13c85230a2a14c46c2818f1ade0b5c46488cf22b24c3c1e3892483db0b446c2850503d92376073819d0206017446e81ca9b6f44b4121487184f221c26d8c515030935760ce80e50fa9250e1469195265923763b9876f0eb6200c227814e821f01ac033810f1b4920de0ce8103227621a477c908a8eab067406f810322e60b5c39787330eae45044158451089e49ba3a6c46d08de00e4081806d00d601747d28f851f6a1d5471e808101ae09cc7be81e50e9a466422592ec8eab1d541398f7c8eab01ac7c280390ea91d360f2808101ae4664397875722824cac0a7844d015e090a34ac70b0dcd05360238125029a4f94033810b00d21a546ae846f0a964f7234ac047029a058434a8067008e04940a693e50216250c9fb4695829a011c0b0812527ca350ca02423b804e005c22385890dcd0536033814d008e01a46ae81030d2a3734085846b1b8e08ec3ac912f280a009c00b84470b1a3664022812a847708ec0a680670216011c0348d5d020621a42a18dce8477053403386951b9a501408584ad008e01a46ae810300ba361c432819d01ce1d343ad8837029e112c902886500ce01a46ae810300d6368c02e82d7047636dc38e804504de36623a6c06700d235740ce88dc8d2b019c034814d1aba042c44785050a7e373a0a6c10b08de053406f869520c6152c7ce4695829a037c07080d7021611bc34a90251cca1d347c44695819602e46d8869509cd36c6036810b08de50b40a680d71cf2011c0348f47020601ac7f7803904de3f343aac1e50172009c00b8447229204ac2ba82a50eaa1dec109414d808e00e403a872f0eae042c237804700d205346d88f470206150c43490609b63152c0a6474f846e09fa0a6c74f008e01a4432872f0eae1cc4085846f007201ac02e8f991e8e3fbc41b819d0206053c225844f029a1c6a3a7c7350eea01a429f874f1e163d24443c1a103951d3e02388650e5e1d5c08581030e9e3e6c434c1ab0a0a053a3a7c04702061cbc3ab87310072042c035805d105620dc0ce844b0a0a113c38d8ff1029b08ec401410b80da042c3a7814d10d24fc42a5905290d3011c034806d029a3d0c08581610e9e00e42a5905301c63a040a6810b008e01a40368f4302c2040c3a7854b20a6038c2a19055035612bc434854d1b62408420388870dcd36c6036806b1fd6017416b8803010a020c80483b31eed21a6034806d1e8601ac7f5805d073240f4171837110d245323a6c0cb242105360a6804702161d3c2a5874d1a87009c00b940d23ad349615680949327100c95d83ac8e9b264c3a6816110ca150c0b0806d00d601747ff9097206a426c16b80e322e606ac91e474d80da01a47b1414d8e9e042c036814d0a9624820a6c10b008e1d3c2a58d2502c205340ee887a829b1d3c08580470a9634940b0889d020600e409286e310861fc409585010e9a13a435d888f0eae1b1428481ab029a0db4696c3ad04e60da2694c30707fd3496036806927f23d7a4c9d1d7081201b413c854b110e248683f8471212d221e06480b9004e005ca0c83330c36111a438c26b0b251d3e03688711f2a1d3c7c682791f5d1d3e0238871021601b40348f0f02060494a12806b0e9e3e0a438c047021600e4036806b00d205944438871015e06740cf8f291e7245cc3978731228244bc095800f020e090499c889c90e3042c023816501be00e443848878216037c023803900da01a449088871e852486085804701be00e4443806d00d209e47b14887833a221a44bc19d112d1ffe8d48772821701b4033804700d237246b1810302161ffc6c5815f033a053c3ad8773132637b469280d9124234a2692c06700da01a46b1819d02be072a4c9c06700da01a46b1819d0206) (q (ReplayFast.packedGroup 6 0x2172804c5612011406631490b8a0270f1c5bd50098bba173a800d1850dc53ffe265866c9ff7211c3714fdb90363f6641886769f9b1b2431486ec98df31bc3148c689f5b1eac1ad4c9b8c4618c464d4fa78c4618c45e545d78bae21127d2c3c112493e8e388854e9f370c94168485790ae1b827ccc4510b4d3e5688486dd0d8a2ec243ac87519413e4e85b8f769f1b17742c94f8b8c4642e27c4d2b30c463e0e40c885f0ddd3e0611985969efb211c8844f778c524c827bac1af01a53dce2f085929e93089c2cb4f3b808e23d279cd27922313cae36090be9e1f0bd434e4f0b808e22ba77fd27925653be677685d29de72f2c3188bd89ddb0bd43364ee78d821b1c5c04ee180b6465a76bc0d924393b060d292468743037c1d04d2581ca349275ec6c91dcd1f5e07187d69d73036c9794e8180c64c8a72dc1ab21bd1e2606d87888e43038c3904e3d8d720ee243cc4d510f1168630a85a091230414448497f80c625fa71bc1a702e538ce07e93129bf30bb498f4df5807e0252424c0e71091210625988409077019441d4db1837636c26f9c1b102ad37be08c93b69bdb0f1c8834deb838246c24c4c70f131137961a083b69bc3184c9584ddf8e164e2a697c1bb24b5347630090f692bf1e6c04080850c32184430b88a51a3a34bc6ef848b097e132c2638e611cba127c72d8de112be39026f0c05b088d377e69786190c221e6c30b88a51a3a020404284291cb6127c73086931cc534be30c86110f36185c4528d1d010602146ef84c922ca122c28a801f08523dcc050849f1ee934766c08dcf1a3a13248b2848b0a2a00cc21b842f1a5d229604080851182229441c88ba9bbf18643088dcf1bbe02fc05191491aa6007c2474ddf8c3218446e791650916354c00f80a49b9f350c6c091489b93014c11b4dbda2ca36ee24584ef1b1f10a4280495f810202147308d8f08de257a68ec083010207e46d980d10996131c151803303fa123c0bf851b1c6638ec71b86b31a3936ce8b2848b086a4a1a6c7cd211cb2360e13b827d0d39257e4af820b11b5360600e801f054603442454d6f8dca1c0438386b30766146a6abc5a3113135560bf851c9aa705fc6a7c51b0d760ef26a1c0bd017e0a8c019848a9a5f020c04081f9054602f417982f522920ee471d8e371c661ad468ec5a30bb222f24e1c6b5076d26f617f841493670c7c20a490584160ad247ec8fd11ce184c47448fd8c3618544d648f7824a0d6a453c8470dbd20e693d820b250a20823f3c34707351e6e47b883912121e6c043808109b6229c479830711a2186c30a8901120a11043f348a7914e1e6c17f938111fa0f7448a48fd8f360bfc4539381078223f44878985924a219e2919288907318444828617120249ec40e88090aaa15e422088f68f370204042883912121864308861711a22414480927b10421e6c159483990ce1b9403f80870102021441c8905130a22f44d985ed256649ec2f7861f122a24042a886d52712186c2ee85d10b9e1c0c12881f9099a0704069900501de398a4d9c81b106220843cd881d101220e44828081010a0acc468861b120215542bc849f0cf9261641c8905010e18844c2937890730204042861511a20acc30989010f2e1e6c42388091072243c33e849f0af21a9436e498987be4e9a4c2c81b106219e24bdc5630c26164a490c67d25f21b8a467d13500ed23261a083b8914303c4051489d89960bd4301866a9133399c9de46a183d21a8244ac70d0e09224e36786c50d963442447c6d908c921e6237892090ef21d464f8621194921d63148623193121ce36c85610b9d21be1de82b921d921ae2208c9890cb07941718240906f13bc28d47858ada00d2396c6c10e591d56810923920491d36389869e8d1f16dc9d741f983f243ca1d0c1a302c644ec1d041558232055233dc711103d19a60f882568ccf199c06886688b430a6c16545078aa64b3c31492cc889b1de43bf423b809e01f20f6d0c903c105363618553271a1b7a087c5532889042e2d193b2808f043c0858047029a11b42a48069019602e437389c30cf63d6a0a6c047021e042c74e89c30f09011e087810b004e005c0f6804728025034034810f00ce011c6b3814d0216500413c8d5b00d6355c1398d5503ca1b9c07484ad00ce01a40358d570a9a1c4438a870d0a82354c6b48eed0476166c9df887710d621d477088788477019c034806b1aae032c064866f10e635b2023c10b021e07b40348047024a11bc7b58d431e224f4406f810f021601a42378f6b029a227411d82791e7508ee432810f00d2042c237806b1e563dac0238039029a017416b91730e5e09cc8a08f1f03ca490c12186c7089a168436e8717108a0424083883c83db01a46d9846d08de3d5a087c10b00da07b4087846d08de08ec3478fa50a86141c83e468f829a042c087846d08de07b411d908700d63fe4023816100ba1d546a7423b8a96011c087816110ca042c23681ed029a01ac02e853f0476037c2838ffb0eaa20da283c047021e05840858505111d08ee035805d1f4e3e047d481ab0972141413c8d3b1f15043e023810b03da043c0af812500ce140427785070d1e150c3a6846b047637923a6c54300ce08ec6fc450780ce152c29f8d8f047714144bd410f913a21940f6810b008e0494036806b00ce223c44a85050a0e140436e86b30d6e) (ReplayFast.packedGroup 6 0x509aa63c5e1045a1662a62c3070e4947ae8f58354a9871b3496254c1866e1b1c1bb54bfa04639dc80580411d7152f63618bcea977168c9df546d818251b2444c047111100860458021293152e6a4883b6a96f00940ff829d01a5527ea4f9494a96b11842e954b3866a1b04a3554b1811600ac9ab54af8d821b1c3618c26a95b159c10d8596a95705ec87654a989925082a53c1471ed952962ad86210bd5528e36386c516e552862ea85cf04a219b2a4fc0c905455276209826b0829526e0d98190a9330ee41dd808d2921525e045808d07755256a488035292705ec9ab5481a8ce05eca33948102ee055aa48c34d069e00d2a47c6c70d8a2f7aa43c3bb0772023435a9486a91b0f74209548b860e0fe2a44c2e90545521e38783dd21f60eeca42c2f50e05520e21c8034a9030d1c1f486d728160e8aa3fc3b71a3a1af2a3ec12b2262072aa3dc70f07ba1c1234ac6170d295086214848aa643188ca1052dd8ab618c496e9320a8f31b6412985610bba1742885c4e90d5a442aa3bc33506a94f669ec86eea67b212c26d933ca8eb4bec88454738c5219daa38c5d50ba251be2678460a8db03340e090faa8d7049488a510ba2161402a34c09105650ff618387970f8e42a415b828b01220edc0cb83c103860ff2a33c34707d20ee2a32c28b28c70d1c1f483b6a8c310dc2c8544fa81e4dbc856541588a23af2a08c20b0d825042909c3070416484a889d11306b5504688490bf108a1aaca0a4d8f830e061228bc08f1b1e1c4440f92890a2e513c54394350c2e2b845388af315962af485a844128222112a2fccff16ce342c615820b26564d4c96753cb863609fa998c20b169540f610593ca8a2f023c28b8d8fa07a1c443918fa322ca123c06880cf006600c400f843508524cc46c78501030e1b9c30c82a326ae43ec91486b5248951762ad8cf8a8b7304c62d83c719e550be2b686bca81707e41db4db3868e36cc08983bca6af0ef41dc82f305454cc6389912b1b1d3ce60a3820b1e31257e3d488f691471ae41db4517a512228c54588a3289e50d430b928915ca155430c8a75041613bc28d818126622beca0591c308f62b04220857f159e203c4af87b115da145c9958a9e937f10ec280495f8d961554318930f08a2207440a85a69147513c277851b030250d499886172512228c541855514fa50bc54648a389de146c0c094352662185ca05895f0c32470c944847b137e145c79c86c126ae228c95453578e262a5c19b86e1108a1ea41aa8201065a177c9ab545988524fe602c8446a6af0cdc37089dd158e211442181470f521ecc99c837b06ae0f0411c8125082a0a0c8a5d1f10a013ce65738a7726ae2a824dfd28908f64fe479c855528b2082c8a58a67261e26fc9c154598aaa3caa79ccf3915bd4fe65738aef27f229daa2bc12522014d5e2aa820b26ad4cc61ee9330a8ab159c10d8592a89b185c2b085db0b21228e2aa84ef100e1ea440d944d24e617a4103820b041e0b844518a67051a1e349c2843b087a140438e812506760d5aa29c55b28055136277944ca7974f2c980544d900e1ea4980944d06b5514636c82530745513e277851b0302470c944944f091600cc013801f1b1d513e05f84bf03c23e8aa26c43b289704942805355a6aa0d6aa24c34707ca0edaa23c0e528355116277805b2887015c28051298c624c3c89493208e4b1c9436f544187e60edaa1fc347077d50e61e39212a8674c0c9c24f399e724c3aa17c441248d50b61058b1aa84f18c436486eca84b0cdca22528584a64a12a0fc033054550765908b47028e27e28bbc2a3076d36ce1a383bd22ee06126b7cd531b66132c6b75331a8161864372808f0e0e270c26586571a86034a28bc6d9011e4ac496985171b024cc48cb8034a8071144a01541983020fb428d86b30e09502693c85e8a7f3155410593f8a807500c37054059002210aa01c84b102e169a941c1c32505500610593fd8aa64fe636190bea7ef0cdc368871ea7eb0cbc35153e58ab618c47cc5111878244429eec32d08214f2e9a9835aa31f463c35153bd8bc21a8a9dbd3d920f14ece1a393af8db20e7a9d2c5170d794e7e06681e0a71b082c89dd13b21654e2e19780d2a7030bd41db51cb865e472a92dd25b17254cce02980a4a65b082c995c33706a94c8e245931f886a4e7a989c20b06b54c3e2ad86310bd14bce0e18fa2a59b132c06952b1868e0f5c1dc52858db21f9a1acd35306b149be25f854ea4b718c45c5524f81e24512923c579217a4422628c6c518a115ce21b8572a47b187c1e091e0a43b0f041fc5211a3ca0b428ebc5610bb6164a8e1c4f70306146a8d8c4bf091546a61f486d70e09465e1a392e6a027404c5ea518d885e131c2455185844e0b2a7a4c4291e91270e4e18704a2ef0d1c1f383b6a2e70ef48b3c3b70372061289dc3372309175e2eb86e0a26b05ec0ca5113a2261b8a893c6dd22121b143638c0a9b1f023c01a813b1b1d43de06783f2a1e70ea41cc50df822604ea84ac04712e524fe023893ea11f0f1c92f5089808e25a2842c63119ad40f6013903ca1030bfc1ff507da31a1b8283dc811105d41e636683c70ddd41862e9825316f541560bb8192a07b032c248503781f6064a81ac70d271140c626a8676a05b156c3619444a05713542a750258daa1762810c437085216427becfcd1efa))) (q (ReplayFast.packedGroup 6 0x1c0c1dd8257243614d42a186830116459447681972762372413f48ed8d721aec09a84ff0c8710e4a48432f83e21ad4ab0909507620cbc9a5954b03210cbe0f883ed069a1c34ab086b52a760a8c35d95490d724a74a4083ad212a1b9c09a84ff046e0cbc29a854322ca4cd4a4884392716119a197c70d1bbe54dc3808257011223b4488868304163ae20f8c70d2ac24a74a4083ad212a1b9ca58954103e20edc38c832f0a86065c9d88d6f0a02190c0f98dc89adf01548f68447017a507a321c6b30e0619fc3418288865f35bc38694b12a821c6429a91650f72486c29f83b703f20ee433994812a2a1ba409a84fb09fe061c0c595330d621be421c949503e652dc06a832f1ba639146e5864309364d8a321c0871c52394c73a8e711bba01840d485a30c85372e8148f9f1fea39f46e590429c8b391424d8fc69ba73f2c73b9023207e3fb47cb8dcb87ee456238cc70d253d07c6aa08d6f29621c34ab0929d29024254a8a83eb293e39647e281910a9e065c1d985350dfa37ac9d892ff01aa025c07781f12a1614020f8d165075a425427884f9216211840f18dd303e24e2ca2f8719200e3d347cf90591dd6057c5194719a0a2416c6e5904720be3fb423684ad0b461c640854dd39e723ef47e88dd3200f179c80384932019374e04390291e9a3e7c6e9906520220b5425588509fa341446e59023208e402c23682a7166d3ef67de8fd10bce3f2a7e2c3eb2a96150c94986b30daa1bec28b84d30a023f0621384649cb3520484a954107d6527c6b7949329621c341d69515026a13ec27f8fc50a9e14d437e8deb22ca4bfc92c932f1e720ecc0c5832f01fe3964134869c9cb33ae47e094bf0bce396424b900ca97f419424b8e7c9f833fb40f294be9d733ee47e08e451f7a3f1c0f480431d71527e27184e525fd3f161f594b12a96061c2a5854325261b5437d93570a2e134c01984649e732d9c5e98c2b199a3ce452c4f7b8aaa17a278cc28726160a026cccd991e323ee47e08fc510fe3deaa2fd45f17a54a761a0813706ce0eac1a0813706ce558ca4f8341026e0d9c1b48273043208a438890ed02fe05dca4994b1253a011c4ac549f874e527aab3c19700a655960cb80a1229254d6aa18fa2a93f1c443738341026e0da4876817f02ee0d9ca4994b104b609cca4f802709e2140421584270db6174c32886810ca614f49498fa2a53b548c858850108564a7427184e50a7e54d40695563868204dc1b383a72ac50ff662d8b5107fa33baab1d5612a120d0409b836921da05dc2a6819700a608648a480bd07e60a8c6f255618e1a5422aa8d4af0db90c7638a81dd063a1ad4aa886e6a3470f5c8d153938e2a07743b0c3d727250c769a2871503ba55041ee83b7082a0c7434b82a3225600943b0555f87564aaaaaec7152a1126f67c594f9078226f2a96d52d176d556e36b83e927214e2e6ef87b90bbe4e2c1f589baa717377c32787b90a6a1a741f5938aaab34b6ca8855578416555680086ab1bd10d96a918364aaa70f1c1fc555187ba10543418702aa9f1c5438683470d7605fc943851f0a6614bc2a3808f0916064ca71801f2a9b02f48a4521398b62d446098cef28b6484aaa5c1d50a8654daaa4c531250d3e663108f989fb3201c7ec546d82ee51b2aa3c6cb10c21bb2aa2c6cb0d9a30221fec3fd2691550e05f853ca5e7148c979554187da05dc1dc553f84162022a9ec20b066e1104404553b87d6195c38155398a6a1c1a94ec70d29620d9c1b490ed04d605dc34e86f9253954de386929d0e0154d61f583b705ea1c1aa99d47f0e0552161f59485076d35be38685311aaa35bc3735531a31a5282a97c1f91bc954b6607938d16990d66105835926011e162b58784aa57201c9a45391a9260edc1dc81f902ee4e42a94c17f0771549e291870690c321842854de99bd215eaa92d383172d4f761d493678e264f724ccd367108520264cc93008aff20243d5835b06aa0494355857f0a0147ae19b91eaa93f086411483a7293d548e10c8229006954861f982fb05ee174aa8fc7950f895476385864f1bbe1a6c8e886989bd3202c6f450bda17a1b8a4a1c2d51285546e9df8374a84b1b1ca1255198516187c2f542b185160ac285ed0bd2691545e220814ca6bf4d7c41753b7878e188c9db540b8e8e1f3c29447e7868e502c3f35493805e524aa8ad2df02b200bc1a79356aa2745c49a4457f887615fa8f5c20b23d543fe36690fe9f073e0ca88c5550bd54cbe9979356a6a74d4c9a4550f828e143aa86c20b26d9541618390ad2a0a0fe2928d36f0cf90ff640483fc901b05fc92847e1901a1f8423c550b8856111aa84c61d0dcd541e291850aaa0b1c9c3e4550388f64de2a80c11d02b153fe36a8702a9fb0f041458de4a9f708ac2ca54f98c4651d2a7bc8451086206ca7ad0b725b9527e1a094b1006a527c06483f31bc953ce3fa94f180aa0652a77c62320f153b696180bb036648d2961c3bd25860ee2a75c6c918f153a618386789003200441754478342511aa73c2e9076d539631186cd0dd9521e1ee9486a9c70fcc87d54e18992122aa6fc0bd2469537614585eaa9b751cc97c9118a9b3079c38e878d0519535e10094d58ac21652a69c33706f1475e30b91d6a9a3185c2cc54cfa6ae00743fac1910fea0652a66c6230ced532e0278282a5cb158497254c98a46) (q (ReplayFast.packedGroup 6 0x17262e486bca83b07740cb540f8db217529f7c61713014f9e07b8286a01b111480653e38ace087c2c953cb8366063a9c8c03502f652627a4c8931e91361e7e78e7b0556403a69fd3e31b0e4f9c69f5131a26204aa9b6c0ff0a66034a9b1c44309e214029aac6470c114d4e045808d07794a76047929ca66f07041dc4f53a1ae174a0bec17d1ea54cd60929112a64f0ba41778608a607016c2c8529f86820d9a94ec4290069053e081814ea12312d4848525b886a122292cc39f073648960de81568c871aec35c86429f971bc48838fcaa42702ecaa1488f9126223a8d1c2fb0ce105d60ba81910362048a481c6cd120543fe2829326a067121c6f0502f82ae0e626dfcdbf205e11b481950fb89ee05f44e085190a36122c0be90d8a14705e428d50658d824cdc884505f8db2408c35e5059807201da828c39f2087047435e4345a1364fbc851434386860d1401a500d88864032811c349204540fe05e80bf0ce1408e1a58034a02335ac2828df09a77018c69d500d826e402e9bd8369068600d2803d25b17193f463d494769f971b246124fc789b6429a7e2c6db0d793ef63db885c822b045408b86bc9f3f1b04aa24f9786960e6a7abc09903253d4e27b851a9e931b0c6644f378dbe4424a5e4d4f8ac6185414d86091d723cdc0bf8d4f07760bec37f81c124513cde14d85630c2a183430484cb1e921222799c3d924493bae0bb83ba9d73185486442cd81320c941664e45a50e35546ccc4f5091535be31190f09a835564962490d84164d52476c62310af0f1c85c431d90b6201c9c24025a53a00940ee87150dce23b430e91a310ae391418e890d2a5a1b043708845100e372c75c490d921a30b45b48ca508822c2e19b820b1a820d52486c555121a302c7cf8bfc921b4e345a94857863a0774277817f25121d3c4108191246a064c291946d066a0d341a7918d273a049409a84e501d6055c6cc83c110ae249448683572a1a1eb4652880b1e712436a0e890d1671215ea51885717622e045078ba3028e24362208dc891db009438a86e703ba18748d180250e2a1b9c486861d1ade1aec19a8b0b03ba0c74a8a934502fe4a244768821246a064c29f813509fe46340758f9707823bac10583550f4e1ecca868c2b1a2e333487f8a589dd72d144fb8b37088237240a38b1e9b933d5c6b0846f1ea535be3a78b0b99d62d44609953d1915243601287150dce077430e91a3004a1c54373929d0c3a4d140ee9515161624345d78a0d16fe2e840a38441177613bc0bf928911da1d3c2978821246a064ca3684ff069a43e46a18dc91e363cdc1538f32804b35bc1a386bb004a4a747de8eeb1c893ef60bf934125125524a36854329be538a6eecbe71446051c6254d6f9bba35bc0124f9f8d8a4c0c9c14d6f8e9e35bc3718845100e15549a4820b27062cb2775ceeb1d713ce6220940e9dd71b8c42288071b9654b275ccb2d271a2fc26eec025253a3ae43a78bb71bba3e5275cc74f2ab639165db94a30dba377642288070aaa54926e9c6c10d8e30c26e5c555270535beaaa820b1699236602388d897230d5c1ad8337285920860bf851e8e9f13bc0bf9357006635ba1fec19703e303c48f6402583e24a743a78347004a533c0bf8ceb177637741fe93910d661b642bf881d10ba33cc96e8ce487fb0ff43a78347004a533c1f283c1253a07c40bf8ceb177637740bb9095293e2e447d1852319e632d4365882097231d3c1a38025299e4a740bf81c307822eec6ee8ceb18b60feca9587c4804b4a740f883fd0e9e00940bf8ceb024a3912447c6c9198d2086a8986f0804b13ec1a394b107724d5c1de932f07820f9c1f2802500660a2c447949f1ade33ac24788212a6a48d2410c1c30a864a4c269861f2a22207441087cb172237742bf4b9187f62e426b7d2891383270428f474fa53a35bc35d83350e9e140421d88ed177637744048cea91db05fc96a474f8e9e35bc1a6929d075a545484a83fd0e221b9c0f88135046e3ce46cc8bbb1b964cd47cb8177076a23b46ee8dd291db14f426484cd11d9374e28b8fa30d023ef26e5c18722ea0eec0fc93cb054536660bf93412512150c7cb474f9ade0d3435d929d075a07c473883af076248d40ea92d905da0bdc6e9813522ea1d3a6b7d29d075a54541fe81f11ade533c0bb817f177637746758eb9076e07e46e581972aca559c9d8801d291236626e5d29d03e235bca67817f1776377467581c328b6372a75cc17f02ee0eb41e083b307e6034417d91651f7a559c0e18dcba6924db440783370f960fec5f54d6fa53a049475c929d075a07c4a768e7102ee05fc1f982ed05ee2eec6e58cea87fb07c494e83fd1dd6187437385410a9a065c7cf834727220edc3598d6f0a013e7e9448f9e9dd707c494e8eeb068e1874373954f1f3f484c5dd4f978326553487d4f4d88f617ba775c12507fa4a7475cc3b902fe391467543fd83e20ff435d8347076239c475c8dd39ba6065275cc1f107fa0d1c73883b1026a18748a486e70a9a064a738c0bd01760fca72ccb6304162f321fed29d2a1215049448e5919d62eec6ee83fc9cb31504944812519d64a74722cbbb122237761058b509ba747b42804dcb824a04d403e827f040224469a9835a865f080413f41f18e1a1b9c94e9481212a0eb4ab081f10d761ad41a695492a760a8c19787b90e0a) (ReplayFast.packedGroup 6 0x360c21080b51dc637d479e40b58f16279c03182d7016a390471f8efc9c8337d48ac8f229c7f3c0c76884ad10b102d616b8063010238fc2d184bb277e02d442c800f1e3e44c47674e3f85ae018c71f8df522b23c7271fcecb1dee12c442c49e793ce38fc76a8df51e5138fe16d808100ca12ec42c80b51f75279e7978df51db502d616d80b48f17174c0ce89e71c7e3d8c3c58f2c9c7f0674057914f1e3d279e0ce80af229e3c8a3c5c5a30cea2baa210c5d31cde39547438e1f1d1e3a4c33a85a314a2057c718429183861c5411d80f7009e56c4138827d07560ea413280eb09fe50742a7925501ea0fd421d9569082a1bfc3739213076614541648291084219cc308903f0b36279c3c58e271cd239b47358e571ca20674256808703ce0b7442a478ba5ea0c443d087810f1256b4727478983ce0a9c3c54421a4064b8c2cd85e50c26111c20c87890842279e7118e471c8239247218e3f033a021cadb4421808a279c7138e571ca2040c0f382dd0841279e8d08e611cba389472f8e4f095a0674043941a8f13383c70491a11c190a4637f83c10a460fd414886170c2240fc2cd87891d8a3b7c4928ecd1542279c0a38ad09dbf29d4545903d15c91e266fa87891d9a29d45458ae5153e0cdca9f4ecd924a29dc5738a8d04163c823c4caf3124a2bd2148d20325c6166c2f28ec51bea1e241488f2522b23cc23c4cf150f123c5a6fac10322610a460f382ab0522462c6fa4ec59dbe020476291a11dc53b1674b8ec51d9e3b34764819d2b6f07a425593beab6b00c4223556983861c5411d80f70a9e13fc27c80f5219202fc38a84150dfe484cab4851eab67121c22355b183861c5411d80f5082d44c60ce815f007e44c40e755af82be3842891c08505aa0a9c89155ad83ca090aad5c15b02b202ecad4c01b00f9569e00695a580262152ad1d58d0a3e146ca548594aadf184cab74f8d8ac23e324bfc06100c60dea210c97f084156869d8827eab3f14c428d559d82220562acdc1bd02b556667998de522a21042acbc2f90cd15656100913aab27016c11b55918a464a92ac7c3410d79443609b910cab1b1adc28d851f086e53829b7c4db088219dc9b78578a91b42e4a469474ab17188ca198f7b2b13124c33b548d87825232ac3c2530db256162b485d0a4c706b42579262ab07136ca394e839d061b72ac0c4870a3155fe196871323ae1784351869b0b26166426285630ce240fc17c823b050545c67bb9171259d55f61d2910ca47f0e9491f55358aaa202c40c95350af53f6e7ed85e8aaf7016c94e55798c3250d2883c5a320ad43f636690fd220d454e0d7808b01f6454a8d5c05f235555de2df8462aaeb05cca0f8076a39f03dc03381c1239d55ce259841f08ad481e0d592069ddb180c776557182ca058c74d556f8ac61822ab6c6490d3555ae3248608865f0bfc19755698bea36f2ab3c0e100f1531e1e094c6aacb15a4940556382fe1aec1dc52758d6a1acc0bf9275250d556e08184ed0a15556638992c0aa9f180c2454999933242d2aa5c46d210d55162918924a5f34be436f4d9182c2057c6c85543874e436aaa0c3d721e54bb69768078aa7b1414001553b8e164e9aa9ad51104020a2c16555338c321c4c193869aaa571af427d8368a98f01b403580690db2503c35c83a2a91b0bfc20853e38c361d8c2cb5355a5020a6c45152818c2a4a02283c6c90a0d349601f8d249263057c49852658e1e5232848c523212145363089354a2571c548954df581b237d2808c61b27c53a460888df2847f018c11f413f80c204fa746c06122992e460cf9264926306740a747d788e200f403b432580ea0014121400382c61f5c23790dd105600440018e8c862b0c9418a80d28e331c644988c0f16f71c34a634931aa5624d44988c05172213945fb8b7b0caa1a1c32785371842119c2288a17180a1c6484d8faf1d224b7c7b1816302be404477d952d809601f2748c837181d2e465bd861f1852301426a8c2b0cee4be485a4b7b9d22285c6028bf72a561354386893512621394615853f0e0e1c049c483c1299e1acc3588c2117ce114485a929b108a212c42787a90fbe1f2c1fd90a708ee10ec0b28a9b1722140409b8b7a9d231c34a968e910e0154b6748870d0e0e1b546108c2909aa30ac60286c50dba212c393867d0fbe2fdc853844118320f745f3830727da2c6aa95c70d0a6a131425f87010d66146460755258daa199438155159bbe193c3dc85db23a21a6aa71c5370a9d1c6661587191d222254a7183c117ce070c1fd87c7108e42d46025509852a0eeaa76c70305ea52141dd811f03094a5610085809d2314c460747199d2230a494a893512622a6c2a181d50e312e461ad8b91040230647b9c6171ee54a6e386881e9d2330aca718be70daa308435f81c30e1a1b7c422884f100e1f2c6948b1b1d221b9a94acc2b29c62f9c36a8c2103860f0494a91189d23186c60c8e9127062fda32ac6552535538e0ee8a9aa9bf0bbc98c54cf87c60f8406954c78a62153a7cdc0991f3552fe05e80bf0cd952f606680cf0cd952de045808f0a3d52c61ce825b0745525635986b502450086045808d0182030c9148020a9271584a44c6d904a651c2a3bc56508861642a36c16502be356aa2fc617088a531a1a4c5670436092c1a481fea85b092c0ff541f8ece1cc2447c6c1111d))))) (q (q (q (ReplayFast.packedGroup 6 0x314061808f011a4d6a4b2c02d0032111a41dc08d011625923e9c83b0fa638da690cd211b2a0ab46d64df58daa15a46fa4efba2de273a77bc6d5285d3bbe36294329dc700d40c194989dbf158c018829b069e4a0490c83bd0996060c2444edb811a023c90c4ed58c3611147c04ed1853616841678ecf81de4512766c22305953b2e079930a83d707940f583549d8b1aac1aa4eb582fe4ac2759c0f11d6312fc2734eaf85364b4a756c0e30fad3aae506820b14953aa60ae802f04ad3a9632b869a9d471b641d14ea1aa264b1274fc6150ad2182274dcff31e960dc48204e9987564d9a74bc3b51a5e51fa74ac6212b124de208ac11500693a3e19b8845108650cc38f87a91cdb10ec8854e6987360e7c0de905102ad395e38783df24ed393e1fc8e498c3e4d92720c297077937a61008de89beb19642e74d7f803a48226bec0e1233135ee1d8851e9af3080485f4d778e16193c2ed86172a2a1a626bac4d129bd35ce92885809ae306ec99b4d678daa19642e84d658dce186c8f64d5980be35626adc33906ad356603080651ac5355e07180df1f1d354602f80e105aa1d1a6a5c3f705b2453a6a4ce6b2331218636588610de1351e081819d28f9351631185ea9a734e941de4d3580ae43a409d8183077134ce268817093cf15a48a649db8d12227245ac0510141045e08981170a3522ce3239266912345c452f487d8976355a43dc0d700f12166333866b09a21c123ffc4c108cd1e8e2f0897a8ee30ea43a8c25305011a5e356850c8a5b4be433e417386c6105a05ac4ff016905c617d866c82df07343ba87a2825b00bc09d40b582e2036405a83f51bea05cc040812d0a7e49540b78def1c7e14b46bc8d751afa01942568383070e35dc6b9819f05c644e20b7c3f51ace05bc0cd8d5103a2125c6b241d1899234e20b7c0d9039a1dc43b384971aca13249d4851502de3542096c17103a2036405a803f07ea37d40b981c301021c542a79239025a35a46b18d3f0342019425c81cd0ee21dbc3b3873d100602548f98d510ea235641d98d5f05ce0b646b68d3d098a1a5a3a8c2df0552357c2008d3c825b1c540e1854f247213e40b880d907ea37bc98d812d0a5b066c0e684218ee21d9c8f9412d81b202d46f7817102e600fc040871507ea35fc6bc8d7b0342019420f81cd0ee61dc43a8873d012a0a94210871d025a078c10183511ae2564c2c786e6884337bc08092b102b1074606c80b5012250740b8803f07ea37d40b981c30e2a07443b987710ea21cf40958891012a040427c84210a9e14b40ab8159037a39741d492ac8a5b21f443d81c31aa214b428c8e51097e1b9c34b85fd1ab60aa46ac452d830a02ec0678e56884314fc8c98d671aa2125c6d88d6482e70fd406c8171007e05943ff81d082e3036405a8171084205cc38a81c30a9e4954296819b033a39046f78e491d4514b601b87150386153c92a88590a5a393a42cc3f523e91e2e780846f1df505ce06c80b5038605c438a84210a9e4954048941d01020fd46a48d4500ca12b42968d33033a05cc0e689db116622d43b7878b10060b4c24b84db1a8e2b3421484c929c218449d4840b26d914b66f792b11c7d05ce06c80b5038605c438a84210a9e05cc048941d1a921c542a7849709b6351c4f18429258253820b9c3f501b206740e687710ece352492a8141092e351c26493a90a2a05cc72044218e2a070c2a78523012250741fa89d9156a2b04210852d1a661e2c0a383a9152114b606c8def232634d4080819b039a113e3b8876702e5108606c80370842070c0cf8925158607265bd8ab682e314fc0b8819b034221646f78eb282e3036405a8091283a05c40e4803707ea10860e691f90ee5072629f8d4b24722ad46a285051a6637bc41b8ab682e3135406c80b50122507438a83f5087605c46f784f90a7e108442c81cd03921dbc6998d4b0fee12e4282852d159e1b04a1e86e0839310840328def01b202041fa81cd0ede07244ed81631d4a12e47368e69100507260328def24720364040844f0392200c73485051d1e279c7774e699d3e279c75344219bde48e46a28ea1006e225a0b8c3f501b202d4210819b039a1dc43b3817093cf070c17189e704f210524f3c1c3081e098c7694421a4720244a0e80d90102070c38a83f51a6a3abc02f8eb50a7e3acc0d084b9039a1dbc40189e708423ab4734841293cf279c74a850513b510860de959b02ae0e0c1c8838f072a006c018842120a121660d0819d1d4907266f7803701b20fd40e488589d1f3c142828efa90b306e402f83f51d4e3a3c28c84bf0852394434b8ee11d363a5c42c91231d3139b60dc8def00be036404083f51cda3a947538e8f0a3214a425f8e510f9e1a5c3a38e9b05aa3a6616d8e990c063aa2747c1850dce006c018940c9cdb00dc06c81c89cd7467418641c982c60722734c2d904f23aaa34bc69701fa139a72bc4e71e66395a730c03700ed397605d80cf09cd395e34b84149ca312fca104e4f82c64f44724c46f1d41391e00d95b49c8700c400d8613088d39067578eb108de34d271fc1bf02b534f6ab8946d1a79279e74a81631a691e2e0e18d3e8b07016c01a84432b2502d60e18715047603d405a95ab0752105a210c583088d0a462c39592816b070c38a823b01ee03ac27f941d0a9e495407a83f52b62099413e82710522) (q (ReplayFast.packedGroup 6 0x9f470f483585de45fa350d12d0d411d0641a87411a76386c41f8e17019e11c4ad647419a76386c3a084ab1c3220fc92247418e8220d668d883f1c2e033c05d8461003e01f23a0d5ab1c0e34ec70d92ef23ea382c3a080830002002470281b70372380c7098163119e495a3a0d5ab1c0e34ec70d92ef228647d470581990e820b8c70981bd0372570c7018e0500f620d439a55ab9a76386c977914323ea382c0cc918b035e06cc68d8e051c26020c1718740a5df038cadf51438b3620fc70b80cf08cd20fe8fa8e0b107e380c0de8e1305c634ec70d81b11c0e039c8a18d1b08de12b444c85a31c4234ec70d883f1c0606c470380e7095a06dc7028083033247d47058063037a384c17181bf1c3a450c68d846f219e19cc3a387cf019e03342cd866f0dd214aa8a1d1f51c16018c69d8e1b107e380c0d88e0701ce12b40db8e05010606640de8e1305c6458c3c0914306da56aa41fcd3b1c3612b48fa8e0b00c6066441f8e0701ce56ec2828e1d038206ec7098e0525de0b8c1b8808322c63a343c081631a36450e8fa8e0b01764c2c8a155c99c3e09f4ad755bb9a76386c41f8e07095a039c00195be907f34ec70d84ad23ea382c8c581af036a06cc68d8e051c3a384c0718505107d4eb69d68d1a9a7734ec70f50dd8972437470b514390ca382269dcd3b22ae346a69dd1f51c16018c0cc8e1f2286384c0d981b90382570c7038e051c3a037c0418d3b1c2e437470882792472383c70a82d7007a447286ec4bd096a38849218e189a77450c70981b91c0a020c0d98e0701be070470e81bd1c064bbcae18e1f23ea382c0cc84b90a0a21a469d90dd1c1e1cd48cc95cca48710bc3475143a286380c0d88e0701be06dc7028083037e38748fa8e0b05c6387c0318199019e3844add8e1709721d1c3ba82791c1e0fdc0e65143a286058cae25143a3ea382c1b882e31c3e572c8a18e0701be21fc92195c8ab9b09bc70455cb8ebe44b48fa8e0b06e2387c0cc943710ca0384ae4ce0904de383aae3c0df2b8b152c70355c3836606f470381631c05570607095bfa316346aaded26b1c2d450e0d881af1c06450c702463f8c7e384aaddd26b22b6118290bc4bb096e485c70b445b8a0a116aadcc16327c34f8468d51f5a3ea387aadbc2db2ae156d61308e10ab63561489b55ada4d63852ac4c1bd02b9561601d94eaaae3387c1318e0ea7c3099470853a384f23842123c1a900c20dc49d1916322f21e040078246a747002400593e0a1cb19d407482d305ee0bcc7058e0d25ea38244e790e5061d1d76123875d274555a6a8a81cea087046c821553f880237aaa8ac163285d4bde16a92f6aa271414a1745b98b72387a867c4af219d483e0e086ff0c06483aa75ce1104b63822956d2ad1c111a262cd866f0d12387aa6fc06701ea034aa3ec46f28db14fc70d543f833e0b6440149db913a276c34380fea64b021416f9162a44f12b425584b11c2e38647109227251946f616b82dd1c1e46f470652eb88564baa8fcc11902ad462e8ab8e1ea2b302fc2658e1904764bf2754d3a500ca383c074803b00f21cbc8a08ea91c160b5c0f2933b048238841b684d10996387470c93250356069c8c58e029d534e9470780e9007601e439c87ef0e5e1f44254943f0b3647e471084d10996387470c80872ae614147018ea91bde0e447028e13034a4562a1fc4a901d246bc70c84cb1c4250f633a84e0a86b03cc1be8d1b274a00ec9e9542f82ba380a8e7c4b9239e3872a10c00f048150362a18e1ca7a7038c03c53ad84ee38429d2c46f08d6346c8f88e148ce30bd426586030ce22274245870b0066207c151430f854e0c3a9b6c3871c2118fe1c08e1085730ebc37480bf05e60ae443783330bca197c339863f1c4136be0428daea6cf06849b2c53f1c394bd699d92f4a6b7004c085533b81d20b94237887ca39f12cc2568e191c36023c8e75337810a020c706931b8766381297cc2d700c621543a4912103c607a43fe82a51c1a19041d985e5075e4d5a97acd1b255b09c470852519c36166c16b91330e8212b4922d0d71c2d44ce000800b2265489e2db8e1ea447021c2558740a42f435c70c51f99c1e0b6c074846f10fa382c8fc920984b638428fcce0f08de19d425680e91c1200ec03c87390fde13828fac2671c21468625d93971c4146760cc815aa3174b7c702515784fa384278bc5a3083612ec22e416fa2ae0fdc0cf816e8b5f16d42d74ecd8132065a3f3c6d70e160fa438186490fcd389e30c83231d9919a633482889c47388c15582a71c4d388e71182a91e2d45bea188dc6a2b710c4280515985b246aa8a6c535248920d60d18834a273060446451318c8e5612008c01108ad41061de81b9076d3e1e78993d31f0d40f635c860107793eee07b952c8d371844993864d0d353e4636594ea9e5311bc2358de69e0b006401582371e523c127c7c08f011a485a1dfc08f011a022c1df86bb0a3d256e9a0895a9f03022404692269e5300640158f289e7f03a43c44f2f826e4d2a796c403292d3ca619182369e47022404686e5059d3b2615582a91d913c7e047808d27593c7635a86b90b9d3c16044808d26753c0e911860a9e033e440b18f3e9b2f1b4c0a3915a9a470d1c9a94d218c2e50d268fcd211b2e347c1538d229b2f0aa41558d969dfb13e435e4dad811a022c1f4943e9b2b) (ReplayFast.packedGroup 6 0x3874ae081a30152020c03091430e861d9c0808e36816700a401180d30062006c9d5949101660ef28a1c1a51c0647d470588dd06e2384c70787d3002638840b682b91c2e00c400d802300521d0425484b90966034c70e8e192756180c72dd4910779237670787d323ea382c15c8e17034a380c01180290e821e7c70988dd095212b48e780d306fa346c4148e0691bb383c3cf8e132b82004c71081a51c06068c04182b91c2e02a40808023005245e42828e1d21aa480c9d5853f0c22150c07f854122ae1a8a3cfc7d32b8247d4705879f0572385c0d28e03004600a43a084a9095a034c70d80f706fa346c43f8e068fa757040098e2123ea382c0d28e030572385c17d8e1306e21e7c3aec4b9095a0c5ea368e1c802747d470581a51c06068c15c8e170152168c25d8013062e383cae088dd06e245fc709431780260ae470b91f51c16069470182e905da383470981e906e21d7446e8e1d02174bbca3640138572385c8fa8e0b0b4606947018101004600a43a0801301aa4bbc0698e1b098612fc70e87d31c31004e15c8e17097647d470585a3034a380c0d1808300c202a43a4874b225a1f6c46e8e5b1c1e0c5c0858d1b0026001422e81472239396e0d28e0323ea382c70882b91c2e12ec0d180a9010601843a4912d0b4609ac9da8e0891bb0ae470b84bb034a380c0d180a9010647d470585a310a521f615c8e17034a380c080802300521d0406a92ef01a6386c26184bf1c3a396c70c479f8572385c0d28e030106068c08080a922f2141470e8061172216fe2a18e068573237415c8e0b0b7e387a15cc1a51c0600c415c81ab242a387215cc03100520694701887d06e2384c05488dd0b36450c8bf836d0e8238443cf8e0f080220b470d92ef07e601846d78e0d0766381404188550e9207943fe8e09057211823cfc79f099e487a3cfc0a92b82450c46e859b1b5e38340d28e0310fa0dc47098e210f3e4be4041931a8f3f388401886750f3d45fe17682f31c1e3834ae08daea28700c42548460a19f384c9788e0ca07b0694701802300521d048e880fd1c2646ec1b88e0a9d830ecc70648dd8062119243ec03108ca487c2668e1d034a380c25481ab0982386c97780a9098e386404380610e9244b42cd8e1f0b7e091470547cfaaee387a2e2c5c500f11e46ab385c5800a0902188c3710481069618881a51c420bd417d81190f21069618881a51c1e046417682e90f2106962e28e17034a382c18880d10062094423445c5834a382c8c58d1b00be0464702831105ee384c1788e0d2b82040425d8ec0862f57042d1941b2559069601885c52b82069408c8e05010602a418880d100621d042308e170b46214c1b6815a834b0c4406880bd0232381408e811b015200c40118029014e069c0d28e1d1c2643548c582f71c42346c70583171c2e51f443e43179c3e16c4234431180620c5c18884611c2d1e7e8618e1a8b7338642cd928c86230c44710802900461d0418b80d301aa1f3c70985b91c16046470280a90b4612ec3cf8e070336433a3cfc0d523160df43b4d3a510fa346a188c119023a046c8bf8311207a1af2188c8dd062e450c33786730e82046408d87cf1c2645fc014802301a6035470280a902020e541de83f307ea43e470783110f3e1d9c71b8768a287046408d811d22fe467470c859b0b82450c70b519d8c060ef28bfc8dd062e1f3c709811d023600c48d1859b0b82385c8a1848b1c31450e01480230e820c5c06980d50f9e384c2dc8e0b0232381405484b3219e066c703918b06fa4e9444c8d1aa19f020c429836d2b35237601480230e820c5c06980d50f9e384c2dc8e0b00c604647028083023a046c054810100621bec37f86bd1c3a069c46e8e19096a1d1c3b58e3691bb17fc46e4317862e4bbc70d918b2b8e346a18bc7cf1c260c5c708838323390c5e25485b91c16018c08c8e05010602a400d87470e92458c3b5912d22c20c5c7109143098e12fc70b8e1b0b464d6c05f8823219d450e08c8e05010602a425485b91c16018c3a3876b062e38848b19161017e040400d8e191c6e387426684c31c2e386c2d191af219f01f468d43178202134418b486f804600a43a080d525de034c2628e1a8f9f04641e0811b07711db63e7852a8b93569422e45c5896212ec70d90c31c2d16e69b685b88b8717142e686bc8b731d040ad40a985a6170c710802f015217242dc82568c7f150cadc8e068b9302a4ada8e0f05b218fa2e1d5b701510c5e71b8e1c815b11bcadf40ab8b861722054c0a905a60404018801b004600a401787411c160b9417182d705ba38847098e0f1c1a02ac6fc80d329be381c68d94910766381405682a310de0c5c70492e30cd638743b6811d1c06058c8cc941f1c6d1db62d78e1e815b382c16e8e0d05c6384c1d980ab05ca38843a080ad0ed33874059c6ff241e13dc29e40ad9c160b7470682e51c42180c70c85e505c6384c1d98e050156008c8678e1b0166040471b876d0fca11fc20f95bd25f902ae70582e51c42132c70c84cf1c2e107c2688e1d00460b7470682d71c1e0b8c70980b3015a02ac0808031003600a4a4883b31c0a38dc3b4876d0fca11fc2f2886f1c12079438e803b2759433e1728e210e8213148de4d3b8342433a3aec2e50a0a168c3ae44b7896212ec25b8e1b1c2e3864047882c919f12c41739162907f))) (q (ReplayFast.packedGroup 6 0x466400484228573079416b95c100061d0412191410e5e46640b1824782ae380a122d0dd26c9069670f868702db13142734151884e1a3a085d3a31c3d02ce001874102ad02a607e8834805350dc70540138eea55a2003c2f905f6382c43f8e12800700c415c8e170026381400184a9097212cc1228e1c8007004c70281a51c0602a4080802300521d040b68e1d021605440598e210b92134406980031c360df48ec80f71c0e383c68d81631ab9000e0a8816d1c3a02cc71085c90f76042c15c8e17034a380c0548101000e381c0ce80030faa572468d400782a202cc71085c902da38743dd810b000e382c15c8e17034a380c03080a9004600a48c58d75274a346c7078745048e1f643ed912d0e721e440a1807a848f0ae470b93a5016638840b68e1d021613440098e05006255cc122c7d31c3102ce0a8816d1c3a008c0098e05048a383c8ec8e1b0572385c0038e0b0b461eec08581a51c0602a4059819d1c0e462c3b442458572385c0038e0b0b4605b470e81510f76042c0d28e030152008c01480b3033a381c8c592691a364cec70d41518216001c70582b91c2e069470180a9048a05441758e210b46091c70982ed05e6383c70690e5139e386c3c387db26523c5c70c90c51c290546068810b000e382c0b68e1d0572385c0d28e030202029c97795c11c36383c81e82ef05d205447108e0d0ebe168c35042eb8216001c70581a51c0602a408082fb05ea384c70681a906e2471a122c10b000e382c0b68e1d002638140d28e030152040428a8e19010e09141758e2105f6384c0d491b285d709140098e0502da387428a8e190216001c70582b91c2e069470180a90b46091c8dc8e130bce0bcc706424581a2042c0b68e1d034a380c08080a725de570470d8e0f207a0bbc17481511c4238343ac87e30c7d042e0b68e1d02160694701816d1c3a16fc0038e0b0572385c2488e13048a0bb417982fb1c1e3834710808503d252ea122c2450b920bac7104245834a380c12281470922384c15c8e1700c202a48b1873305e2001c70580131c0a02a46d78ec085e3114403d95be848b124470981a51c0605b470e80a90202008c014824505e238842e484d10a7e150c37f90d51d1a0f4c70386892b5e20fc07f44918572385c0d28e03000e382c03080a906e20bc471085c922c61ccc3c083d308a2387c43285c5062e38221e9c0a9000e214c705431784ea346a178c245000e382c15c8e170152168c42982eb8572385c0038e0b0b46187c0b68e1d00263814018802300521d040428087117a383470c84c90a2a124406992130c0a4092122c0071c1605b470e80131c0a0ae470b80310e8203441228085010e383470c82f50a2a1244710853d0c0a168c81288bc848b001c70581a51c06018405491630f02091471082f5224a3832122c2b91c2e02a42d18244800f05b470e800705e2383417c8e21010a02a41758e0f2b820694701806105ee384c0d4874b0fca18fc401876f0e921efc8b1875b01a204043a083171c0e0fdc1e987d5105656bc1328d1a87a706a429e86e9039e051c1e9463f8026381415c8e170a2a210470c431782da5032003c16d1c3a0694701863f27c20ae470b81a51c060c5c0b68e1d0f7602a4080802f10fa001c2dfc19d0b7d21f60b68e1d0026381401880871c3221be26487d38a2a1222003c0611d1a1d2c89b836d0fb6001c12b859b10450c5e0b683168f77008c014874101aa4bbc06984c31c3505b60b6879fa3ea382a0b6c7bb1c0e05b470782b91c2e1f4c71085a3034a380c0548e1110de037c3cf486f8356141405947bb8fa638840b68e0f0026381415c8e17034a380c080817b10de0bb47098371235a1eec903486f82da383c07c82b91c2e1f4c71085a3034a380c3a0886f10fa0dc47098e1108020782437c2b91c2e1f4c71085a3034a380c0d58505015202ca3e9c16d1c1e069470181ab0572385c28280131c0a02a4080874105de21bc2e491790fa60dc47038e13080e03e40bd81e08b93004c70280310b911f4e0b68e0f05de21bc0d28e0303560ae470b8505015204043ea81632b5e1e7e13b8d1a82db05b4adf47678b4602ca0b6d5c1034a380c0d582b91c2e14140098e05015200c405985a31c42387c0b685c9810a021c7068e190996180c0c1849082db069470180a90356384415c8e170a0a004c702811f02021f548bc816306da0dc47038e13080634b2059d2712b4e1172009c2b91c2e069470180610152020c0d191f51c161f4c70780b32b82166c0098e1d0a0a12e43a587db0b91004e3cf8e1300521f4c70780232b821d9c05980131c4247d40d2816d292a0ae470b803100361bfc46e84b3095a386470d91a10baa1a1c7768e5a91bb1f4c70795c1034a380c0d1808300c202a4080913e8f3f1f4c70791f51c16069470183710f3d1f4e0098e2123ea382c0d28e030346020c15c8e170152040401180290e820bbc437876701a6537c07c80fd1a36381c70d8163095a384487f8e8d1c3a0db41b8953f1c251d9e0098e21034a380c0d180830572385c03080a90952132c26884c50e96386470e8e1b0fb61d9a059c0131c42069470181a301060ae470b80610152383cae091430e961f6c05984cb09a2131470c8e1d1c361d9e20f8505015a115a059c1a51c061d040b680131c42383c3e988dd23ea382c1b88e130166) (q (ReplayFast.packedGroup 6 0x40141558fc281630ab41548fbe815b06e49e5407b81ce48ea038c0552539004e333866f09961832003c0df2a79000e3cf8e1100060b5c70782791c3d000e00380030026489c1be40138006462c009800701fe01c470c875d248901c625a9364802701c400180b10166380c00380d5017a462c68d874101fa03e425b8e1b1c0e3884257801302c638747058e112a7e50dc709407180060db40388e0b244e02cc70180072316346c70d837d01fa381c4148e0e80e31d7470b80131c36470470f40298b964c52009c75d1c2e12bc2588e1d1c42172c90d40038052382c00180b31c06462c68d801302c63844703838104b6264a009c07b00e21cbc8be80b31c06068c70280030052382c99b80131c1e0ecc70694eb03ce4bda03dc0030052382c99b800701aa462cad88d1a8053462c68d807b1c12079400380d5000602b439791410482042c8be80291c1e4bdc70682430166380c99b83b3047e068c702410b80f638240f280ad0e5e45041208003000e03548c58d1b00be050c99b8802815b01ec704918b1a3600ec0598e03000e035405f807502c6381c1be824507a656f470a407b9c2209cc70f4071800e02cc701819d1c0e0df40d58e1d01aa462c68d87d700f638549d292551c2d00a60019337002702cc701800701f2381c0ce80fd1c36035405f918b1a36017c401911d0e5e00f403d8e1508de56f2001c0b31c06001c06a918b1a36384c0d480031c1e03e47038163005255c4001c00701aa462c68d805f0166380c70981a90026458c3c088030e5e02b405f82eb1c2a000c7058371286e214c3c882470b3601c41e984631c2d000e8c58d1b2b0a02b40598e031c2606a48c58d1b00be001c06a801310061cbc1758e1500061d0488e95151c0e384412d810b1c110bae8c58d1b007a0baa009c0ad1c2602cc70180070172000c04280870002002c7068e19002638240f9957b1c2a0bac39791410622482470542eb800e03548c58d1b00061d04122807506fa0c5a009c0871c3202b40598e031c26001c0098e0723ea382c1b8886522821cbca1a92448027462c68d80b31c0606a400380d500061d040b183f72332004c39a40ad815a1e7a085c007017e042a123c00701aa462c68d805f1c360df407e8e071722383a085d4350f9e385a056c0b31c06384c0d4800701aa462c68d943706da02cc7018e130352001c06a80bf2316346c0b18e0706fa03e470780ad1c2a49ac70b846f0922000400592412acd02b601e824508e246ac397800b001345041204007815a385c0038009099a0bac70e4009815a385c08591f51c16001c0598e030352384c3a081a31c0a022c03681ab1c3a43547108e1f0012386c33a92f11c1a0b5cae082470e6e1e941878e1104e63822123c0091c3602b470b918b1a360914ad640078012386c00380ad1c2e042c8fa8e0b05ae462c68d95c1048e385401e8471235644cc04385b8848f02b470b8427015a385c23080091c36001c0568e17021647d470595c1099e131c7108e190cea021c232859b08464be47094245807a11c49e94009801202b470b8433048a386471080ad1c2e13043a0806d0956091c9788e0d0bce47d4705800702160b5c4e787870f8246fc32044ab848a386404380ad1c2e1304003806d021647d470582d72b821d042558daf0846433a255c0ad1c2e10ce2cd87fe8847001c08591f51c160b5cae080030e8210cc42942479c2606b40cf8e1d0a8a381a122c0ad2489001e0598e03015a385c036810b2316346c3a092171c42091470e84af096a386c70c9155000e5712122c0ad1c2e495470a946d2316346c05880ad1c2e042c8fa8e0b095611c470c82452519050e1b680030e82050ca1740ad815a386c12380030e824d9c70381571c0606ac2a28e1c848f000c3a08157015a386c12380091c41091e08591f51c16380c0568e1b05ae570425d87670a0a4d92056c449021647d470582d72316346cae08741267602b423784ad1c4222642cd8e1f048e383404682f501a601a4701842310da124602f880322c646ac3a2872f0f02001403d81470481108e0d484911c25091e8fa8e0b2316346c08582d7095a570423788991c3e166c99d8e21089202b400184231c260bec12384911c0648dc0458e05034e464c70e44918356387490186850cfe1b9a123d1f51c1607a404284ad2316346c237810b05ae570402f80030e82200c8b187450e5e1e0403d8241028e091a211d1f51c1607a404284ad2316346c08582d72b82017c00187410846458c3c0824108670dc4123442380061d040d482468217042c70743d388de4f4a18bd5151c0d0bc616d916285731f343ce40ad9c2e382c0568e090572388499d95be815b0b5c03292ef0952000c3a092f51c42132c2688e191c3a021c20f80ad05d61d244019163225a1cbc8b08e1f08ae544c1b685c5062d0bae0d580b31c050ae616b82ff099638642688e1d015a021c97784a901a21d048ac8d1b00763aa48d581a11c0d091626a82d72b82166c91192511c3106962b185968013387c0858e0f1c2206941338e0b04e603dc68d8e0900760b5c05e854b1c0e570434384c500061d0412282eb1c2e0ae4004859b00f219ac39785e522fa055c9708e031c1a21444ed80871c310bae2db84630d1e19ac2f184330c26165a004c2d72b82000c3a082b908a2055c701816310a2) (ReplayFast.packedGroup 6 0xfa43444007a12237dc85090931f66001c7b44f7581163dd271cc081010e38e2288c5110992496a605c6c51815397e0428081010e397a7b3d0b10a0138b60188db09c571af427bc4f709ea00d23f2ce2b0fca38b42508f66a33312c4a1e518b81f2101c19951898dca0fa4a3195190e05461e36f884510362e3415385eaa30b1b0c3109119223e4ff45c6884b0f121c9c0748676a2ff201c40d938509324de28bcc6150c321b94a3183e90dae0a5442c93a6a2e709142659280a2bf158c832515b89ca1a7a8accdc10cea37ea8abc29b2349450e8ae8196a283132caa74123830613dc09151338106457a890c4930bd1447e88c92792949420e28b92a4a02f423480b85e721053c4e0d081ab1e250456033804b0229447683491071fe5440e2b784870c1d43fe24290f29d933b2400150fba9224b0a879c52f0a39439601c80df02ca01d286ec08505aa458a703ce091c0d20a638793cc874b4cfc1ef83a51051433e385956ca18b0a6cab750c18d7613c42799523252142162a28dbca0ff14c46ef5065844e0cf2830c6d70a622252829c5df26b141462ef8d32a07b132c244501387f64624884500b842e089401a4ec39d86364478950059c8e140216fc2e305be3f7a7ecd3970a313f2e08d958898171b1c3608c0a9f873e7c3698c329d1b066c7464e038d92380a78ac61727790c46171831088b712e422d4f0187ba525a6a8c0851aa1398630b957e9caf00bc78a40258aea0092699cf010f711a2638586888dff1bfc6994d678752395a148c5691acd07de0fb82909aaf03846ab487b81ae398201bc03710f53bb62658eec9f7f1844ab5488f8dd2223a010c02d0041198e38686628ed3061c3b44f958c2648ca459c61111653d561f594ec9e93445c7e54f318696414278bc6c52805043e361810e9e2b006c87d4f01a79e5472010c01900413bd63608f488a7714eca0c4ec5884e456a760c669050d3aa607691c49d4b03b477a4e8d81b2072a737c75b0f02508492b4e5b82224892725c0550852111a712c2f50c0649f2710d40720a51d9e35886b90ecd387e09a812f0f09387630f94789c2b0f049a14bd3828e18fa5e8c64f13111f869c184410fc12f265048bd2976f201c2a88578973b093c129866a94132edc5048e14971b4bec36f4a8789a219b2504cbb70a461cb44928a8714122e72543ca0917a218a45e48e1d171a0bfc1e08715082a07745434e1d87821ba48098e1b8db20d1c1dc82531c3337bc1d14bb7950e4a245db4b9d97a21cdc5ce4e1788d62eaa707c25321e52f5631486c91ae905060a2814122792826504851714124a945db4bc184361a8a504c53f0e2228245ea869917a6383c42288070bc2177c5e08b9d179238462a9938297ab2f4c291861f1c221cb45ea4e159c222f525d5c5530b4d28262918e1117a6185c5e08b9d17aa2eac36584411f2a1cb492388430c3e1aa42a987f10a162f245048509028e177c22490609c27114483f4e118a622eda707d0b51755383630d831f2309382e65790ab076d38267048d0f0c62344a704c6230c52342a703cd111a32188468b4dc59e023712702c77f0e7a4772701c55b0c6216a26f4c1a1033e24926f1c17f0fe936be3118fd92709363e306860705ea19ba6bad35f0ced1f6e3ed8e231c4935760a3837a9a5b0a840ff4d1b82fe4d5a65bcf7f1e4e058c6d14caf85ee095a5ffc1b907e518161ef860497230f74414947a834b184c0d249db8416201c3d48ec50af5264e23d92a491bb13bc2bf48998656105a43fc13509fe520a43ec1c10dfe064c268884182fe14f241fc047212a42e44bb48358dfe13449018759234520ae0ce81ca8cc71b5429a86630e0120a63878413082235d4381459f8b3e378a3f2ce2b1ea91f6e0488e231e2a0ab479847d9a49211823ebc0bd273d1f5607680a28fa7188ca8847cf8c92262222ec4b90a0a11723e6c6d50e091f060c9805103211eee02b805303291e9614d8edf1a9e45ca3cfd11f23460eda118d2a704620cf23cec23120151e4608981848f0f01449274769822606bc0c24767a49211923afc3ab253d1d7627b84f521811d6638892c08e97176430f872c8e8b183426593a88e83184430a83328e6f136c49046f58a66428a351d2a70b291a8630a829b059d1a3e40387a9270e15ea2e5ccdf210a3362099c1330b951a2632487028d0b13c4a44464d8e160c6c752464ba656440c83c43278e26186419386a28b8b193432545ad8b8a16b436286c717fe1afc38683e90e0518fe37181670e5221322d6c5ad0b8b1b043628cb68b73088caa145ad8b7216b432785c52729181619f923f074a461c20845cb845e4aea2e4cde9050517163628cb10c3e1a9437188451096206c39385e90b7f125433b45b98d861b1465745ad8d8a1b0c32c8cae8a8b00c400f813a896f023c03582f9259912d604784c9262d02c60588e6f1c960a9c73144ab8dca1042248c4510b59118e38a92ae88671c5420844238ad2158c2f144058c32139a157c2af23d20d521bec6210ced0cf630d8596862f187cab7430f92f6568a178c0e522410bae0a3906485570cf442a42478d6a1acc09b850106d210ec94a42458c2a0a6c306423f870a101437a83f283cf04e4a2292ba835308bc09c8368834706bc94f81131b1d050e30d82271f19042e17d931c8167039417840b18162)))) (q (q (ReplayFast.packedGroup 6 0x3e62812d2a311e93fe600b86d7112a0fc4a9b4fbf8c9214c47ccc8f50bfe478c3598fbf0766567a79dc3832b353c2e00b912b015221b2302c6d70c090e9600b86d707493a8e00b86d50e1a40d433188950c3e0bec81892a091470a6c4518244978313bc0bf880d178217f41dd4d27814a4dd402981a49043558c4104bc1802e05fc41086e7090e151c3e0949892ef1aec4104973826e03224b7c125257525a641894e892c7005c27b9581006917fe29886b70d6214642ff88f492bb17dc38349599aaa1b9c2fe8d5292ab27fc1058a2a927f244c35e491b869e0d0409d4913802e427a384c6d507660ed49cc870891eb14c49744365802e0d9246cc0170432548c2b78e2a915f02648ab431785160c5a444c611219d0cbea3d86b30e1e0f743e68707065e270a31fc6592711167e30a86e687ab005c5e0420d802e354c943829709ed05ce0cf8b8d0a5a0b9c25880e707a9043e0d7818703c102e699e86dc80d703f48dd40698222055a033d04302ad011e2cf8d26804f11b47fc40238ab63e6200bc0271e1602e438a81dd0dce005c011813722860daa011c017004e3c2c0ee9095008e043c47a4017804e0eac79d80470752246c19b90950d8e008c78587150dce077400b9115024a4b5c0cb4023804601a484a40238046009c1d587150a96105a011c023212a019c034c02700d601a402388891e7625540b99541123505ce85a88430f66011c0138715066e4d0c10683c10829019e3af80268047425409280270e2a008c895854f11b2070c2088067008e22249e4863e80cf0f5c013402380ce080401387150046005c457813b0a8605ca46cc0270046005c9a648af808e0494013813710da3cec1d491811235019e013871500d6019c011801704fe0eac023813b03ba153c20a8829078255144bb486d8e2a45aa41fc49309423a2a3bdc77b06d1142609b883e8a071854304420d804e077445740cbaa3e42a2063c62129d101b6256845680bb088c95d40279e16011c02e897300da258c2848027041a1c4435b86bb26ba140ca954027808e01b44b1805d018e011c1d3891b127e25cc8598843216e25bc7728977108a201c44480cb017201a4013801712aa051c38691ef10da257411593ed0c2641148a4848b09ce16243f2486d826e4b3c0a68201087620fe948877b8d761402284c0c7008e25cc1d3891b2166211440386b52522080411592cf12b9083609b877b0a01017603680c7008e258c4b983ad0d861b8442190b700ba0494457820d0d661b5c28089770a121dec4b74509808e3f34291928712b108360238973068e20fa02ec0c7008e01b44b183ad12e624fc36186e1108a1ea479d891312ee0d5c19d83350d5a2134394888902d6356c2eb88430fe2255441f86b100ba25a44ac405d84021b0c023886d00ba148c2a08f7d0e5a142c284896f0c7618f40a284531ee6207c8b1871d12ba083446c4969a5123c2a41fc047122625dc035806907460f044ac89250a464a24457406d80da42522e4c223252101b6036804712a901b6023806d00d6019c85a884b0e4e20fc2e9861f209625dc9e786d512de4f0c2ea895d0aa219e417f85c8907f011c2cd85df12de448485a884b0e4e211440d86c512ba25a433b883f204a41f4844483f808e24fc035806912ee20fc42b8ea292d340ec06380470b36177c4b7912112ba42d442190b7108a201c036806b0c3e40d44bb8623237a25a4375856921761b641d68247115d46f6023893f00d601a44928ded1d470f0448d83471d4540ee29190b5108642dc02391bd0e5a40ea8dec523008e177c4b7893f00da01ac30f91bd12d240942b489770bb237b436c891aa37b188c81dd03b12ed44862ee8962a0fb15548909432a09701ac03685d30c3e011c49f88572172531c48d504580d6019c4bd828321120bfc7a2503b8a6225627a2c6c30c422e327a0c70d29fd0dbe09b929e865f19c428c40c98a864f5a063c0c90876031c7a08f0a818f3cec0639095021f22241b78125008e01ac0348067196e4f1c4aa86c5222a0cdc48d83992766244c1e0896312ee168c85c40c7819210ec84a8047127e031c05c81c303c2043c48d8f41065e3cea7a0c1371acb140435d83668a0708049fe895c819324fc064850303864254087c06900d60e641e0804725322552064c503018e02e42a685430a96078444480470192257448d80cb00d601a40138955028e3d047a384ff1aca043c7149289092e12247a2450380d2019c1b784ff1b8e50c4444436f80d2019c28140c9808e246c84a893f00d2019c013857501924fe41b781c30a0734fc444436f865e4a7c79d432f8d8e1b8442287a900d6019c19b8355065e41f2087d095008e246c36386e110861ecc1e0929f1e760cdc9a188888193011c4aa9095008e246c36380c9018e01ac7f480691e820dc481d83f30dc2210c1b7806d208a1414281904b0e3e043c6f586fd0aa217644b151b98aa611442bc92cb1d794096036806b1eaf15a432c902483b307647ab51b38d7613dc8d2c2a10779468e02c94f08def185414d92b507761ae41a381c10dce1bdc940509789de048283bc3b50d792e461ee9497172126fe4df85809bf714e441b487990f237ecaa590969e53381c83b487990f23ca46f8416b838e41f4070816aa343148c28746258c4a136433b519d8c42428689086769f67) (q (ReplayFast.packedGroup 6 0x20844c28abf2212213c3e583c72172187c31486232aa60c1c5338abb2aca2af2842d565060e2cba4c2d085104348244c29241248a07244108c371912442442190b720f2187c1e3884f0f961b1c77292c5249e491c4aa8afe904305fc3639109108a206c9288c3f170650445919257078220841dd847b05160a6c9398c3ca4af442442190b721723ddc962861f1876559461e5251908642dc422881b0f5205fc0108ded0a464a1c6a98d550d760a2c23d9529258649cc0d992170f82049400b91011791493e8848843078e1ecc42287a90d8e555439291011206404c107830b1a8f057c6a35247973655945e4520986824a441008137130a072401092450d8e4822099c34102664ad40bd9042930b49049228c39078e26146415241a48a1b1c0e48c971c4621143d49241174644040928c8d01930324944524180424902922ca9117e62fe40e48bfd17e24a24291897316e21cb4a089183162125ce4b99288a4830d0409b929104024826982843b218214028c1c61f0c52188c5fa956517ed45fe32392b6a10b0724561504b87820cb4714503b9e5e4302802c7250c5a511a74bc31f1c531c548c14e238dbe44243638bfc92ab0c1caa948f98cb6197406948978076225a458d03b24cd223684294e090b3391c7b3422f837220da090c121030a1e4480241c9845e28cc42c81c90e16207c117888d13d622c44aa93fd237628b2458c88d237628b40a693fd0876080428489d890b308bc51543a59f7e14c4841422f8392256c38583a5045e2b0455c8a7d103e46ec5339401157508be0e4907d12c208ba1d2c1c90e16207c1d28ac1157222c455a8a67216a211440d88591522051c3ac8abd156e13bcacf853103ce46ec6f792a5014a2aec23d814d27fa49cc25282011c4638c413c8e2890b30724385881f0dae0fa4a31946723523a5c9d343a583921c2c40f8f2f25820094117c1c92096320a0e4c8f9039208bc1d28859158229f436383370dbe555c4228a670f52438430a8abd0aaa50cc736883c874b08bc0e488f915220e945608a7d1ace555c53343a591620e9454850bd82b63d2a4e1c1471e9521660d181c88e13216438141c991f22a8c47c822f15821b8c4258727157e2ad436289c303861c240e490bd2412299c86d90ad0402127c98250bd956a1b1438686e70c2a2af485e9433156e080421d853109de4a945bd90db0a0234e62a291b08e131c348d48531156d07264e181c315821b8c4258727108a0eb43848a67215a13540e44709a3de0d0445882230352185402e937b157a13ec8bf8ab7157614c4acf92a50daa1e143848d3893872b0438686e3109e1f2c422939b1a520f0453386e70c2a2af455b917f0a6213bcacf92a515761c244e1422f91f22ae210ec5010ef613cc278822f043a00d2919c3130642034a8c4ce5d0a9d416e8f382c8a093391c8ec50478362056a73cc0bf019e07821c6c38d04fd0c560bb83149cef1b5c8c44e7387ba0b14161882903120eea695c9130c1d043673c810d092e124c739410da08e128473b4047808e043424984a11a5539e673c905b0936412284fc2d51fbd37ee1a08137213e4aea6fac17f251220346fd86f71b7923e647c928b1bea320c9198c8a9beb4a2c5cb928b190647bc30e83411bea4a441008c8b27fa321247cc8f9251632228bcc43b1d1f442ca1248f991f247bc30a8e8f068e0fa4a339179233b37bca284e8fa516320c6438555191616b45f88e8f0dc523e692091ef0c2a17245d088f9172a2f2436290b50aaa50cc422884b10361c9c8ce8b9b1d4614c45cb5241973217261a085c8a47709349dd5233aaae2cb2140c28524660a0291bc2850502013c919c0f500f91a1635b8684a44f0a04a6f8284a44747c49d88196a39347a485d91c901a5487e9d882c50505485e0dc949aa13f3cbc09b822f043a542c7b3433186621c3c84f468b8d16478284fd09f0caa54e2907d497239b0cac8e652099582481e53e8a91271a299a697cd2f030a0d3ca3f51f583be034a0d1c1a3065f14c419741a387ba23241d581a324c946ee6ef8537237546ce07780a2802f005c8d94f67802e3d9a7bac0171ee938ae00b8e2a89ef005c27b4b91802e2e42860c0172181402e00b900aa1f7005c87d4e1f802e387a8e5c017239521fe00b887e8f3b005c3ce46a3802e1a8a3aec0170eb908c600b8230896b005c25a51e9802e4a823c2c0170f09171600b85c4a2ab005c8aa4071802e01c28ecc01725d5474600b957a8153005c054410b802e042a82fc01720bd3b8e00b8ee2a39f005c95351cd802e47326bbc0171aed160e00b8582a38f005ca5c4315802e0c528e2c017299d454e00b9152a383005cacc4655802e19528dfc0172721190e00b8642a37b005c94e4f33802e3cca8ddc01727150d0e00b8342a01b005c8065181802e527a811c017204545ae00b9522a2a3005ca485143802e4542890c017263143e600b92f0a1ab005c97f4df9802e37e2867c01724d942ee00b92929377005c4dd50b1802e435284fc01721f1034e00b80d2806b005c01a5095802e42c2409c81b10254226137869ea0fb19ec3ac8024a097005c385853124ea14eca9b50458a6225621cecdef0739410e48992809beb0d0436a86630cb215a43ec8df50bb2099c12f90da9b3314c4acf8d990a3940ee86b85d8a0631c2c9604f998c92) (ReplayFast.packedGroup 6 0x1a5c9a1436587561aec27984f106c9255654d8a71155a255457a549995a64e1456b54939a522c6aa48c3b307e635c441b52a18a7e4a82a41c319080245daa3fd12b02fe484aa3ed4ab071551b619b9342a84b0934a1254519f7a4b12a10cba7284232b2a23c1270abd50f65238a1f29de29322afc7b3028e4d0c1bd81e505c6090c3bf871b0abe13ac38f4e458cc614c47224179817605e2284cbc9171653bc5e742358b4a44ec09282010a021adc2ca4221826e14242808235044147a60bf92c2a06b14c4332c6630e1a40d433291e8a86f271c93d89b09433286489d8a0a9de73bcc5e45435828e240aa18c78525d150be29892a4a84b0a5c0ff523ba4764252a10d2bf024a1692a0fc6c50d8e3002a0cc62319f5503635986b7294148ee14b923aa80f1314336540182f600d2908c6c70d86305a713c3230c32389c855822324214fe60c0851e8a2f145c28e4c038d86300a9f0c34f04564d5c08992ba82470d3c09144138382104a9eec533239549c62e9918d0a321acc9384bff8682436c9e98bff21d94f4e1a090db24fa0eda9e7c3db1bc94f1e9f78025191d4c869e382d098071b143638c02a49f05ec2a681909fb31ac47ec50e789f2535c89d422184424252461c443006918e6990899325650dd61a0955f0756439c1ba929f0ed243b21bac341065a557c74c83ab249e4e7c0eb91810ca21a72155c561279e4e5415586d5251642cc42187b3147e32cc0a38375068208aca954375875a2ee419b913b06f6080411c923729a90aae9e7859b1186316485988430f6628fc6788cb3133e33a442b83c7211e051c31c863726720dd40e381c505554f3e608928b11854f2e29893caa79b13fc95d48c3a5121d3c406852f0d6a54c223ed2130a9d109654e93951512166c19b85a522761b840228201118a2bc453988c313c62be4421884d29aa080c09387b3159a10ec9a18147079a0dec121877f0e36157c22584eb08fa10929cad3951ba54f2e1d88894a7931c5436a83dd290e0cbca3d87031a5f06ec69753c7a7620a0a9e1c3ad27620a229e0c18327750ff642b861f2aa6423c17f81c307fa1a729dec97318194b5660f8b77181a13bc0bf874f29664b529ddc4ef106e147c297888ca767148c84153ad8d821bba9d5c3c129394e966f290ed03725482178c3c710ae249431c90b3109e1f2c42b84bd211e554c0d082f0a74745ac95d539f817a094478c53998f0a17429c8c3470d794e360889192a7170fa4a5853898b0e3bf29c3cdef29613f6635b85311fb223d29bbc0bf066548469088282a6db14d4069536780a6015c0cb53658ac24f042139470a6b70a241c08282a6b30fa4384c6d70746093c38443ef87de195ca9d531988864c629a6c685232e524a99dc4f109e60e2a99bc4f70a314ca618f886ca63b137c902531b8c3643221c5c22d043600d20a9c38b02a6019a98cc561088a4b8a98bce790a9d4bfe949879ca5fb044c1dc4f0f85460ba478742558db2194c12a85d0a5f7538428b43f18dae0fc429b8704a5f31d643a752f78c3e54ea97ad1cb05054bc619185a0a5074a0c1b9452189ee1482977c3d727b905e60e9817924694bae84a86bca5d313bc35e52e3a12a417a966c0ab0d394abe1f283e701a54ab66f788c8873b0d1c1ce52a7867e0e0c0ab811106cd4a4e09c9292873b0e741dc52a381a613947d152a1a362146294ec05b29954a662e885d30ad648524c9c523132538f66f78e3ca52b13043ec5283a5064f5a949c131006938661a383e91c3149e61eb8412a4e31adc2e8526d8e1a14c48d45263868e386670c83b8a4a314bc28c912b090212148d8518387d20dca7d2c3c106e539b609780349c470f5c1d492849783503c924948892b7256c55b8a91154628260f384ef0eb20d0483c8ded26ee187c29181c30a364a947d1818121ae1a4c8d88033086e38ac36d8f532a4254ba4c2c28b1a89246648c8e6d130a072471188451096206c3938a091f4a2f048c18b3328222f227d2cb3528222e7a5e0ca090392261471188430f66246473692511f4a50445e04fa596222bfc19b926297832e5c94485231f4a2f02934d2891659498e4f58b2b26862cb41e0925797824a22928ca7d2822299a504ca0912325574410524f8e2a20ec1a090e7075643b40c091c11133077c44c5247908642dc422881b0fa653f49624a09930a24640e48e6d0d8220843af883b0682439c1d582290432080494f80a5212a4c1485f8131087615441b286bd0db628242528e7a94131c5413785bb082e104421c81df09063cca48ec2ff0a59246648c8abf123207244c28e2310961c9c422881b1cda208475c9183157924660e48e23108a210c736882112322fe44038a08923307244c28e2310861ecc425872710420fd448e8918a3071b04ac54dfb89263dea48ec1dd0e2a26f475c891c94131ecc5048b9f066e0c7c5188e291c2a31f2504c2471bf5247618f92451c52282451783c1066e4d0c63d491997f2246448e91830cf242e4396867705b203a49314e6d957220844c2910917e621143d4875f17320cdc1ab81251cd949161a083ab258d39b60ee93d71905261641081c9192e2ff4363898517460cdcaab8e231672211442187a92aaa080418f85a1194a1554a198e6d0e3d49069a19209878238a24c2c1c9158620843afc1370ebd20864108aa3248a))) (q (ReplayFast.packedGroup 6 0x1b8c42187b3291e37745118be7129a252c99c837b024e00541718db68aaf05b44528bc8887b10f42ab8578914b0494371884f0f96210c3f8884b0fbe21144038665142e30146148933125e1c6487a81270d8a30b422084db01724e0c23c862d0c5e1aa42ab816502c244f49cd81ad0a1519969a588a50386152c2a1908f0cca4a2467648a5832e06449d892df1a7e4f5c51e489797921b8c42287a9100e16941ab8c190d564e0a24ecc61197630645238337028e4d0c4818f4b0782340471f870d0f990ffe092816d17925554100816d075a006408a8f9d03aa152c0ad8f4b1bba0eb483186e3109e1f2c1ff82ff2786128c73d41158386065c0c893b125be374444b8f4a803305b400c83ad114a177408a945f289a029422184259cf64bec24e905c822b05b400c8115114a10941d686e310961c9c6c38a9d15222a3c5318e4989b642b26e9d1131dd2080427f85949b0f1b8c42187b3108a1ea42ee86c7066e4cac2d290e7040204942809375246e08e40fc837b1b0e274c0a38a6894e31b543868e4e914b045400c859b114a05b408a94a30dba21144038a831b9629f2452c8a5152e555c53148a58dc621143d488430d8e16949958955008a1ecc19b897f13ba2b1c452944692ab1b8c42287a9100e15548bc9384884b29e437184250daa1c345308a7b1c9e2a22212ca7b151223b4546411582da00645e484250dc6045442291d70f5208046e9442582da2f2400c8abd13c2109436a870d1c921c62212c16d17921b8c08a85dd109e1f2c4aa8424822b29c4aab8ae08033050c33d882102da006408a86d50cc636f479e942f127a2b4a79ec70d17921c644f08e498d8e1b7442187b3066e2b2c57893431c9202e26e9d32b1535045633d86e3108a201c0a18821022a372c5718ae7152e23b4554491b978e2ddc5e188ed171104560b68bc90dc6210c3d989e115962a6c556943515e9006633d81150032246c9a9411582da15140a18125022a0804874900b02260ef416091ef18164f048898ad30b7b4c1c5e4411582862084092811502da16f40a186e3127a211454b8d37150524f63718845100e372a2decbc90b4a1c622d9d04d20ae11ac83141158286208427d816d09fe0eb408a85bd1ba624f42d94dd38dc621143d48807024a0cd41ab8bc91b962a0a2d9c4fb0d7a16cc6e945bd828620840b686b50b7a24f46e9c16d0dc6213c3e58143075a09fc17f8dd315ce2a5caa98aa89ba71b8c4228807024a372c142cbc90b4a2a6a08ac545209a0a1435a86b9069a04546e8847108da418c8619056850b0a1449ec04b00fa04ec05d811325850a166e8828508da170c82b493b8bba53520e3cf2f201905b60e38223257604dc0e3814302da177c2dc89190446436c13c92bb248a0d0441d937b027248ec3c2959d0d7a509435f90cd0b764a4c49e86df05160a544228807103624ec6e9949109fe246421c847b1e7a4acc9398ae29e7b27845568acb15c22a6c0a38441078e3d3a6f2c4390d6617520b6c341038e088c95d813910764dec3c2923b0d7a1b5435f92450b72050c0b6832306420c4c48c86df108a201c6f28dffa08251026f2c137068220ec14b92931ba6524489c91430a5e12049524dd3a9321104569416d9076071c11192bb027248ec09b834102da186416893b10f0e4b34141416d838e088c95d883b027204dc1a0937b0f0a48ec35e86d5127a0a5435f90db248a16e40a189190dbe211442588070fbe13fc0b6893b1ba60a0c2e9806f089211dc24f873e9ba709942e188790a7e39741f98a0917da1bac846909d08da38025f6d08b213611b46ff4a09a0e6376c236906e927b49141a085b9076e4da47389144873f1aec9e5959e82db52fc03e85c102da21e21bac6d51279071e0e3822b0bba15849e694fa838f0e7c0e385df06ea071c41d91bb18161b74421884f216e1f2c5f686371412081454b4bed907646ec4c083410bbe04dc8609291253e140410c822904b6111c76285d3274a1a047874a0998161b7442787cb108642dc42288070c6e256c5048dcb155928264ad8c0b0dba21144038843216e213c3e58637127620ec50484412931256e60586dd108a201c42190b7109e1f2c31b893b10762aa45048ad292772b9c6e58af48c6f256c561420595262a6c2208eee838f0e7caae893b2ac2374c36f8845100e20ec1a081c7026e25cc8609291253e26fc66d41c7927655846e986df108a206ca1b859b15c62a7436f884f0f96210c3d98acd15e22abc53989e315f2051c9838857211e0f1caa982050c6e37a40e3951a927b1e14975493b92760e7e19f839b8db20e9c129839b073e06f4953493baac224ecaae8c0b0dba24f45f68c19004a2a6a5f6c84b0e4e188c9238be329d22c5a49ecc0b0dba213c3e5884b0e4e24f45f680250dba213c3e5884b0e4e379455649bf84020d8c4df4de5a93642b45384bed96ae527c630493d8dba210c85b884510363e2c476924707823794145863918a524ee48c955d18161b7442787cb12763cf4680802515e924ee49e8b2112762fb41838d2902e60fe279ecc0b0dba21144038f3d253e436c09b820126922b9a79ec341295600949488cc1149a2d74633826b21da09cc0a3830725be3cf2a55cc0b15ce52862209432a93f526c8564e4f909e1f2c4258727060e393ca74549baaa619d442b4697828e) (q (ReplayFast.packedGroup 6 0x372c4ee492f8ab61b7442187f10f6621144038e11158e256c2288f1715a614c491e86969257201c55d8dcb15bd241e48c890715522aac8c28aae920f300c36e884b120e231649388c513c5249e39388170c420054a748a68918b156c36e88430fe21ecc85b884510362b341a08451028e3c5c96e86970a1e187c4628af892371c3438349078dba213c3e588430fe2212c3938a6f15d62b244ef8adf215a53a418388ed028e3bbc235861f07f22bbc28788c587821c34a9347b98016300c36e8845100e2af45748e1115c11e76684830716bd0a2633d82888a132a144aa8ade840b2a5c1028a9085130a241d6879d044e002c60186dd1096205c3dc85091532215454e45098c361b7442187b30a12241c19b897f054a2abc46282f123de2be2483c2a512122e3c48382f123de2f62284c61b044e1b7442190b71096205c42a88bd0a12229689d85a5159213644ef48558ab6447c3108f45051616a417f82c904725682284d1ef0a111ee660186dd17922a6c2d2812515962ba49f1843b15e2212c3ef8fc715790a263ce82270046110c22284ff0511008e9bd802302721dea2ccd36b0c3651dc8088599088a4bfa3cec00b1232215400585e30f3a0eb448c8c030dba212c40b891b114a2a7460186dd108a201c9c2884b0e4e205c3dc8a9892371b7442287a929422f24565891b209a3f04574845120ad246e89d843b0aee3a3a3cec9190016300c36e884b102e1e7448d891f9836305c60c80151801246e48c8c030dba212c40b8845100e372c452cc2118521c646028553282a30b23cec91900161e7442ac85515c1225e62f887f98c60054623485598061b744258817158e2b8c00a8ade8f3b088c48c800b18061b7442288071b961e723dcc6211c2e0df23ced37b02b224642f18c030dba2114403879d1c22293a3cec79d12de051c75384ff08823d6a3cec845100e38446614133907604ca106ce2f04191d16388915a8ccb03a48cc42218d8a3f0a0b5c0e702d5071e0e38220873f1ad41cf42219e5e0882302c70f0c091896176918a8abf00c472b45578392325a1f8c70d07e112760418e38871f0e3c7e5414180c205021ffc4fb10fd0ff63a28608877f017c976437b90764702155c0cd1ea90a269b5879c85030394a1f407b834201ea0b7c0e502dd08d61df8ee28463185476841c581c235220b5c1a10399008e9b582308033525c8e340158d9e008a005c01900164fbc00a867b20fa4fbc0b692d5125646ea00ac59b0dc6210c36380150b4a44ec00585df02d625540e2801912aa44ec10085a5024a0cdc363800b0bbe19ec371884f0f96210c11a82811476391495f83fd14990a0619b87b30b36051c9a184d912060f043dc89b8846b05b41d6800b0bbe1b8c42187b30032508465692371c8a08e48778cc082d705b41d686e310861ecc1ff849c802b002c00c816d075a177c33d86e3108a201c5e48015022b00945cc40159b9628145d38bb3028e13bc37a90bc801705b400c800b06f604540a180150dc6212c393816b16222fe45ee891f29d242b431184d517e240d45fe416b8032002c0b683ad0bba15841bd8dd3024a4d8c08a823517d2136c0b5906317c213e495042358032002c0b683ad0bba15841bd8dd3024a4d8c08a81430dc6212c393816b09f20aac26d9063215a4a8458a4115875a17740a18235227613fc2228201050209449118115051243447ce437b8016050c0b686e310961c9c1bd8b6f16fa2dc47248afc86f705b400c800b075a050c0b584ff0886111427c837b1bc62e5a1bdc16d075a177400c837b171e2e1c26d92a120c50dee0b685dd09fe050c371884f0f96212c393837b0aae157c4f48e491431157e0a38f4b25be1fd22abcbad1c922c021bdc5dd0402488c1a9c11521020a220b5c1430bba24ec826849f094a418c8b48e7a8017208400a8019127a002c60d8c010d8a02e460686231c8a307a005c019002a20841a9816b127a1b8c421859b0d8e44ec1e1800b038b252450f84d9188d002e2cd800b04060cdc42787cb10861ecc85b884b0e4e21143ca81c506f613645248a712879136602287b3066e25fca23437ba57a26c20e2ca3712fa32f431290f529d234a431381c502be21541bd400b93de002c59e43c3a2761b1c410893d0dc60a941e18a1f0016311a1e1c2a52276208449e86e30d8e210c85b83c300162924a1e928b1475002e02288430f660cdc4bf88451036049c0a3855f06f6002c19493b5089a084a1e1ccbd11da32b49458cc082d70d4c41080150dc6213c3e5884d0e52212c39388450f5216946ad83570d561a9c49e8c1b17c6249c50a89290c4a05ac1e18b1702e753a469483070c4605cc39243c3924e2f8c37188451036006415283c3183e391460643c39f1653e46a283cb12850d4e410801506a605b400c891b25162eca1a9c6e3108a201c6e5801582da1b8c42287a900320eb45e480150bba15840a18dd3024a4d8c1e1820106a616546ee94f325be3d2a1e1cfcf26560d5449a833528f90d4e42787cb0cca0454a498c28802b20840b68bc90dc6213c3e588430f66212c39388450f52166c44b801518c232ec4d68c19148e33f436283372276051c87a812926860dec1e183c503d6090c42a877f09b21de48568212802b05b400c8821112e2f243718845100e0eb42cd9555041e081c1a9843d0aae) (ReplayFast.packedGroup 6 0x212c42287a9108618dc3dcd32b22024fdc462812509d21114221835384024d2c3fa9151244605ec8e786bd0db647bc2c483528c6f1c9c40b8bad018e18da24ac4d9075a0bc4144855b029208140058c030dba12543a984511e2e18c4012855b108a1ea43fc9101118a0494a7987b902fe051c51d47f9978e0e945d947538ab621143d48025174e4404462812529e605fc6564495875a156c60186dd10961c9c40b85e3092a00542288f170b561d4c012814714911256012849489b30bc4144855b040a002c60186dd108a201c81d8137038e140421d8fc1270a13642288f170c62391c0ac87f9149a552451d47f9828e3d8c7a1850984e64aea26cc9731959125659e80c719790a261788149040a002c60186dd092a0a249f788bd0dba212c393884309b21fe42848a511c9227c23fcc84b0e4e2f2c7248b0689b3212c3938b3f1c923312144c6dd10860a2401288bd148a14245df4495908a201c81d8137038e140421d938512e6335a178c149040a002c60186dd05e20eb45e485a5004a049424a84d927de291c65d814708a21ee226cc84b0e4e136422887b9028e27cc7248a5689b32d047248cca892b33d49f7879d0e6e3422178d03b026e140421d82f1038e05344b98cd8838f08ac0e342f1804a4aec1158cf4829308140058c030dba212c40b814905e230f461d8495075a19ec48c8c3f044e215224ac2230cf6071c48c42f1829208140058c030dba210c178867b10861ecc4258817108a1ea46018919044e071c1d683c310aa28c463e8b9f028e44044818125195237d464443c3917a2e6c51684d918f10bc685b800b193219ec48c8ca10c363b948f78ca4829319ec0a4421d917a0bc45c541498016300c36e820502920b2c10e83ad10861fc44258817115a0cdc24a902d09d20f0c00a8451144a31640a3850f0a461464851817d21ae055c7a143c38786313224ac00b18061b744258817040a0524165821d115a210c45e82f194421424624421d9096205c42288071e5e04dc111867b043a071c21d9385112d0b2e60186dd10861fc43d98a231bba312c4838c68829319ec0a442899752255465c41498016300c36e88451096205c42187b3040a05242e483ad054a1ea414482cb114a0cdc995895512fe080442a8a491136186c17891ef14b90b2e144800b040a05242e48c030ab60a9436e88430fe21ecc4258817059611440a385ab0d2e143c11e83c50ab63c5c31a86330c62212c3ef8845103614ac3fc916d051a17bc24a8499214d1d4e7a591072b3a3b1423242cb854a1b74425872707862eb44c1898712aa0bc4165842519a50f0e31080b88513002c60186dd108a08140a485c90f520a245288a0711da44041e18a5485131d4c00588bd18061b7410281490b920eb426c82891795136642287a910864cac26c91008513300c36e8845100e372c425872711da136c33e82ff1236089c30d8288923733ec9458cd68ea7002c60186dd108a08140a485c90f5233145d488ed220233241e1c3c3084b186c8f742cb997a18849b041498cf60522144c2cb05a242acad04149840a002c60186dd10861ecc85b884b0e4e1f7c42287a90b920eb45e4932b220204940228289084a11443dc8147029204ac52b875309b61cd433e8d7d08ed1ee642187f1108a1ea428684e922163f047a1817582b2056c08d8174884b332c7728ccf1bea32c2144ccc3149e051c4818ce11bea3432102c00b18061b744258817051208141d684251806298c53c8a9315322a6c54887b92aae11442ad8a970b56169c30b85e1220e51dc23248ad970a2e2c00a8b8e914b282c00a8a008c6f2c0400a8b08884b0814144800b18061b7442187f10f6618dc452855b084a2a8c53d8a65154a22b44eb88ab2276169419b93f70412080c228940309d6051c09393430e36143c31886330ff206b429544258016300c36e8843040a18dc14488a50f66212c393842514ce29f455a89d9028e240c55b8ac3074a031c55f48c5908a1ea442188bfa2164fda452c8bd114a2a12284d13b09b21692212c5090016300c36e8843040a0eb431b82891096211445f861728be17840529477084922fe39387a91152156c49389e3159a2a2456c814708a24fdc9dd910b25be3f047a148a9925629ba284c00b18061b7442182050c6e0a2428488a9240e2ae2454c6dd108a212c49388a90dba210c3f88845100e372c4ee8ac715a6051c22891a1210522a65718a7313b62a2231bc6371579081645f820504560a240058c030dba212c40b88a915362a443dc861728be17847b9945527c2473a45fc8c5040a002c60186dd108642dc422881b117e2aec55b84ef06824b7456185310d2a1464a818abe918b246c55e48bf9236002c60186dd10861fc43d9884b102e22fc5558aa513ae156c00a84512806051c55786970a1e187c31883c10a46478455948bf8512081448d800b18061b7445f93ef0dba231442548bf8456212c3938a6f117e4aec9bd8139239e3dcc495ce4915d5246e0058c030dba18dc421490788a21a5c287850d0782148c35494030c3e1bac48d8c728c6f1fc43d98aad13c22ba4565814708a2143c28686970a461aa41e083c71e2e2bd430f891a840b18dc10247b9953a2a4c00a8a988c6f0a2400587b9120e300c36e884f0f96210c85b8845125624bc0e48636925f1b744228807125e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x19fc2ef898d03921b6c1bd86bd249215cc269498d949e0cb44b382191d3220ec1b28d6506c2557c2a58979050e177c4c683dd0db526366b28361149e557c41d82190452152c1a19249120d25e612f92cd195d25be6e4896f1319259e52783d71d3125864b0897112f2141c4b34a4fa48a08acaae498d931a358a43bc6db2b1d21d686b887886cf21dc43a434386860d9a523c89909cd291648c8a32946f418c82684a11cf528c67b58f5b094238c2515c4e7098a45540628d2a944b139c72e882d098a174a511d3150c1d28864f1873713c9287e7f5846f1fdd27be4f79314943324645604a17802618222dbd0d70b6e378250acf3b255927ce30590cb002615bc86c460b8c12182c047891293e31bec36d465583be19524f7d46f0b8e492248fc03308c1009e013891e93af16ec3ec432581c20b5c18687a10e661e04192493d8c3a3a722f3c5e7202e11b449e4987930e17524e0c5bb130f492486c87d8930736746cf846b1b35247e6d48da508d6369a013c02708e211bc7fb4027804e3ff243bc877123d25fe1438caf0821073e06f81ce92df11c42368f5e8bcf37dc6da85e71c01256e1b185011d8a1acc35b846504b651c24aad1591c01252e23790a4927b427484985e7203524d6959907b08a924ce05a8f9c925f418c6e8847120990dae985807d02720daa44cc715113124b63118d74920f3884483942b1b9924ae6e8906308de415a1b3d29306cd249e0a38c1c8fc3136c3f0491f993632a248dc5e320d11df6310877c920f4fc42358dc690eb21d465248ed888a04d495f48c5a80a1b7a456cab70b5a2b7456293e515a9229636b88f491371b043119186912f13bc43fc2f10852147a42ad2e70f0a417a3c1c6190f051fe636294528f7307245d147838646094c2ef93208ea71b5c1298ddf0c9e177c94c463784020ad2319c6231fb516fe10095548acb05fcac644ed811a022416744dd8f224aea26cd27b1ef649cc17094d8843b46fc10e803482970f140a58378892b1b5423ac39f0d791156311936087870d3414b8353877a41043c842f189de270441b42cb8a824a22120c5311d4508f609a812f239d08760bd921721f50816359889483333eec0b9c46d1ba105262f094d0828b18842df9378822b40ec8cf40638ab618cc22a85a6801708140058c030dba212c3938817022a018c5ee8bf517ee05140e383ad02922c4406393ef17f1052611393ef10aa2fe20a2cbf3123219ec0124063822a08140058c030dba212c40b8149075a05cc10e8063028a2f7c00a845103322fa20a2c00b18061b744258817040a04540a483ad02e6087403181450e4e0b2c2288199022a05cc10e855b0016300c36e884b102e1c9c1028149075a018c0a282cb08a216ac78b8635047a21143d481eb04821e0c3de912d0c66005442787cb163a24dc1e18fc1088a110c82b858d09fe13e41a98fc885972c4c06393ef180d08f65b9801508a22df40ccc6170bc251dc2329056828b156c601822727de21546038f170c6210946184063875a08f41658063161e555c5f140638ab6300c36e884b102e0bc422885ab00c61f7c42287a91e2e18cc31a81eb04821e0c3c0912d0f7a00944948a15162e0f0c21d8fc1214e11d40719163033205140ad8f4287873c5c22886dd10861fc442287a92216443c28693a1235a0c1439242f19802555c58942cb804a2dda11ecc030dba212c40b8845100e19ec6e5891e843b05cc08a82050016300c36e884b0e4e1f7c5f38c05043a08f458d82cb27de30a2165d4e90c521c64616423d926a0a249f7843b1f8e30a210ecc03043a1b720b9c1150016300c36e8845100e30845f2823d05962c640b993ef184505ce49688bd0dba213c3e5884b0e4e05ca165cc2118061b7442587270c364fbc61191ef26c2188c61342898c36089c19e93e3295a159409a8e6c847b30846e58c16829308140058c030dba2114403903b026e071c280843b029208749c293bc843b21144038e111831052660b938518410456102800b18061b740a4821d047a04545c18c3d187616944aa855b024a30e446284451bc630da08ac00b040a052410e823d075a300c36e8289059604549f7855b109e1f2c4258727108a1ea442187b915fe031c5cf411590861ecc08a80250ea60cdc2ab8a2b078e4d0a165cc030dba210c3d98c7b145e2f240a38903194a4a2c64342898786326211ecc030dba210c85b88451036071c48c802506824f1c64892dd0aad08760a482050016300c36e884305120b2c178821d092a13649f7855b0dba212c40b84510b5608f403194030c66005442187f10f661f7c4568a25129e2c9c9fb81470d2e44ec10488c509da13ac287871d08763a0426e90a689b30b2c2ad8c032806114436e884b102e0eb442184d90c6e156c60186dd10864fdc2748955118a287c6298fc1028e3d0c37a815a8c6f187c3f887b313fa401c0a386970a1e0f0429191e089b322b44aa887e892b156c5c280250b4a23146238125088a378c62242f18dba210c3f887b31096205c4228807207604dc0e3850108764e1450f8c5f188e051c2ad887f08a2500c28787110d2e187c318852307821c1c6334289892a4fbc24a84d9075a0bc4144855b029208140058c030dba213c3e58843108a1ea431b8f170f72212c40b80151de64a2c5dc46378ab6300c36e884f0f96) (ReplayFast.packedGroup 6 0x181c14f86e521a2153c29188790892302c37088430fe20dec51085bb88820eaa1bdcc0b15520dec9ed8a9687e7397454741a385da09cc95d82ed005209e413982672b3a13ec27f813102720d7c2cd883b0b5e1e14a9586bf0b762fd40058ac1034650945d4843908f60fcc1e083b9076e36c414589cf09aa152c3c38935167e2dbc3758afa96df3d646b4846d1ec12cfe7ae8f6508da35b249ac00b126a27064e08a5a926b002c5f283c1126a2f7c3758b3f02c634c46dc8dc31b420fdc8a74935926a29624e7c02712de0dc45f28c2b126a30ba1f9c00b2b3a0fcc44c83b7051630047a78d5f08da3d421f9c00b2b3a25bc0628c011ce20a2c82d41a38016567427d84ff0c3a029474e86e7004e25bc2a081a306e22a7a0d1c00b2b3a25bc5f28027018a2fa441b851903720ecc23d83f318020b4c4e781e90efe45b4149828d1a3e2b940d18b6f26fa2702600cbe517fe27047c48c2b028e33325ffca59177e3e0c5254bf585da5674098835f005216846968ba90872121c5478e5d17ea2b045f4d59d004e25bc5f48bf794d62b6455384db2a092f9666a8be514bd2fd641086e3004e25bc42787cb17ce2fa61b88a9497cf29ac56c948b154d2f7e4e08bdf19aa2f960a38c3297bf43c43118af2977f296452d862314bd2266738821509cd21de44c88771a992eae6ed8fa102ca3bc25d4c83b25264e8a5d3c13725752e2e02790c727ea01f2061c57101852e16993833296e7486c3ff931708cd2dbe5258a5b14b24df452f4b5fa5be38fc41b4b41946e1402061c9130186023430542ed86de0bb2448c8911436297c1e38a26967f3eac7d8846d1b252ca6529862914bd2c9e5f58a27165218146274b1b81a205c49c04b199ce254848a49054962705fc27a84870a3d085606890f684231acc3588438800b0844002821486d741cc1b5907494a339fc83a84a120dd19be11581a48be702f405f866e8187199c48986010be6030c528456b8ad63792587c2ef06652c269658baa88ef11dca1d86dc960f136c8434b01890e10e257ecddb20ea11bc8394aad8bc63ca2552d0890d31224652d8a531122292a51bc6b71b2a42521b5c46b20dd0bb6176836b01ee4ec486d929f04ea13fc51b49c1985e051c66842ed80520bb457e929f026220ec86d8219252608ac1a092c7005227045528d710a8237ac1f98a8f0dce0bcc881861c9383436c11582ed148a4a7c27f8131045220ec10c909525260d041dc8aa50a7e36c4556921b138224ba556c87908721e142f14aa5a1b608ac1768a45253e13fc098834104520864963883b00522c044838e9d1cba2a3c4b1861c85db4a7c27f834121b608a410c92c700520bb438892c121da2ffc587831b155a1a4c2ef854f24362a92556c287273e382a176d0db045600a4176882115810bb6556929f09fe20ec86d821925260d040148b070a7e35c448383f32436492417685bb273d2c1e0148e71253e13fc1a08b01160e241c1de81b924a60fca556c341253e29c486d822904560864963802907722c3c6e28aad16112c3e94f813110761f5c2a1876912c62ffa584c82118822fec1e38caa955b0d041db929f09fe436c41d821925262c1c29f890724362ab49244b07a53e13fc098883b21b60864949822906824b1c0148b01120e397454792a50902258c6a184e696034a7c098883b21b608649498341258e00a42179249254a1b6c2e68a8f0b762a4c1434afd8eb2002c4f24aad8b7624ba552c00b120e2b02549c0cd01760cca547c185258529c696f91d30771297647c85d294af3deca2e85e894ab440c901896294a315bc30590d90cdd293e2b7860e949b1884a0c4a479ba23e740b18f4a944b02c4535494ba13a252c7004a238bc624aa4bfc66712fd287e27f887892ff0d9c834496188da3f5a44ccec302ca058c75340c591320314236847120e122668368dd508de41aa219c4331ad51d7e9d48d8e87573ea46f381631eb500a63af83ab005121de6c88d6a8c0b051c3ed457388da4ffa241cdb51be2370425c894288673dac2388f5a882735ac1b88daa86f72934660950f183d0d9635d84f125260da21b0cde50bea174a0d1c02708da11c47428dbf1fae426470293b4818b375c2358dd8805300a444c836a80530decaac857321b60d841bd8201045208640d1828708260314abe833f005204c4047891306ca1af41c98432818b1c544bf4029850e08e47ca8605005200b405b80c508ca139c43c8960805355f4098833f06ca0d0c48984390d7a00a41c984ab0c0d104e1b081a3050e0864114837b10760d941a1825921ae120c2438a4710f22ada12cc56908720d042e141a3843208a41b0837b1f2a096418c832b0346023c86b8365068615bc24184e701a621e40e4841310ee096450f441383923d4c77693ce83470cac18c8259043208a41b0837b143e20ec1b283430ade104c1a081a31f89104e2b78439144a117c0698a230dca075c209854e9447499c1a089ee943f4ac41eb83999bde0e621b0c57321b60dec211822b0bc60864114883b068600c41b2826f06f61c5486484171aca150c0eb836112c61e444e08439131b17f41de4979a1ae288a4b3d0d7262a37821bdd0db06f615ce27f929e89a7287c6d1437b949e3a64196822911322604aaf81d712ce20ec10c834306ca08ac38a8d6506c2150c2a58979050e)) (q (ReplayFast.packedGroup 6 0x1a04341828322ea01f42a78e710a4609641b5845f8dda216c40d951115e50dae5f287e484b3325449a836a83ff001c2ef81ff04460c8c30c92bb05a21e1c34e41ff838e001c2ef8341107600a410e85d303fe260430b825925860d745478791005e006c42c435da54a14bc29f91cb0d390966067891f019b0334151904083ff001c2ef85d3231a071e3ac800783fe001c11592bb068200a41ae800b038e31d468c8c2f1a26199c7038d0f20f2156c42d881b04b2537422f4259a0f2218c3e5885b10360f1c6898b6b0bd60a2c1fc83bd054e0aa457b818b1c9907fe23481fe838f001c0e3825888d3071c003425984b20d74014800b15f509662348007045600a41ae800b03fe381c23b844326f62ea42b6825900162bb22b6c29708bd11de1ae8029001607fc7038469000e08ac0118aed04b309641e38a9e84b31b247bb8d7510be1c9ca7484db166d07fe003822b25760d041ae80290bba24ec0a18059043a110c9bd825909fa52d42e980bf00fa07fa234c007038e00a41ae800b15610d7601480070cde08ac95d856306820d7402c8edb0262230a22fc22325760d040148dff077a02f418982c90316479a219cf3f0cf102b695d822904320d0441d802922d646fc0bd8e712586452405643f3868200a4111829b0b420c4c6ff435d9a5a0a84124c2491bfd0cce96f92c3037b06f41dc43118ada509212ccb1b297a3ffc5438251a54a2a3a10ec25103f237fa0f2c6f501a5011e2b486e4800f011c1768007005207949a5825925760864114835d043a0ba636d842a84b3045402341e5826e011e17680070bc600a4023800b0cce381c1a082591c024ec413b827104ca3a4c81c92bb1fba400c538804b03ca38147b7807d062239c455642598052001c023834100162b0470386670bc6096484684ff25763c1c100822321da224496f81611edd09660058e070cce11b4238909d0ffe4292023c2ed008e096413892ba853b4a348fb860684b30bb4003804704b24aec11492bb06ba1b6ca8542599432011c1768007005209641a085cc84b3178c43c895b2575011e176800706c60d7c023804b00fa02dc9bd89130db654aa023c2ed06be001c01480470bc6286485582591426287a12cd0ab0ece25e2023c2ed06c6001c2f18283008e0144767404785da001c2f18363050600a435085e31432011c50f8e9d01fa494c3a04047808e02fc2334047a51a2c3c19980d105d2293c234400785da001c1388ba705da001c13892bb00520bb4003827d04e20994023800b15824ec40258fbb00fa02ec73891b509fe0962023d2bb276201bc025835f1f7601f405b80bb1ce246d42b48d2d25861e4408989872526425c35f848709fe4a4c2b484390892011c560825994a224d422081a394622c1c4e0404790421cfc41f8476800f001c11183f32575001e00383f304b20a740d1400780520bb402383f3269609640d189732576285410c822904d6096c10e91a70ba610a432e865b29e642ec0bb8197163214f48b480071232322a1f9c137008d096602382ed04e62e9a0d1c115008d058e07e924b29ce0cca023c43304464aec27f816300520bb412c80470346117c28085490a9614fc1b1835f0866173cace813102721354560883b0dce0fcc3c288990f0e4a9497483b7141211ec77686bf05160af43bd493598ca30741e38d068ef724d47ad8d6b08da3d8a2e7c2ed02620d7c01490d7139d170e919828288bf1acc35b84f12186503426285ce8867058c023893c82c70964560816304464f340d1887921ae058c111877b09f604e4176835f2b3a4dec0238259005220ec2e085c30f0a4e6414194250d7e0c4c9498dff08be0a2c91993f928b610ca2fbcc71078e30aa219c43317ca2ffc1b0ccb5028e2a7a0b1c0470346058c27f829d85da00a41a092bb0432096c10a926b06c10856068821522ed07fe213802910762ea42e1878508c207fc14e93770505058e0d182ed04b22b0443c895b2576011c27d813105da0d8c1a081a3005221e42e085c30506187454986e7151e1504938404782c6011c0d182ed00520d0491c89ef2576096c2e98e9d0bee284e44c83b693df13fc023416384b2058c560437b8fb6058468f416385da0d0441d8a15008e09640d1802909fe4aec114826b04b6469c2e9865b02c60edc2fb8eed06f5058e738810b10ee2792023c0290682058c2e680468dcb093469645cd9d3a14fc44c8e5d07720edc84b85fd0a0214643c84163868220ec2b482230b424a0414d8321208223e2023c25903462b041768a15068215a4014887912b6435ca9585c70b9a183c303828323660a7c37282ff21a2153c29189ef0fca011c4e0816309b63ed24f7ca5f14364f6c51343619df24e9212cc2590052002c1768821034620ec1a092bb043208a412d8f67234e174c1b08e9d0a7e390c2fa89cfa54a0fca1b0c2ed2576096c2e9826b044628541a08c0b0052002c1b083b71c4a17dc1bdc6e70a9a1504952800795fa21dc1a28a13000e06b48488413010e1e2c01c8d57226e0b8c16c8fe486c31b8442787cb078254846f581b9106e2f9a12cc4ff05da0d7c014800b026204e441081a310760d841268ba9212a09642e1848707e621e21b0c2ed06be00a4005813102b20d8c2b481a3050634b45d4837b01fa3a74988836086f70bfc410800b10f227bc86b9281149e) (q (ReplayFast.packedGroup 6 0x3f64298896309fe2dcc1508d2d039209841328ae50162287c4fb854b0b75043e1d38007014a47bc386813902620d7c014883b06a6244c15085fd252642540e340a5874e001c08780a52ac1031695d812322d5029608783a7000e029495f8531254a079cad940a5808e29040238af7074e001c386810f0046027401483412576285410a827116e621dc0e4854b0189027699991b3013a028c0528283017a007412b4215821e0e9c003870d00460da48f78219045209c4135883b142a3d9c43b84470a96150c2158429015a27c44aa81611c623da424b8f6a821f08ac95d4023821e0e9c003929b0a12043c13985e309fe008a087c3a7000e043c2f085092b3a011c10a835f04fa09e4139813723de1a4c33f89e5228e0a4427785312b3e47841d983d28523072410e80331afe11941b0896e821f0e9c284959d042a09e41398007008e00a409b829113ca14c495284ef2b3e451c0878b7b097e0fcc273410fa28e043c1f9cd4307a50a461d38215000e55840238a41074e001c8f78589008e0854284813700520e9cace835f000e09cc13e8131158211a4a95821d00661194677870d07e60a441dc89f108722fac6388c6b189e18840a38b3e85230a440c244398e1a0f0437e902b2a0a29aa1f9c76907720f045fb43d3953e29d43028ace852306ec8c442158a120d7c148827307a60e9c14880071f7e09cc284883b04ce0d7c3588d2d0bc6085433743d3a6f604e40ff429184e60d0494883a7000e0d0413992bb06a60a8441d9293052240c42f14291888619ba023c029008e16e4005822305220d0495d92b503161a82148c047005216e4005822305220dae11880510d410cfe69e8eb71b0a0584784429180ba011e02382910456550a199c03b07a50a46023822b0052002c2b1897b0cde3b6c1a090db2576099c696821588864a4a0b6cec91d8d011e0238291042a177c0b686470c223c7c82882ed0db2094c8984215808e085414887e71dea0dac19f90db0402443436e88451086206c85b83ab06662b9a1d5c6dd108a201c2c09307259e21aa1aed31f24b215b412f883506b90e661cc83b886d71d64148431b89ee2c02174c3e72271091e1238f8e85470ecc52a4291842a0cfc02382910db2094c0b685691cd10a4610a8047221a00a415190db253e08041488db305163bd436e88450f2a2b6455390a914d50a4602390db04020a8c10a910d067e00a414882e90d861b0457742e98dba2114425884310361c9c85b82e906660c6c6334365867e436c10c80cd27a6093c817433395be4b74570431b99f634145ae80c71a010ba636e8845100e4c1c9678ae88523011c94f883b21b608649498229212a04c410082a3042a4434489829112c6121c35f85230dba210c85b82e915ce2b7c7e68ae285d31b7442288070b0210ec90d84388547085419f80470546436a0ffd34103fd0a8e36b946707d24e1a148c33f10762362128c6c12989092631494e8848f1adca5b4215808e0dbc1a08007008e436c10c8029001620ec11480cf253e0d4c3868131252642548f78375122607f62fe81c789fe2dcc21c404780520e9c0058759074e001c014800b10760d0450a91ef008e071c09b928b022a4a440e485e3087635fc72392230dc64764422884b100e1f7c12381fd18c6317c7e38c4683fb1c3451d88770386150c9cd83c10159071e01483a70016011c00391ef142a0d0441d870d038e14c42ff91c303ce14ec9528963015a02945b984850bfa078c10c8d2d1afe0fac86a81c90bc6098413280d5016221e45f68d590a963c4c4e984830ae60eaa0e3c3a70052002c02381c715a5011e1a0883b074e001c36a8569004e011c1b286bc838f00a455383a7000e300c8f7870d0052002c3708845100e0d045358ad9298a393c1e086b3077202b44df8d7109b9033e29891c312c502b64ae83b6815709cc1358888804f09cc12d8290800f009c2e4802704464aec003861906460b4402883f30156451481f8744804f009c0558341026e045417480ac818b1e2c6a64027815600a401381c706821e7c0678215099613440178250804f009c05583411076001c1768029018a07f4115861712f6515415141fd85da001c062802701560d0441d81c703fa0d8c10c82291ece1b6c82441fd800e02ac1a0883b00520a8c124828306361b6c6ff81fd2a55092685582488547382c10a80cd25e903161388d831f764aea013c0ab00520bb41a083331076001c2f0827904e6099c13e92bb0eb2002c388914713021a3427d8b7309fe1b6c997952b0aa211a40c084770ada148c29785430a2a29d407f836b01a63e7c16985cd00160a2c1d9845f0b9e009c4b780c506e20a8c2fb45cf994618c464e45cd876e2c9c72f8d1f0fb60f047a4885b10c6201c3e5857b07f60fe442882ad1d1115b67d192a51cf24c8a23bca4b183a32fc64a814712dd11a61a981fd04390a8e3188c2484b34a3490d92a4843b4d5c066879083ff244c97440ab800e19ec05580070052071c1a081ff0ca637fc93e929083ff001c2ef80290682071c10e85d301560bb45d383631d8a02b2055c0070bbe0d0441d81ff04b2088c191861905a24aec9d88051050648ec055425980520d0400381ff0ca637fc14586510c3e071c00585df0666087493e82a31a3a4aec8eb801d006651bca3886bf0e22260424591471afe) (ReplayFast.packedGroup 6 0x33b44258727108a206c0a28a4319ce177443b43318686043c00581dd02ba0a9c187800b03ba1c544de86c70dba21143d49101024a50740c891d525be321c05c8a3d0c5221dc2ee8ce0861f1c540038bc9137a2ef2153c15d27de33c400393ef0d8e1b744228343021e002c0ae8bb92192077442588170f52440451f8125283a06448ea92df10ee16246748cb3191224ec9f28ce282bb043c1a1800b03ba1b1c36e884b0e4e205c422836f02ba21143d4837482bb043c2af800b02f2057438a84ef03ba0fd49f786c7000e2f244de8b0d141e2ec40a383310172136c00a86270cfa2f3c17f85dd127638a41878f211ed60ecc8a782a703e2398a1b7c10f0abe002c0bc815d03ba1ea49f7800706de0dd6a2b93d686df282c5d6817f27ae20340a38b9f0326225c8c688b523aa25ba1afd0c902fe2c4c8f791a3002e1bd487d423d867a08f49f14331973e0a164de8ba284af1c5419894e30a6e1a2a126d1c523c108ae0eb86548293136c5d1410f84564c6c115824d0292178430b91d71cc21c4c196864d28aa095c087424d800e0a149ca835f0dba08ac1a18ad909de4d041b785dd12760c3c9ba8443088a4b7c54e8acd15f22a244f183370306051c17580351c620f0412680b509463e1c2a58f6a86df4e54425881706d32b3457c8abf15d64f94578435f850a08ac1978ad8850b0d0c1af82850bba449c6058845108642dc1b084ef061e206c9a0893b088a110c21d85dd0686001c1b48ac314ce2af45488a7d29f20dbc31c43698172136c30f8e830892174c126818300690d86893884b0e4e2adc56b845515b90a161af834306c25544425872706d210ec95f8125050a0d9c24f8676850b52bc00380b90efa0a121b7c2a722750da6aa8884b0e4e1f7c422881b295e0d961b28abd028a2aea1b2c0b909b61df42398ae908a22b2a1b0d4af06a50d7e115834327920d0c115835d865e300c1a9cab701722b543108ad6868708ac18dc61321910bb61ee870f0c26158c932887108290ba614d83fc857b08c402a86a08547158c76a82308457002c4bd85dd0456002c0d28edb088611148a8422b8016158c0d28223042908a635e92e9146e1d7c15080d1142d088e005821d8c2647ba10cd36114ce53a4551421589f23f12108c099206d07f6362899883cf473c71541c78cb255ba0d4c4c509861c1a0d1c4131bb506662b488b082731eec3fa41378cc2197c06941318c2219243a640c58e1e0f84a92402389de3f6424a400780460d041cd8006804f044492c4007804e04dc01180070daa009c06283411076008c0f3813128610316011883b0682001c013813902620dd410c831106a60a8477b84fd127646ecab040278046001c36a834110764a7c95d82190446009c139825b21da03140bd916b23b2492498f856a818b4aec003929f0046009c95d822b0446031494f4185a0ae41340cc85b2821f2e2c1414047a4961c1a011c02306de011a067ca230391011e0c2802321b60d04963810f21da060c06782ed06ca0ba494f883b22d608ac023802903460f948c082590782060c27f835d042211ec57d8af322522bb20d1c6671c0e246a0c2c759021e008c86d82291076086427b8343090e147c94f81310682033c17682a3073208e401190db019e011c115820115ee2b9457d850715d904565948a5a819f008c1a092c721b608ac94f8229043220ec1a1810f09ee00a438680cf23de3f6429881c70a762dcc27f861d0392120408a83eb254646048698906822b4f4c32b8706821f011c087802305da0d0486d8219258e4a7c10e822b04021d642f1811507822b645698afb22e22bb208ac0470682436c94f88c9073237bc3b4825d148e2902087c3410046436c114883b04324254963929f043a04c4489834306a600a438681fd23dd03362658700815b0c6c01a40a58d6e15bc9f9405da15602c2011c0a5026e017495d80a500460e9c003853102fa4d2c10c822909ee14648e892be81574f449ef4023814a4d2c95d82290fea05ec8b582710456086450a8341074e001c8f78023008e045421491d9085a02ac83e8cdc81571c3430e80ab015a150c43b8a4081570ecc4f8860e814b0334055835f014a088c01183a7000e00a438686e70c2a1c3429d93ed268e14c49528837231a07240c28b7b1f7646c425f80332466382c14140cd86c20e9c003870d021e02acace835f014a03341118023008e00a40d4813123de20ec1e183531c162ea484a82bd05060724037807d017e45940e385510346296c3f08a4a83470af41418fbb09fe0b0c0d18441042a1f920d1c2bd21560b0c1418fbb09fe068a1b0c0a50446008c2cc410f81560294111836a819b008c1d38e2681570174052c0cd01560d7c1b1810f014a0e9c0118029000e40c438586e709de14c4acf92a516e607240c28b7b1f761a448d882830066382a0c2c7d722a645d450f40cd804602ac1af83a7008e043c0528007019a087401981c908ca35fc572844115da384c56740cd874e40c400340ab821e02941d38007257602ac062c341257643b410c80cd045220ec0c28a1510760e9c00392bf018a10a4a17418590b20612087c3a7000e1a54052c3a7000e043cab08047014a04e4098836300462334148c4ff0d4508564938cbe821f02941b1802312f604e409883a72b3a0d7c04e8029008e001c386810f2682)))) (q (q (ReplayFast.packedGroup 6 0x1052098c10f0162001ca5786dd108a08ac09883c1124a482c291861d0db60a7441b92a5076217e49744131821e001ca5786dd108a08ac098854b0a86077c0eb810f0162178c48c90c90c3a08bc09083bb077242ac35d828322ea452a117c837254a0dbc94685fd1eea0bf41328afd068a1bac4a5422b86d62b9a098c715082902c619681310bbe02c49a783272a661394271865301a60f6c0ae40b184560cb409886530ca202c4327810f0c3e001c60586dd108a05741e090b909122b9a0aec715292e057420a422b8262177c19680b10d3a139427188a1045611dc512422b865a04c42ef869d0e2a152c20a4131aaf208bc09883dd065a1c54a4b822b082904c6117810f01620cb4098824d0a6e0484a43424d87ba4782098c611246204c43a284e30a7e0932058d5790ad641fc087856b0bbe15b430f86470ae60cb4003871509de028c8418c0b0a86141c36e84150a3e21141d9880701622b9c59c8dcb16d115ce00393b30e5915b62b585df065a001c95b869d0c2214fc841456b865e08ba1b8c70d29c50c4610b831080c71b3c031402b803a00aa171c37105c514ee36986968a13022c9514507899222321ffc12f07fd0b1e163921e89fb001c8fd44dd81ce34ea261c34f25f9120e9a28f0a87ab38bc4b1402b80560f52171c2e31cdd0dae403836a845f043c1178482891329dc4ed8bbc8907001c23ecad3295e1b744228807053a0daa117c22f0c3e0cb4003810f09062b9c244872d0a4611f2241d4af0dba21144038007021e120c1b5c4c313b60daa261cbcf1c221ee2241c007045e120c244c61f0e5a148ca5792a50db64e5c26592e9066a298488a81252ab236f2241c22f0c3e1cb4291832d08fb028c9528671016219fc8644477811a3cca1b5cb651c222ce214eca6b15a65044540422f845e1d6414e422f88fa0dac0e0822e86d70cb423e8713000e120c0ef84770c224d041b59082890711f4196871325560f64241854f1b0614bc9a080a301fe3cca241c4e52302455435d8d7a82b356740ac802f0036391c5a0447d88fa120c2448611053912569c294131a191226196871308ed120e19687130829120627785330302146a23ec32d0e26001c20a87590a86420a23bc54b0d3d11a61ef906115a5117e0118ad2887319647a0442d8122507218ac6150b421a847cd808901360c5479991730d72244c0bd92b483cb4d1492881e486d714bc7994231853608c415e836b0036007c95f842d0d72459c95a442d848a45cc24444138766064a18ac29b11460eec9aa84cb06290ff630a829b2502410447c8a1687e7188c85040a3a6ea22843ea914701464afc1d343e1a212212c3938b55165e560c5ac875916ae442442588170d824f9459e439b93b62a320fec6eb03f9043e08782190db21774129936512750d0e5538a6b1c9e2b62153d34109de417a148d1bd266d04f609e81fc84334fbc10c810f06861c341f88290847b1c34380925d0a9d08660878219054e0f8430d834700421b9c11e844508860e6c2b3829728590f86087821906864fbc1538ef50dbe212c3938817108a206c1a3874f07c20fcc676814519cd0fce36f8843216e212c39383f307820edc14583fd0c46447c99e8c8487fb321c8ef936087e74b147bb90b918de1e7439243e199e232246598ce327ca33a21a1c2190686043a1b7c52f090a4a921a1cedb034a110c22290230ac6353c1e1836e85231b5c1a383e90e1238f403342198432043c148926d07c216b41a143e1821e08641f883ef0e161b5c6d683e91c3246a41ce89bb04c23c52148c10f04321b5c76d81a50ac6111422190231df9086677a821907c21b8c422881b10961c9c1f98af505222bbc74a8af887e73bd410c83e10dc6211440d884b0e4e205c3ef83f306ca127ca6d86770c462ba21f9caf1157e2b349f28aea87c308647b988b7053a56340c1945f239d0a7677a86dd1096205c4568ad68453060c44b4219834a10ec3d182191dea0a4210cc2a3054e069408785631db6110c22290231dea1e8c10c83e11a4e184c14e822907860fcc01a42198dbe212c3938abf043218a455d43f38dbe212c39387df08760fcc454843b08a2429c7e384a315b239d40c1815309fe52521f9c6df10961f7c5578fc715550f8677a86df10961c9c1f08b2b18fa31e41248c3487c33bd436f884b0e4e0f845348e4915990f86626958318910f0e1258d2c85a3077491a42a785a20c7c15343a78e2a11f21a9c5dd0ea10b4616883a7054d0b4608782a70c360b441eb83a9081e3aa404f93e2854f043c18d82a703f10d0e1a98ad883f30d1c1eb92d303f20e62153c3a9021d0a465778af915862b4426d84511d0505760eb91f4821f0d0c087800b074e043c1a1800b27de057400383c3290e05ec14882a68787002c0ee871518160ff41e183f307c10ff65be8c1107e71d3c064833528d50f8660789bd18290f4e26d8b1087872f244de8b80874f186c3738f23047a110c222839b052e38321cdc03509fe493a1bad58d112e0cf21b7c445088600d427f833182f653ca187ce49174505760ae810f0c3643246a7800a82bb043c1a1800b02ba0a9c0978291826a4d140ee9265105209e414842a783ba064438a83dd105205dc9078535035244aa0aec3310d8e0d0c087800b03ba0574153830f0dba21143d49101024a50740c891d525be) (q (ReplayFast.packedGroup 6 0x49b445c8ac715c22b9c3629109108a210c40d90b7049a148c293852521064a94571847b29f2188c31c830b060e17a40f78942849b0d1c56984ef284e1bc456f83c1232e46741784247808201740878ad3048e49b457342478456043c02e8a8300822b1c36286df109e1f2c4258727108a1e5445c88bb0bca091c536875915c60c1c85694e91a521c9425184df09ae18bc0cf82b7251e1d2410191fe8083043c020805d0456002ca0f8a83152e2b1c569829d15ce117c7df8adf15c61b7c126884b024a1f7c95f8919053f10ec7e3429d821e017419b83c705d62772126c05d021e169454b4247868e0312115c041021e017455441598dae3eca062d27f22221682058c3c105fe1c9202ec00700ba02c41f480c50dae1c3403085ad274e2b5c12386df0c3e155424c9408818b01741f486d7008208c4344870d00c216b41a186de816301741a380b12aae03140a681590456091e56b85ad286508ae0a6822b28661b143608ad084572bd457491090db221145db92e882b30d1c1188a6b14de1b642b492e8818b5554aab84410932127c2bb8a67046203120a2c33b09b1031633d8abd158618cc55f40b1951a2a048848845100e02c40a68579150a154436c92e88163110453e406189de3f6423a405d80ba031400380610d821b1c115406180820514aab800b0bca043c36f8845100e01842bc86ab222a0564058823114d502c601180b114ed08ae550802315290566aaa820f2aae043c48c86df10861ecc020800b02b208ac26d852d048e240c1e3830b1a8e497a123c23114c908ae1188a7282b30104005823114c50516020800b150229ec5448a7900461b1c54683c7298a08c453040c5800e0314020810f1232178c220814d15de2a6456a8531106e2b241d689df25be270a062c0410d824424421884f0f661f2c0628a8515562a64aaa83c724be10744819553041e03946a340c5a212212c39388450f52210c2a9814d0876127ca398a89117e2a7202ec04100164bc43088711000e017406288b30c8e177c9108f53026234cc1308a8d1f9e082c53b40c580ba010400592f1000e0104005810f016a3efc540955714d502d6a5780c480bb010400592f10c221c44003815900ba091c45986470bbe3d4c09884850d321204035405d800e4424422880700ba504405a41318c22414a058c23115e9028e30885df22fd0106020810f016211a402081450082388c0878041075204c405880a30e2a178c7e78e7b15ce0f8456982ad204e0cac18c81f9256249e41b78f74816304c402083a9247e02c41ef86d7267e359c0fe810f0a62178c7e7822b041629aa115c531150107f61d482531c1e3e5c8c940b1808205140988041075248fc05881fd1c4601020fec10f0bc63bd47e7820b0dbe21141b580b5816a299a0aec6291e2d02c60878041247e388c79b884501620daa0a2c3a90e2a0f5c93b4131a5de0102062c36b255102d68848845100e50447088a6e81634424422880700b9027619685df0ee101765428e1114f90106087804101620174a0f8ae30dbe212c393809d1d72117c573891908aa2b8204ec10f00ba0104a0f80b115c6117c56989dd152e028c2778a6d158e43240a3861d16be24641b784db123a04c202ec0410162043c02e809d028a0c7c75c805d016a198c06283dd02b902d648c8c0b0dbe21143d48361016a2a848808125257e10eca198af4816b1b7c42187f10f66212c3938845100e11549c180b913c22a6c56586a90d564d0c0a380b4828b043caab8a6b0046302c53b86df108a210c40387f112324e0c05c89d314c629a435486ab028e0bac05ac6eb0a15027608780b10082001c05a8eb917922a040118ee7013902d608780b100ba001c5408a7f0082008c53080b1021e02d448c41318fb617f414f851f0766057205acee70dbe2114403839b01724e0c4ea8a790d521aac175814703f90176003805d1d724e5436e8845100e2bc4030938480bb4e5454492a913b629ca020c0410162043c02e8ae31d72484436e884b0e4e211440d8adf028a2b8202ec0b1021e010475c86e31096205c02e835d0dc6212c40b805d123252bc22086e310961c9c3ef884510360d9204ed43300c3110448c405da72a2b641978368808308ac02e80b1021e178c48c8fcf013a39ec14e8e7b00821c541fa80b520ce075c0ef854b02b6418c7a580dd095e01840d581310c4a103412687070cbe1872115c0a300ba02c408785e312323f3c73d822b053b14fc90d8543126616ca115c0070146178c73d804112320fd483380b503ae077c2a5815b20c63d2c06e84af00c206ac09883190c4a1034a4b861d01a60dbc23e41319e32409c8559123201d02d673d87151f3a153c05a80d91cba1ffc0ad81851e96351c774405d816208ac371810f02620a7438a805d06e2153c9018535049a105214ec1d703be3cb48f781370c39017608785e3013a212c393861f09aa131472e84e70cee093407b8a7300ba0a0a115d4af0dba211409880b10cce187c087800704561cb4291847d0e2a4a94132c5f50dcd093619583191e02034a0acd109108a29ac4ed8a808263001c38a813106560c6413b8401292e0564383853726d9056608780b10bc6102417f89190e2a52bc36e840b108a18741158159049a153c90d8a1f10ee2882126c4e706de0a72098c13107ba1c54383822f8a86) (ReplayFast.packedGroup 6 0x1adc70f850108761544a11410d838a002a029c47d0bc211dc02b8053032e02340ed81d5021a0bd42e2927c821b1c4408686110a962a92086c47700a6016c23e8d810a9609cc086447d83e61c449ae847726ce1d642a58f0e88ef07cc003823688eb4ad435c824488d31c34822431385361854189831f142e1ae46ff40db81b6437222fce2b275100463ab87d10a0a12e4008886888bb00f403b8ead01be3e12206c7d9252a103221cd25b1b1d107675f8d8d02c23c420fcc3a902424c6c0fc439b9d5627da1b5c6b306d504861eb8121073510467f584b91fe10e6e1d4871524f104860eb87150752118c20891cd256204841cd44118e2a0ea4208440d899a153a205c523074d102635b8ed52129100638886d707e245341f780d32396139478a41f9a192184c0fc43ff840206921a9c6d9289a176c129936486331b5c5c8417182e24cfc1ef86d703f905c636c85dd0ac251e4129940f099e05c418c866d26ca3e520b8c2530ac21b642ee94791e62503c26783530716109c7ca859102e212aa1fec2372b26510a1f0c6291a010f5699389f2804f1b6401343d38aaa188c9bf400380063b241568edc8787151476243b5868e49fc17192b507ca0ed41fe8321115d0ed62b7817b1226402c04d86a082430dbc09043aba63e123a1d3c88f0de10e6e1eb927703f10dae35b86bb1cd10da695f8135025e244c056431d8c460c74377433f8a5e49bc8794327879244f2192c4db1ae50c469af94e8861b0d1c93f42418db2094c12042fd9672082c5d142eb9fa63f54237898285c70d1c1f4927e858f0f7c83042b980ae08da013c027275d09de3608c5084c30d1c1e14247868e2152120c5df226108567d38bc8842303e47ba41cd82f60ef20e2c007007504fe0be83d4819b425449f40b5896a0332039c2cd1e6500ee01d80b5063e0d8402e403b86ba15d405a803b21c2187409f81c90d8e1794371884513b6210c3d9884b0e4e1f7c40386e907ea11047089305039a136c9b08e830a5a11e425d82db038a01cc32282b90619073619b89f51686091c17e9342827f01740ee835d0dc621144ed8b1d10520bfc1e98920807702d43718845100e0174870803b0c2a2f249c293490402155418f881b1ce60b2414584990bdd00ee02e835d016a1b8c10894a3268a43842ba861d0bca1e6c42187b310961c9c3ef8845100e1ba41fa81cd039210f422093831c22136c9b0847308f24c1435585590a5a12ec070803b05fe38a41e0933906ee085416d813f0649085642287e90602453c32284a7104a1f8c23f41cd90961c9c42288070aea2dd412081cd16f1084687085750c3a211440383dd08722f2c0e6ce110391005e0bf92870f82005a0d1c327237d02d602e80b5063e38a49a281dd0e2a0d7475c86e707b2068c108848d039a064c0ec819105863ccc1de84cd0d720d341ff41cd9d72017418f8e2907b2084424683c10a4624942ba8919268a07741d8853f074e3ccc60584cd0dba211440381cc842305fc0ec81e48347017405a831f1c520f641ed8eb9268a1c548958c0b0dba21140d184c11e66472404c8211024a0ecc16482010d1e16f20d1c0b51d720174944912b0e461c54373934503ba0d740d187c10326064416184ff0c860ef20d1c05d18161b744228807063e38a475c912b25121c8c2ba89190762068c0e6c2611d724d141888215039a10ec9c28cec84c3110424a41a380ba0c7c71483b1076615d475c89190e2a302c36e8845100e10f442587df07b244aca0392890e46135437381dd10da05541e082a5268a0fd449290b90346166c1888215283a07349d8843b0b024e1423c8473147a21dc19f807304ce0b6c18687890f4245843c0845d276a3c9210ace1f07fd07369a28f67013650720d1cc0b0aea246402e85e30756080416493b1058e062c65788771afe179c51e4155a32205540c840b586ba15d4aae805d268a0d742ba80b506560c64168817b02ee034c60586dd108a07340d183c108020ecc10a852309a21324492860f0ad20daa10ad12b09064554515860f026a1d8a0d1c05d016a0cac1ae81cd05a24b7c38a86e7268a0c640bb80d30aea24640ee83f508c609e413b8261034644ac2668878839b13fc8f6941c8347302c36e884500ba05dc0bf82ff0aea246426a882d015245544908a5d06d630447c381a31bd2037c0e687730e66439410a83b70d72183a10ac5fb05420ed410a83ff141221dc76c82e31d4d02d61ae8575123201749a287151c520f6c37380b5017e0d9429e82ea86cb03240bf8b13101a04d48a8898c85d702fc02e87151c520f641ed83c1268a4a248e4812518161b7442187b3108a0bac5de89db16422d1ca3689f885d7302c36e8845100e0baca0885a516290bae5018b7527061aac1758ba4816b017471483d907b60f049a2835d0aea3ccc168817b07660d94895852309a21324492860f0ad202d21b2c4c522aa28ac307801d026a1adc2b48423195e4a7428041e589de07921b0c1dd10510d76389881f00ba556401243459caa168c7434343853637fa193c2a100310bf61e08438853b187cab2405d800e0172126c50100ae480409d4247aaae2d82115cd7f2b25017602e81ef8b7e010202ec05d151a010410093fd150a008c540405d808208048848845100e1604220955514f90106003805d021e08ac020824715a6))) (q (ReplayFast.packedGroup 6 0x13c05f85c90b9b49ac7f445c98ad63fbc2388da30b8b03ac2dec4a11ca5013e2b58fef01aa134c7f580f501d603cc03284ad08d63f847298f7f1fd23fcc04085bd0e7a013c7fa82db0e86066c0ce85c19ee237bc793404f81ea3f842b58fef01e63dfc0758e530b7a1cec8be804f0ad63fbc05f84971fda16fe21491410916111c7ef85e50b1a4b847dc45bd809e125c7f684290a0e111c692858d1f7116e68a08fde8b6713e42d7456b81e203dc7298da30b6648bc2d980fb1efe03542b5917a8b6703dc6d180fb1efe02ec2b645a3996e05949c68ed28b33435c2bbc49b1fd915ce6d18f7f0adf21ec2b6ccb700d305940348ed28ad70684285c53f1fe1141e27f8ed282e30ea40b843a782fe0a6c1d341e782fe0d1c6a783bd0abe563414b81e70466468c19e440b860e50e21a1c34315d90e9e37b8d528687142c1d38ce507820d0c635952906e61aec6129549078e34421d3cce506a20e9c33d871126ba33e472c85071a22102c46e885c874f0d0c6358d0f074e2d8c18383f90f8642dc2838d110817339420592888a0f4a2c67243a7868633940bf80c925124a2c4068cc7024a148c37b8d1108f6224c6858e09074e4dfc42d86ab27a910ce962885f0e4e3e0c750843312590d0e576850b03f2309419b8a530ad604941ab87a70f66331c0fc8c25066e4d0c1e083430a0d15ae0648ce48ab30ea4964450b800e2f32283c1dd1c52064c07787c124990d0e0bf8ce482670d0c93f82fb026513de06f920486f7001c5e4416d820a020c03284bb05b644fa001c37b000605b2096c01d02591396042922c89bf1d9491544d9985e00ec60d41f9868e4d4c0fc44d7838243e2189c31319520724653810f062632a40e48007173e329c100913b17f21b5ca31834723de1c34309861b290a49f2247c70f07e70774a4e4313957e329c1f98c3f0052123c1898918891f0fcc61f8029173e329c88488450f522afc247820126562fe475a8c88891f043c65343f387e60f0455f83c717f20dcc64443f387e62afc65389712172249480985230386123c65080171911123e653861f07ea179464d947900150fce6538abf1232001c1894319a6761af2151cd4f05450c4e5cf8313192607246549411166a25c41da4313839232a436086df108a206c3d4880719262e7ca08896d19421554a1993490876083c21f910b0932051441e4219a6123272108c3f3043230d4108831317de0ea418c4313862631dc63f8401892a44ea108c219186a0c4c63b8d21156a31f46408c7f042231e431490b907823e4410c8c35171a0bfc71442198432320426b831318ee255c200848f07ea002c63f44d798fa123c63d821919020fd41088c7918fe12d60059465223d123e25a8c7d042231e463f848f0d861b7c425872729d22cac1898c77099f089c08744b58432320432484b4891f0c4c63b821118f2187cab7828b096a31f42478b2b18fe0c1c36186df0a5a21143ca84a30565123e1898c77044e123a25ac31318ee55bc86287a300a62ad210cc31318ee084463c82190c524fbc63e42198432192c5f784b518fa31fc1a3821118f2442485c884b07821c9ca748b2b076e0c34145911f18f512d618993ef18ed123e0878c7e84330804108831318ee086463f4313862631ec247810d18fd123e1088575039232047c88c79068e31fca7b86de862708442ba81c919023e4463c855318fe504459583131af24bc2189c575039232042478c35042231e463e8629099e2cac25a82ff062619e4186882f07823e4a267c9db12d112d61088c790aea072464086290b420804325917117de0f04186448f98fe15d40e48c8106a200eca088eaf16550fce0038b9484230fcc0e48c81091e084430f8c7f1232094c36c90b90782498a247c3f3091d12ae14592d089131f642ea43f38bba4d3463f8bef000e043caca8b9484230fcc2448c7d116608442448c7d091f31fc63b824700b9122663f8007172a1224595848f2aae31da247d479000e2e5463f8bef066e123c42287a906aa1256100810e891f0fcc63f8de121ae402436a9109190112261f98615028619cc63f83f312321b64129819887e7001c5ca8c7f07e6122463b947922762fba244cc7b0aea15540e48f2b19010fce63f8c7b000e2e54100810f18ee07241058c8116561b048848845109650cc63d8c7f021e31dc393810d103631fc08781c9190231dc2aa83f30f0631f21bbc6cd28a20dda1bfc37f0759121636f91090d86327a108c5e10421120e119821f006912068e1838a8423120404786170e2226ac34c918f09964e5c9fd85932752016c241851504223e8a241d3dd0a36086c27b44818c2e120c4bd821b0c2e120c7ca897b097e4ea42408837030647420fac6bd03ea047c8e84483a3623944a304481811e158c24087110d3626ea240c4bf1f2a14cc9d4447d8b4612ec9df42f585ae4052123c759021a1b6404640c19a46091a046c759021a0bd404680c108fa140409a919720bd11f62ef87590d0a0432060c759021a094c2ef82f50ba2177c3ac810d04a60bd4a0784cf0eb204342ef82f504a649aca07408d8eb2043412985df05ea1744327940f099e095400385750116023405b80c11e0a0274914848112ca11f2240c6bb271e0e8a23ed3410b82140419a81250dc621149ea88fe85eb001c3ac857505ea3c147c0802485eb) (q (ReplayFast.packedGroup 6 0x13e6f98f268027004c793815f009e3b4a009c0131b4601be00095a900024c2c9d88fb91ca63fcc13d8fe11a9648947f3404f8026368c000952c8027004c03781c3196e013c0de806f038615b2027c06f038637bc65b403f89fe3fa4037859926e5004e03781c302ca3b4c65b83472b39003608d8df2800300047bf803f1ca6004c7f885c90b9a3fac0068fec800300fc729856b1fde004c7f884af000206840278fe7071e3c9c2508fe900e214a43fd875b1262141a038c0131fe202fc282926b1fd5013e0098ff1034215ac7f781c3007e394c00080d50176013c0e5816b07ee3f8407a8cb70236055a027c0131fe206842b58fef010212bc02780d50ede1ddc3fb87ef0a56212437486eb0ce6125c7fa94bf1fda180c16f85c9100601947f5403f8ad63fbc0098ff1095e000402780eb01de03b46d18fe11efe017c01f838f1fce0fdc0b584190edd00fe0768f7f01d603547938cb710561dcc39980da8027004c7f4856b1fde17140098fe90002150c7bf807b009e15ac06a8da303a245ec22e40138002150c7bf807b009e15ac7f780d500e2368c07a80eb1fc2394c04092551fd60194256801309fe3b4c0c7803f02da025439d841910063f9c16d887d1fe9004e2a180711b4603d4000804f023e0e3c793801313b1047e7f08f7f1fce103c8db40b788523fb203dc19f033a3f9c1c78f2680e3150c7bf828f1e4e067403781d100be00042b58fef01aa49547f584ad00f603bc7f080b70e6643747ef81fb0502021c0418fed1ee2047c0384281800201bc2a18f7f24aa3fac03d80ef1fc2017c1478f27033a15ac7f784ad01aa074405b873321ba3f7c14083af1fcd0a0603785431efe49547f5807b01de3f842b58fef095a074402f82810e5e036a147c0010236464a0e8c54300021ae435a80bb00ce32da0b6c0010d721ad435d82a920ee3f7a06dcda3016f013c8cd4013806e03cc0098f7e806f368c0b085068027057c283400185aa394c0008fe90ad612847f74001802603cc7bf80f51fc20b5472980810ad63fbc06d8feb095a019400080d5092e3fb4214886f1ee213fc0cd8ed323e605b43b58ff50e8e115c84f401385aa368c729804f006e000416a80b7017e02f403d8f7f22423f843f682d51ca615ac7f784a11fd2000424b8fed2952144406d8feb095a013c06a80bd09c219947f986731fea4e5c22b85af0bea1af437c801280f7394c6d1856b1fde070c03d828f0ee612847f48e8d092e3dc40e88fec85ab000402780eb01da368c7bf828f233615ac7f780db1fd612b402780d50e5e1ce43f784e10002036c07580ed051e0b547f48f7f01de3f842b58fef1fd612b4032804f0ce619d47fa8ff308323f9c2d9920288330f041fb8281081e250216ac0ed1efe03bc7f080eb1b4615ac7f78feb095a019402780d5017e02f401e926100ee166c39c87330fde0b5433986751fea480c3358fe7033e4c942498fdf0c063fb216ac56b1fde12b402780d509c10a3e7bf85a31b45036e05f80011fe6275c90d400180021064729400d801a03e47f080f31b460204032856b1fde12bc02780d5017e02ec25084571fd23f7c21482d50916179406d916d232a1d0c9d081a71e4e47e47b840db85520b54032828f25c2078c7dc91d1006e036c0d381ab1ee204647934457894245042148fe8883315ac0a8c4a31fdd01ee03781c3009e02ec0a8406989fe3fa2006cff5001a3f8407a8da301f23dfc032804f0ad63fbc05d807b00d221243f681518e6615ba034c00d1fc203e47bf81a101ea368c2b58fef095e18ac31780690ff614aa034c04f01764584399845b10f601a4793407b9efe02042b58fef009e02ec03d872f0ae5003604080650ad63fbc257804f01aa0b6c33287eb100644cc0d585c0800305447f580651fe2013c2b58fef01de03b47f08f7f00023fb4043800d1fea0b6c33a84dc801b3fb42b58fef1fe2124c7f48fed010e03b47bf81a101de3f840758da300ca15ac7f7804f017e02f40068fdf05aa1c8426e859b0ce617cc33592190391003602a8fed01da3dfc0778fe101d6368c2b58fef001a0ccc15f91db08ed0cce6d183331f71003620f808700ca15ac7f784af009e035405f80bb017a1cbc39c87d105021fbc8d784571fce13842cd85050ce617cc3358f270df61804033400181da3dfc0d080ef1fc201942b58fef095e013c06a800109c219943398ff31fea16d47ef82d521ba00348b084188b6b450444e85b5263d00360778fe100ca035405f800d08361d0c7f4916d00aa16fa20cc04f0ad63fbc0778fe10cca3fd425780d509c219cc0768f7f034203ac6d188230b3622742f98fdf0dd21db46a8400181da3dfc0758da300ca15ac7f784af009e03543f687eb22c200040778fe101d6368c2b58fef017e0b6416d82d51fce3fd47ef86030916106498f88230df6166c3cf415182a2173c7f6842f0b92394c0778fe105b60b542dc8ff4806f1ccc01b45cf8ad63fbc24b84931ca63fa40778fe105b6173a0a8c56b1fde3fc402785c91ca603ac07780ed1fc2175433285d11fea3fcc7f6815109263fa22eacda300be3dfc2b58fef095e013c06a87eb000300048998cb71bde3dc2000c05f0fda1fac399807b000201da2e8c04f0ad63fbc3328ff524863fca2e7cff502a23fca2e6c56b092e3fba2e4c56b1fde02fc25085cc809f) (ReplayFast.packedGroup 6 0x3f7c9b884e505c21ccc9d090590ffa136c3204037800213347f88f270356006c6d180e31fea017c0078fed010e00dc39787330eca233c7f383b31c6e3dc201bc01b1b46038c01f8ed30072004c03a401b806e4ec40a88e52800300447bf801b007e3b4c00980011b4600e4027809f1ee2150c2a58ff11fde134c0d380e32ae900060088f7f003606c400095a902ad006e793801b1fde00de00880368037003c7f680111efe125c2498e531fd201547528f710036038c8f88da28037135401f8ed300223dfc00991f11b46134c01c807709be1cba008c0130022068400d8fef01ce072c3b980650036054472980691fd2000402a9149084e111c0a18fc080cb006c0a88e531fd601949d884d280cb003c7f6841f0e66458400d8fef01ce00fc769801300da019482c8da280d3006c7f7800f016d012e20280a08037003c7f6804b1fd2126c72993b100350196008850500dd012e863801b80f2368a008cff10022006c28581510096134a00dcff10a7e004c01f8ed31fe201a46d1803901be01dc39787650e66029c0088feb02a2394c02a80651e4e067400d809480cb3fc405381511ca60154044821100223fac0078fed0966107c009803f1da601a46d1803901be01dc39787d108b21b3c3998065010e00040df8095033601ec0cf8f711fce046496f90b1072a3fd4215859d006a078c38b810702121abcaad40958112003c7f684b300ca021c000880305a602540698fe109a23fd427282bb1fbd01a603480a79fd2003c7f6853f00a7124c7f7404ba762394a00dc1bb23e63dc2008c4cd08c210c401f92550a01003e057801b1efe004c0298fef01ce003c2648010801f02cc053801b007e003c6d191e523aa15040c8859f0a2a1232007c01300a63fbc0078fe91d5a1cd43ba84ad00ca029c00d8f7f01ce023c000804b01a60b4c06b8f710a2a21bc29e9165003e10dc09b92812291035e041819b09ed029e00d8f7f00a63fbc073801300233fc40d081cb01661dbc0538013001e3fa43b987331d5a368c7f8801b1efe0044037c06f1e4d029e0078fe908d602ca024c67b23a9006e2a58fef0166004c0078fe90092368c756873301c6017c06b8e5301b23c9c6f9809f0362006c7b8808301b6069c05340db895a023c000916305a6034c2658ff509ca0b6c7ef82bb1fc103660278013001e3fa40248da31d5a1cbc3ab8869014d013e01f8ed30202040c02740498002035c729804900f9035e2a581508167435c7f5400f801e02be729805302a1029e2a18ff0813f04646f94053a1ae014a007c00123da392c9f6800f0a923fba007c00123da10a47258575007e3b4c0348da30072435c7f582a5011e004c23780e300ee1cc4897877902560404007848304263ee2034c0010475014e01b8feb097e000402980791b4614fc2738ff100d2394c024867b229101e606f80790e6a1dd4009853f110e3fc203cc03f21ca3b4a029c03f1da63dc4082819b089e070c0298da301be3dc40cd80130395014e7b8803f0002014c729804903224512034c037010212e4032803f1da6004c00081a101b248140e582d30ee645543ad81b71e4e14140a74053807e3b4c009854b1efe1084746404b802606fc0da8f2710563dfa021c04b000e04ea01fc069007e394c2bb90d7008500fe000803f23cd010e0298fef008601a2029c0690a963dfc29f8ff103420004a968da301be10447f58065002611b401e80770e5e1cd439980110eea3c9c0e781112b3a055c72d888b07e23f9c8b183c91469010e03c803f8026000401f8e53031a062c7bf8f71033613fc7f480431fde039c0e587730e663ab4a968da2808713fc7f4803f1ca606347bf818b1ee2066c00980011f76368c01e80df03961dcc39980771fe64dcc3499310807f01a401f80dd01ae3fbc7dd8da2807f000401f8f272a5a010c21d80130002368c2508fef0a963dfc0ce882b1dae1dcc399887b26e63fcc26084e71c66014c7f0403f8026000408891931fe254b46d184a11fde152c7bf81a103961dcc399803f10f5025600080b305b23fd48588fe680f3000425091e71ca5014e15282a9055a3f7c0298fb8806f152c7bf401380263dfc01b854b1fdd00de03c803700263dfc3ea800100f2004c7bf809f03c2036c05380af0e2a0fd401b91e5012a3fac15281ed241a0b147f08e6b0665027e03c803723ca004c04f8f7e81b701e401b80131efe1f5400080131efe00dc03c81d723ca368c071871507ea02547f584ad00ca48340f68fb905860b1406d409f83623c9c01b8da302c2027a06dcfe122463f7a03cc03700263dfc06d8da301c606247b880951fd612b403280010a8615347f886e7034e01e47f4805522ba4b5c8a483331fc20b0c39990dd1fbd01e601b80131efe06247b8818d1da6036c6d185431fe2069c0b08f27036200e404a84d509a604140418feb0836038c256807923560efc39c82d30926399c3f790cf1fda1384265862b1fe9036e9d88036812b00dc9d88094813f027c76940959b4602547f490d7016f124c7f64095806e004c7bf809f1da6058479381b1001a056c1b58fc100e316c47f94037800216f47f480711e4e08ec01b407180e2004c7bf800103623a440ad81571bde046c04a8395077102567cb840723f901c62de8fe900263dfc8f885bd1fd20a1c13f858d00b6394c24b80b7088d))))) (q (q (q (ReplayFast.packedGroup 6 0x47ba001d3470a621c34001804303b6061cacf851d0d66003c05a8010808714c403086b30a324a34001926d000e045c021832f0a960eb427f83a5009e241c0678069821e2b02001d26d0006001c1d24003800601a40368531065e1c3438388950d66567c0d79347026e002c28c84b725be11ec30f80070392178c04e83ad1d3502761a18719185e302400a881314ad01b60348531112a1acc28c928d000e000c19780fb01e60eb40674069800601a403680bd01e60cbc003806f875a178c760406d83660cbc9a3853100da042c2658d5503c101b60d988f5065e01ba034c32f268e03e403681b31bf201a447a806fa4ea0782036c0f90a621c3444a87070d660bbc28c84cb00dd000e19785310e1a4fbc00180f927da011e5878046800714c4952853100061c34383832f11ea1accacf83b32ade36ec0bf8e7880074fbc9a384cb113a01b485d866b090e01bc07980ed0006043c9a385310901000e298935123862d7c9a3838b13ca000c53a406fa68e14c47ba810b040a567a036c4cb0cc236f2034c53909964a92032c1372085017e0038004809f13bc28d92bf288a437a002ca0d000a281402780e31415013e9f78a05141a001602f800500be04340278a07179215540328a0b17a2283c79582010139017e034806d141e017c0e287cf00ca282a02fc06900da017a034c06f00d2017e02f8a0e80d301a4037c0652af2282a032c065038a002c02f8a0f00d201b2032ca0300ca283c163805e80cb019403681f900d101965e480050e2a0194507862307525232032c04f140e1b6400283df03fa4cfa02fc05f00ca281a02fc6d5000a196402f406593fe27f42cd8e11100e20c40328a0b14063efc002406589b642b407789e8800b28340028a0f009e281c032864f1416187c03786c5140101be5e4855500de1b7c422884b00a7206c39390a0800b0014506404f97921554506810d020244644228843103642dc0298a0f0c62013a029c6c300a504065068bc90aaa043488c88451036040c50789890c3e0402081ca0d2232211440d8bc90aaa043431881018bd60a2c969406d941a01b407a89fc80db27a450686c111062204884806d1096213c50387270f9627541238a0b060e53a4316862f298a14b469483cb263901b6506951713fd01a650689fd00d201b450393fd124a080429180412512280a036c29b1d3e187c03640f583f20712077ca07141a545c2678a0481c727fc371884b0e4e4d8430f84db021e19f407189fd06362f243108455140e283c36a805e81c70c1c11389e881bf3ccc957800a81bb001c5d040dba606164a06cc3db0829035e1238040816f05fc31187d31ef60a2c23d8977077902ce0d683d0815f188c21940a7ab3a54040ba409f8c524dba04ac8f92ac9012e0c987c101e2012a03dc1c1108101e6716886e80ef089c15140758ac6091410f82331dbe121c01a406fa8662f2201dcbb9007601d403b8bd900de0f0403d8079106e148c396821524ae2a2203dc4ef068e4b9203cc07717b2442442190b7108a206c01d810f17722f2c03c861f0e5a148c9448a8880f301e46f092a529922f2203cd44508f614549878bc92ade07cc09f8a8880df01dc5ec8bb90076043ca22890b2172249430f8523254a01e410a848700de55ba03cc03b00ea01dc5ec8e1d217101de03a926d177101d601d810f17722df49ca807517b21c347ec853116be2eb49528b9f1416435c0a386dd10861ecc3f8807707824d0c29d833508a24ba436a8bca80ef1f345e584511e8609cc7b1407596fa2ee401d810f288a01d438a8bad2192163c2c592bf22122d7c0928b9f108621345058bd30f661fc4394814703863d6c0b4846d275614ea03acb7d12162e3c0058857078e184c2b1861f124a1824819852300df07cc8e1803480772ee42778bc300de2df4086803b00ba2e3c8598843216e11a45ec8ded0a464a1a037cbc30dc621144038bb900de15442a98bcb0db201c61a392e880df4e0c189405180a2044c0c5813a80d30f041e3806880db283485c8857078201a618689fa80cb002c36b805f91ea280a029c6df108a206c5e485550016014ca3285ee80a72f2424c9432800b002c5e489fd0d824424422884b1086206c39390b7000a014c502943300be281c24c930e80bf2f2400289e92212211440389fd0016206c4258727108642dc0298a052692155444d8a0b04021b64046804080a727a44428053140e1b64129810f28f2158410d861f29d24eb450583c1289a4a141a391d902a60e8a029cbc9284e4c3c291847b254a280a002d109108642dc422881b100e002c5e4834700a600149a48a0502864b7450340538aaa156c5028143140d001610082a500160d1c884884b102e211440d836d179227f402983c107920edc1458d4514161e0c50386311c06544480a844d0009014e8848843216e1b045e492c52172282c3188783140d013e9d685eb007f0f042554039959e114456040378d6e161c280401f8d8623142d4401b88a615742d340138066007c11b4011a176003e29888f505f62252006c70f282d0006000800f08c210c4006803f0a01003e0068fe90002003c7f684c100a50036000842708c251bc7e080111efe013c009800d208e0dac0384013800213347f892391fde12a42cd8f27006e06ac00d8da301c63fd402f800f1fda021c01f8ed30026) (q (ReplayFast.packedGroup 6 0x7e448791eb1271054e0a88e29063e23ac0a989d108c638a417f8087010202141d4832d1272273419b82af0566082c3c989b510220c6c95989c882a7000c4d24061917a054c04080851cc619c40304153810e02047454151800e243a099c3410265053e00d8ba081d735bc31186a51fb501f68ba807d01d6064a055c0ab083900ce01986150ae20a64095414b806a454472041378bc6061409b413f85d6260c2388960826f178c4bf412b8c1240f4306411f83a6105208dcf9f0442335208cc413059104461e1846082171b5c44a41099cee47ba083c357179104167868d8902c23aea081d3491791040600383ac81f71b1c45340f988820c9202fc0f9145e017c07d8313000e00140808a1102b2006a080c00701f60c4c07c8a2f00be02743d18201000a44ec519405f946603ec080805f0aea072451a8201062603e4517941125e227aa080c0072aaa001207dc05f146619cc07d809d039228d4884884f0f9650444f58a452aaa080451980f9145e03d41a380c5143903ee519849501f228bc30986e70aea28cc386913b003503e602f80f906264fbc2f28a330392027451a91090aaa04347959557109608044f5861906461e0ca9a8631145903e651980f90392027451a8053a21215543608623108a212c029943281f32764519857501f228d4884862329f2210c85c82ff216e0f047148a1d29de006a07cc003145103de36394d280d73b6c035402f8ae20982015c02f005503ce01d8bd6814b158c05240ef9c5e0a42076c61505d1030e2b480c2807b1b4c0a5401b816a027400d803d001101a69a9940126ad00f61a3803d26a601a40768c8b02fe21fc35981e681db0d1c0774069868e00f49a98351021e133c10d90ed02f6160a01ecac1021e08b410d8ab70452110c9a080348013027405a801b001200f4076822700d103b62f085dd0cce0d9c560810f04e64ccc82784a51cf900f604e834701da00f410d810f01df1d3c64540ed868e4d4c144809c807b0d1c9a9803d044e133c19e8c8b0d62079a01ec34726a6346c645810f0dc60804116884512be3d9a004c01b068e00242ca8201045a086c9a98211007a224c7b3812506b6175c3d687a71956328c1a1881929e900f636c82531781002600d83470ace4fbc004810f278a322c68d8ac08013158400d866706ce089c2c2800920d209ac81c40098cce0d9c1899069075209c412d80cf090a42347009003108a00f4ab382d70f521cbc0f58008819f31041838b3680374fbc00d8cab01de07e46208313019e03cc59b80ed042103ce3098edb0ac601ac17440ef8c3e51e410c40ed83f2310418386cb27b20f0456083731915033e65583130c26158c8af8f950b2e2cdc2ee826f04e608b41838219203e40a425285f32292399200dd3ef062607e40878201044e086c10886c5019e006c7ca85dd01d9006e0fc810f04023b6c10886c50dbe21143d4835506760ce41ad884f0f96210c85b884b102e4fbc189931901de235c46d8b23166227ac7e686291eee04a487a81ad0a4a006c19340ef8dbe210c85b810f040207e40378c3b1eee2a8c7d28c3681db1b1436f88450f52184c2b194ad0b2e0804116835b024a2d02067cc4300de2ce205ac09d17fa2fec884810f108a0804113822d0f520d6c5488bf1024a378a04ec0cf016a027464a80e38eb2002a05ac347016a027455c92f91905033e04e80cf25de2fca067cc9500522e6419b85570d9a445455c81250192320a05ac67b013b027448c8c94813b32542ab83130d821b7c42787cb108642dc1a38ab9013a0f041eb90b91eee4b1461c861f191e324484283f8813b54a464140758da218a41e3831080df1b7c422884b0f2a1c9c036d0a9062e53a2006c6d5001901ae03a82a280874cd495f402390ee0e0c5d540118c5251d2007c3371b2e4402001c023000e01ac0018b7b0086004419793470a6201b41f886d720c202a40078fd901a603dc2778837254a4afc97481f506fe0e32036c32f000e01ac008800316f64d1c29883ad00da027417c806f257e02a48638668813b01b403582f92b2e42ac003832f075a000c5bd804300221354343826304d2178c3359219021e06945af8eb3068634fc1648a271472296c51989f708a20c1c3aa406d800e0cbc1d6806b0022000c5bd93470a6201b434385e300de4d8c95f80a9218e3b8413f406d80062dec008853100da01be05d8837254a4afc0dc8e5123c63ac2036c007065e0eb4035800316f6010c9a380a900da4f9c069406d80d600440018b7b0a62003c33086b30a323944280406b8a621c3438383eb0a621c3438388a5065e23d4359959f07661ac40378007075a1464946934700062dec02181b900d644741a1800b0a0601b40089227239208ac027406b80d60bdc8aa80f71d8101be036853111ea1acc28c800316f6010c00885e31f7e36f2036c5310e1a1c1c47a86b32b3e0ecc28c800316f6010c008956f1b7501861a28e92808714c425f84c520490046277870d0086004429882650a31010e298832f00223e642ff839f00062dec7dd870d114a23d438380070d66567c1d9956f0a060fac0b1806e802300440018b7b00c223d426280431b3101865bd85310d6614640038d388087000c298870d0e0a003c47a81b90a1219aa008d27500062dec298800f11ea131427785192b3e1bd4284823d0bea) (ReplayFast.packedGroup 6 0x1ae362898e80c34fbc02d80710106018481880fa80c3020c88c82471179016e003806100b61e540068081010a1e6c468928f13022422030c05b108642dc0038071053618540068083130247bc47d80f3122a1b140c383c1078e0c34478405b8f521e54040808500d6016c030820106b6049495f82b511c5018602d806b01061e540408085021e01040308995120a238a030c07100fe4afc0bf8b13026a04bc8a891a50069016e035800d01061e5403883f500fe0204042843b00b6043c0208061120a053445e88e30ad205fc5899289234645441538d71000647a2030c79500e20034040808511ce4a3c3ac89b080b710ec1a887a90f2a01c403f820103ee016c1ad83552656049419a80c5011a184c22180db00c24ccc6f194f303460ecc09540618b1a110c043808101863a2c73d90d710e601841c4938881b705ac46940c58f520d5435588070af902360b588e680d701c43d4800d010601ac30a8843216e0fd403f808d074e1b9c0208201288a0d5435583350d4e4ad493f8183078207fc82186f30c3e4eb485f89b8811b003442787cb0f5201c40468201018a1aec19a86b906ae03b4a25408d80e21ea403589952aaa020a035c2a304020d5419a806b0f4901c60a988450fd2201c03880db010600341fa800b010e02044b58e11088222f425386d91182136c04689c681b701c404180db24f501c603889ad02164fbc4e3410b810601c44d6810f001a042c4e59109108a1e540408085251e089c4744071810601c406dcffb103901c60858083001a0fd40058163117a01c40a883291c3a26e2038c083001a0fd40058163117a1b64043808502d2036c2f7855100e2265206dc083001a0fd400586d9010e0204042856123ae176c12a834701b60eac80e8e8b057e49f206dc6170ac2176c06d944d23ae020c00683f500161b6403f8087010a0d1c972842b1c561d7497d81f3203905a6041800d07ea002c0b188bd00fe021c04289b1021e08042f786ab133e0d1c972875d200224220b1c087010a05a2085c163021622f40a9884510361e54041800d010202140b6928f223e23f48f7416da7de021c04289c702d3156c2f74163821622f40a988451036020c00683f50016021c04289ad223e156c1f489b125ee17c2085c153108a020c00683f50016042c1a381631329042e041800d07ea002c0b49467010600341fa800b068e4b94a31807f1aee1e5404080850216144c4cf928f11c60a5c204410b810600341fa810b001505a6041800d07ea0fa4005416382a6211440d8083001a0fd400586d7010e021427792e925ca15442f789ac81f744244dc400d8106003437140f5a16a25f2061c0870102021474591411cc500360618845001a058c07a81691036021c042957901f655644d685ed0bde187c2ad88bb117a20343a785df231a3c720b4c08306ba265207ac08301ea26c20b1c007108a1ea40fc8d21010624240ba8936801b030c0b1884502d2003404181c502da3ae44d641878dde3ddc30f8e9f117905d624a932a82db020c2678168801b020c0e2881b010e021495994a5065222f430f800d263626e20b4c083038a211440d8087010a05a495994a5065222f430f816d001a26e20b6c083021e080440d83290c3e0214a5288bd010e4acc0b6800d11dd05b63ca816b8102021415a4169810607140b488fd219105a60b5800702d105ae04181c5108a1e540408085056a08040b58795010a020415a8201010607143d48041021e24a4880817f024a07740c8416b8106043c4ca4169810607144228795010202144808637021e020a0b1c1f9018503ee07a80828187030c07d88d50106020404295571292054c422879502d905460418087010a3bfc88440fb81f605a44a78083010e02140a988451086206c85b815112a64acc4a6830d078242e47bb816282a3054c422881b01f605a44a7808300fe0d1c1719463129a12d414b927b117a252420492e481f7030c48b8083010202140b588d502a2252407d879702db125415a416b8106002c0b5894900d625120b5c083001601741d3894482d34fbc4a4800711e605a448b81510cf623520b4c00711e64fbc4a48711010605a40b589532822167c46a416b82b205a64a68153108a206c93d93ef1291054e371808282a3020404291ea8107232c4d281510f321f243c9881102a6254404188eb010e021400189d102d2273418392b31392487492b416982a21e4c40893ef136a49ec3ac89c882a3020c475815312a20204042928f139a4fbc4da890502a1020e0a98083010202144d2800302fe0e9c4e889c902d238d424e867b139a3bb43118e3a82d3054c4d283a7139205a440c885f000627444a8807f0136026410685230a5e14cc6f680d312720a54a244169810e021493d89b527de186c4e692b323de27420b1c29d1179058695a829b069e0eec1f680648187001c47940338132026c1d3817702f60a6c2d080950066030c1ea415382a6232a0add17300e5054e0ad81531d722722039c615053601ca0a9c15b02a60f04043808507ba0f5c4e889390d9a3e24abc89cc82b723ac0ad89c902a60f040438081010a001c4878161136a4fbc4e681690f260acc17f886d075224e44c586d31f12058a0b4c161136a4fbc4e68087010a2044959816387ba27420b0c081010a20e20adc8eb0102021418d89b5000e))) (q (ReplayFast.packedGroup 6 0x205c39387811d7a51cc25680e902a505b635d92c2815b1b14287402d8dc621143d4802d021e080447b856126c61774a44402d800e4fbc01d80ad005a043c10086e310961c9c0b8817302ea05b45c141758d820c1c03794f9179105ce1878b9282e3050c00393ef00761b8c425872715fe05b670e9360823b2c3422a8afe816742b4a668b92805b001c0168353007500b6339856102e217740169488815b001c371884b0e4e1d4ca3c803b0c3e000c9b08b968153002408740918f7e04a2018d3ef221242d46604009801202a40f986d70ac63b6c11680310716408c35e811d271500c636b8edb00620d1c0664009840205ac3cb883300da555c056828b056a128c0fc86131db608040b588330cee187ca3c8de101220e2c74e8008812302440b5883304ee1b7c42287a906b604940599473226a2aca059d135155502b6100816b0f2e20ccab7861f0cee02b425182b4815b08040b58797106601b4aab92192ade187c33b84d5001219e418080ac8013184c1b6842f204210a41398275120e0022056c1f9045a086c2b18edb0bca08040b5885d06da09dc36f884510961ea440b83550d560ce4149878d0f1e1e043de91250b5202b49d680b30e5902b69718c6c815308040b588332ade187c33b84d524320a940e386d70dd2132c2b186131db6086c116816d0b224a34139825f04ea3cc448380ad015105b68e8834b08bd05ae3d5930c801b003423e4169801a48120a0c00d0281058e006940a82b70034a0d4153801a3a020a8c00d0e3505360068742827f00344014129801a1d2208ac00d10a5044e69f807082070fe4620400183f2000404e810300020db400d4103800e0c4c5d18b8315fe1b0418394f91792035e24a806e8003001c0fc859b0626094c94280010782035c5d18b8304a22bfa06bc00d0626555caaa8b3916461b0485c8925200a404a02dc75900b6035c2ba81c9090a210c85b88451036001c0818ba317922e6ca13930f0a4611ec9528b96820715d40e484850206016c388820b0082207c5998b311672210c85b94270a4649a2081d5550e2215d40e480071746442442292c10205016e2ba81c9000e080402d875902062114242405b84020904003805b0207201c081934913b619ec599410ba09a05cc82b40eda6622ed2061c069018603b207dc3dd091d03d65dc8b4f2aae336a076c31327de0722061c0c31916133c07640eb81d6002a076c1c900d103ae38686d707d20b8c8d49263274e14d45ce40c3991602a603480a901862cb206dc00d0d8e0c1caab899122761c942d286df171a14b410182e7078a0494422884f09621e543e58d290386039c3a4919505264a3c048819715a5030e61b83070392031430f80db0e4a0f04061822281b71b1c3618bf128f23212062c3070b5a2e32061c6d70e1a1c0a05bc5ad00dd02a603481c919161c3c1ee810f07e62ada04ac2ff056101a66468add00d231746798007177a1c540ee80950152337c267810f0636527489d90eb25a6305204ac007177a08040878cdf038a082c2ac8b5280d32b7467980070b5a2ef404a81250152337c9f784cf021e4d8c6788b53040208b410d900100de0cd403440a9801a001c5de8a43012a049c0948cf30b5a1b8442288071352555470884411b9610f41038ce70e3a091c4138cf109b602e44908e8305b612ec322409599e6001c2d686e1108a201c5de85d7222a0804355810f2706337a046c6ad10c1021e38380a90a9d021689580838e2a077420a80fd0352139a040c0031a0d01fe57b8af30c462bea038c9e500c301c452c806127de296c520800314be13bc0bf851f0a3611ec291805f09b603aa030ca4b010229040bf8a410006297c0308a270e2a1b9c2778083026a292c0ee807f00e22964003819305e2225c28f851b25ae10bc29f8a391c52017c9d886cb078204fc18e839b2af2296a041c061144e07749eb8a4080ff01fc40787b1010901fe03f8a4b00e22964100930101031104519407f8402018451393ef14b6020409280850f56020c4fb89e5085a01fa042c007000a08040308a27265607e450d40818402001c0028fad0102020e030931b144d02069f78a5b0402018451389f713ca077403f8091032605fc520407f80c2289c0ee885d0f2e01c452c82b5056e0a2c17f92d3105238a450d8a5f0782530a038c9e500e2227c1b28a4080ef0a6c2b4809502b63baa038c0612192289a030ca4100c2000c52f406b9ef6264c376406193ca01ac525806114b6001c1fa8a390d9601c452c83a713ee0e6c18380f9146501c605b881910be53bc03892c480d701844f2817f14b601ac18389f700ee089c1ba406b93ca28e43658061000e001444f806b0c2601fc50d835f07fe50e203fc9e500c228e4365806b162605fc87f85630dd2227c1b983c107ca4f6485d81150f820a9a035ca5b0dd229645df93b700d501c67d28a1a80d7286c7d293d880c34fbc525907d13c9015e1b184ff04e6015c09d8113044e04b48748f9526ad0036041800d00b72114371400d801a016c038808300c20b8c884806b0dbd018602d80830dc2020c36386c512450036003808700c2016c3ca808300fe003436f86c511bd00360068081010a4a3c484820b136101fe3ca807e810f1e54041810f0402001c03fc16b00b61ea404190af11a10186030805b01064fbc07a805d0105) (q (ReplayFast.packedGroup 6 0x560c9f48bd5106220cc0d683c10f2a20548648c5b28b601d41e48347076e32d41458525092242a49478865012600ba04bcb5127de33bc0038bbb0c2601a44d38f8d0bba086c1008f952632304c20590c918b501e626d800080e7000403c8adb000e2a04039802d03de2b4a03ccac515b62b542d686e11096205c422880700f23844569407980e6001c54093ef15b2005456b810f044e00245354073800e2a0403384011529019e02e8ad280bf001c02e8041040244ec541405b962e2f8c183805b000e2ddc02f83c107760a2c1dc83350d821b7c88a8845024a1e54a34819480bf2f8c1288b1680b705fc606403380160a6c30a83bb0d4200cc020403d807a18c43108d04809f33d45268cf6807b0f8467e4035878e1ed43e2885b21de4d0c01e83f91bda41e417280e50a4a05a2017d12d0251008e0a394ef1f7a240a00dc09901360c341a392af256a45cc0bd8912800301cc00080070036027408680230f722f243718845100e212c393881b006a016c189402380e6000400d809d021a1b8c42787cb10961c9c422881b100e008c0f7805b03f20c4c00f80351932321c01784ef0abe04d40604035a70a188c6fd94cc80470274aaa82010082027408686e3108a201c0e48ca5270a10ec40d849901863dec27792bf0abe016c09a80c106cd006e039800127de008c00d81750dae0fc438686e3021e00b4422820122261ea41aa8125066a00dc0339358803701cc000801a805f30f49418c868037008c2ba84010035008e0038a7d000e2f249f783130046021438a81dd0509008e00384cf15fe2f249f7831300162e0c1838f45005a2e6a000c07301521d6448c81f9015202743ac8073000e00040178615004500be0398007013a008c0e48919068e001c14d92b528922adc14d836f1e06010403c8487288a111c027402394ce555c53e400181521d64039809d000e072401080b500020d9406540018dce01cc48c80b50392008402f854d000200bc01a80970176498c1e0924b26b63c649b3802309f613f205dc347049602ec1c08387077221dc0bd8135019902ee1ce8391148d025e3588b85012e0e5c1c48a46812f1acc1a380071e320a0c1c283fd05420eda01ad3b12a5a065a017c6e7123202741a38211000e072405e80bb017e00bc23380350d661ac450b82a107fa025c913823f06e6032e5969557172d025e1c9839707120dcc7a59057242614148334035868e02fc01780bf0dc621144038313068e119c00380350aa215c42bd857905fa10ec00f836901d900d605f86bd25d210e2017c2530db215a4244400180e624641a386e310961c9c18981c90bc6108c12986d900021af40cc926304f209f413984f109e6187c32d802f006a19dc95784d5012e03fa05ac0731232072401083b4815301cc00380b5019e02a49f7831281531b8c4258727108a1e54054810f040201b406540cf816a0db42b18edb0aea033c00d80730dc621143d486d7021e08041aa83350631033e0398007099e2bfa065c1f9170502d69f7800700e60c4c06580b50d8e035c06740dd9dca0242067c073000e02d40878201044e44ec57f40b58c2615d48f780b4819701cc00380cf108a1ea42ba80cb021e0804995831b1705033e03980070aea42cc065c0b5010a2f72039c0dd1916053c0e48cab013a2b040398c4102ee0c4c0c38b37019e082c2058bfb02fe0d1c1b983bd07820a2c0658102830f053c0e48cab013a05dc1898ac100e6084436583a725122034651852308f60f4a0a7c14f1582322c16593ec829f2b040a781250192322a0a7c07302ee0c4c067857506a2061c08187c519161ea40019101029d061e1e08ac100e631040c387a7216e322c94483730006148c5fd8ded1955061e560857506a244045fd814f2306322a057c81d10ba3502039cac100522e840bb831327262fec19b818707820f7465586cd00be01cc65192c510ba1edc057407380522e840398b3700be061c1e0939317f60cdc18d809d265a1e9c3d980afa6860842039d39317f6061c1ee8cab0d9a0f0438a83f502ee0c4c9f6809d00e645c40578201062a328a039c2a507ba32ac3668177078200a45d08337062625d41a180731946188c1bb8f8303d20b7477d828c80e701cc2b49172830f38a4195831f05a205fc6454177a7de027483e8ac082c308b4087408b869a4692044c17500cb0a6c30a8089059e455c190822500ca11d4047816080cb0a6c30a8089059e08948ab832101160192044c0890132026c0b0806582f605dc0324185810a000c2d686df0e1a555c7278c52830746745a54175810a002a0b9c82901f70774042800315b5021604284cf01f5047e540913b152903ee042810f02e61c3c1ee8703023e51eca4b8085000603ec29b82ab1a5e034ca4381df05d905ce0b98085021e1c3c1ee949c82e702140878003000e07748f7858b0b1e05c436a86b308ca140402b8185156d05c62a29362823f1c142688702810b05c40ee93450e1e05cc1f1811f0a6e095c042417382e20f74043c1dd268a1c3c714815b0a6a021a0b8c1f900060714569415ba41e10520a9d1c301dd03a60c18520816b02d45b84091a0f237b425e83c7066e1f2c3d8872b07f20fec99590ef01ca06840ad40119efa06b4008947305b20c24257809107a1007e314855306da1b8c00f8f7d00224ff485c884b05ea) (ReplayFast.packedGroup 6 0xf044c283b681070074360802f00161b8c42190b7108a206c5a692c5068e0f0496e8183077101d624a801c80df012400e802f00661b8c42787cb10961c9c0038b8717922c0ca4580c7060e53a41e08bb500cb53e430f8f4100d1012602480071771012600e835101ea1254017801d006633a400586e3108642dc422881b0f520d5435583350092338c96e810900d1012600e802f0066002c1a8802d01e900ce00e800700de00cc07a8033134201cc1da8615003a00bc0198c59134201bc66d8c110d8e47bc02493fd04020222024c033003a00bc30a91ef00d2304462c8ce32aca187c42b4033805e0074041804900ca01d4aab8087164a024c01990b92032187cab28c54806700bc4a386e9003a0f04019409380e600bc00e804900ea555c0438b25128e0ed2043c01d009201d4aab80652212210c85b884f010e083c10380dd01262c54470801f16960d1c04b90b90782027204bc5690db20d1c35e84e904a6442442288070d82187c316862f0bb21124000843d1c360f0449287250616025a04ed19d0771025e88488430fe21b0437592970342058c0b481410a19024e04180730c2a13b41da801d00ca020c30a84ed0d821ba401780898b4202c40194075803a01948848843216e001c0178b870112024c5ba88571dca187c03a409380ca022400388ff076a01ca044c02f000e2e1c00e9109109e1f2c42587270d822c0c1838249298a554c5da83c11c362dd2032c01d000e00bc03480c301122e1c0328b03060e16b426d852c80cb0194039408980e600740348049005e555c04480651649022600e80492aae01cc0348087041e081c03280c3003a01a42d6870d0dbe27b459d88451096210c42780b909b6110440387df0e4e1fc43e5867d282615e4239843d21ea0c0c5a586a909760504a83863e809301bc0248069000e2ecc0178c530bca007403980651692036c60686d7030901260378997003a01cc8848843109e42dc04483b50091022600e9109109e1f2c42587270dd200bc6298b49060e522c69480c5049242b4aa983c107920f2c375861f0c5a335c0738c0d250a561c2b481150db2094c1a382791fc617646b8911a8107080400e806f005e020c043955518a5021e00e806f00e644ecaaa8997181a1b8c0b588450f2e1f1c3d48355066a0ed45a490a925b6522a041c201000e01bc5d9801d0106030c22093050d8a2e92041c00700de2ecc00e86c1008e4c12037c007005e0074267806f18b22e1c59280870402002489d8be080df0074087801d00de1b8c42287a900e6133c0038bb902c23b6c100807786b6049410d93631ece0cc41c5406f80ee00742b181611db6133c04180870402086c037909501122c5437186d7108a3f4435e4089816e0072037c0870402007403b808300d21b04037801d099e2c5437188450f520d54355802d16762d2c0ae8000810f043c00e4083899e001c58186e3108a212c3ca8727092a01b203bc01d099e001c363810f040201dc037913b160501de00e8401177101d6ab28bb4809301cc606802f18a60074044806902663b940488bb2805f01cc9a2802f003a012409081c480930074042806900ee012403a831f005e01cc2e59209217101de75c807583f201d2024c02f000e0074042806900e6388c0e28c0d176601dc66c910910861ecc0ee80490e2a08e44de94c12096336a03bc0730106185414d82cd00ed020e7118075803a0214034910910861ecc0e28007005e2ecc60685a5024a0cdc03981dd283a06448ea92df147621dc69f8279248232b2024c0071c4607145d98c0d010a01a403981dd19b244ec2d28715137a08040928cdb283a0cb402485df050500be18d802f003a01cc00393ef0e2a07745dc876108023042017c01d010a01a4039871503ba26f40038bc90ec21004607401d800e2eec00e8cdd00e600bc03480c3088201d45a8820b20fa33bc26d80f9289e0bfc1b08c5a80eb00bc0348cb5003a337406184410e1a47bc0038bbb103e1854677807119d615549c2936f100a187c31087b310220d0c73b8f4118260f04a36402f803a3374374802f18261b3403a8cef01062d4465a80010882136c8dc8daf068633acab28eb90c3e516c6ba4083805e304c0038bbb003a337499687ad10163ce40004075800e2eec0178c13066e007466e867b0eb22d44a868cea808f1104000402f83f201cc00e8cdd20fa269c039802f19d60ed46778c5b16a2007466e80071776082c18380f9000100be677801d19ba1554311802ba6de000200ec01d00e6353c9f78cef19d600740a183430c3647bc0348cb5000200544009582803b4fbc039801d00560f7407d808300e60dc4043402b8056304c5a8801d27de33bc37480c309b601cc62d83070e1a32d405380710202051c7a38f3501fa14fc023402b803a0874a408072803b4fbc6778b5100e601a40178ceb0c460074015939318b60c1c9ec86cb196900ae9f78cef003a01a40178ceb18261b34962885d0f6e01c40038bbb066e4d0c65a401d80e6269c1e0807503ba007435c834d08c61c54714949d04f216542228443237d0076039802f078201d40ee84631c524324a41801d25ae065c27f8279005501d61e0945b005e0d1c1db828b07724fbc6778ceb196a46741a194a5103a205400a8000805f4fbc677806916a2268c309800109b6025c1a186290d92)))) (q (q (ReplayFast.packedGroup 6 0x1242918d53250e1aec1dc82f3009a43fc85d8016809b355423d8d53051605fc0038cff0a2e3e246814049936e05fc0188c65000e2f14378885b10c61ea440d87cb07f60fe40e18191032604948808357183a1aac19a8373077a0a2c02492af21fe43cc7a68cfe809300c4632809916b60c1c97c8d028063001c1fa803118ca01245e28c1d066e01c40bc804d06ae0494064404d983a0cdc0ee87150f4e1ecc2779251197e38540ad403187ea012460e87151d72001c67f8bc5066e19ec0188d031a0e1b3474b83c1258a21743db83791496051c65f404983f23192018c3dd01f626ca005c6d31ab90016029803104da00a41388ecb0092002c30991ef0052014c018826d04e24c2c7658049009a086c003800502e239c41008235023d012638a8416806300a402b831b0052001c002817100a608040189445023d00c6014805300ae3b6c2b1861300620404024812b16be048c1c540499db645442b1861300b6163400081f3212a1af48f78e9d0db60124495405b9ece4afc0f9812a806300140298007040204ec27f80310a7e470c08f405780a600a400580570b16432202bc0530052086c1168005000e016c02e80570a023d9c35d935280bb0004497810b0982044202dc0530052002c2c790c8809311842e384c71bc100c6014800b1f2a014c000805b04e6241a002c029000a0c6c02440058052133c014800700a605d4005803100ba2f2400286e310961c9c02f814906fa19f433b8bcf05fe187c2ee8b810dc6210c3f887b310da38a412d83c10ba6112429d8bb080bf53e47c582ff24110176029800b02ea0804889812503ba4d9ca0e813922920284a3f4031806200a400380530016080407990c90b1e010c00e405b8b6e259a029c10f005100c69f78029806201740148049801600fe00e934106ca4a242a086e6806300a4018800717122f8c02f85a5024a032400e4031806200ce001801c8063001c019805f00622f1c2d281250192337a018c0330052001c018800b0eb21b1c01f8b0516b21b7c421884f216e037201fc3c70d8e531401d89af21660cdc1e388451086213c3d490b70f661f2c04890791bda03dcaa983fb0c7618f487181ab060a05a2019c031183e00a40058a9700b61d6460d40318062017c54b40318052002c1d3801c805300a400e402f89de00fa014c4ef005200cc0178031007f0104115824c8063432438a84ef2682071404280c924a21bd40ee8365251204940ad861d0a460f040188925108a34dc60f4033805200cc0ee8715005e071401f9109108a210c3d487b32af2012402989bd09b20cdc18f8e2914920f049a18cbc80a7049475c81c522023062024c1dd27ae007201fc033038a0214000867b1a0a02140e28c1f0d8e3ae40ee93450e2a136c29682ff1c5200740bf81d9067e037a019c02f038a0104100913b152d00be014802f038a2ddc363800117861b744258727010a2f1c38a803303ba26f45e484db0cfa0bfc20a83c1124a148c4ac801c806700a40e28a82805f07141968713005202145e38a831302077471480d907820f6449285230a9e460427183b10095007e3118bc88037006c350401d80e6007400f803300d2030c00393ef253600bc01f86c300922ecc4cb8c0d16921b8c1f788451096210c3d488170fe2056466c855b07e23fe429a8a3b195a148c06984510ff2443c03184eb01aa16aca1480ad0c6a07ac1aa8209028100fe039801f006601a400e929b000e00fc1238b4b2aae2ed201fc02f003e00cc03493ef181a1d4c66b402f806601a400f801d005e0db4818800a8067007c00e802f01c6007400f80730dc621144218807103642dc01f8033054a014c9a48007068e4b7412380ec80a7007401f86e3109e1f2c42190b7108a206c00f802f27de314c1a392dd19ae386c1e083e507ce24941fd918125e500ce019803f003a1b8c42190b7108a206c00f8073068e260430b92dd1692091c5a5403f807e012600f907d00e500fe00f93ef19b21d6400f40338cf6007e00e803f099e007c0198007176500ce00e804900d21b0400f86e310961c9c422881b0066001cac58bb88067007c019837a8093007c00e80330dc6211440386e9000e030c5e48dcb1765007e00e801f006600fc01780ea803f00fc152801d00661b8c422881b0f52201c42180690d82007c4ce8ce919b655542aa9385041e10ec885843f0932051438f401f803a01a4360802f0066002c37188450fd2201c423804900a633644cd9555003e33846588e1b078242e4492862d0a4e000421e84410e4a0c0c1858675027e053439d87e323ba11fc2534053805e00cc00e800b0dc601a43608843216e211440d92c50782014c1a392dd2772467466b4053803a014c034404998a6315c3118347015d00fe019804900de00fc0328075010601a203acb4d003a1b8c42288071692155437493830185019600e802f0dc6213c3e5884b0e4e555c6298cd92916031c18380c50782019466b403f80de012400e802f0dc621143d4807300ea00fc061810f011208b40498307128e01da049c073003a043c11688e500ed022639b801c810f136c33e403f8066012400e803f010e53e201fc01d005e002c371884f0f9621143ca8c57169a522c01f90a8810f0074360802f0066002c37188450f5201bc0248843216e206c041830718ae0d5496283470d56) (q (ReplayFast.packedGroup 6 0x9c039836d005201c4373814716be0cdc04886cb26824d0c87e87b50e56148c3d48863254a20dc1aa8357258a0604100812500264afc1b782310c2617f472591cd0fb60222011c3370052024401b80a100e6009c1e380350f520d541ab8201024a4afc03880230062004c18382bd011100d61e387c5006a0fea014c07309de005433d8089000e00ec014802d066e4fbc002820b0e2215fc3cb80471012004c4f38095026100a6039867b01124fbc00280070076082c00a85df004e00dc36586d904a60904009804726022014014861f2532420a014d0b7102201aa00dd3eb2201005600d93ef012201cc00080a9004e18a4364803709b6560c87888330a461f7440a8029002a1544009829f254a121c3099341257e165c08b838a805302a401c8ebc8037006c0548005004e00a43188759002500a600080a9004e1b2470880391611006e00d802780e6000c021401b800202a40028553013e024200bc34f0399004e014801b10ce009c03793ef0102004c00084db007a01d436593e9002d009e03780270cf60202013c005004e00a400e84ef0abe1bd40388157019205fc9448135112e015c2a1800100fa0404220916e80af00a400e817f112e20348c680c90ce6004c1a3952900ae1b6402d4077a5120072037c0290162020403b8027010601bc18383f90f921c9c043800080ef009c0418013007a0f041e38077068e54a400e40b180524fbc83e8004802f050c0544005800a005a057c005022501fe002807e80e3001403840ad800a046a01cc005007102a60028342814f00145f240a5800a381a050c005118d02760028cd0812f00146044093800a2eba048c00515ed02260028a74810b00145bf4083800a31c2040c0051a2501de0028c2a80eb0014666406f800a2d9a036c00516d9019e0028d1880cb001466a4061800a2f6a02fc005163d01760028c2e80a300145584043800a2bea020c005168900f60028d16807700145454037800a2b3a016c005153d009e0138049005300145794027800a2bcc01393ef20fa005a013c01d000a2bcc864861d1a26004c68b81f918561b34002817f0026345c00092890192203447684db00fa225c291853f004e4fa41a140278002177443a401faa12034a00dc00519d5004e002800319d500460028c2b185e188c6194009800a2f6c00f80f2800b00149f78012800b004c002834700be010410d822d001236b41f486d7212a1af48e784c3006d0026009805f008208b410d82010dc621143d48027000e00749a0800900760d6c1aa8043024a1ab42c181530246148c09e8acc8013004c002834700ba1b8c00d801d09de4b9402f804110961c9c004801115de2bd40638ab28013080400d8013000a1b8c4258727108a1e5402f805d000e00240368a7a8037004c013801b000a158c0148edb02c242549c886d7005a0004371884b0e4e017c5378a732b0629da00dc013004e017c00380410402086c53593410036010c11485828037009c00180608027006c013805f000e0104100801315a62a0ca2284470085009e02f8041044e019c001801b00be01041138027007a0964569403d80be0104113802721ae089410b80051a4642541a3801b25ce030490a80e915a5009e02f8041044a085c0028d23212a0d1c113803d25ce111c7b3805f0082089c1a38253004e09cc037403d80be010400283470002089c00d867b0bc6014401e83c10732097403a403d80be010411380050cf61b8c42190b7044a006c03293ad222e187c01e85230c2a0a6c3059281014a470c6d9405180be010411380050cf6178c11282171a46425400383470dc6210c85b8001003609ac138807507820e1403286bd275a00f48ab92b500a2029203ac3b724fe0b0401e86671d3a252a037c5d31c36187c1e090b900c901a628d801c80cb017c00d8ae6809f05f400e403d807a013a031c44b0a19017e019805f00ba008400e8005068e13bc1b9880d02fe1bd4064836f07ca435486b808b025e4e741b4405f800a007402f83470cf61d3a02fc01d000a460c02f801d000a0d1c1b9880d0192015c1c2918d28b21b6409b405f803a157c9a08007099e043c9f782010436160c02f804300c30174371884b0e4e0004003803b1792136c059811c80bf00748c1800480bb07e4002401180ba2aac455801080bb4424425872704920c1ca7c8ae880530a841a440118dc6212c393836d0022406200dc01b004b13bc00e401b80520184012805d00be006c0204061804a01740208061013604d495c801c80c30184280812500021b8c42287a9100e001c9c18dcb0d56041a030c6e3108a201c21d85790d56154400393851792009402e804110961c9c3d4805f0aea00046bf84471c8e109c1ab8125003a488c00186f501de19ec29185430a5e3b34069824f0b86178c36c85d90e96187c9b08d1480bf4d0400e405d84021b8c4228807008e160202dc385026d015e2b292e880a7146400e402f906e0072014c57500510096017803f004900be0298575000e00ba029ca6b0dc621144ed8575000e00bc5404049a6360124026c0d1017e079400e4049a652077438a85590052005c0308001063e38a40aa80491d9a026408c827104e613fc2dd4049863e38a49a28f32802f005c66e4031a20a4d0a00bcae5010232fc0188c650d96005c1e083c706e6307200bc17f136e) (ReplayFast.packedGroup 5 0x77400a804a800300040248002800300c41d4800100124fbc00280070022004c005820b1221002e01883a9001201c400380110026003c00580010e2a017c19b91010f4e1ecc9a183c1045d00469f780050002028c0548553121a017c023801a801f001c00493ef000a00c41d48001012e010419b804706b1001e00493ef000a41f4003803a801300cc003800f00620ea4042802b001601c400181dd1c52055418d90c900121bfc0ee8023002a024c014804b294d003e001802b00620ea4005807103ba38a40aa831b001e20a404b831b0a46000488087a7216e019400994e50139003e71483c10002003c71486ff268a077402e80330022008c00a8f330326475407880791bfa3db47bc83a11f6d00ae0058173000e00c41d4852300e200ac1e0803500c202140168092806b000c864861d006200ac2018155078200c41d48523000e01c400080150322022c15c803500da017c0168040806b02b4002820b26261e9c85b86f109fe011c0538f1a8057002c0154031801621b4001400b8656000c00a800a805b051c04690fc805301e4079400180024fbc002907d000500060928001000650740ee93b1032237bc0574001805a049400080250a01000600087150a9e13e40148715024a153c2cf81f1006900a67288052800300041d48e3e80031c5409280710a7e00c428086b30d76103401b80ab0072041401480011b1500e60b2815f1ac200046b140378e2a049401885010d761acc20680710a7e09f401b815f1eb63dac0008f62806f3ed47d480011f5d00c60928031276200d6a0e8002806304940388877000650740c880550092495438a86e70b124b5c8a485e304ce187471480bf1eae01ea016c1dd000500ae7148002800311ac000402988e2000200ec51d0039009e28f801c804714bc00e40198a66007200ac17f0039003627a801c801701241684003800e00a40488073000613bc00a800b005a1b641a3939125ca15442b4800500fe00aa005c03b0052024401b8073004e005419b802300a21c5403881470dce00c41e083cf079a00d43d687a70f5e202c3ef88190e4e1ecc394800b001a04942a2812d1a6a08d402c893b02ce000400284db1e7205bc33e400d8052024403992bf0876000400c84db000a1604103867d08f211cc33b80e1001900d601b802700e601c40a383370d96028400a859b06aa0d5c0228125024e4afc00080350f6a1fcc00581eb04861dfc0a884eb00c500d621d802300a21c543738807103600640028b0b270a022430a8012803300a401b80730006009c22184450c260064009807f051617ac2f686a908f65644aa340318076008c0288715006e))) (q (ReplayFast.packedGroup 3 0x1e0248021013602640048023000e006400f40078092008404d8009004602640e08005255e001c87d4009809e01a4006814a800b11ec0248021001219ec00286f70046538437f81c10026463495784d7086e034c2aa92c3001e0bdc35a80670bb202947ed849f1389003e1e08013002a0ef435d86b50d720d1c013806908f646340058deb22520bdc2ec80a880170ef41dd81c125b1002621280490042005400493ed0032008c2a387c1032602640698295002e0ef48e786bb069a009c8de906480130054004804f00d2023c35b84350c36052c24191a30b2d002600a801c800f0034013400180060134000912b2192) (q (ReplayFast.packedGroup 1 0x14001400783261f046e7954d001500160198015005e01240108007032600240ea81db00460014957816d004d00261dd83b9052a1aec85d802300d1) (ReplayFast.packedGroup 0 0x140018033004a000401f8077002a150c0038026800b)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39997 : (runProg 6 (evenMask 217) (s39997,get4 s39997 0) p39997).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H1_R1_H3_R1_H3_R1_H4_R1_H4_R1_H2_R1.H1 := by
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
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z309 := (m.upC 6 0 [4, 22] (by decide))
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
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z465 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z509 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z512 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z519 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z531 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z540 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z543 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z544 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z547 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z548 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z551 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z557 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z620 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z623 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z626 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z629 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z632 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z641 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z644 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z758 := (m.sepC 15 (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z782 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z805 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z814 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z825 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z827 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z830 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z845 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z847 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z886 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z928 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z932 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1013 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1014 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1015 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1017 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1018 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1019 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1020 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1022 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1060 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1079 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1097 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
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
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1250 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1317 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1372 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1373 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1374 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1378 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1379 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1422 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1431 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1553 := (m.sepC 30 (by decide))
  have Z1558 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1559 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1578 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1580 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1581 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1582 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1583 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1604 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1637 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1638 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1639 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1640 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1650 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1674 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1675 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1680 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1767 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1768 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1779 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1782 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1790 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1803 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1816 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1822 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1877 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1908 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1909 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1911 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1914 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1919 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1920 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1926 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1929 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1931 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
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
  have Z2033 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2036 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2043 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2046 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2079 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2097 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2099 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2115 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2126 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2128 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2177 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2204 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2207 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2209 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2213 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2214 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2332 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2336 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2339 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2344 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2345 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2346 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2347 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2348 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2368 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2401 := (m.sepC 46 (by decide))
  have Z2418 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2420 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2423 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2425 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2426 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2441 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2443 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2453 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2485 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2486 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2487 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2489 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2490 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2497 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2498 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2499 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2504 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2590 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2598 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2599 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2605 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2625 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2626 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2629 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2632 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2633 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2634 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2635 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2637 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2638 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2693 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2696 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2699 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2705 := (m.upC 51 1 [49, 55, 19] (by decide))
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
  have Z2800 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2803 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2807 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2809 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2813 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2816 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2821 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2826 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2827 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2828 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2829 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2830 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2832 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2833 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2834 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2836 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2837 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2838 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2839 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2840 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2842 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2843 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2847 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2848 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2850 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2851 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2852 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2853 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2854 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2855 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2857 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2858 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2859 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2860 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2863 := (m.upC 54 1 [52, 50, 38] (by decide))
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
  have Z2901 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2904 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2907 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2908 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2909 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2910 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2911 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2914 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2916 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2917 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2920 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2921 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2923 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3059 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3069 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3097 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3157 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3182 := (m.upC 61 0 [60, 45] (by decide))
  have Z3189 := (m.upC 61 0 [57, 45] (by decide))
  have Z3191 := (m.upC 61 0 [53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [63, 53] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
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
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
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
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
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
  have Z3895 := (m.poolC true [11] [2, 4] 1 0 (by decide))
  have Z3911 := (m.poolC true [25] [2, 4] 1 0 (by decide))
  have Z3915 := (m.poolC true [26] [2, 4] 1 0 (by decide))
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3927 := (m.poolC true [35] [2, 4] 1 0 (by decide))
  have Z3939 := (m.poolC true [42] [2, 4] 1 0 (by decide))
  have Z3951 := (m.poolC true [49] [2, 4] 1 0 (by decide))
  have Z3955 := (m.poolC true [50] [2, 4] 1 0 (by decide))
  have Z3963 := (m.poolC true [55] [2, 4] 1 0 (by decide))
  have Z3967 := (m.poolC true [59] [2, 4] 1 0 (by decide))
  have Z3971 := (m.poolC true [62] [2, 4] 1 0 (by decide))
  have Z3974 := (m.poolC true [11, 13] [2] 1 0 (by decide))
  have Z3976 := (m.poolC true [11, 13] [4] 0 1 (by decide))
  have Z3982 := (m.poolC true [11, 21] [2] 1 0 (by decide))
  have Z3985 := (m.poolC true [11, 25] [2] 0 0 (by decide))
  have Z3987 := (m.poolC true [11, 25] [4] 0 0 (by decide))
  have Z3988 := (m.poolC true [11, 25] [4] 0 1 (by decide))
  have Z3998 := (m.poolC true [11, 31] [2] 1 0 (by decide))
  have Z4002 := (m.poolC true [11, 35] [2] 1 0 (by decide))
  have Z4003 := (m.poolC true [11, 35] [4] 0 0 (by decide))
  have Z4004 := (m.poolC true [11, 35] [4] 0 1 (by decide))
  have Z4014 := (m.poolC true [11, 42] [2] 1 0 (by decide))
  have Z4018 := (m.poolC true [11, 44] [2] 1 0 (by decide))
  have Z4026 := (m.poolC true [11, 49] [2] 1 0 (by decide))
  have Z4030 := (m.poolC true [11, 50] [2] 1 0 (by decide))
  have Z4034 := (m.poolC true [11, 52] [2] 1 0 (by decide))
  have Z4038 := (m.poolC true [11, 55] [2] 1 0 (by decide))
  have Z4039 := (m.poolC true [11, 55] [4] 0 0 (by decide))
  have Z4042 := (m.poolC true [11, 59] [2] 1 0 (by decide))
  have Z4044 := (m.poolC true [11, 59] [4] 0 1 (by decide))
  have Z4046 := (m.poolC true [11, 62] [2] 1 0 (by decide))
  have Z4053 := (m.poolC true [13, 21] [2] 0 0 (by decide))
  have Z4055 := (m.poolC true [13, 21] [4] 0 0 (by decide))
  have Z4059 := (m.poolC true [13, 25] [4] 0 0 (by decide))
  have Z4064 := (m.poolC true [13, 26] [4] 0 1 (by decide))
  have Z4069 := (m.poolC true [13, 31] [2] 0 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4074 := (m.poolC true [13, 35] [2] 1 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4092 := (m.poolC true [13, 44] [4] 0 1 (by decide))
  have Z4097 := (m.poolC true [13, 49] [2] 0 0 (by decide))
  have Z4099 := (m.poolC true [13, 49] [4] 0 0 (by decide))
  have Z4103 := (m.poolC true [13, 50] [4] 0 0 (by decide))
  have Z4104 := (m.poolC true [13, 50] [4] 0 1 (by decide))
  have Z4107 := (m.poolC true [13, 52] [4] 0 0 (by decide))
  have Z4109 := (m.poolC true [13, 55] [2] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4115 := (m.poolC true [13, 59] [4] 0 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4118 := (m.poolC true [13, 62] [2] 1 0 (by decide))
  have Z4191 := (m.poolC true [21, 25] [4] 0 0 (by decide))
  have Z4195 := (m.poolC true [21, 26] [4] 0 0 (by decide))
  have Z4203 := (m.poolC true [21, 31] [4] 0 0 (by decide))
  have Z4205 := (m.poolC true [21, 35] [2] 0 0 (by decide))
  have Z4206 := (m.poolC true [21, 35] [2] 1 0 (by decide))
  have Z4207 := (m.poolC true [21, 35] [4] 0 0 (by decide))
  have Z4218 := (m.poolC true [21, 42] [2] 1 0 (by decide))
  have Z4219 := (m.poolC true [21, 42] [4] 0 0 (by decide))
  have Z4221 := (m.poolC true [21, 44] [2] 0 0 (by decide))
  have Z4223 := (m.poolC true [21, 44] [4] 0 0 (by decide))
  have Z4224 := (m.poolC true [21, 44] [4] 0 1 (by decide))
  have Z4231 := (m.poolC true [21, 49] [4] 0 0 (by decide))
  have Z4239 := (m.poolC true [21, 52] [4] 0 0 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4251 := (m.poolC true [21, 62] [4] 0 0 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4266 := (m.poolC true [25, 35] [2] 1 0 (by decide))
  have Z4267 := (m.poolC true [25, 35] [4] 0 0 (by decide))
  have Z4268 := (m.poolC true [25, 35] [4] 0 1 (by decide))
  have Z4279 := (m.poolC true [25, 42] [4] 0 0 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4284 := (m.poolC true [25, 44] [4] 0 1 (by decide))
  have Z4291 := (m.poolC true [25, 49] [4] 0 0 (by decide))
  have Z4295 := (m.poolC true [25, 50] [4] 0 0 (by decide))
  have Z4299 := (m.poolC true [25, 52] [4] 0 0 (by decide))
  have Z4301 := (m.poolC true [25, 55] [2] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4304 := (m.poolC true [25, 55] [4] 0 1 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4310 := (m.poolC true [25, 62] [2] 1 0 (by decide))
  have Z4311 := (m.poolC true [25, 62] [4] 0 0 (by decide))
  have Z4319 := (m.poolC true [26, 31] [4] 0 0 (by decide))
  have Z4321 := (m.poolC true [26, 35] [2] 0 0 (by decide))
  have Z4322 := (m.poolC true [26, 35] [2] 1 0 (by decide))
  have Z4323 := (m.poolC true [26, 35] [4] 0 0 (by decide))
  have Z4324 := (m.poolC true [26, 35] [4] 0 1 (by decide))
  have Z4334 := (m.poolC true [26, 42] [2] 1 0 (by decide))
  have Z4335 := (m.poolC true [26, 42] [4] 0 0 (by decide))
  have Z4338 := (m.poolC true [26, 44] [2] 1 0 (by decide))
  have Z4345 := (m.poolC true [26, 49] [2] 0 0 (by decide))
  have Z4347 := (m.poolC true [26, 49] [4] 0 0 (by decide))
  have Z4348 := (m.poolC true [26, 49] [4] 0 1 (by decide))
  have Z4349 := (m.poolC true [26, 50] [2] 0 0 (by decide))
  have Z4353 := (m.poolC true [26, 52] [2] 0 0 (by decide))
  have Z4354 := (m.poolC true [26, 52] [2] 1 0 (by decide))
  have Z4355 := (m.poolC true [26, 52] [4] 0 0 (by decide))
  have Z4356 := (m.poolC true [26, 52] [4] 0 1 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4363 := (m.poolC true [26, 59] [4] 0 0 (by decide))
  have Z4365 := (m.poolC true [26, 62] [2] 0 0 (by decide))
  have Z4367 := (m.poolC true [26, 62] [4] 0 0 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4423 := (m.poolC true [31, 35] [4] 0 0 (by decide))
  have Z4434 := (m.poolC true [31, 42] [2] 1 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4440 := (m.poolC true [31, 44] [4] 0 1 (by decide))
  have Z4447 := (m.poolC true [31, 49] [4] 0 0 (by decide))
  have Z4453 := (m.poolC true [31, 52] [2] 0 0 (by decide))
  have Z4455 := (m.poolC true [31, 52] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4467 := (m.poolC true [31, 62] [4] 0 0 (by decide))
  have Z4478 := (m.poolC true [35, 42] [2] 1 0 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4482 := (m.poolC true [35, 44] [2] 1 0 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4490 := (m.poolC true [35, 49] [2] 1 0 (by decide))
  have Z4491 := (m.poolC true [35, 49] [4] 0 0 (by decide))
  have Z4492 := (m.poolC true [35, 49] [4] 0 1 (by decide))
  have Z4494 := (m.poolC true [35, 50] [2] 1 0 (by decide))
  have Z4495 := (m.poolC true [35, 50] [4] 0 0 (by decide))
  have Z4496 := (m.poolC true [35, 50] [4] 0 1 (by decide))
  have Z4498 := (m.poolC true [35, 52] [2] 1 0 (by decide))
  have Z4499 := (m.poolC true [35, 52] [4] 0 0 (by decide))
  have Z4501 := (m.poolC true [35, 55] [2] 0 0 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4510 := (m.poolC true [35, 62] [2] 1 0 (by decide))
  have Z4512 := (m.poolC true [35, 62] [4] 0 1 (by decide))
  have Z4590 := (m.poolC true [42, 44] [2] 1 0 (by decide))
  have Z4599 := (m.poolC true [42, 49] [4] 0 0 (by decide))
  have Z4602 := (m.poolC true [42, 50] [2] 1 0 (by decide))
  have Z4603 := (m.poolC true [42, 50] [4] 0 0 (by decide))
  have Z4609 := (m.poolC true [42, 55] [2] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4611 := (m.poolC true [42, 55] [4] 0 0 (by decide))
  have Z4614 := (m.poolC true [42, 59] [2] 1 0 (by decide))
  have Z4615 := (m.poolC true [42, 59] [4] 0 0 (by decide))
  have Z4618 := (m.poolC true [42, 62] [2] 1 0 (by decide))
  have Z4619 := (m.poolC true [42, 62] [4] 0 0 (by decide))
  have Z4625 := (m.poolC true [44, 49] [2] 0 0 (by decide))
  have Z4626 := (m.poolC true [44, 49] [2] 1 0 (by decide))
  have Z4627 := (m.poolC true [44, 49] [4] 0 0 (by decide))
  have Z4628 := (m.poolC true [44, 49] [4] 0 1 (by decide))
  have Z4631 := (m.poolC true [44, 50] [4] 0 0 (by decide))
  have Z4633 := (m.poolC true [44, 52] [2] 0 0 (by decide))
  have Z4637 := (m.poolC true [44, 55] [2] 0 0 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4640 := (m.poolC true [44, 55] [4] 0 1 (by decide))
  have Z4641 := (m.poolC true [44, 59] [2] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4645 := (m.poolC true [44, 62] [2] 0 0 (by decide))
  have Z4675 := (m.poolC true [49, 50] [4] 0 0 (by decide))
  have Z4679 := (m.poolC true [49, 52] [4] 0 0 (by decide))
  have Z4681 := (m.poolC true [49, 55] [2] 0 0 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4686 := (m.poolC true [49, 59] [2] 1 0 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4691 := (m.poolC true [49, 62] [4] 0 0 (by decide))
  have Z4695 := (m.poolC true [50, 52] [4] 0 0 (by decide))
  have Z4698 := (m.poolC true [50, 55] [2] 1 0 (by decide))
  have Z4699 := (m.poolC true [50, 55] [4] 0 0 (by decide))
  have Z4703 := (m.poolC true [50, 59] [4] 0 0 (by decide))
  have Z4706 := (m.poolC true [50, 62] [2] 1 0 (by decide))
  have Z4707 := (m.poolC true [50, 62] [4] 0 0 (by decide))
  have Z4711 := (m.poolC true [52, 55] [4] 0 0 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4719 := (m.poolC true [52, 62] [4] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4726 := (m.poolC true [55, 62] [2] 1 0 (by decide))
  have Z4731 := (m.poolC true [59, 62] [4] 0 0 (by decide))
  have Z4734 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [11, 13, 42] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [11, 13, 49] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [11, 13, 50] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [11, 13, 52] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [11, 21, 44] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [11, 21, 49] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [11, 21, 50] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [11, 21, 52] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [11, 25, 42] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [11, 25, 44] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [11, 25, 49] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [11, 25, 50] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [11, 25, 52] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [11, 26, 44] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [11, 26, 49] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [11, 26, 52] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [11, 31, 49] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [11, 31, 50] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [11, 31, 52] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [11, 35, 44] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [11, 35, 49] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [11, 35, 50] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [11, 35, 52] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [11, 42, 49] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [11, 42, 59] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [11, 44, 49] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [11, 44, 52] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [11, 44, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [11, 44, 59] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [11, 44, 62] [] 0 0 (by decide))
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
  have Z4901 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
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
  have Z5203 := (m.poolC true [21, 25, 50] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [21, 26, 42] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [21, 26, 44] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [21, 26, 49] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [21, 26, 50] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [21, 26, 52] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [21, 35, 44] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [21, 35, 49] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [21, 35, 50] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [21, 35, 52] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [21, 42, 44] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [21, 42, 49] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [21, 42, 50] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [21, 42, 52] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [21, 42, 59] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [21, 42, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [21, 44, 49] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [21, 44, 50] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [21, 44, 52] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [21, 44, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [21, 44, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [21, 49, 50] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [21, 49, 52] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [21, 49, 62] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [21, 50, 52] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [21, 50, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [21, 50, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [21, 50, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [21, 52, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [25, 26, 44] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [25, 26, 50] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [25, 31, 50] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5355 := (m.poolC true [25, 35, 44] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [25, 35, 49] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [25, 35, 50] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [25, 35, 52] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [25, 35, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [25, 42, 44] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [25, 42, 49] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [25, 42, 50] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [25, 42, 52] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [25, 42, 62] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [25, 44, 49] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [25, 44, 50] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [25, 44, 52] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [25, 44, 62] [] 0 0 (by decide))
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
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [26, 31, 42] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [26, 31, 49] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [26, 31, 50] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [26, 35, 44] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [26, 35, 49] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [26, 35, 50] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [26, 35, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [26, 42, 44] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [26, 42, 49] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [26, 42, 50] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [26, 42, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [26, 44, 49] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [26, 44, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [26, 49, 50] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [26, 49, 52] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [26, 49, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [26, 50, 52] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [26, 50, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [26, 50, 59] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [26, 50, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [26, 52, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [31, 35, 50] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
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
  have Z5631 := (m.poolC true [31, 44, 62] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [31, 49, 50] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [31, 49, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [31, 50, 52] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [31, 50, 59] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [31, 50, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [31, 52, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5674 := (m.poolC true [35, 42, 49] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [35, 42, 50] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5679 := (m.poolC true [35, 42, 62] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [35, 44, 49] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [35, 44, 50] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [35, 44, 52] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [35, 44, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [35, 49, 50] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [35, 49, 52] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [35, 49, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [35, 50, 52] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [35, 50, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [35, 50, 59] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [35, 50, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [35, 52, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [42, 44, 49] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [42, 44, 50] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [42, 44, 52] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [42, 44, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [42, 49, 50] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [42, 49, 52] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [42, 49, 62] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [42, 50, 52] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [42, 50, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [42, 50, 59] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [42, 50, 62] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [42, 52, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [42, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [42, 59, 62] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [44, 49, 50] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [44, 49, 52] [] 0 0 (by decide))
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
  have Z5863 := (m.poolC true [50, 52, 55] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [50, 52, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [50, 52, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [50, 55, 59] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [50, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [52, 55, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [52, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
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
  have Z6745 := (m.poolC false [3, 9, 46] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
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
  have Z6761 := (m.poolC false [3, 10, 46] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 10, 54] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 12, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 12, 18] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 12, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 12, 30] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 12, 39] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 12, 46] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 15, 46] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6799 := (m.poolC false [3, 17, 34] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 20, 34] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 27, 46] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 54] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 33, 46] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 34, 39] [] 0 0 (by decide))
  have Z6866 := (m.poolC false [3, 34, 46] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 34, 54] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 36, 39] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 36, 51] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 39, 46] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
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
  have Z6893 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 9, 36] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 9, 46] [] 0 0 (by decide))
  have Z6899 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 10, 17] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 10, 20] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 10, 23] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 10, 27] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 10, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 10, 36] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 10, 39] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 12, 36] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 12, 54] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6946 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 18, 20] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 20, 34] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6986 := (m.poolC false [5, 23, 36] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 30] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 34, 39] [] 0 0 (by decide))
  have Z7020 := (m.poolC false [5, 34, 51] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 36, 39] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 36, 51] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 36, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [9, 10, 12] [] 0 0 (by decide))
  have Z7039 := (m.poolC false [9, 10, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [9, 10, 20] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [9, 10, 23] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [9, 10, 27] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [9, 10, 30] [] 0 0 (by decide))
  have Z7046 := (m.poolC false [9, 10, 34] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [9, 10, 39] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [9, 10, 46] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [9, 10, 54] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [9, 12, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [9, 12, 30] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [9, 12, 39] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [9, 12, 46] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7074 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [9, 15, 46] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7084 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [9, 17, 36] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7105 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7106 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7132 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [9, 27, 54] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [9, 30, 46] [] 0 0 (by decide))
  have Z7143 := (m.poolC false [9, 30, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7149 := (m.poolC false [9, 33, 46] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [9, 34, 39] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [9, 34, 46] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [9, 34, 54] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [9, 39, 46] [] 0 0 (by decide))
  have Z7165 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [9, 46, 51] [] 0 0 (by decide))
  have Z7172 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [10, 15, 23] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [10, 15, 27] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [10, 15, 33] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [10, 15, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [10, 17, 20] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [10, 17, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7207 := (m.poolC false [10, 17, 33] [] 0 0 (by decide))
  have Z7208 := (m.poolC false [10, 17, 34] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [10, 17, 39] [] 0 0 (by decide))
  have Z7213 := (m.poolC false [10, 17, 51] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [10, 17, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [10, 18, 20] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [10, 18, 27] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [10, 18, 39] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [10, 18, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [10, 18, 54] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [10, 20, 23] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [10, 20, 33] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [10, 23, 27] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [10, 23, 33] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7243 := (m.poolC false [10, 23, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [10, 27, 30] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [10, 27, 36] [] 0 0 (by decide))
  have Z7252 := (m.poolC false [10, 27, 39] [] 0 0 (by decide))
  have Z7254 := (m.poolC false [10, 27, 46] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [10, 27, 54] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [10, 30, 33] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [10, 30, 34] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [10, 33, 36] [] 0 0 (by decide))
  have Z7267 := (m.poolC false [10, 33, 39] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [10, 33, 46] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [10, 33, 51] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [10, 33, 54] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [10, 34, 39] [] 0 0 (by decide))
  have Z7275 := (m.poolC false [10, 34, 46] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [10, 34, 51] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [10, 34, 54] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [10, 36, 39] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [10, 36, 51] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [10, 39, 51] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [10, 39, 54] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [10, 51, 54] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [12, 18, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [12, 20, 33] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [12, 20, 39] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7391 := (m.poolC false [12, 39, 54] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [15, 27, 36] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [15, 27, 46] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [15, 27, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [15, 33, 46] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [15, 34, 39] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [15, 34, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [15, 39, 54] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 27, 33] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [17, 27, 36] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [17, 34, 39] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [17, 39, 46] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [18, 23, 46] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [18, 27, 36] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 27, 46] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 27, 54] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7609 := (m.poolC false [18, 33, 46] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [18, 34, 39] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [18, 39, 46] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 27, 34] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [20, 27, 36] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [20, 34, 39] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [20, 34, 51] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [20, 36, 51] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [23, 27, 34] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [23, 30, 34] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [23, 33, 46] [] 0 0 (by decide))
  have Z7713 := (m.poolC false [23, 34, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [23, 39, 46] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 30, 33] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 30, 34] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 30, 36] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7742 := (m.poolC false [27, 33, 36] [] 0 0 (by decide))
  have Z7743 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 33, 46] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 33, 54] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 34, 36] [] 0 0 (by decide))
  have Z7749 := (m.poolC false [27, 34, 39] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [27, 34, 46] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 34, 54] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 36, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 36, 54] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 39, 46] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [27, 46, 51] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [30, 34, 39] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [33, 34, 39] [] 0 0 (by decide))
  have Z7800 := (m.poolC false [33, 34, 46] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [33, 36, 51] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [33, 39, 46] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [33, 46, 51] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [34, 36, 39] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [34, 36, 46] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [34, 36, 51] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [34, 39, 46] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [34, 39, 51] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [34, 39, 54] [] 0 0 (by decide))
  have Z7830 := (m.poolC false [34, 46, 51] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [34, 51, 54] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [36, 39, 46] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [36, 39, 51] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [39, 46, 51] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  intro h28 h30 h38 h46 h52 h64 h84 h93 h94 h102 h106 h108 h112
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u38 := posOk (f:=f) (i:=38) ((cell (p:=z) (x:=37) (s:=0) (by decide) (by decide)).mpr h38)
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u102 := negOk (f:=f) (i:=102) (fun eq => h102 ((cell (p:=z) (x:=37) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u20 := (R u84 Z970 84)
  have u29 := (R u93 Z1447 93)
  have u42 := (R u106 Z2136 106)
  have u44 := (R u108 Z2242 108)
  have u107 := (R u112 (R u108 (R u106 Z2269 106) 108) 112)
  have u100 := (R u112 (R u108 (R u106 Z2279 106) 108) 112)
  have u124 := (R u112 (R u108 (R u106 Z2280 106) 108) 112)
  have u76 := (R u112 (R u108 (R u106 Z2281 106) 108) 112)
  have u110 := (R u46 Z2348 46)
  have u48 := (R u112 Z2454 112)
  have u57 := Z2931
  have u121 := Z2932
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u62 (R u46 Z3182 46) 62)
  have u58 := (R u62 (R u46 Z3189 46) 62)
  have u54 := (R u62 (R u46 Z3191 46) 62)
  have u45 := (R u62 (R u46 (R u38 Z2356 38) 46) 62)
  have u14 := (R u62 (R u46 (R u38 Z2368 38) 46) 62)
  have u122 := (R u126 (R u121 (R u106 Z2997 106) 121) 126)
  have u125 := (R u126 (R u121 (R u93 Z3157 93) 121) 126)
  have good : Claims4 f s39997 := ⟨⟨⟨⟨⟨⟨(R u1 Z4 1),Z3757,Z7624,(R u1 Z4 1)⟩,⟨Z864,(R (R Z4790 u76 76) u107 107),Z864,Z864⟩,⟨Z1637,(R Z5475 u107 107),Z1637,Z1637⟩,⟨Z2758,(R Z6883 u52 52),Z2758,Z2758⟩⟩,⟨⟨(R u7 (R u1 Z195 1) 7),(R Z3985 u76 76),Z7802,(R u7 (R u1 Z195 1) 7)⟩,⟨(R u84 Z1018 84),(R (R Z4944 u14 14) u45 45),(R u84 Z1018 84),(R u84 Z1018 84)⟩,⟨Z1908,(R (R Z5679 u100 100) u107 107),Z1908,Z1908⟩,⟨Z2907,Z7009,Z2907,Z2907⟩⟩,⟨⟨Z387,Z4291,Z387,Z387⟩,⟨Z1186,(R Z5199 u107 107),Z1186,Z1186⟩,⟨(R (R (R u106 Z2187 106) u110 110) u122 122),Z5859,(R (R (R u106 Z2187 106) u110 110) u122 122),(R (R (R u106 Z2187 106) u110 110) u122 122)⟩,⟨(R Z3258 u125 125),(R Z7165 u52 52),(R Z3258 u125 125),(R Z3258 u125 125)⟩⟩,⟨⟨(R u93 Z641 93),(R Z4603 u107 107),(R u93 Z641 93),(R u93 Z641 93)⟩,⟨Z1372,Z5326,Z1372,Z1372⟩,⟨(R (R (R Z2586 u52 52) u54 54) u58 58),Z6779,(R (R (R Z2586 u52 52) u54 54) u58 58),(R (R (R Z2586 u52 52) u54 54) u58 58)⟩,⟨Z3501,Z7415,Z3501,Z3501⟩⟩⟩,⟨⟨⟨(R u65 Z24 65),Z3809,(R Z7690 u28 28),(R u65 Z24 65)⟩,⟨Z899,(R Z4833 u76 76),Z899,Z899⟩,⟨(R u1 Z1674 1),Z5499,(R u1 Z1674 1),(R u1 Z1674 1)⟩,⟨Z2826,Z6900,Z2826,Z2826⟩⟩,⟨⟨(R Z296 u102 102),(R Z4046 u76 76),(R Z7835 u52 52),(R Z296 u102 102)⟩,⟨(R u93 Z1067 93),(R Z4965 u14 14),(R u93 Z1067 93),(R u93 Z1067 93)⟩,⟨(R u38 Z1937 38),(R Z5702 u100 100),(R u38 Z1937 38),(R u38 Z1937 38)⟩,⟨Z2929,Z7046,Z2929,Z2929⟩⟩,⟨⟨(R u65 Z431 65),(R Z4334 u107 107),(R u65 Z431 65),(R u65 Z431 65)⟩,⟨(R u84 Z1220 84),Z5221,(R u84 Z1220 84),(R u84 Z1220 84)⟩,⟨(R Z2347 u125 125),Z6719,(R Z2347 u125 125),(R Z2347 u125 125)⟩,⟨Z3326,(R Z7213 u52 52),Z3326,Z3326⟩⟩,⟨⟨(R u7 Z714 7),(R Z4640 u45 45),(R u7 Z714 7),(R u7 Z714 7)⟩,⟨Z1392,(R (R Z5361 u100 100) u124 124),Z1392,Z1392⟩,⟨Z2629,Z6805,Z2629,Z2629⟩,⟨Z3547,(R Z7459 u52 52),Z3547,Z3547⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3854,(R (R Z7739 u28 28) u52 52),(R u1 Z41 1)⟩,⟨(R Z938 u20 20),(R (R (R Z4881 u45 45) u76 76) u124 124),(R Z938 u20 20),(R Z938 u20 20)⟩,⟨(R u38 Z1724 38),(R (R Z5596 u100 100) u124 124),(R u38 Z1724 38),(R u38 Z1724 38)⟩,⟨Z2848,Z6947,Z2848,Z2848⟩⟩,⟨⟨(R u71 Z324 71),(R Z4107 u14 14),(R u71 Z324 71),(R u71 Z324 71)⟩,⟨Z1109,(R (R (R Z5000 u14 14) u100 100) u124 124),Z1109,Z1109⟩,⟨(R u71 Z2010 71),(R Z5806 u107 107),(R u71 Z2010 71),(R u71 Z2010 71)⟩,⟨(R u57 Z3019 57),Z7079,(R u57 Z3019 57),(R u57 Z3019 57)⟩⟩,⟨⟨Z497,(R Z4423 u100 100),Z497,Z497⟩,⟨(R u121 (R u93 Z1268 93) 121),(R Z5281 u107 107),(R u121 (R u93 Z1268 93) 121),(R u121 (R u93 Z1268 93) 121)⟩,⟨(R u112 (R u108 Z2486 108) 112),Z6739,(R u112 (R u108 Z2486 108) 112),(R u112 (R u108 Z2486 108) 112)⟩,⟨Z3382,(R Z7249 u28 28),Z3382,Z3382⟩⟩,⟨⟨(R u71 Z751 71),(R Z4703 u124 124),(R u71 Z751 71),(R u71 Z751 71)⟩,⟨Z1553,Z5404,Z1553,Z1553⟩,⟨Z2651,(R Z6837 u52 52),Z2651,Z2651⟩,⟨Z3613,(R Z7512 u28 28),Z3613,Z3613⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3885,(R Z7760 u28 28),(R u7 (R u1 Z99 1) 7)⟩,⟨(R u84 Z1001 84),(R Z4921 u14 14),(R u84 Z1001 84),(R u84 Z1001 84)⟩,⟨(R (R Z1813 u100 100) u107 107),Z5639,(R (R Z1813 u100 100) u107 107),(R (R Z1813 u100 100) u107 107)⟩,⟨Z2866,Z6977,Z2866,Z2866⟩⟩,⟨⟨(R u7 Z340 7),(R Z4221 u45 45),(R u7 Z340 7),(R u7 Z340 7)⟩,⟨(R u7 Z1145 7),(R Z5043 u14 14),(R u7 Z1145 7),(R u7 Z1145 7)⟩,⟨(R Z2055 u48 48),(R Z5828 u45 45),(R Z2055 u48 48),(R Z2055 u48 48)⟩,⟨(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),Z7121,(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64),(R (R (R (R Z3094 u28 28) u44 44) u58 58) u64 64)⟩⟩,⟨⟨Z548,(R Z4492 u100 100),Z548,Z548⟩,⟨Z1322,Z5304,Z1322,Z1322⟩,⟨(R u121 Z2535 121),Z6756,(R u121 Z2535 121),(R u121 Z2535 121)⟩,⟨Z3437,Z7275,Z3437,Z3437⟩⟩,⟨⟨(R Z805 u76 76),(R (R Z4747 u14 14) u76 76),(R Z805 u76 76),(R Z805 u76 76)⟩,⟨Z1588,(R Z5435 u45 45),Z1588,Z1588⟩,⟨(R u84 Z2705 84),Z6857,(R u84 Z2705 84),(R u84 Z2705 84)⟩,⟨Z3658,(R Z7578 u28 28),Z3658,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3778,(R Z7645 u28 28),(R u1 Z12 1)⟩,⟨Z881,(R Z4795 u76 76),Z881,Z881⟩,⟨Z1649,(R (R Z5479 u107 107) u124 124),Z1649,Z1649⟩,⟨(R Z2767 u125 125),Z6887,(R Z2767 u125 125),(R Z2767 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z221 65) 71),(R (R Z4002 u76 76) u100 100),Z7811,(R u71 (R u65 Z221 65) 71)⟩,⟨(R u84 Z1022 84),(R Z4949 u14 14),(R u84 Z1022 84),(R u84 Z1022 84)⟩,⟨(R Z1919 u102 102),(R (R Z5684 u45 45) u100 100),(R Z1919 u102 102),(R Z1919 u102 102)⟩,⟨Z2911,Z7022,Z2911,Z2911⟩⟩,⟨⟨(R u1 Z396 1),Z4303,(R u1 Z396 1),(R u1 Z396 1)⟩,⟨Z1198,Z5205,Z1198,Z1198⟩,⟨(R Z2210 u44 44),Z5863,(R Z2210 u44 44),(R Z2210 u44 44)⟩,⟨(R Z3263 u125 125),Z7191,(R Z3263 u125 125),(R Z3263 u125 125)⟩⟩,⟨⟨Z680,(R (R Z4614 u107 107) u124 124),Z680,Z680⟩,⟨Z1376,Z5346,Z1376,Z1376⟩,⟨Z2598,Z6785,Z2598,Z2598⟩,⟨Z3517,(R Z7434 u28 28),Z3517,Z3517⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3823,(R Z7696 u28 28),(R u65 Z28 65)⟩,⟨(R u84 Z904 84),(R (R (R Z4841 u45 45) u76 76) u100 100),(R u84 Z904 84),(R u84 Z904 84)⟩,⟨(R u65 Z1692 65),Z5503,(R u65 Z1692 65),(R u65 Z1692 65)⟩,⟨Z2830,(R Z6907 u28 28),Z2830,Z2830⟩⟩,⟨⟨(R u7 Z305 7),(R Z4064 u14 14),(R u7 Z305 7),(R u7 Z305 7)⟩,⟨Z1079,(R Z4985 u14 14),Z1079,Z1079⟩,⟨Z1977,(R Z5706 u100 100),Z1977,Z1977⟩,⟨(R u57 Z2945 57),Z7052,(R u57 Z2945 57),(R u57 Z2945 57)⟩⟩,⟨⟨Z454,Z4347,Z454,Z454⟩,⟨Z1224,(R Z5245 u124 124),Z1224,Z1224⟩,⟨(R (R Z2423 u45 45) u48 48),Z6724,(R (R Z2423 u45 45) u48 48),(R (R Z2423 u45 45) u48 48)⟩,⟨Z3337,Z7220,Z3337,Z3337⟩⟩,⟨⟨(R u7 Z722 7),(R Z4645 u45 45),(R u7 Z722 7),(R u7 Z722 7)⟩,⟨(R u84 Z1425 84),(R Z5385 u107 107),(R u84 Z1425 84),(R u84 Z1425 84)⟩,⟨(R Z2635 u52 52),Z6813,(R Z2635 u52 52),(R Z2635 u52 52)⟩,⟨Z3564,(R Z7466 u52 52),Z3564,Z3564⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3861,(R Z7743 u28 28),(R u65 Z62 65)⟩,⟨(R u84 Z944 84),(R Z4891 u76 76),(R u84 Z944 84),(R u84 Z944 84)⟩,⟨Z1765,(R Z5620 u107 107),Z1765,Z1765⟩,⟨Z2853,Z6954,Z2853,Z2853⟩⟩,⟨⟨(R u71 Z328 71),(R (R Z4114 u14 14) u124 124),(R u71 Z328 71),(R u71 Z328 71)⟩,⟨(R Z1123 u94 94),(R (R Z5024 u14 14) u107 107),(R Z1123 u94 94),(R Z1123 u94 94)⟩,⟨(R u71 Z2018 71),(R Z5810 u107 107),(R u71 Z2018 71),(R u71 Z2018 71)⟩,⟨(R u57 Z3029 57),Z7084,(R u57 Z3029 57),(R u57 Z3029 57)⟩⟩,⟨⟨Z509,Z4447,Z509,Z509⟩,⟨(R u121 Z1276 121),(R Z5286 u45 45),(R u121 Z1276 121),(R u121 Z1276 121)⟩,⟨(R u112 (R u108 Z2497 108) 112),Z6743,(R u112 (R u108 Z2497 108) 112),(R u112 (R u108 Z2497 108) 112)⟩,⟨Z3388,(R Z7254 u28 28),Z3388,Z3388⟩⟩,⟨⟨(R Z779 u14 14),(R Z4715 u124 124),(R Z779 u14 14),(R Z779 u14 14)⟩,⟨Z1562,Z5408,Z1562,Z1562⟩,⟨Z2657,(R Z6841 u28 28),Z2657,Z2657⟩,⟨Z3617,(R Z7524 u28 28),Z3617,Z3617⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3915,(R (R Z7768 u28 28) u52 52),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u84 Z1006 84),(R (R Z4928 u14 14) u107 107),(R u84 Z1006 84),(R u84 Z1006 84)⟩,⟨(R Z1817 u107 107),Z5643,(R Z1817 u107 107),(R Z1817 u107 107)⟩,⟨Z2873,Z6985,Z2873,Z2873⟩⟩,⟨⟨(R u7 Z344 7),Z4239,(R u7 Z344 7),(R u7 Z344 7)⟩,⟨(R u71 Z1158 71),(R Z5047 u14 14),(R u71 Z1158 71),(R u71 Z1158 71)⟩,⟨Z2083,(R Z5832 u45 45),Z2083,Z2083⟩,⟨Z3211,(R (R Z7135 u28 28) u52 52),Z3211,Z3211⟩⟩,⟨⟨(R (R Z570 u28 28) u44 44),(R Z4498 u100 100),(R (R Z570 u28 28) u44 44),(R (R Z570 u28 28) u44 44)⟩,⟨(R (R Z1339 u94 94) u122 122),Z5309,(R (R Z1339 u94 94) u122 122),(R (R Z1339 u94 94) u122 122)⟩,⟨(R u121 Z2544 121),Z6761,(R u121 Z2544 121),(R u121 Z2544 121)⟩,⟨Z3445,(R Z7281 u52 52),Z3445,Z3445⟩⟩,⟨⟨(R u1 Z823 1),(R Z4768 u76 76),(R u1 Z823 1),(R u1 Z823 1)⟩,⟨(R u93 Z1592 93),Z5440,(R u93 Z1592 93),(R u93 Z1592 93)⟩,⟨(R (R Z2740 u54 54) u61 61),Z6862,(R (R Z2740 u54 54) u61 61),(R (R Z2740 u54 54) u61 61)⟩,⟨Z3672,(R Z7589 u28 28),Z3672,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3784,(R Z7651 u28 28),(R u1 Z16 1)⟩,⟨(R Z886 u20 20),(R (R Z4801 u76 76) u100 100),(R Z886 u20 20),(R Z886 u20 20)⟩,⟨(R Z1654 u94 94),(R Z5485 u45 45),(R Z1654 u94 94),(R Z1654 u94 94)⟩,⟨(R u126 Z2800 126),(R Z6891 u28 28),(R u126 Z2800 126),(R u126 Z2800 126)⟩⟩,⟨⟨Z247,(R (R Z4018 u45 45) u76 76),Z7820,Z247⟩,⟨(R Z1048 u29 29),(R (R Z4954 u14 14) u100 100),(R Z1048 u29 29),(R Z1048 u29 29)⟩,⟨Z1923,(R Z5694 u100 100),Z1923,Z1923⟩,⟨Z2920,Z7030,Z2920,Z2920⟩⟩,⟨⟨(R u65 Z415 65),(R Z4308 u124 124),(R u65 Z415 65),(R u65 Z415 65)⟩,⟨(R Z1207 u20 20),(R Z5210 u100 100),(R Z1207 u20 20),(R Z1207 u20 20)⟩,⟨Z2332,(R Z5868 u124 124),Z2332,Z2332⟩,⟨(R u126 (R u112 Z3304 112) 126),Z7197,(R u126 (R u112 Z3304 112) 126),(R u126 (R u112 Z3304 112) 126)⟩⟩,⟨⟨(R (R Z701 u94 94) u110 110),(R Z4625 u45 45),(R (R Z701 u94 94) u110 110),(R (R Z701 u94 94) u110 110)⟩,⟨Z1384,(R Z5350 u124 124),Z1384,Z1384⟩,⟨(R Z2607 u122 122),(R Z6791 u52 52),(R Z2607 u122 122),(R Z2607 u122 122)⟩,⟨Z3524,(R Z7444 u28 28),Z3524,Z3524⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3827,Z7709,(R u65 Z32 65)⟩,⟨Z908,(R (R Z4846 u76 76) u100 100),Z908,Z908⟩,⟨(R u65 Z1700 65),Z5507,(R u65 Z1700 65),(R u65 Z1700 65)⟩,⟨Z2836,(R Z6915 u52 52),Z2836,Z2836⟩⟩,⟨⟨(R u7 Z315 7),(R (R Z4076 u14 14) u100 100),(R u7 Z315 7),(R u7 Z315 7)⟩,⟨(R (R Z1098 u30 30) u54 54),(R (R Z4989 u14 14) u124 124),(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,⟨(R u7 Z1987 7),(R (R Z5792 u45 45) u107 107),(R u7 Z1987 7),(R u7 Z1987 7)⟩,⟨(R u121 Z2955 121),Z7063,(R u121 Z2955 121),(R u121 Z2955 121)⟩⟩,⟨⟨(R u106 Z476 106),Z4354,(R u106 Z476 106),(R u106 Z476 106)⟩,⟨Z1228,(R Z5253 u100 100),Z1228,Z1228⟩,⟨(R u112 Z2430 112),Z6730,(R u112 Z2430 112),(R u112 Z2430 112)⟩,⟨Z3352,Z7227,Z3352,Z3352⟩⟩,⟨⟨(R u71 Z736 71),Z4683,(R u71 Z736 71),(R u71 Z736 71)⟩,⟨(R u93 Z1485 93),(R Z5389 u107 107),(R u93 Z1485 93),(R u93 Z1485 93)⟩,⟨Z2642,Z6822,Z2642,Z2642⟩,⟨Z3570,Z7473,Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3866,(R Z7748 u28 28),(R u65 Z66 65)⟩,⟨(R u84 Z950 84),(R Z4895 u76 76),(R u84 Z950 84),(R u84 Z950 84)⟩,⟨Z1773,(R Z5624 u107 107),Z1773,Z1773⟩,⟨Z2857,Z6960,Z2857,Z2857⟩⟩,⟨⟨(R u71 Z332 71),Z4191,(R u71 Z332 71),(R u71 Z332 71)⟩,⟨(R Z1128 u94 94),(R (R Z5028 u14 14) u107 107),(R Z1128 u94 94),(R Z1128 u94 94)⟩,⟨(R u71 Z2023 71),(R (R Z5814 u107 107) u124 124),(R u71 Z2023 71),(R u71 Z2023 71)⟩,⟨(R u57 Z3033 57),Z7094,(R u57 Z3033 57),(R u57 Z3033 57)⟩⟩,⟨⟨Z519,(R Z4463 u124 124),Z519,Z519⟩,⟨Z1288,(R (R Z5290 u45 45) u124 124),Z1288,Z1288⟩,⟨Z2507,Z6748,Z2507,Z2507⟩,⟨Z3415,Z7258,Z3415,Z3415⟩⟩,⟨⟨(R (R Z784 u14 14) u48 48),(R Z4731 u124 124),(R (R Z784 u14 14) u48 48),(R (R Z784 u14 14) u48 48)⟩,⟨(R Z1574 u29 29),Z5412,(R Z1574 u29 29),(R Z1574 u29 29)⟩,⟨Z2661,(R (R Z6846 u28 28) u52 52),Z2661,Z2661⟩,⟨Z3642,(R Z7530 u28 28),Z3642,Z3642⟩⟩⟩,⟨⟨⟨Z156,Z3951,Z7777,Z156⟩,⟨(R u84 Z1010 84),(R Z4933 u14 14),(R u84 Z1010 84),(R u84 Z1010 84)⟩,⟨Z1831,(R Z5648 u124 124),Z1831,Z1831⟩,⟨Z2877,(R Z6992 u28 28),Z2877,Z2877⟩⟩,⟨⟨(R u71 Z364 71),Z4255,(R u71 Z364 71),(R u71 Z364 71)⟩,⟨(R u71 Z1167 71),(R Z5051 u14 14),(R u71 Z1167 71),(R u71 Z1167 71)⟩,⟨(R u121 (R u106 Z2117 106) 121),(R Z5836 u45 45),(R u121 (R u106 Z2117 106) 121),(R u121 (R u106 Z2117 106) 121)⟩,⟨(R (R Z3234 u61 61) u64 64),(R Z7143 u52 52),(R (R Z3234 u61 61) u64 64),(R (R Z3234 u61 61) u64 64)⟩⟩,⟨⟨(R (R (R Z623 u14 14) u29 29) u45 45),(R Z4504 u100 100),(R (R (R Z623 u14 14) u29 29) u45 45),(R (R (R Z623 u14 14) u29 29) u45 45)⟩,⟨Z1358,(R Z5315 u100 100),Z1358,Z1358⟩,⟨(R u121 Z2551 121),Z6765,(R u121 Z2551 121),(R u121 Z2551 121)⟩,⟨Z3470,(R Z7322 u28 28),Z3470,Z3470⟩⟩,⟨⟨(R u65 Z840 65),(R Z4779 u76 76),(R u65 Z840 65),(R u65 Z840 65)⟩,⟨Z1598,(R (R Z5446 u45 45) u100 100),Z1598,Z1598⟩,⟨(R Z2745 u61 61),(R Z6867 u52 52),(R Z2745 u61 61),(R Z2745 u61 61)⟩,⟨Z3716,(R Z7594 u28 28),Z3716,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3801,Z7668,(R u65 Z20 65)⟩,⟨(R u84 Z892 84),(R Z4810 u76 76),(R u84 Z892 84),(R u84 Z892 84)⟩,⟨Z1659,Z5495,Z1659,Z1659⟩,⟨(R u126 Z2813 126),Z6895,(R u126 Z2813 126),(R u126 Z2813 126)⟩⟩,⟨⟨Z287,(R Z4038 u76 76),Z7826,Z287⟩,⟨Z1056,(R Z4961 u14 14),Z1056,Z1056⟩,⟨(R u46 (R u38 Z1929 38) 46),(R Z5698 u100 100),(R u46 (R u38 Z1929 38) 46),(R u46 (R u38 Z1929 38) 46)⟩,⟨Z2925,Z7041,Z2925,Z2925⟩⟩,⟨⟨(R u65 Z424 65),(R Z4321 u100 100),(R u65 Z424 65),(R u65 Z424 65)⟩,⟨(R u84 Z1213 84),Z5217,(R u84 Z1213 84),(R u84 Z1213 84)⟩,⟨(R (R Z2342 u110 110) u125 125),(R Z5872 u124 124),(R (R Z2342 u110 110) u125 125),(R (R Z2342 u110 110) u125 125)⟩,⟨Z3318,(R Z7205 u28 28),Z3318,Z3318⟩⟩,⟨⟨Z705,(R Z4631 u45 45),Z705,Z705⟩,⟨Z1388,(R Z5357 u100 100),Z1388,Z1388⟩,⟨(R Z2612 u122 122),(R Z6796 u28 28),(R Z2612 u122 122),(R Z2612 u122 122)⟩,⟨Z3531,(R Z7448 u28 28),Z3531,Z3531⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3832,(R Z7732 u52 52),(R u1 Z37 1)⟩,⟨Z917,(R (R (R Z4874 u76 76) u107 107) u124 124),Z917,Z917⟩,⟨Z1706,(R Z5592 u100 100),Z1706,Z1706⟩,⟨Z2840,Z6926,Z2840,Z2840⟩⟩,⟨⟨(R u71 Z319 71),(R Z4097 u14 14),(R u71 Z319 71),(R u71 Z319 71)⟩,⟨Z1103,(R (R Z4996 u14 14) u100 100),Z1103,Z1103⟩,⟨(R u7 Z1995 7),(R Z5802 u107 107),(R u7 Z1995 7),(R u7 Z1995 7)⟩,⟨(R u121 Z2962 121),(R Z7072 u28 28),(R u121 Z2962 121),(R u121 Z2962 121)⟩⟩,⟨⟨(R u106 Z486 106),(R Z4363 u124 124),(R u106 Z486 106),(R u106 Z486 106)⟩,⟨(R u57 Z1244 57),(R Z5257 u100 100),(R u57 Z1244 57),(R u57 Z1244 57)⟩,⟨Z2441,Z6734,Z2441,Z2441⟩,⟨Z3359,Z7241,Z3359,Z3359⟩⟩,⟨⟨(R u71 Z745 71),Z4691,(R u71 Z745 71),(R u71 Z745 71)⟩,⟨(R (R (R u93 Z1496 93) u94 94) u125 125),(R Z5394 u45 45),(R (R (R u93 Z1496 93) u94 94) u125 125),(R (R (R u93 Z1496 93) u94 94) u125 125)⟩,⟨Z2646,Z6830,Z2646,Z2646⟩,⟨Z3579,(R Z7491 u28 28),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3881,(R Z7753 u28 28),(R u65 Z70 65)⟩,⟨(R u84 Z997 84),(R (R Z4899 u76 76) u124 124),(R u84 Z997 84),(R u84 Z997 84)⟩,⟨Z1788,(R Z5629 u45 45),Z1788,Z1788⟩,⟨Z2862,(R Z6972 u28 28),Z2862,Z2862⟩⟩,⟨⟨(R u7 Z336 7),(R Z4206 u100 100),(R u7 Z336 7),(R u7 Z336 7)⟩,⟨(R u7 Z1137 7),(R (R Z5033 u14 14) u45 45),(R u7 Z1137 7),(R u7 Z1137 7)⟩,⟨Z2036,(R Z5824 u45 45),Z2036,Z2036⟩,⟨(R u121 Z3059 121),(R Z7105 u52 52),(R u121 Z3059 121),(R u121 Z3059 121)⟩⟩,⟨⟨(R (R Z543 u76 76) u107 107),(R (R Z4482 u45 45) u100 100),(R (R Z543 u76 76) u107 107),(R (R Z543 u76 76) u107 107)⟩,⟨(R (R Z1312 u28 28) u58 58),Z5300,(R (R Z1312 u28 28) u58 58),(R (R Z1312 u28 28) u58 58)⟩,⟨(R u57 Z2516 57),Z6752,(R u57 Z2516 57),(R u57 Z2516 57)⟩,⟨Z3424,Z7269,Z3424,Z3424⟩⟩,⟨⟨Z798,(R (R (R Z4739 u14 14) u76 76) u100 100),Z798,Z798⟩,⟨(R u93 Z1581 93),Z5416,(R u93 Z1581 93),(R u93 Z1581 93)⟩,⟨Z2665,Z6851,Z2665,Z2665⟩,⟨Z3649,(R Z7550 u52 52),Z3649,Z3649⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),Z3971,Z7797,(R Z164 u20 20)⟩,⟨(R u84 Z1014 84),(R Z4937 u14 14),(R u84 Z1014 84),(R u84 Z1014 84)⟩,⟨(R (R Z1844 u44 44) u52 52),(R (R Z5675 u100 100) u107 107),(R (R Z1844 u44 44) u52 52),(R (R Z1844 u44 44) u52 52)⟩,⟨(R (R (R Z2900 u52 52) u54 54) u64 64),(R Z6996 u28 28),(R (R (R Z2900 u52 52) u54 54) u64 64),(R (R (R Z2900 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z368 71),(R Z4268 u100 100),(R u71 Z368 71),(R u71 Z368 71)⟩,⟨(R u71 Z1174 71),(R Z5055 u14 14),(R u71 Z1174 71),(R u71 Z1174 71)⟩,⟨(R u108 (R u106 Z2164 106) 108),(R Z5855 u124 124),(R u108 (R u106 Z2164 106) 108),(R u108 (R u106 Z2164 106) 108)⟩,⟨Z3254,Z7155,Z3254,Z3254⟩⟩,⟨⟨Z629,(R Z4512 u100 100),Z629,Z629⟩,⟨(R Z1364 u28 28),Z5322,(R Z1364 u28 28),(R Z1364 u28 28)⟩,⟨(R (R (R Z2581 u52 52) u54 54) u58 58),Z6772,(R (R (R Z2581 u52 52) u54 54) u58 58),(R (R (R Z2581 u52 52) u54 54) u58 58)⟩,⟨Z3489,Z7391,Z3489,Z3489⟩⟩,⟨⟨(R u65 Z849 65),(R Z4783 u76 76),(R u65 Z849 65),(R u65 Z849 65)⟩,⟨(R (R (R Z1628 u28 28) u30 30) u64 64),(R Z5451 u100 100),(R (R (R Z1628 u28 28) u30 30) u64 64),(R (R (R Z1628 u28 28) u30 30) u64 64)⟩,⟨Z2751,Z6875,Z2751,Z2751⟩,⟨Z3752,Z7607,Z3752,Z3752⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3763,(R Z7632 u52 52),(R u1 Z5 1)⟩,⟨Z869,(R (R Z4791 u45 45) u76 76),Z869,Z869⟩,⟨Z1638,(R Z5476 u107 107),Z1638,Z1638⟩,⟨Z2761,Z6884,Z2761,Z2761⟩⟩,⟨⟨(R u7 (R u1 Z205 1) 7),(R Z3987 u76 76),(R Z7806 u52 52),(R u7 (R u1 Z205 1) 7)⟩,⟨(R u84 Z1019 84),(R Z4946 u14 14),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1909,(R (R Z5681 u45 45) u100 100),Z1909,Z1909⟩,⟨Z2908,Z7011,Z2908,Z2908⟩⟩,⟨⟨(R u1 Z389 1),Z4295,(R u1 Z389 1),(R u1 Z389 1)⟩,⟨Z1191,(R Z5200 u45 45),Z1191,Z1191⟩,⟨Z2204,(R Z5860 u124 124),Z2204,Z2204⟩,⟨(R Z3259 u125 125),Z7166,(R Z3259 u125 125),(R Z3259 u125 125)⟩⟩,⟨⟨(R u93 Z644 93),(R Z4609 u107 107),(R u93 Z644 93),(R u93 Z644 93)⟩,⟨Z1373,(R Z5340 u100 100),Z1373,Z1373⟩,⟨Z2589,Z6780,Z2589,Z2589⟩,⟨Z3503,Z7416,Z3503,Z3503⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3818,(R Z7691 u28 28),(R u65 Z25 65)⟩,⟨(R u84 Z901 84),(R Z4834 u76 76),(R u84 Z901 84),(R u84 Z901 84)⟩,⟨(R u1 Z1675 1),Z5500,(R u1 Z1675 1),(R u1 Z1675 1)⟩,⟨Z2827,Z6903,Z2827,Z2827⟩⟩,⟨⟨(R Z297 u102 102),(R Z4053 u14 14),(R Z7846 u52 52),(R Z297 u102 102)⟩,⟨Z1072,(R (R Z4979 u14 14) u100 100),Z1072,Z1072⟩,⟨(R u46 (R u38 Z1939 38) 46),(R (R Z5703 u100 100) u124 124),(R u46 (R u38 Z1939 38) 46),(R u46 (R u38 Z1939 38) 46)⟩,⟨Z2930,Z7048,Z2930,Z2930⟩⟩,⟨⟨Z436,(R Z4335 u107 107),Z436,Z436⟩,⟨(R u84 Z1221 84),(R Z5235 u100 100),(R u84 Z1221 84),(R u84 Z1221 84)⟩,⟨Z2401,Z6720,Z2401,Z2401⟩,⟨Z3328,Z7214,Z3328,Z3328⟩⟩,⟨⟨(R u7 Z716 7),(R (R Z4641 u45 45) u124 124),(R u7 Z716 7),(R u7 Z716 7)⟩,⟨Z1393,(R Z5362 u100 100),Z1393,Z1393⟩,⟨Z2632,(R Z6808 u28 28),Z2632,Z2632⟩,⟨Z3548,Z7461,Z3548,Z3548⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3858,(R Z7740 u28 28),(R u1 Z42 1)⟩,⟨(R Z940 u20 20),(R (R Z4882 u45 45) u76 76),(R Z940 u20 20),(R Z940 u20 20)⟩,⟨(R u106 Z1746 106),(R Z5597 u100 100),(R u106 Z1746 106),(R u106 Z1746 106)⟩,⟨Z2850,Z6948,Z2850,Z2850⟩⟩,⟨⟨(R u71 Z325 71),(R Z4109 u14 14),(R u71 Z325 71),(R u71 Z325 71)⟩,⟨Z1112,(R (R Z5001 u14 14) u100 100),Z1112,Z1112⟩,⟨(R u71 Z2012 71),(R Z5807 u107 107),(R u71 Z2012 71),(R u71 Z2012 71)⟩,⟨(R u57 Z3020 57),(R Z7080 u52 52),(R u57 Z3020 57),(R u57 Z3020 57)⟩⟩,⟨⟨Z499,(R Z4434 u107 107),Z499,Z499⟩,⟨(R u121 Z1270 121),(R Z5282 u107 107),(R u121 Z1270 121),(R u121 Z1270 121)⟩,⟨(R u112 (R u108 Z2487 108) 112),Z6740,(R u112 (R u108 Z2487 108) 112),(R u112 (R u108 Z2487 108) 112)⟩,⟨Z3384,(R Z7250 u28 28),Z3384,Z3384⟩⟩,⟨⟨Z758,Z4706,Z758,Z758⟩,⟨Z1558,Z5405,Z1558,Z1558⟩,⟨Z2652,Z6838,Z2652,Z2652⟩,⟨Z3614,(R Z7520 u52 52),Z3614,Z3614⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3886,(R (R Z7761 u28 28) u52 52),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u84 Z1003 84),(R Z4922 u14 14),(R u84 Z1003 84),(R u84 Z1003 84)⟩,⟨(R Z1814 u100 100),Z5640,(R Z1814 u100 100),(R Z1814 u100 100)⟩,⟨Z2868,(R Z6980 u52 52),Z2868,Z2868⟩⟩,⟨⟨(R u7 Z341 7),(R Z4223 u45 45),(R u7 Z341 7),(R u7 Z341 7)⟩,⟨(R u7 Z1146 7),(R Z5044 u14 14),(R u7 Z1146 7),(R u7 Z1146 7)⟩,⟨(R u112 Z2064 112),(R Z5829 u45 45),(R u112 Z2064 112),(R u112 Z2064 112)⟩,⟨(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R Z7126 u52 52),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64),(R (R (R (R (R Z3097 u28 28) u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z551,(R Z4494 u100 100),Z551,Z551⟩,⟨Z1328,(R Z5305 u124 124),Z1328,Z1328⟩,⟨(R u121 Z2538 121),Z6757,(R u121 Z2538 121),(R u121 Z2538 121)⟩,⟨Z3439,(R Z7276 u52 52),Z3439,Z3439⟩⟩,⟨⟨Z811,(R (R Z4748 u14 14) u76 76),Z811,Z811⟩,⟨Z1589,Z5437,Z1589,Z1589⟩,⟨(R (R Z2713 u100 100) u124 124),Z6858,(R (R Z2713 u100 100) u124 124),(R (R Z2713 u100 100) u124 124)⟩,⟨Z3663,Z7585,Z3663,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z13 1),Z3780,(R Z7646 u28 28),(R u1 Z13 1)⟩,⟨Z882,(R Z4796 u76 76),Z882,Z882⟩,⟨Z1650,(R Z5480 u107 107),Z1650,Z1650⟩,⟨(R Z2769 u125 125),Z6888,(R Z2769 u125 125),(R Z2769 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z231 65) 71),(R (R Z4003 u76 76) u100 100),(R Z7815 u52 52),(R u71 (R u65 Z231 65) 71)⟩,⟨Z1023,(R (R Z4950 u14 14) u124 124),Z1023,Z1023⟩,⟨(R Z1920 u102 102),(R (R (R Z5685 u45 45) u100 100) u124 124),(R Z1920 u102 102),(R Z1920 u102 102)⟩,⟨Z2914,(R Z7025 u52 52),Z2914,Z2914⟩⟩,⟨⟨(R u1 Z398 1),Z4304,(R u1 Z398 1),(R u1 Z398 1)⟩,⟨Z1202,(R Z5206 u124 124),Z1202,Z1202⟩,⟨(R Z2212 u44 44),(R Z5864 u124 124),(R Z2212 u44 44),(R Z2212 u44 44)⟩,⟨(R u126 Z3292 126),(R Z7192 u28 28),(R u126 Z3292 126),(R u126 Z3292 126)⟩⟩,⟨⟨Z683,(R (R Z4615 u107 107) u124 124),Z683,Z683⟩,⟨Z1377,Z5347,Z1377,Z1377⟩,⟨Z2599,Z6786,Z2599,Z2599⟩,⟨Z3519,Z7436,Z3519,Z3519⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3824,Z7698,(R u65 Z29 65)⟩,⟨(R u84 Z905 84),(R (R Z4843 u76 76) u100 100),(R u84 Z905 84),(R u84 Z905 84)⟩,⟨(R u65 Z1694 65),(R Z5504 u124 124),(R u65 Z1694 65),(R u65 Z1694 65)⟩,⟨Z2832,Z6909,Z2832,Z2832⟩⟩,⟨⟨(R u7 Z309 7),(R Z4069 u14 14),(R u7 Z309 7),(R u7 Z309 7)⟩,⟨Z1082,(R Z4986 u14 14),Z1082,Z1082⟩,⟨(R u7 Z1981 7),(R (R Z5707 u100 100) u124 124),(R u7 Z1981 7),(R u7 Z1981 7)⟩,⟨(R u57 Z2946 57),Z7057,(R u57 Z2946 57),(R u57 Z2946 57)⟩⟩,⟨⟨(R (R Z462 u14 14) u42 42),Z4348,(R (R Z462 u14 14) u42 42),(R (R Z462 u14 14) u42 42)⟩,⟨(R u84 Z1225 84),(R (R Z5249 u100 100) u107 107),(R u84 Z1225 84),(R u84 Z1225 84)⟩,⟨(R (R Z2425 u45 45) u48 48),Z6725,(R (R Z2425 u45 45) u48 48),(R (R Z2425 u45 45) u48 48)⟩,⟨Z3339,Z7222,Z3339,Z3339⟩⟩,⟨⟨(R u7 Z723 7),Z4675,(R u7 Z723 7),(R u7 Z723 7)⟩,⟨(R u84 Z1431 84),(R Z5386 u107 107),(R u84 Z1431 84),(R u84 Z1431 84)⟩,⟨(R Z2637 u52 52),(R Z6816 u52 52),(R Z2637 u52 52),(R Z2637 u52 52)⟩,⟨Z3566,Z7467,Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3862,(R Z7745 u28 28),(R u65 Z63 65)⟩,⟨(R u84 Z945 84),(R (R Z4892 u76 76) u124 124),(R u84 Z945 84),(R u84 Z945 84)⟩,⟨Z1767,(R Z5621 u107 107),Z1767,Z1767⟩,⟨Z2854,(R Z6957 u52 52),Z2854,Z2854⟩⟩,⟨⟨(R u71 Z329 71),(R (R Z4115 u14 14) u124 124),(R u71 Z329 71),(R u71 Z329 71)⟩,⟨(R Z1124 u94 94),(R (R Z5025 u14 14) u107 107),(R Z1124 u94 94),(R Z1124 u94 94)⟩,⟨(R u71 Z2019 71),(R Z5811 u107 107),(R u71 Z2019 71),(R u71 Z2019 71)⟩,⟨(R u57 Z3030 57),Z7088,(R u57 Z3030 57),(R u57 Z3030 57)⟩⟩,⟨⟨Z512,Z4453,Z512,Z512⟩,⟨(R u121 Z1277 121),(R Z5287 u45 45),(R u121 Z1277 121),(R u121 Z1277 121)⟩,⟨(R u112 (R u108 Z2498 108) 112),Z6745,(R u112 (R u108 Z2498 108) 112),(R u112 (R u108 Z2498 108) 112)⟩,⟨Z3390,(R (R Z7255 u28 28) u52 52),Z3390,Z3390⟩⟩,⟨⟨(R (R Z780 u14 14) u48 48),Z4719,(R (R Z780 u14 14) u48 48),(R (R Z780 u14 14) u48 48)⟩,⟨Z1563,Z5409,Z1563,Z1563⟩,⟨Z2658,(R Z6842 u28 28),Z2658,Z2658⟩,⟨Z3619,(R Z7525 u28 28),Z3619,Z3619⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3923,Z7769,(R u71 (R u65 Z126 65) 71)⟩,⟨(R u84 Z1007 84),(R (R Z4929 u14 14) u45 45),(R u84 Z1007 84),(R u84 Z1007 84)⟩,⟨Z1819,(R Z5645 u124 124),Z1819,Z1819⟩,⟨Z2874,Z6986,Z2874,Z2874⟩⟩,⟨⟨(R u71 Z361 71),(R Z4247 u124 124),(R u71 Z361 71),(R u71 Z361 71)⟩,⟨(R u71 Z1161 71),(R Z5048 u14 14),(R u71 Z1161 71),(R u71 Z1161 71)⟩,⟨(R u57 Z2097 57),(R (R Z5833 u45 45) u124 124),(R u57 Z2097 57),(R u57 Z2097 57)⟩,⟨Z3231,(R Z7136 u28 28),Z3231,Z3231⟩⟩,⟨⟨(R (R Z572 u28 28) u44 44),(R Z4499 u100 100),(R (R Z572 u28 28) u44 44),(R (R Z572 u28 28) u44 44)⟩,⟨(R (R Z1340 u94 94) u122 122),(R Z5310 u124 124),(R (R Z1340 u94 94) u122 122),(R (R Z1340 u94 94) u122 122)⟩,⟨(R u121 Z2547 121),(R Z6762 u52 52),(R u121 Z2547 121),(R u121 Z2547 121)⟩,⟨Z3446,(R Z7285 u52 52),Z3446,Z3446⟩⟩,⟨⟨(R u1 Z825 1),(R (R Z4772 u76 76) u100 100),(R u1 Z825 1),(R u1 Z825 1)⟩,⟨(R u93 Z1594 93),(R Z5441 u124 124),(R u93 Z1594 93),(R u93 Z1594 93)⟩,⟨(R (R Z2741 u54 54) u61 61),Z6863,(R (R Z2741 u54 54) u61 61),(R (R Z2741 u54 54) u61 61)⟩,⟨Z3689,(R Z7590 u28 28),Z3689,Z3689⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3786,Z7660,(R u1 Z17 1)⟩,⟨(R Z887 u20 20),(R (R Z4805 u45 45) u76 76),(R Z887 u20 20),(R Z887 u20 20)⟩,⟨(R Z1655 u94 94),(R (R Z5486 u45 45) u124 124),(R Z1655 u94 94),(R Z1655 u94 94)⟩,⟨(R u126 Z2803 126),Z6892,(R u126 Z2803 126),(R u126 Z2803 126)⟩⟩,⟨⟨(R u38 Z263 38),(R Z4026 u76 76),(R Z7821 u52 52),(R u38 Z263 38)⟩,⟨(R Z1049 u29 29),(R (R Z4957 u14 14) u107 107),(R Z1049 u29 29),(R Z1049 u29 29)⟩,⟨(R u38 Z1925 38),(R Z5695 u100 100),(R u38 Z1925 38),(R u38 Z1925 38)⟩,⟨Z2921,(R Z7036 u52 52),Z2921,Z2921⟩⟩,⟨⟨(R u65 Z418 65),Z4310,(R u65 Z418 65),(R u65 Z418 65)⟩,⟨(R u84 Z1209 84),(R Z5213 u107 107),(R u84 Z1209 84),(R u84 Z1209 84)⟩,⟨Z2334,(R Z5869 u124 124),Z2334,Z2334⟩,⟨(R u126 Z3305 126),(R Z7200 u52 52),(R u126 Z3305 126),(R u126 Z3305 126)⟩⟩,⟨⟨(R (R Z702 u94 94) u110 110),(R Z4626 u45 45),(R (R Z702 u94 94) u110 110),(R (R Z702 u94 94) u110 110)⟩,⟨Z1385,Z5351,Z1385,Z1385⟩,⟨(R Z2608 u122 122),Z6792,(R Z2608 u122 122),(R Z2608 u122 122)⟩,⟨Z3527,(R Z7445 u28 28),Z3527,Z3527⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3828,Z7713,(R u65 Z33 65)⟩,⟨Z909,(R (R (R Z4847 u76 76) u100 100) u124 124),Z909,Z909⟩,⟨(R u65 Z1701 65),(R Z5508 u124 124),(R u65 Z1701 65),(R u65 Z1701 65)⟩,⟨Z2837,Z6919,Z2837,Z2837⟩⟩,⟨⟨(R u7 Z316 7),(R (R Z4086 u14 14) u107 107),(R u7 Z316 7),(R u7 Z316 7)⟩,⟨(R (R Z1100 u30 30) u54 54),(R Z4990 u14 14),(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,⟨(R u7 Z1990 7),(R (R Z5793 u45 45) u107 107),(R u7 Z1990 7),(R u7 Z1990 7)⟩,⟨(R u121 Z2956 121),Z7065,(R u121 Z2956 121),(R u121 Z2956 121)⟩⟩,⟨⟨Z483,Z4355,Z483,Z483⟩,⟨Z1232,(R Z5254 u100 100),Z1232,Z1232⟩,⟨(R u112 Z2431 112),Z6731,(R u112 Z2431 112),(R u112 Z2431 112)⟩,⟨Z3353,Z7230,Z3353,Z3353⟩⟩,⟨⟨(R u71 Z739 71),(R Z4686 u124 124),(R u71 Z739 71),(R u71 Z739 71)⟩,⟨(R u93 Z1487 93),(R Z5391 u45 45),(R u93 Z1487 93),(R u93 Z1487 93)⟩,⟨Z2643,Z6824,Z2643,Z2643⟩,⟨Z3572,(R Z7477 u52 52),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3868,(R Z7749 u28 28),(R u65 Z67 65)⟩,⟨(R u84 Z952 84),(R (R Z4896 u76 76) u124 124),(R u84 Z952 84),(R u84 Z952 84)⟩,⟨Z1779,(R Z5626 u45 45),Z1779,Z1779⟩,⟨Z2858,(R Z6961 u28 28),Z2858,Z2858⟩⟩,⟨⟨(R u71 Z333 71),Z4195,(R u71 Z333 71),(R u71 Z333 71)⟩,⟨Z1129,(R (R Z5030 u14 14) u45 45),Z1129,Z1129⟩,⟨Z2024,(R Z5815 u107 107),Z2024,Z2024⟩,⟨(R u57 Z3034 57),(R Z7097 u28 28),(R u57 Z3034 57),(R u57 Z3034 57)⟩⟩,⟨⟨Z531,Z4467,Z531,Z531⟩,⟨Z1296,(R Z5291 u45 45),Z1296,Z1296⟩,⟨(R u57 Z2509 57),Z6749,(R u57 Z2509 57),(R u57 Z2509 57)⟩,⟨Z3417,Z7265,Z3417,Z3417⟩⟩,⟨⟨Z787,(R (R Z4734 u14 14) u76 76),Z787,Z787⟩,⟨Z1578,(R Z5413 u124 124),Z1578,Z1578⟩,⟨Z2662,(R Z6847 u28 28),Z2662,Z2662⟩,⟨Z3644,Z7539,Z3644,Z3644⟩⟩⟩,⟨⟨⟨Z159,Z3955,(R Z7780 u52 52),Z159⟩,⟨(R u84 Z1011 84),(R Z4934 u14 14),(R u84 Z1011 84),(R u84 Z1011 84)⟩,⟨(R (R Z1839 u44 44) u52 52),Z5649,(R (R Z1839 u44 44) u52 52),(R (R Z1839 u44 44) u52 52)⟩,⟨Z2878,(R Z6993 u28 28),Z2878,Z2878⟩⟩,⟨⟨(R u71 Z365 71),Z4263,(R u71 Z365 71),(R u71 Z365 71)⟩,⟨(R u71 Z1169 71),(R (R Z5052 u14 14) u124 124),(R u71 Z1169 71),(R u71 Z1169 71)⟩,⟨(R u121 (R u106 Z2119 106) 121),(R (R Z5837 u45 45) u124 124),(R u121 (R u106 Z2119 106) 121),(R u121 (R u106 Z2119 106) 121)⟩,⟨Z3242,Z7145,Z3242,Z3242⟩⟩,⟨⟨(R (R Z625 u29 29) u45 45),(R (R Z4506 u100 100) u124 124),(R (R Z625 u29 29) u45 45),(R (R Z625 u29 29) u45 45)⟩,⟨Z1361,(R Z5318 u107 107),Z1361,Z1361⟩,⟨Z2556,Z6766,Z2556,Z2556⟩,⟨Z3471,Z7335,Z3471,Z3471⟩⟩,⟨⟨(R u65 Z843 65),(R Z4780 u76 76),(R u65 Z843 65),(R u65 Z843 65)⟩,⟨Z1604,(R Z5448 u100 100),Z1604,Z1604⟩,⟨Z2746,Z6868,Z2746,Z2746⟩,⟨Z3718,(R (R Z7595 u28 28) u52 52),Z3718,Z3718⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3803,(R Z7671 u52 52),(R u65 Z21 65)⟩,⟨(R u84 Z894 84),(R (R Z4811 u76 76) u124 124),(R u84 Z894 84),(R u84 Z894 84)⟩,⟨(R u1 Z1663 1),Z5496,(R u1 Z1663 1),(R u1 Z1663 1)⟩,⟨(R u126 Z2816 126),Z6896,(R u126 Z2816 126),(R u126 Z2816 126)⟩⟩,⟨⟨Z290,(R Z4039 u76 76),(R Z7830 u52 52),Z290⟩,⟨(R u93 Z1058 93),(R Z4962 u14 14),(R u93 Z1058 93),(R u93 Z1058 93)⟩,⟨(R u38 Z1931 38),(R Z5699 u100 100),(R u38 Z1931 38),(R u38 Z1931 38)⟩,⟨Z2926,Z7042,Z2926,Z2926⟩⟩,⟨⟨(R u65 Z427 65),(R Z4322 u100 100),(R u65 Z427 65),(R u65 Z427 65)⟩,⟨(R u84 Z1215 84),Z5218,(R u84 Z1215 84),(R u84 Z1215 84)⟩,⟨(R (R Z2344 u110 110) u125 125),Z6713,(R (R Z2344 u110 110) u125 125),(R (R Z2344 u110 110) u125 125)⟩,⟨Z3319,Z7207,Z3319,Z3319⟩⟩,⟨⟨(R u7 Z707 7),(R Z4633 u45 45),(R u7 Z707 7),(R u7 Z707 7)⟩,⟨Z1389,(R Z5358 u100 100),Z1389,Z1389⟩,⟨Z2613,Z6798,Z2613,Z2613⟩,⟨Z3534,(R Z7450 u28 28),Z3534,Z3534⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3833,(R Z7733 u28 28),(R u1 Z38 1)⟩,⟨Z928,(R (R Z4877 u45 45) u76 76),Z928,Z928⟩,⟨Z1712,(R Z5593 u100 100),Z1712,Z1712⟩,⟨Z2842,Z6931,Z2842,Z2842⟩⟩,⟨⟨(R u71 Z320 71),(R Z4099 u14 14),(R u71 Z320 71),(R u71 Z320 71)⟩,⟨Z1105,(R (R Z4997 u14 14) u100 100),Z1105,Z1105⟩,⟨(R u7 Z1996 7),(R Z5803 u107 107),(R u7 Z1996 7),(R u7 Z1996 7)⟩,⟨(R u121 Z2963 121),Z7074,(R u121 Z2963 121),(R u121 Z2963 121)⟩⟩,⟨⟨(R Z487 u76 76),Z4365,(R Z487 u76 76),(R Z487 u76 76)⟩,⟨(R u57 Z1245 57),(R (R Z5277 u45 45) u107 107),(R u57 Z1245 57),(R u57 Z1245 57)⟩,⟨Z2443,Z6735,Z2443,Z2443⟩,⟨Z3372,Z7243,Z3372,Z3372⟩⟩,⟨⟨(R u71 Z746 71),Z4695,(R u71 Z746 71),(R u71 Z746 71)⟩,⟨(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R Z5395 u45 45) u124 124),(R (R (R u93 Z1497 93) u94 94) u125 125),(R (R (R u93 Z1497 93) u94 94) u125 125)⟩,⟨Z2647,Z6831,Z2647,Z2647⟩,⟨Z3609,Z7496,Z3609,Z3609⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3882,(R Z7754 u28 28),(R u65 Z71 65)⟩,⟨(R u84 Z998 84),(R (R Z4901 u76 76) u124 124),(R u84 Z998 84),(R u84 Z998 84)⟩,⟨Z1790,(R (R Z5630 u45 45) u124 124),Z1790,Z1790⟩,⟨Z2863,Z6974,Z2863,Z2863⟩⟩,⟨⟨(R u7 Z337 7),(R Z4207 u100 100),(R u7 Z337 7),(R u7 Z337 7)⟩,⟨(R u7 Z1139 7),(R (R (R Z5034 u14 14) u45 45) u124 124),(R u7 Z1139 7),(R u7 Z1139 7)⟩,⟨(R u38 Z2042 38),(R Z5825 u45 45),(R u38 Z2042 38),(R u38 Z2042 38)⟩,⟨(R (R Z3069 u107 107) u124 124),Z7106,(R (R Z3069 u107 107) u124 124),(R (R Z3069 u107 107) u124 124)⟩⟩,⟨⟨(R (R Z544 u76 76) u107 107),(R (R Z4484 u45 45) u100 100),(R (R Z544 u76 76) u107 107),(R (R Z544 u76 76) u107 107)⟩,⟨(R (R (R Z1314 u28 28) u30 30) u58 58),(R Z5301 u124 124),(R (R (R Z1314 u28 28) u30 30) u58 58),(R (R (R Z1314 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2518 57),Z6753,(R u57 Z2518 57),(R u57 Z2518 57)⟩,⟨Z3425,(R Z7270 u52 52),Z3425,Z3425⟩⟩,⟨⟨(R u112 Z799 112),(R (R (R Z4742 u14 14) u76 76) u107 107),(R u112 Z799 112),(R u112 Z799 112)⟩,⟨(R u93 Z1582 93),(R Z5417 u124 124),(R u93 Z1582 93),(R u93 Z1582 93)⟩,⟨Z2693,(R Z6854 u52 52),Z2693,Z2693⟩,⟨Z3651,Z7558,Z3651,Z3651⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(R (R Z3974 u14 14) u76 76),Z7798,(R Z166 u20 20)⟩,⟨(R u84 Z1015 84),(R Z4939 u14 14),(R u84 Z1015 84),(R u84 Z1015 84)⟩,⟨Z1871,(R (R Z5676 u100 100) u107 107),Z1871,Z1871⟩,⟨(R (R Z2901 u52 52) u54 54),(R (R Z6999 u28 28) u52 52),(R (R Z2901 u52 52) u54 54),(R (R Z2901 u52 52) u54 54)⟩⟩,⟨⟨(R u71 Z369 71),(R Z4279 u107 107),(R u71 Z369 71),(R u71 Z369 71)⟩,⟨(R u71 Z1175 71),(R (R Z5056 u14 14) u124 124),(R u71 Z1175 71),(R u71 Z1175 71)⟩,⟨(R u108 (R u106 Z2166 106) 108),Z5856,(R u108 (R u106 Z2166 106) 108),(R u108 (R u106 Z2166 106) 108)⟩,⟨Z3255,(R Z7156 u52 52),Z3255,Z3255⟩⟩,⟨⟨(R u93 Z631 93),(R (R Z4590 u45 45) u107 107),(R u93 Z631 93),(R u93 Z631 93)⟩,⟨(R Z1365 u28 28),Z5323,(R Z1365 u28 28),(R Z1365 u28 28)⟩,⟨(R (R (R Z2582 u52 52) u54 54) u58 58),Z6773,(R (R (R Z2582 u52 52) u54 54) u58 58),(R (R (R Z2582 u52 52) u54 54) u58 58)⟩,⟨Z3495,(R Z7401 u28 28),Z3495,Z3495⟩⟩,⟨⟨(R u65 Z854 65),(R Z4784 u76 76),(R u65 Z854 65),(R u65 Z854 65)⟩,⟨(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R Z5452 u100 100) u124 124),(R (R (R Z1629 u28 28) u30 30) u64 64),(R (R (R Z1629 u28 28) u30 30) u64 64)⟩,⟨Z2752,(R Z6876 u52 52),Z2752,Z2752⟩,⟨Z3753,Z7609,Z3753,Z3753⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3775,(R Z7641 u52 52),(R u1 Z6 1)⟩,⟨Z871,(R Z4793 u76 76),Z871,Z871⟩,⟨Z1639,(R Z5477 u107 107),Z1639,Z1639⟩,⟨Z2764,Z6885,Z2764,Z2764⟩⟩,⟨⟨(R u7 (R u1 Z206 1) 7),(R Z3988 u76 76),Z7809,(R u7 (R u1 Z206 1) 7)⟩,⟨(R u84 Z1020 84),(R Z4947 u14 14),(R u84 Z1020 84),(R u84 Z1020 84)⟩,⟨Z1911,(R (R Z5682 u45 45) u100 100),Z1911,Z1911⟩,⟨Z2909,Z7017,Z2909,Z2909⟩⟩,⟨⟨(R u1 Z392 1),Z4299,(R u1 Z392 1),(R u1 Z392 1)⟩,⟨Z1196,Z5202,Z1196,Z1196⟩,⟨Z2207,Z5861,Z2207,Z2207⟩,⟨(R Z3260 u125 125),(R Z7170 u52 52),(R Z3260 u125 125),(R Z3260 u125 125)⟩⟩,⟨⟨Z647,(R Z4610 u107 107),Z647,Z647⟩,⟨Z1374,(R Z5343 u107 107),Z1374,Z1374⟩,⟨Z2590,Z6782,Z2590,Z2590⟩,⟨Z3505,Z7418,Z3505,Z3505⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3820,(R Z7692 u28 28),(R u65 Z26 65)⟩,⟨(R u84 Z902 84),(R Z4835 u76 76),(R u84 Z902 84),(R u84 Z902 84)⟩,⟨Z1680,(R Z5501 u124 124),Z1680,Z1680⟩,⟨Z2828,Z6905,Z2828,Z2828⟩⟩,⟨⟨(R Z298 u102 102),(R Z4055 u14 14),(R Z7848 u52 52),(R Z298 u102 102)⟩,⟨Z1076,(R (R Z4982 u14 14) u107 107),Z1076,Z1076⟩,⟨(R u46 (R u38 Z1942 38) 46),(R Z5704 u100 100),(R u46 (R u38 Z1942 38) 46),(R u46 (R u38 Z1942 38) 46)⟩,⟨(R u57 Z2939 57),Z7050,(R u57 Z2939 57),(R u57 Z2939 57)⟩⟩,⟨⟨Z440,(R Z4338 u45 45),Z440,Z440⟩,⟨Z1222,(R Z5239 u45 45),Z1222,Z1222⟩,⟨Z2418,(R Z6721 u28 28),Z2418,Z2418⟩,⟨Z3333,Z7215,Z3333,Z3333⟩⟩,⟨⟨(R u7 Z719 7),(R (R Z4643 u45 45) u124 124),(R u7 Z719 7),(R u7 Z719 7)⟩,⟨Z1421,(R (R Z5382 u45 45) u107 107),Z1421,Z1421⟩,⟨Z2633,Z6810,Z2633,Z2633⟩,⟨Z3550,Z7463,Z3550,Z3550⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3859,(R Z7741 u28 28),(R u1 Z43 1)⟩,⟨(R Z942 u20 20),(R Z4889 u76 76),(R Z942 u20 20),(R Z942 u20 20)⟩,⟨(R u106 Z1758 106),(R (R Z5617 u45 45) u107 107),(R u106 Z1758 106),(R u106 Z1758 106)⟩,⟨Z2851,(R Z6949 u28 28),Z2851,Z2851⟩⟩,⟨⟨(R u71 Z326 71),(R Z4111 u14 14),(R u71 Z326 71),(R u71 Z326 71)⟩,⟨Z1118,(R (R (R Z5021 u14 14) u45 45) u107 107),Z1118,Z1118⟩,⟨(R u71 Z2013 71),(R Z5808 u107 107),(R u71 Z2013 71),(R u71 Z2013 71)⟩,⟨(R u57 Z3021 57),Z7082,(R u57 Z3021 57),(R u57 Z3021 57)⟩⟩,⟨⟨Z500,(R Z4439 u45 45),Z500,Z500⟩,⟨(R u121 Z1271 121),(R (R Z5283 u107 107) u124 124),(R u121 Z1271 121),(R u121 Z1271 121)⟩,⟨(R u112 Z2489 112),Z6741,(R u112 Z2489 112),(R u112 Z2489 112)⟩,⟨Z3385,(R Z7251 u28 28),Z3385,Z3385⟩⟩,⟨⟨Z764,Z4707,Z764,Z764⟩,⟨Z1559,(R Z5406 u124 124),Z1559,Z1559⟩,⟨Z2655,(R Z6839 u28 28),Z2655,Z2655⟩,⟨Z3615,(R Z7522 u28 28),Z3615,Z3615⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z3895 u76 76),(R Z7762 u28 28),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u84 Z1004 84),(R Z4924 u14 14),(R u84 Z1004 84),(R u84 Z1004 84)⟩,⟨(R (R Z1815 u100 100) u107 107),(R Z5641 u124 124),(R (R Z1815 u100 100) u107 107),(R (R Z1815 u100 100) u107 107)⟩,⟨Z2869,(R Z6982 u28 28),Z2869,Z2869⟩⟩,⟨⟨(R u7 Z342 7),(R Z4224 u45 45),(R u7 Z342 7),(R u7 Z342 7)⟩,⟨(R u7 Z1148 7),(R (R Z5045 u14 14) u124 124),(R u7 Z1148 7),(R u7 Z1148 7)⟩,⟨(R u112 Z2076 112),(R (R Z5830 u45 45) u124 124),(R u112 Z2076 112),(R u112 Z2076 112)⟩,⟨(R u126 Z3201 126),(R Z7130 u28 28),(R u126 Z3201 126),(R u126 Z3201 126)⟩⟩,⟨⟨Z557,(R Z4495 u100 100),Z557,Z557⟩,⟨(R (R Z1336 u94 94) u122 122),Z5306,(R (R Z1336 u94 94) u122 122),(R (R Z1336 u94 94) u122 122)⟩,⟨(R u121 Z2541 121),Z6758,(R u121 Z2541 121),(R u121 Z2541 121)⟩,⟨Z3441,Z7277,Z3441,Z3441⟩⟩,⟨⟨(R u1 Z814 1),(R (R (R Z4749 u14 14) u76 76) u124 124),(R u1 Z814 1),(R u1 Z814 1)⟩,⟨(R u93 Z1590 93),Z5438,(R u93 Z1590 93),(R u93 Z1590 93)⟩,⟨Z2719,Z6860,Z2719,Z2719⟩,⟨Z3670,(R Z7586 u52 52),Z3670,Z3670⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3782,(R Z7647 u28 28),(R u1 Z14 1)⟩,⟨Z883,(R (R Z4797 u76 76) u124 124),Z883,Z883⟩,⟨Z1652,(R Z5482 u45 45),Z1652,Z1652⟩,⟨(R Z2770 u125 125),Z6889,(R Z2770 u125 125),(R Z2770 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z232 65) 71),(R (R Z4004 u76 76) u100 100),(R Z7817 u52 52),(R u71 (R u65 Z232 65) 71)⟩,⟨(R Z1044 u29 29),(R Z4951 u14 14),(R Z1044 u29 29),(R Z1044 u29 29)⟩,⟨(R Z1921 u102 102),(R (R Z5686 u45 45) u100 100),(R Z1921 u102 102),(R Z1921 u102 102)⟩,⟨Z2916,Z7026,Z2916,Z2916⟩⟩,⟨⟨(R u1 Z401 1),(R Z4306 u124 124),(R u1 Z401 1),(R u1 Z401 1)⟩,⟨(R Z1203 u20 20),Z5207,(R Z1203 u20 20),(R Z1203 u20 20)⟩,⟨(R Z2213 u44 44),Z5865,(R Z2213 u44 44),(R Z2213 u44 44)⟩,⟨(R u126 (R u112 Z3293 112) 126),Z7194,(R u126 (R u112 Z3293 112) 126),(R u126 (R u112 Z3293 112) 126)⟩⟩,⟨⟨Z689,(R Z4618 u107 107),Z689,Z689⟩,⟨Z1378,Z5348,Z1378,Z1378⟩,⟨Z2602,Z6788,Z2602,Z2602⟩,⟨Z3521,Z7437,Z3521,Z3521⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3825,Z7705,(R u65 Z30 65)⟩,⟨(R u84 Z906 84),(R (R Z4844 u76 76) u100 100),(R u84 Z906 84),(R u84 Z906 84)⟩,⟨(R u65 Z1695 65),Z5505,(R u65 Z1695 65),(R u65 Z1695 65)⟩,⟨Z2833,Z6911,Z2833,Z2833⟩⟩,⟨⟨(R u7 Z312 7),(R Z4071 u14 14),(R u7 Z312 7),(R u7 Z312 7)⟩,⟨Z1088,(R Z4987 u14 14),Z1088,Z1088⟩,⟨(R u7 Z1984 7),(R (R Z5790 u45 45) u107 107),(R u7 Z1984 7),(R u7 Z1984 7)⟩,⟨(R u57 Z2947 57),Z7059,(R u57 Z2947 57),(R u57 Z2947 57)⟩⟩,⟨⟨(R (R Z465 u14 14) u42 42),Z4349,(R (R Z465 u14 14) u42 42),(R (R Z465 u14 14) u42 42)⟩,⟨(R u84 Z1226 84),(R (R Z5250 u45 45) u100 100),(R u84 Z1226 84),(R u84 Z1226 84)⟩,⟨(R Z2426 u48 48),Z6726,(R Z2426 u48 48),(R Z2426 u48 48)⟩,⟨Z3341,(R Z7225 u52 52),Z3341,Z3341⟩⟩,⟨⟨(R u7 Z725 7),Z4679,(R u7 Z725 7),(R u7 Z725 7)⟩,⟨(R (R Z1443 u76 76) u124 124),(R Z5387 u107 107),(R (R Z1443 u76 76) u124 124),(R (R Z1443 u76 76) u124 124)⟩,⟨(R Z2638 u52 52),Z6818,(R Z2638 u52 52),(R Z2638 u52 52)⟩,⟨Z3568,Z7469,Z3568,Z3568⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3863,(R (R Z7746 u28 28) u52 52),(R u65 Z64 65)⟩,⟨(R u84 Z947 84),(R Z4893 u76 76),(R u84 Z947 84),(R u84 Z947 84)⟩,⟨Z1768,(R Z5622 u107 107),Z1768,Z1768⟩,⟨Z2855,Z6958,Z2855,Z2855⟩⟩,⟨⟨(R u71 Z330 71),(R (R Z4116 u14 14) u124 124),(R u71 Z330 71),(R u71 Z330 71)⟩,⟨(R Z1126 u94 94),(R (R Z5026 u14 14) u107 107),(R Z1126 u94 94),(R Z1126 u94 94)⟩,⟨(R u71 Z2021 71),(R (R Z5812 u107 107) u124 124),(R u71 Z2021 71),(R u71 Z2021 71)⟩,⟨(R u57 Z3031 57),Z7089,(R u57 Z3031 57),(R u57 Z3031 57)⟩⟩,⟨⟨Z514,Z4455,Z514,Z514⟩,⟨(R u121 (R u93 Z1279 93) 121),(R Z5288 u45 45),(R u121 (R u93 Z1279 93) 121),(R u121 (R u93 Z1279 93) 121)⟩,⟨(R u112 (R u108 Z2499 108) 112),(R Z6746 u52 52),(R u112 (R u108 Z2499 108) 112),(R u112 (R u108 Z2499 108) 112)⟩,⟨Z3412,(R Z7256 u28 28),Z3412,Z3412⟩⟩,⟨⟨(R (R Z782 u14 14) u48 48),(R Z4723 u124 124),(R (R Z782 u14 14) u48 48),(R (R Z782 u14 14) u48 48)⟩,⟨Z1571,(R Z5410 u124 124),Z1571,Z1571⟩,⟨Z2659,(R Z6843 u28 28),Z2659,Z2659⟩,⟨Z3620,(R Z7526 u28 28),Z3620,Z3620⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z3927 u100 100),Z7771,(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z1008 84),(R Z4931 u14 14),(R u84 Z1008 84),(R u84 Z1008 84)⟩,⟨Z1822,Z5646,Z1822,Z1822⟩,⟨Z2875,Z6987,Z2875,Z2875⟩⟩,⟨⟨(R u71 Z362 71),(R Z4248 u124 124),(R u71 Z362 71),(R u71 Z362 71)⟩,⟨(R u71 Z1163 71),(R (R Z5049 u14 14) u124 124),(R u71 Z1163 71),(R u71 Z1163 71)⟩,⟨(R u57 Z2099 57),(R Z5834 u45 45),(R u57 Z2099 57),(R u57 Z2099 57)⟩,⟨(R (R Z3232 u61 61) u64 64),Z7140,(R (R Z3232 u61 61) u64 64),(R (R Z3232 u61 61) u64 64)⟩⟩,⟨⟨Z599,(R Z4501 u100 100),Z599,Z599⟩,⟨Z1341,(R Z5312 u124 124),Z1341,Z1341⟩,⟨(R u121 Z2548 121),Z6763,(R u121 Z2548 121),(R u121 Z2548 121)⟩,⟨Z3449,Z7286,Z3449,Z3449⟩⟩,⟨⟨(R u1 Z827 1),(R (R Z4776 u45 45) u76 76),(R u1 Z827 1),(R u1 Z827 1)⟩,⟨(R u93 Z1595 93),Z5442,(R u93 Z1595 93),(R u93 Z1595 93)⟩,⟨(R (R Z2743 u54 54) u61 61),Z6864,(R (R Z2743 u54 54) u61 61),(R (R Z2743 u54 54) u61 61)⟩,⟨Z3691,(R Z7591 u28 28),Z3691,Z3691⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3787,Z7662,(R u1 Z18 1)⟩,⟨(R Z890 u20 20),(R Z4807 u76 76),(R Z890 u20 20),(R Z890 u20 20)⟩,⟨(R Z1656 u94 94),(R Z5487 u45 45),(R Z1656 u94 94),(R Z1656 u94 94)⟩,⟨(R u126 Z2807 126),Z6893,(R u126 Z2807 126),(R u126 Z2807 126)⟩⟩,⟨⟨(R Z268 u14 14),(R Z4030 u76 76),Z7824,(R Z268 u14 14)⟩,⟨(R u93 Z1051 93),(R (R Z4958 u14 14) u45 45),(R u93 Z1051 93),(R u93 Z1051 93)⟩,⟨(R u46 (R u38 Z1926 38) 46),(R (R Z5696 u100 100) u124 124),(R u46 (R u38 Z1926 38) 46),(R u46 (R u38 Z1926 38) 46)⟩,⟨Z2923,Z7037,Z2923,Z2923⟩⟩,⟨⟨(R u65 Z421 65),Z4311,(R u65 Z421 65),(R u65 Z421 65)⟩,⟨Z1210,(R Z5214 u45 45),Z1210,Z1210⟩,⟨Z2336,Z5870,Z2336,Z2336⟩,⟨(R u126 (R u112 Z3306 112) 126),Z7203,(R u126 (R u112 Z3306 112) 126),(R u126 (R u112 Z3306 112) 126)⟩⟩,⟨⟨(R (R Z703 u94 94) u110 110),(R Z4627 u45 45),(R (R Z703 u94 94) u110 110),(R (R Z703 u94 94) u110 110)⟩,⟨Z1386,(R (R Z5354 u100 100) u107 107),Z1386,Z1386⟩,⟨(R Z2610 u122 122),Z6794,(R Z2610 u122 122),(R Z2610 u122 122)⟩,⟨Z3528,(R Z7446 u28 28),Z3528,Z3528⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3829,(R Z7716 u52 52),(R u65 Z34 65)⟩,⟨Z910,(R (R Z4848 u76 76) u100 100),Z910,Z910⟩,⟨(R u65 Z1703 65),(R (R Z5589 u100 100) u107 107),(R u65 Z1703 65),(R u65 Z1703 65)⟩,⟨Z2838,Z6920,Z2838,Z2838⟩⟩,⟨⟨(R u7 Z317 7),(R (R Z4088 u14 14) u107 107),(R u7 Z317 7),(R u7 Z317 7)⟩,⟨(R (R Z1101 u30 30) u54 54),(R (R (R Z4993 u14 14) u100 100) u107 107),(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,⟨(R u7 Z1992 7),(R (R (R Z5794 u45 45) u107 107) u124 124),(R u7 Z1992 7),(R u7 Z1992 7)⟩,⟨(R u121 Z2957 121),(R Z7066 u52 52),(R u121 Z2957 121),(R u121 Z2957 121)⟩⟩,⟨⟨(R u106 Z484 106),Z4356,(R u106 Z484 106),(R u106 Z484 106)⟩,⟨Z1235,(R Z5255 u100 100),Z1235,Z1235⟩,⟨(R u112 Z2435 112),Z6732,(R u112 Z2435 112),(R u112 Z2435 112)⟩,⟨Z3355,(R Z7238 u28 28),Z3355,Z3355⟩⟩,⟨⟨(R u71 Z740 71),(R Z4687 u124 124),(R u71 Z740 71),(R u71 Z740 71)⟩,⟨(R u93 Z1490 93),(R Z5392 u45 45),(R u93 Z1490 93),(R u93 Z1490 93)⟩,⟨Z2644,(R Z6827 u52 52),Z2644,Z2644⟩,⟨Z3574,(R Z7481 u52 52),Z3574,Z3574⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3875,(R Z7751 u28 28),(R u65 Z68 65)⟩,⟨Z961,(R Z4897 u76 76),Z961,Z961⟩,⟨Z1782,(R Z5627 u45 45),Z1782,Z1782⟩,⟨Z2859,(R Z6969 u52 52),Z2859,Z2859⟩⟩,⟨⟨Z334,Z4203,Z334,Z334⟩,⟨(R u7 Z1132 7),(R (R Z5031 u14 14) u45 45),(R u7 Z1132 7),(R u7 Z1132 7)⟩,⟨Z2030,(R (R Z5816 u107 107) u124 124),Z2030,Z2030⟩,⟨(R u121 Z3055 121),Z7100,(R u121 Z3055 121),(R u121 Z3055 121)⟩⟩,⟨⟨(R Z540 u76 76),(R (R Z4478 u100 100) u107 107),(R Z540 u76 76),(R Z540 u76 76)⟩,⟨(R (R (R Z1310 u28 28) u30 30) u58 58),Z5298,(R (R (R Z1310 u28 28) u30 30) u58 58),(R (R (R Z1310 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2512 57),Z6750,(R u57 Z2512 57),(R u57 Z2512 57)⟩,⟨Z3418,Z7266,Z3418,Z3418⟩⟩,⟨⟨(R u112 Z788 112),(R (R Z4735 u14 14) u76 76),(R u112 Z788 112),(R u112 Z788 112)⟩,⟨(R Z1579 u29 29),Z5414,(R Z1579 u29 29),(R Z1579 u29 29)⟩,⟨Z2663,Z6848,Z2663,Z2663⟩,⟨Z3645,Z7541,Z3645,Z3645⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),Z3963,(R Z7789 u52 52),(R Z162 u20 20)⟩,⟨(R u84 Z1012 84),(R (R Z4935 u14 14) u124 124),(R u84 Z1012 84),(R u84 Z1012 84)⟩,⟨(R (R Z1842 u44 44) u52 52),(R Z5650 u124 124),(R (R Z1842 u44 44) u52 52),(R (R Z1842 u44 44) u52 52)⟩,⟨Z2888,(R Z6994 u28 28),Z2888,Z2888⟩⟩,⟨⟨(R u71 Z366 71),(R Z4266 u100 100),(R u71 Z366 71),(R u71 Z366 71)⟩,⟨(R u71 Z1171 71),(R Z5053 u14 14),(R u71 Z1171 71),(R u71 Z1171 71)⟩,⟨(R u121 Z2126 121),Z5853,(R u121 Z2126 121),(R u121 Z2126 121)⟩,⟨Z3244,Z7149,Z3244,Z3244⟩⟩,⟨⟨Z626,(R (R Z4508 u100 100) u124 124),Z626,Z626⟩,⟨(R Z1362 u28 28),(R Z5319 u45 45),(R Z1362 u28 28),(R Z1362 u28 28)⟩,⟨Z2560,(R Z6769 u28 28),Z2560,Z2560⟩,⟨Z3472,Z7338,Z3472,Z3472⟩⟩,⟨⟨(R u65 Z845 65),(R Z4781 u76 76),(R u65 Z845 65),(R u65 Z845 65)⟩,⟨Z1606,(R Z5449 u100 100),Z1606,Z1606⟩,⟨Z2748,Z6869,Z2748,Z2748⟩,⟨Z3722,(R Z7596 u28 28),Z3722,Z3722⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3805,(R Z7676 u52 52),(R u65 Z22 65)⟩,⟨Z895,(R (R Z4826 u76 76) u100 100),Z895,Z895⟩,⟨(R u1 Z1668 1),(R Z5497 u124 124),(R u1 Z1668 1),(R u1 Z1668 1)⟩,⟨(R Z2821 u102 102),Z6898,(R Z2821 u102 102),(R Z2821 u102 102)⟩⟩,⟨⟨Z294,(R (R Z4042 u76 76) u124 124),(R Z7832 u52 52),Z294⟩,⟨(R u93 Z1060 93),(R Z4963 u14 14),(R u93 Z1060 93),(R u93 Z1060 93)⟩,⟨(R u46 (R u38 Z1933 38) 46),(R (R Z5700 u100 100) u124 124),(R u46 (R u38 Z1933 38) 46),(R u46 (R u38 Z1933 38) 46)⟩,⟨Z2927,(R Z7043 u28 28),Z2927,Z2927⟩⟩,⟨⟨(R u65 Z428 65),(R Z4323 u100 100),(R u65 Z428 65),(R u65 Z428 65)⟩,⟨Z1217,Z5219,Z1217,Z1217⟩,⟨(R (R Z2345 u110 110) u125 125),Z6716,(R (R Z2345 u110 110) u125 125),(R (R Z2345 u110 110) u125 125)⟩,⟨Z3321,Z7208,Z3321,Z3321⟩⟩,⟨⟨(R u7 Z710 7),(R Z4637 u45 45),(R u7 Z710 7),(R u7 Z710 7)⟩,⟨Z1390,(R Z5359 u100 100),Z1390,Z1390⟩,⟨Z2625,Z6799,Z2625,Z2625⟩,⟨Z3545,(R (R Z7451 u28 28) u52 52),Z3545,Z3545⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3835,(R Z7734 u28 28),(R u1 Z39 1)⟩,⟨Z932,(R (R Z4879 u45 45) u76 76),Z932,Z932⟩,⟨Z1715,(R Z5594 u100 100),Z1715,Z1715⟩,⟨Z2843,Z6941,Z2843,Z2843⟩⟩,⟨⟨(R u71 Z321 71),(R Z4103 u14 14),(R u71 Z321 71),(R u71 Z321 71)⟩,⟨Z1106,(R (R Z4998 u14 14) u100 100),Z1106,Z1106⟩,⟨(R u7 Z1997 7),(R Z5804 u107 107),(R u7 Z1997 7),(R u7 Z1997 7)⟩,⟨(R (R (R u121 Z2964 121) u122 122) u125 125),Z7075,(R (R (R u121 Z2964 121) u122 122) u125 125),(R (R (R u121 Z2964 121) u122 122) u125 125)⟩⟩,⟨⟨Z493,Z4367,Z493,Z493⟩,⟨(R u57 Z1250 57),(R Z5279 u107 107),(R u57 Z1250 57),(R u57 Z1250 57)⟩,⟨(R Z2453 u107 107),Z6737,(R Z2453 u107 107),(R Z2453 u107 107)⟩,⟨Z3373,(R Z7246 u52 52),Z3373,Z3373⟩⟩,⟨⟨(R u71 Z748 71),Z4698,(R u71 Z748 71),(R u71 Z748 71)⟩,⟨(R (R (R u93 Z1498 93) u94 94) u125 125),(R Z5396 u45 45),(R (R (R u93 Z1498 93) u94 94) u125 125),(R (R (R u93 Z1498 93) u94 94) u125 125)⟩,⟨Z2648,Z6832,Z2648,Z2648⟩,⟨Z3610,(R Z7502 u28 28),Z3610,Z3610⟩⟩⟩,⟨⟨⟨Z88,Z3883,(R (R Z7757 u28 28) u52 52),Z88⟩,⟨(R u84 Z999 84),(R Z4902 u76 76),(R u84 Z999 84),(R u84 Z999 84)⟩,⟨Z1791,(R Z5631 u45 45),Z1791,Z1791⟩,⟨Z2864,Z6975,Z2864,Z2864⟩⟩,⟨⟨(R u7 Z338 7),(R Z4218 u107 107),(R u7 Z338 7),(R u7 Z338 7)⟩,⟨(R u7 Z1141 7),(R (R Z5035 u14 14) u45 45),(R u7 Z1141 7),(R u7 Z1141 7)⟩,⟨(R u38 Z2043 38),(R (R Z5826 u45 45) u124 124),(R u38 Z2043 38),(R u38 Z2043 38)⟩,⟨(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),Z7107,(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64),(R (R (R (R Z3092 u44 44) u52 52) u58 58) u64 64)⟩⟩,⟨⟨(R Z545 u107 107),(R Z4490 u100 100),(R Z545 u107 107),(R Z545 u107 107)⟩,⟨Z1316,Z5302,Z1316,Z1316⟩,⟨(R u57 Z2521 57),(R Z6754 u28 28),(R u57 Z2521 57),(R u57 Z2521 57)⟩,⟨Z3427,Z7271,Z3427,Z3427⟩⟩,⟨⟨(R u112 Z800 112),(R (R Z4745 u14 14) u76 76),(R u112 Z800 112),(R u112 Z800 112)⟩,⟨(R u93 Z1583 93),(R Z5431 u100 100),(R u93 Z1583 93),(R u93 Z1583 93)⟩,⟨(R u84 Z2696 84),Z6855,(R u84 Z2696 84),(R u84 Z2696 84)⟩,⟨Z3654,(R Z7566 u52 52),Z3654,Z3654⟩⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z3976 u14 14) u76 76),Z7800,(R (R Z189 u76 76) u100 100)⟩,⟨(R u84 Z1016 84),(R (R Z4940 u14 14) u100 100),(R u84 Z1016 84),(R u84 Z1016 84)⟩,⟨(R u38 Z1877 38),(R (R Z5677 u100 100) u107 107),(R u38 Z1877 38),(R u38 Z1877 38)⟩,⟨(R (R (R Z2904 u52 52) u54 54) u64 64),(R Z7000 u28 28),(R (R (R Z2904 u52 52) u54 54) u64 64),(R (R (R Z2904 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z370 71),(R Z4283 u45 45),(R u71 Z370 71),(R u71 Z370 71)⟩,⟨Z1177,Z5193,Z1177,Z1177⟩,⟨(R u106 Z2171 106),Z5857,(R u106 Z2171 106),(R u106 Z2171 106)⟩,⟨Z3256,Z7157,Z3256,Z3256⟩⟩,⟨⟨Z632,(R Z4599 u107 107),Z632,Z632⟩,⟨(R Z1366 u28 28),Z5324,(R Z1366 u28 28),(R Z1366 u28 28)⟩,⟨(R (R Z2584 u52 52) u58 58),Z6774,(R (R Z2584 u52 52) u58 58),(R (R Z2584 u52 52) u58 58)⟩,⟨Z3498,Z7406,Z3498,Z3498⟩⟩,⟨⟨(R u65 Z856 65),(R Z4786 u76 76),(R u65 Z856 65),(R u65 Z856 65)⟩,⟨(R (R Z1630 u30 30) u64 64),(R Z5453 u100 100),(R (R Z1630 u30 30) u64 64),(R (R Z1630 u30 30) u64 64)⟩,⟨Z2755,Z6877,Z2755,Z2755⟩,⟨Z3754,Z7613,Z3754,Z3754⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3776,(R Z7644 u28 28),(R u1 Z7 1)⟩,⟨Z873,(R Z4794 u76 76),Z873,Z873⟩,⟨Z1640,(R Z5478 u107 107),Z1640,Z1640⟩,⟨(R Z2766 u125 125),Z6886,(R Z2766 u125 125),(R Z2766 u125 125)⟩⟩,⟨⟨(R u7 (R u1 Z207 1) 7),(R Z3998 u76 76),(R Z7810 u52 52),(R u7 (R u1 Z207 1) 7)⟩,⟨(R u84 Z1021 84),(R Z4948 u14 14),(R u84 Z1021 84),(R u84 Z1021 84)⟩,⟨Z1914,(R (R Z5683 u45 45) u100 100),Z1914,Z1914⟩,⟨Z2910,(R Z7020 u52 52),Z2910,Z2910⟩⟩,⟨⟨(R u1 Z395 1),Z4301,(R u1 Z395 1),(R u1 Z395 1)⟩,⟨Z1197,Z5203,Z1197,Z1197⟩,⟨Z2209,(R Z5862 u124 124),Z2209,Z2209⟩,⟨(R Z3261 u125 125),(R Z7172 u52 52),(R Z3261 u125 125),(R Z3261 u125 125)⟩⟩,⟨⟨Z679,(R Z4611 u107 107),Z679,Z679⟩,⟨Z1375,(R Z5344 u45 45),Z1375,Z1375⟩,⟨Z2596,(R Z6783 u28 28),Z2596,Z2596⟩,⟨Z3506,(R Z7421 u52 52),Z3506,Z3506⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3821,(R (R Z7695 u28 28) u52 52),(R u65 Z27 65)⟩,⟨(R u84 Z903 84),(R (R Z4836 u76 76) u124 124),(R u84 Z903 84),(R u84 Z903 84)⟩,⟨(R u65 Z1689 65),Z5502,(R u65 Z1689 65),(R u65 Z1689 65)⟩,⟨Z2829,Z6906,Z2829,Z2829⟩⟩,⟨⟨(R u7 Z304 7),(R Z4059 u14 14),(R u7 Z304 7),(R u7 Z304 7)⟩,⟨Z1077,(R (R Z4983 u14 14) u45 45),Z1077,Z1077⟩,⟨(R (R u38 Z1947 38) u54 54),(R (R Z5705 u100 100) u124 124),(R (R u38 Z1947 38) u54 54),(R (R u38 Z1947 38) u54 54)⟩,⟨(R u57 Z2941 57),(R Z7051 u52 52),(R u57 Z2941 57),(R u57 Z2941 57)⟩⟩,⟨⟨Z443,Z4345,Z443,Z443⟩,⟨Z1223,Z5244,Z1223,Z1223⟩,⟨Z2420,Z6723,Z2420,Z2420⟩,⟨Z3335,(R Z7217 u28 28),Z3335,Z3335⟩⟩,⟨⟨(R u7 Z720 7),(R (R Z4644 u45 45) u124 124),(R u7 Z720 7),(R u7 Z720 7)⟩,⟨(R u84 Z1422 84),(R Z5384 u107 107),(R u84 Z1422 84),(R u84 Z1422 84)⟩,⟨(R Z2634 u52 52),Z6811,(R Z2634 u52 52),(R Z2634 u52 52)⟩,⟨Z3563,Z7465,Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3860,(R Z7742 u28 28),(R u1 Z45 1)⟩,⟨Z943,(R Z4890 u76 76),Z943,Z943⟩,⟨(R (R Z1761 u100 100) u102 102),(R Z5619 u107 107),(R (R Z1761 u100 100) u102 102),(R (R Z1761 u100 100) u102 102)⟩,⟨Z2852,Z6953,Z2852,Z2852⟩⟩,⟨⟨(R u71 Z327 71),(R (R Z4113 u14 14) u124 124),(R u71 Z327 71),(R u71 Z327 71)⟩,⟨Z1121,(R (R Z5023 u14 14) u107 107),Z1121,Z1121⟩,⟨(R u71 Z2016 71),(R (R Z5809 u107 107) u124 124),(R u71 Z2016 71),(R u71 Z2016 71)⟩,⟨(R u57 Z3022 57),Z7083,(R u57 Z3022 57),(R u57 Z3022 57)⟩⟩,⟨⟨Z503,(R Z4440 u45 45),Z503,Z503⟩,⟨(R u121 (R u93 Z1274 93) 121),(R Z5284 u107 107),(R u121 (R u93 Z1274 93) 121),(R u121 (R u93 Z1274 93) 121)⟩,⟨(R u112 Z2490 112),Z6742,(R u112 Z2490 112),(R u112 Z2490 112)⟩,⟨Z3386,(R Z7252 u28 28),Z3386,Z3386⟩⟩,⟨⟨Z775,Z4711,Z775,Z775⟩,⟨Z1560,Z5407,Z1560,Z1560⟩,⟨Z2656,(R Z6840 u28 28),Z2656,Z2656⟩,⟨Z3616,(R Z7523 u28 28),Z3616,Z3616⟩⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3911,(R (R Z7766 u28 28) u52 52),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u84 Z1005 84),(R (R Z4925 u14 14) u100 100),(R u84 Z1005 84),(R u84 Z1005 84)⟩,⟨(R (R Z1816 u100 100) u107 107),Z5642,(R (R Z1816 u100 100) u107 107),(R (R Z1816 u100 100) u107 107)⟩,⟨Z2872,Z6983,Z2872,Z2872⟩⟩,⟨⟨(R u7 Z343 7),Z4231,(R u7 Z343 7),(R u7 Z343 7)⟩,⟨(R u7 Z1149 7),(R Z5046 u14 14),(R u7 Z1149 7),(R u7 Z1149 7)⟩,⟨(R (R Z2079 u100 100) u102 102),(R Z5831 u45 45),(R (R Z2079 u100 100) u102 102),(R (R Z2079 u100 100) u102 102)⟩,⟨(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R Z7132 u28 28),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126),(R u126 (R (R (R (R Z3210 u94 94) u110 110) u122 122) u125 125) 126)⟩⟩,⟨⟨(R (R Z569 u28 28) u44 44),(R Z4496 u100 100),(R (R Z569 u28 28) u44 44),(R (R Z569 u28 28) u44 44)⟩,⟨(R (R Z1337 u94 94) u122 122),(R Z5308 u124 124),(R (R Z1337 u94 94) u122 122),(R (R Z1337 u94 94) u122 122)⟩,⟨(R u121 Z2542 121),Z6759,(R u121 Z2542 121),(R u121 Z2542 121)⟩,⟨Z3443,Z7278,Z3443,Z3443⟩⟩,⟨⟨(R u1 Z817 1),(R (R Z4750 u14 14) u76 76),(R u1 Z817 1),(R u1 Z817 1)⟩,⟨(R u93 Z1591 93),Z5439,(R u93 Z1591 93),(R u93 Z1591 93)⟩,⟨Z2735,(R Z6861 u52 52),Z2735,Z2735⟩,⟨Z3671,(R Z7588 u28 28),Z3671,Z3671⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3783,(R (R Z7650 u28 28) u52 52),(R u1 Z15 1)⟩,⟨Z884,(R Z4798 u76 76),Z884,Z884⟩,⟨(R Z1653 u94 94),(R Z5484 u45 45),(R Z1653 u94 94),(R Z1653 u94 94)⟩,⟨(R Z2771 u125 125),Z6890,(R Z2771 u125 125),(R Z2771 u125 125)⟩⟩,⟨⟨(R u71 (R u65 Z233 65) 71),(R (R Z4014 u76 76) u107 107),Z7818,(R u71 (R u65 Z233 65) 71)⟩,⟨Z1046,(R Z4953 u14 14),Z1046,Z1046⟩,⟨(R Z1922 u102 102),(R Z5693 u100 100),(R Z1922 u102 102),(R Z1922 u102 102)⟩,⟨Z2917,(R Z7029 u52 52),Z2917,Z2917⟩⟩,⟨⟨(R u1 Z402 1),(R Z4307 u124 124),(R u1 Z402 1),(R u1 Z402 1)⟩,⟨(R Z1205 u20 20),Z5209,(R Z1205 u20 20),(R Z1205 u20 20)⟩,⟨(R Z2214 u44 44),(R Z5866 u124 124),(R Z2214 u44 44),(R Z2214 u44 44)⟩,⟨(R u126 Z3294 126),Z7195,(R u126 Z3294 126),(R u126 Z3294 126)⟩⟩,⟨⟨(R Z700 u110 110),(R Z4619 u107 107),(R Z700 u110 110),(R Z700 u110 110)⟩,⟨Z1379,Z5349,Z1379,Z1379⟩,⟨Z2605,Z6790,Z2605,Z2605⟩,⟨Z3522,Z7439,Z3522,Z3522⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3826,Z7707,(R u65 Z31 65)⟩,⟨Z907,(R (R Z4845 u76 76) u100 100),Z907,Z907⟩,⟨(R u65 Z1698 65),(R Z5506 u124 124),(R u65 Z1698 65),(R u65 Z1698 65)⟩,⟨Z2834,Z6912,Z2834,Z2834⟩⟩,⟨⟨(R u7 Z314 7),(R (R Z4074 u14 14) u100 100),(R u7 Z314 7),(R u7 Z314 7)⟩,⟨(R Z1097 u30 30),(R Z4988 u14 14),(R Z1097 u30 30),(R Z1097 u30 30)⟩,⟨(R u7 Z1986 7),(R (R Z5791 u45 45) u107 107),(R u7 Z1986 7),(R u7 Z1986 7)⟩,⟨(R (R (R u57 Z2948 57) u58 58) u61 61),Z7061,(R (R (R u57 Z2948 57) u58 58) u61 61),(R (R (R u57 Z2948 57) u58 58) u61 61)⟩⟩,⟨⟨(R u106 Z473 106),Z4353,(R u106 Z473 106),(R u106 Z473 106)⟩,⟨(R u84 Z1227 84),(R Z5252 u100 100),(R u84 Z1227 84),(R u84 Z1227 84)⟩,⟨(R u112 Z2429 112),(R Z6729 u52 52),(R u112 Z2429 112),(R u112 Z2429 112)⟩,⟨Z3351,Z7226,Z3351,Z3351⟩⟩,⟨⟨(R u71 Z733 71),Z4681,(R u71 Z733 71),(R u71 Z733 71)⟩,⟨(R u93 Z1484 93),(R (R Z5388 u107 107) u124 124),(R u93 Z1484 93),(R u93 Z1484 93)⟩,⟨Z2640,Z6821,Z2640,Z2640⟩,⟨Z3569,(R Z7472 u52 52),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3864,(R Z7747 u28 28),(R u65 Z65 65)⟩,⟨(R u84 Z948 84),(R Z4894 u76 76),(R u84 Z948 84),(R u84 Z948 84)⟩,⟨Z1770,(R (R Z5623 u107 107) u124 124),Z1770,Z1770⟩,⟨Z2856,Z6959,Z2856,Z2856⟩⟩,⟨⟨(R u71 Z331 71),(R Z4118 u14 14),(R u71 Z331 71),(R u71 Z331 71)⟩,⟨(R Z1127 u94 94),(R (R (R Z5027 u14 14) u107 107) u124 124),(R Z1127 u94 94),(R Z1127 u94 94)⟩,⟨(R u71 Z2022 71),(R Z5813 u107 107),(R u71 Z2022 71),(R u71 Z2022 71)⟩,⟨(R u57 Z3032 57),Z7090,(R u57 Z3032 57),(R u57 Z3032 57)⟩⟩,⟨⟨Z515,Z4459,Z515,Z515⟩,⟨(R u121 (R u93 Z1280 93) 121),(R Z5289 u45 45),(R u121 (R u93 Z1280 93) 121),(R u121 (R u93 Z1280 93) 121)⟩,⟨(R u112 (R Z2504 u110 110) 112),Z6747,(R u112 (R Z2504 u110 110) 112),(R u112 (R Z2504 u110 110) 112)⟩,⟨Z3413,Z7257,Z3413,Z3413⟩⟩,⟨⟨(R Z783 u48 48),Z4726,(R Z783 u48 48),(R Z783 u48 48)⟩,⟨Z1572,Z5411,Z1572,Z1572⟩,⟨Z2660,(R Z6845 u28 28),Z2660,Z2660⟩,⟨Z3629,(R (R Z7529 u28 28) u52 52),Z3629,Z3629⟩⟩⟩,⟨⟨⟨Z141,(R Z3939 u107 107),(R Z7774 u52 52),Z141⟩,⟨(R u84 Z1009 84),(R Z4932 u14 14),(R u84 Z1009 84),(R u84 Z1009 84)⟩,⟨Z1825,Z5647,Z1825,Z1825⟩,⟨Z2876,(R Z6990 u52 52),Z2876,Z2876⟩⟩,⟨⟨(R u71 Z363 71),Z4251,(R u71 Z363 71),(R u71 Z363 71)⟩,⟨(R u71 Z1165 71),(R Z5050 u14 14),(R u71 Z1165 71),(R u71 Z1165 71)⟩,⟨(R u121 (R u106 Z2115 106) 121),(R (R Z5835 u45 45) u124 124),(R u121 (R u106 Z2115 106) 121),(R u121 (R u106 Z2115 106) 121)⟩,⟨(R (R Z3233 u61 61) u64 64),Z7142,(R (R Z3233 u61 61) u64 64),(R (R Z3233 u61 61) u64 64)⟩⟩,⟨⟨(R (R Z620 u14 14) u29 29),(R Z4502 u100 100),(R (R Z620 u14 14) u29 29),(R (R Z620 u14 14) u29 29)⟩,⟨Z1355,Z5314,Z1355,Z1355⟩,⟨(R u121 Z2550 121),Z6764,(R u121 Z2550 121),(R u121 Z2550 121)⟩,⟨Z3469,(R Z7292 u52 52),Z3469,Z3469⟩⟩,⟨⟨(R u1 Z830 1),(R Z4778 u76 76),(R u1 Z830 1),(R u1 Z830 1)⟩,⟨Z1597,(R (R Z5445 u100 100) u107 107),Z1597,Z1597⟩,⟨(R (R Z2744 u54 54) u61 61),Z6866,(R (R Z2744 u54 54) u61 61),(R (R Z2744 u54 54) u61 61)⟩,⟨Z3696,(R Z7592 u28 28),Z3696,Z3696⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3789,(R Z7665 u52 52),(R u65 Z19 65)⟩,⟨(R u84 Z891 84),(R Z4809 u76 76),(R u84 Z891 84),(R u84 Z891 84)⟩,⟨(R Z1658 u94 94),Z5494,(R Z1658 u94 94),(R Z1658 u94 94)⟩,⟨(R u126 Z2809 126),Z6894,(R u126 Z2809 126),(R u126 Z2809 126)⟩⟩,⟨⟨Z284,(R Z4034 u76 76),(R Z7825 u52 52),Z284⟩,⟨(R u93 Z1054 93),(R Z4960 u14 14),(R u93 Z1054 93),(R u93 Z1054 93)⟩,⟨(R u38 Z1928 38),(R Z5697 u100 100),(R u38 Z1928 38),(R u38 Z1928 38)⟩,⟨Z2924,Z7039,Z2924,Z2924⟩⟩,⟨⟨(R u65 Z422 65),Z4319,(R u65 Z422 65),(R u65 Z422 65)⟩,⟨Z1212,Z5216,Z1212,Z1212⟩,⟨Z2339,(R Z5871 u124 124),Z2339,Z2339⟩,⟨Z3317,Z7204,Z3317,Z3317⟩⟩,⟨⟨(R (R Z704 u94 94) u110 110),(R Z4628 u45 45),(R (R Z704 u94 94) u110 110),(R (R Z704 u94 94) u110 110)⟩,⟨Z1387,(R (R Z5355 u45 45) u100 100),Z1387,Z1387⟩,⟨(R Z2611 u122 122),Z6795,(R Z2611 u122 122),(R Z2611 u122 122)⟩,⟨Z3530,(R Z7447 u28 28),Z3530,Z3530⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3830,Z7724,(R u1 Z36 1)⟩,⟨Z915,(R (R Z4870 u76 76) u107 107),Z915,Z915⟩,⟨(R u65 Z1704 65),(R (R Z5590 u45 45) u100 100),(R u65 Z1704 65),(R u65 Z1704 65)⟩,⟨Z2839,Z6925,Z2839,Z2839⟩⟩,⟨⟨(R u71 Z318 71),(R (R Z4092 u14 14) u45 45),(R u71 Z318 71),(R u71 Z318 71)⟩,⟨(R (R Z1102 u30 30) u54 54),(R (R (R Z4994 u14 14) u45 45) u100 100),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,⟨(R u7 Z1993 7),(R (R Z5795 u45 45) u107 107),(R u7 Z1993 7),(R u7 Z1993 7)⟩,⟨(R u121 Z2961 121),Z7071,(R u121 Z2961 121),(R u121 Z2961 121)⟩⟩,⟨⟨(R u106 Z485 106),Z4359,(R u106 Z485 106),(R u106 Z485 106)⟩,⟨(R u57 Z1239 57),(R (R Z5256 u100 100) u124 124),(R u57 Z1239 57),(R u57 Z1239 57)⟩,⟨(R u112 Z2437 112),Z6733,(R u112 Z2437 112),(R u112 Z2437 112)⟩,⟨Z3357,Z7240,Z3357,Z3357⟩⟩,⟨⟨(R u71 Z742 71),(R Z4688 u124 124),(R u71 Z742 71),(R u71 Z742 71)⟩,⟨(R (R (R u93 Z1495 93) u94 94) u125 125),(R Z5393 u45 45),(R (R (R u93 Z1495 93) u94 94) u125 125),(R (R (R u93 Z1495 93) u94 94) u125 125)⟩,⟨Z2645,(R Z6829 u28 28),Z2645,Z2645⟩,⟨Z3575,Z7482,Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3880,(R (R Z7752 u28 28) u52 52),(R u65 Z69 65)⟩,⟨Z969,(R Z4898 u76 76),Z969,Z969⟩,⟨Z1787,(R Z5628 u45 45),Z1787,Z1787⟩,⟨Z2860,Z6971,Z2860,Z2860⟩⟩,⟨⟨(R u7 Z335 7),(R Z4205 u100 100),(R u7 Z335 7),(R u7 Z335 7)⟩,⟨(R u7 Z1135 7),(R (R Z5032 u14 14) u45 45),(R u7 Z1135 7),(R u7 Z1135 7)⟩,⟨(R u38 Z2033 38),(R Z5823 u45 45),(R u38 Z2033 38),(R u38 Z2033 38)⟩,⟨(R u121 Z3057 121),Z7102,(R u121 Z3057 121),(R u121 Z3057 121)⟩⟩,⟨⟨(R (R Z541 u76 76) u107 107),(R (R Z4480 u100 100) u107 107),(R (R Z541 u76 76) u107 107),(R (R Z541 u76 76) u107 107)⟩,⟨(R (R (R Z1311 u28 28) u30 30) u58 58),Z5299,(R (R (R Z1311 u28 28) u30 30) u58 58),(R (R (R Z1311 u28 28) u30 30) u58 58)⟩,⟨(R u57 Z2515 57),Z6751,(R u57 Z2515 57),(R u57 Z2515 57)⟩,⟨Z3422,Z7267,Z3422,Z3422⟩⟩,⟨⟨(R u112 Z794 112),(R (R Z4738 u14 14) u76 76),(R u112 Z794 112),(R u112 Z794 112)⟩,⟨(R u93 Z1580 93),(R Z5415 u124 124),(R u93 Z1580 93),(R u93 Z1580 93)⟩,⟨Z2664,Z6849,Z2664,Z2664⟩,⟨Z3647,Z7547,Z3647,Z3647⟩⟩⟩,⟨⟨⟨Z163,(R Z3967 u124 124),(R Z7796 u52 52),Z163⟩,⟨(R u84 Z1013 84),(R Z4936 u14 14),(R u84 Z1013 84),(R u84 Z1013 84)⟩,⟨(R (R Z1843 u44 44) u52 52),(R (R Z5674 u100 100) u107 107),(R (R Z1843 u44 44) u52 52),(R (R Z1843 u44 44) u52 52)⟩,⟨(R (R (R Z2899 u52 52) u54 54) u64 64),(R Z6995 u28 28),(R (R (R Z2899 u52 52) u54 54) u64 64),(R (R (R Z2899 u52 52) u54 54) u64 64)⟩⟩,⟨⟨(R u71 Z367 71),(R Z4267 u100 100),(R u71 Z367 71),(R u71 Z367 71)⟩,⟨(R u71 Z1172 71),(R (R Z5054 u14 14) u124 124),(R u71 Z1172 71),(R u71 Z1172 71)⟩,⟨(R u121 Z2128 121),Z5854,(R u121 Z2128 121),(R u121 Z2128 121)⟩,⟨Z3246,Z7153,Z3246,Z3246⟩⟩,⟨⟨(R u93 Z628 93),(R Z4510 u100 100),(R u93 Z628 93),(R u93 Z628 93)⟩,⟨(R Z1363 u28 28),Z5321,(R Z1363 u28 28),(R Z1363 u28 28)⟩,⟨Z2570,Z6770,Z2570,Z2570⟩,⟨Z3475,(R Z7355 u28 28),Z3475,Z3475⟩⟩,⟨⟨(R u65 Z847 65),(R (R Z4782 u76 76) u124 124),(R u65 Z847 65),(R u65 Z847 65)⟩,⟨Z1614,(R Z5450 u100 100),Z1614,Z1614⟩,⟨Z2749,(R Z6872 u52 52),Z2749,Z2749⟩,⟨Z3750,Z7605,Z3750,Z3750⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3806,(R Z7689 u28 28),(R u65 Z23 65)⟩,⟨Z897,(R Z4832 u76 76),Z897,Z897⟩,⟨(R u1 Z1672 1),Z5498,(R u1 Z1672 1),(R u1 Z1672 1)⟩,⟨Z2825,(R Z6899 u52 52),Z2825,Z2825⟩⟩,⟨⟨(R Z295 u102 102),(R (R Z4044 u76 76) u124 124),Z7834,(R Z295 u102 102)⟩,⟨(R u93 Z1064 93),(R (R Z4964 u14 14) u124 124),(R u93 Z1064 93),(R u93 Z1064 93)⟩,⟨(R u46 (R u38 Z1935 38) 46),(R Z5701 u100 100),(R u46 (R u38 Z1935 38) 46),(R u46 (R u38 Z1935 38) 46)⟩,⟨Z2928,Z7044,Z2928,Z2928⟩⟩,⟨⟨(R u65 Z430 65),(R Z4324 u100 100),(R u65 Z430 65),(R u65 Z430 65)⟩,⟨(R u84 Z1219 84),(R Z5220 u124 124),(R u84 Z1219 84),(R u84 Z1219 84)⟩,⟨(R (R Z2346 u110 110) u125 125),Z6717,(R (R Z2346 u110 110) u125 125),(R (R Z2346 u110 110) u125 125)⟩,⟨Z3325,Z7210,Z3325,Z3325⟩⟩,⟨⟨(R u7 Z713 7),(R Z4639 u45 45),(R u7 Z713 7),(R u7 Z713 7)⟩,⟨Z1391,(R Z5360 u100 100),Z1391,Z1391⟩,⟨Z2626,Z6801,Z2626,Z2626⟩,⟨Z3546,(R Z7452 u28 28),Z3546,Z3546⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3840,(R Z7735 u28 28),(R u1 Z40 1)⟩,⟨Z935,(R (R Z4880 u45 45) u76 76),Z935,Z935⟩,⟨(R u38 Z1718 38),(R Z5595 u100 100),(R u38 Z1718 38),(R u38 Z1718 38)⟩,⟨Z2847,Z6946,Z2847,Z2847⟩⟩,⟨⟨(R u71 Z322 71),(R Z4104 u14 14),(R u71 Z322 71),(R u71 Z322 71)⟩,⟨Z1108,(R (R Z4999 u14 14) u100 100),Z1108,Z1108⟩,⟨(R u71 Z2007 71),(R (R Z5805 u107 107) u124 124),(R u71 Z2007 71),(R u71 Z2007 71)⟩,⟨Z3018,Z7077,Z3018,Z3018⟩⟩,⟨⟨Z496,(R Z4422 u100 100),Z496,Z496⟩,⟨(R u121 Z1265 121),(R Z5280 u107 107),(R u121 Z1265 121),(R u121 Z1265 121)⟩,⟨(R u112 (R u108 Z2485 108) 112),(R Z6738 u28 28),(R u112 (R u108 Z2485 108) 112),(R u112 (R u108 Z2485 108) 112)⟩,⟨Z3378,(R Z7248 u28 28),Z3378,Z3378⟩⟩,⟨⟨(R u71 Z749 71),Z4699,(R u71 Z749 71),(R u71 Z749 71)⟩,⟨(R (R u93 Z1499 93) u125 125),Z5403,(R (R u93 Z1499 93) u125 125),(R (R u93 Z1499 93) u125 125)⟩,⟨Z2649,Z6834,Z2649,Z2649⟩,⟨Z3611,(R Z7510 u52 52),Z3611,Z3611⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3884,(R Z7758 u28 28),(R u7 (R u1 Z89 1) 7)⟩,⟨(R u84 Z1000 84),(R (R Z4903 u76 76) u124 124),(R u84 Z1000 84),(R u84 Z1000 84)⟩,⟨Z1803,Z5638,Z1803,Z1803⟩,⟨Z2865,Z6976,Z2865,Z2865⟩⟩,⟨⟨(R u7 Z339 7),(R Z4219 u107 107),(R u7 Z339 7),(R u7 Z339 7)⟩,⟨(R u7 Z1143 7),(R Z5042 u14 14),(R u7 Z1143 7),(R u7 Z1143 7)⟩,⟨(R u38 Z2046 38),(R Z5827 u45 45),(R u38 Z2046 38),(R u38 Z2046 38)⟩,⟨(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R Z7116 u52 52),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64),(R (R (R (R Z3093 u28 28) u52 52) u58 58) u64 64)⟩⟩,⟨⟨Z547,(R Z4491 u100 100),Z547,Z547⟩,⟨Z1317,Z5303,Z1317,Z1317⟩,⟨(R u57 Z2524 57),Z6755,(R u57 Z2524 57),(R u57 Z2524 57)⟩,⟨Z3428,Z7273,Z3428,Z3428⟩⟩,⟨⟨(R u112 Z804 112),(R (R Z4746 u14 14) u76 76),(R u112 Z804 112),(R u112 Z804 112)⟩,⟨Z1586,(R Z5434 u107 107),Z1586,Z1586⟩,⟨(R u84 Z2699 84),Z6856,(R u84 Z2699 84),(R u84 Z2699 84)⟩,⟨Z3656,(R Z7568 u28 28),Z3656,Z3656⟩⟩⟩,⟨⟨⟨Z194,(R Z3982 u76 76),(R Z7801 u52 52),Z194⟩,⟨(R u84 Z1017 84),(R (R Z4943 u14 14) u107 107),(R u84 Z1017 84),(R u84 Z1017 84)⟩,⟨(R Z1897 u45 45),(R (R (R Z5678 u100 100) u107 107) u124 124),(R Z1897 u45 45),(R Z1897 u45 45)⟩,⟨Z2905,(R Z7007 u52 52),Z2905,Z2905⟩⟩,⟨⟨Z386,(R Z4284 u45 45),Z386,Z386⟩,⟨Z1182,(R Z5196 u100 100),Z1182,Z1182⟩,⟨(R u108 (R u106 Z2177 106) 108),(R Z5858 u124 124),(R u108 (R u106 Z2177 106) 108),(R u108 (R u106 Z2177 106) 108)⟩,⟨Z3257,Z7164,Z3257,Z3257⟩⟩,⟨⟨(R u93 Z635 93),(R Z4602 u107 107),(R u93 Z635 93),(R u93 Z635 93)⟩,⟨Z1368,(R Z5325 u124 124),Z1368,Z1368⟩,⟨(R (R Z2585 u54 54) u58 58),Z6776,(R (R Z2585 u54 54) u58 58),(R (R Z2585 u54 54) u58 58)⟩,⟨Z3500,(R Z7413 u28 28),Z3500,Z3500⟩⟩,⟨⟨Z859,(R (R Z4787 u76 76) u100 100),Z859,Z859⟩,⟨(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R Z5473 u45 45) u107 107),(R (R (R Z1632 u28 28) u30 30) u64 64),(R (R (R Z1632 u28 28) u30 30) u64 64)⟩,⟨Z2757,(R Z6881 u52 52),Z2757,Z2757⟩,⟨Z3756,(R Z7616 u52 52),Z3756,Z3756⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39997 ok39997)
