import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1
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
private def s16833 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 1103500666968145956) (lf 155659) (lf 155659)) (lf 4228243495) (lf 1859751) (lf 9150359765465805717532)) (node (node (lf 95117487743109) (lf 6494019600652427411464) (lf 95117487743109) (lf 95117487743109)) (lf 136901614297269) (lf 3227913) (lf 1116987273641803820)) (node (node (lf 14563860617) (lf 828743699054985236) (lf 14563860617) (lf 14563860617)) (lf 125907840311491) (lf 3375445) (lf 9150611981338590085174)) (node (node (lf 125906229436549) (lf 8560036937906308562980) (lf 125906229436549) (lf 125906229436549)) (lf 1531272257522516036) (lf 1116987273641295883) (lf 1116998268758130752))) (node (node (node (lf 1335443) (lf 6124949611188743929864) (lf 1335443) (lf 1335443)) (lf 12282405043) (lf 16644907236) (lf 864776897878818844)) (node (node (lf 1187857) (lf 7453367386077380771848) (lf 1187857) (lf 1187857)) (lf 846779546229620890) (lf 3277079) (lf 8412580087702768582708)) (node (node (lf 837755303000948874) (lf 8560262109091584475156) (lf 837755303000948874) (lf 837755303000948874)) (lf 4899528773) (lf 3514795) (lf 1116994970222919738)) (node (node (lf 3825524745) (lf 6494019617145101828134) (lf 3825524745) (lf 3825524745)) (lf 1777753) (lf 1116992772475125814) (lf 136347495825480))) (node (node (node (lf 13221601413) (lf 8559955857719852957704) (lf 13221601413) (lf 13221601413)) (lf 103916265447603) (lf 2007219) (lf 1116978477548781596)) (node (node (lf 12013707411) (lf 7305604284502109274124) (lf 12013707411) (lf 12013707411)) (lf 96111964126363120197550110) (lf 3244331) (lf 1116991671688183860)) (node (node (lf 990895282651824268) (lf 891797393312579610) (lf 990895282651824268) (lf 990895282651824268)) (lf 13691871370) (lf 3391859) (lf 105558888218688)) (node (node (lf 58827831861283) (lf 8560081977201117233194) (lf 58827831861283) (lf 58827831861283)) (lf 14832804045) (lf 1116998268757737483) (lf 116555749605460))) (node (node (node (lf 79174032212100) (lf 891787497707929608) (lf 79174032212100) (lf 79174032212100)) (lf 828762948696850582) (lf 136904835801273) (lf 864785693971841068)) (node (node (lf 12147925139) (lf 8560081960708442816524) (lf 12147925139) (lf 12147925139)) (lf 15235326147) (lf 3506491) (lf 100061330079798)) (node (node (lf 12013854883) (lf 891803990382395424) (lf 12013854883) (lf 12013854883)) (lf 647243) (lf 105562176487435) (lf 954868681635692608)) (node (node (lf 1351106279510409228) (lf 891820483057057854) (lf 1351106279510409228) (lf 1351106279510409228)) (lf 1603338648727339076) (lf 9060614230) (lf 1117018059967381604)))) (node (node (node (node (lf 1106053) (lf 1103489672657010736) (lf 1106053) (lf 1106053)) (lf 7583703085) (lf 1908841) (lf 810733702350274588)) (node (node (lf 95118293049477) (lf 7305703361494888349704) (lf 95118293049477) (lf 95118293049477)) (lf 12953526453) (lf 3260685) (lf 8412535051706494795828)) (node (node (lf 14564139157) (lf 7305649324896429572116) (lf 14564139157) (lf 14564139157)) (lf 125907840311429) (lf 3490133) (lf 864793387868880954)) (node (node (lf 1026919682161262724) (lf 7305703376888051138596) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 119311307530437) (lf 864790088797028363) (lf 116555749425224))) (node (node (node (lf 1089541) (lf 7231754255613330292744) (lf 1089541) (lf 1089541)) (lf 12550856883) (lf 1630361895557480490) (lf 85769423749148)) (node (node (lf 2214731785) (lf 8560181037701221892104) (lf 2214731785) (lf 2214731785)) (lf 12685107373) (lf 3391773) (lf 954862082686779444)) (node (node (lf 18143888236557) (lf 747680005676646422) (lf 18143888236557) (lf 18143888236557)) (lf 57729259986953) (lf 3457381) (lf 954865383100809274)) (node (node (lf 7046832165) (lf 7969786164642314584102) (lf 7046832165) (lf 7046832165)) (lf 66526426865737) (lf 102263910252602) (lf 1117004865827684428))) (node (node (node (lf 1105927) (lf 6789077433839769534472) (lf 1105927) (lf 1105927)) (lf 9002857885867424759972) (lf 134155586912434) (lf 9150395803058917769260)) (node (node (lf 14161207443) (lf 828739301008474124) (lf 14161207443) (lf 14161207443)) (lf 4362592289) (lf 3440941) (lf 1116991671688314932)) (node (node (lf 10625612834976808796176) (lf 747682204699901978) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 5167996997) (lf 3252619) (lf 105560633049152)) (node (node (lf 94569476931722) (lf 7305793455477668479024) (lf 94569476931722) (lf 94569476931722)) (lf 1802456) (lf 9328869448) (lf 136347495645270))) (node (node (node (lf 352267) (lf 6493992579054663139336) (lf 352267) (lf 352267)) (lf 35737953558581) (lf 2007261) (lf 94565516771372)) (node (node (lf 14295474325) (lf 8560172032700990390284) (lf 14295474325) (lf 14295474325)) (lf 14161633475) (lf 3547567) (lf 918834387058524214)) (node (node (lf 1351717) (lf 1044936275599491104) (lf 1351717) (lf 1351717)) (lf 1513252360850833424) (lf 954848891969896476) (lf 105560230510656)) (node (node (lf 103915460059277) (lf 8560181070686570725444) (lf 103915460059277) (lf 103915460059277)) (lf 1603338648727093284) (lf 136347495645195) (lf 1103463281693196296)))) (node (node (node (node (lf 1597573) (lf 1103509465208782916) (lf 1597573) (lf 1597573)) (lf 105564995944592) (lf 66527500738633) (lf 819740901202378780)) (node (node (lf 7527046280383705464964) (lf 828737102388068360) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 1531963) (lf 3211535) (lf 7084387492795500675124)) (node (node (lf 118759605059732) (lf 8560081965106489327636) (lf 118759605059732) (lf 118759605059732)) (lf 1026932878448541828) (lf 3490135) (lf 864793390553235514)) (node (node (lf 12282290339) (lf 7305739405685070168100) (lf 12282290339) (lf 12282290339)) (lf 121510330671253) (lf 1116991672695062580) (lf 7516897352))) (node (node (node (lf 1409392645) (lf 5682263782215928414216) (lf 1409392645) (lf 1409392645)) (lf 12550824083) (lf 974931) (lf 9150539909450900865052)) (node (node (lf 401425) (lf 6789068428839538032652) (lf 401425) (lf 401425)) (lf 12953559197) (lf 3522845) (lf 918833287546896436)) (node (node (lf 1279039888305635340) (lf 7231952421693516349462) (lf 1279039888305635340) (lf 1279039888305635340)) (lf 57729259970569) (lf 3391851) (lf 1116994970223067194)) (node (node (lf 7046897713) (lf 891803990382592038) (lf 7046897713) (lf 7046897713)) (lf 2040025) (lf 1116994971498381370) (lf 112157703094348))) (node (node (node (lf 1122439) (lf 693629111553441800) (lf 1122439) (lf 1122439)) (lf 9002857885867424645268) (lf 2007221) (lf 837764096207568940)) (node (node (lf 29139004465171) (lf 8560027917512914272268) (lf 29139004465171) (lf 29139004465171)) (lf 12953551024) (lf 3391797) (lf 9150422830154240180278)) (node (node (lf 1297071879269613584) (lf 7305703371390492999706) (lf 1297071879269613584) (lf 1297071879269613584)) (lf 121509793849541) (lf 3449251) (lf 918839883140268096)) (node (node (lf 1417261) (lf 8560199074089963962416) (lf 1417261) (lf 1417261)) (lf 15369789635) (lf 136348502523976) (lf 136347495776342))) (node (node (node (lf 1400971) (lf 6494001586253917896712) (lf 1400971) (lf 1400971)) (lf 66524816023607) (lf 991345) (lf 954857684774584364)) (node (node (lf 117110136283269) (lf 6051225691885624573972) (lf 117110136283269) (lf 117110136283269)) (lf 46734143692867) (lf 3227975) (lf 9150539923744552026166)) (node (node (lf 6778429477) (lf 1044942872669356064) (lf 6778429477) (lf 6778429477)) (lf 5839167571) (lf 85769423388683) (lf 105560230543424)) (node (lf 846773498580123812) (lf 1099005867797004484) (lf 1117018059967332363) (lf 1103489669972656136)))) (node (node (node (node (lf 1597575) (lf 5460866824533992112136) (lf 1597575) (lf 1597575)) (lf 1466419) (lf 8121098345) (lf 9150422815860589019164)) (node (node (lf 81605370723245044590002182) (lf 8560117987306438590472) (lf 81605370723245044590002182) (lf 81605370723245044590002182)) (lf 102816351084699) (lf 3227925) (lf 7527136372163099492404)) (node (node (lf 50031738724379) (lf 7305793440084505690132) (lf 50031738724379) (lf 50031738724379)) (lf 47834058006599) (lf 3473755) (lf 102260621770810)) (node (node (lf 2617548809) (lf 7969876235535350530084) (lf 2617548809) (lf 2617548809)) (lf 9003002018649834291348) (lf 100061598367755) (lf 125351842578504))) (node (node (node (lf 10000343173) (lf 6493920521460625080328) (lf 10000343173) (lf 10000343173)) (lf 1387139475112869908) (lf 679987) (lf 1116978477548650524)) (node (node (lf 1543675923) (lf 6051225687487578062860) (lf 1543675923) (lf 1543675923)) (lf 7084401006900703232156) (lf 3277089) (lf 9150539922645040398388)) (node (node (lf 846763051944411276) (lf 8560262110191096102934) (lf 846763051944411276) (lf 846763051944411276)) (lf 1663051) (lf 3539307) (lf 1116994970223198266)) (node (node (lf 10920940896786848186376) (lf 6789194546121779052586) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 1558295504352788506) (lf 105559156588555) (lf 1117009263874195540))) (node (node (node (lf 1122313) (lf 747672307484590088) (lf 1122313) (lf 1122313)) (lf 101717107957927) (lf 2039929) (lf 864785692227010604)) (node (node (lf 46732801122309) (lf 6789167508031340363788) (lf 46732801122309) (lf 46732801122309)) (lf 5033746499) (lf 3522869) (lf 864791190053584950)) (node (node (lf 11476967587) (lf 7305793443383040573466) (lf 11476967587) (lf 11476967587)) (lf 990904631520952460) (lf 3187075) (lf 954868679890862144)) (node (node (lf 26941055082509) (lf 7969885253729721565240) (lf 26941055082509) (lf 26941055082509)) (lf 1876069) (lf 116554273030155) (lf 7517061210))) (node (node (node (lf 42334217805837) (lf 7305658325498614562824) (lf 42334217805837) (lf 42334217805837)) (lf 8120639541) (lf 3195139) (lf 1116987273641672748)) (node (node (lf 12282159251) (lf 7969687075554907602964) (lf 12282159251) (lf 12282159251)) (lf 55531042086981) (lf 3490125) (lf 100062672404534)) (node (node (lf 125906229436579) (lf 6494001601647080685604) (lf 125906229436579) (lf 125906229436579)) (lf 14295916691) (lf 864785695783780396) (lf 1026926275673751616)) (node (lf 846773498580074636) (lf 1099005867796758692) (lf 136347495825415) (lf 1103490770423824406))))) (node (node (node (node (node (lf 548875) (lf 1103478676869480486) (lf 548875) (lf 548875)) (lf 1450033) (lf 15235342503) (lf 7084360458003596869660)) (node (node (lf 95118293082253) (lf 7231889363602151653384) (lf 95118293082253) (lf 95118293082253)) (lf 12953526455) (lf 3178765) (lf 1116987273641852972)) (node (node (lf 14564139159) (lf 891794094777696276) (lf 14564139159) (lf 14564139159)) (lf 125908377182403) (lf 3391829) (lf 100063075188790)) (node (node (lf 810742502000967812) (lf 6494019616045590200356) (lf 810742502000967812) (lf 810742502000967812)) (lf 1531272257522515988) (lf 1116987274916986924) (lf 112157702848584))) (node (node (node (lf 1597587) (lf 6272523563778688778248) (lf 1597587) (lf 1597587)) (lf 12550840499) (lf 199018786078794) (lf 9150449837458353291292)) (node (node (lf 1140957193) (lf 7969876220142187741192) (lf 1140957193) (lf 1140957193)) (lf 102816283967642) (lf 3293463) (lf 864790091615698996)) (node (node (lf 102264984453258) (lf 891795194289324054) (lf 102264984453258) (lf 102264984453258)) (lf 5973286983) (lf 3375461) (lf 7822338323837052616762)) (node (node (lf 7046897703) (lf 765703200279183398) (lf 7046897703) (lf 7046897703)) (lf 48934106603593) (lf 102263910105146) (lf 954875278705459276))) (node (node (node (lf 11074183301) (lf 6051207670890045292552) (lf 11074183301) (lf 11074183301)) (lf 103916265447589) (lf 1859795) (lf 1116978477548830748)) (node (node (lf 14161191059) (lf 7969687071156861091852) (lf 14161191059) (lf 14161191059)) (lf 1581121) (lf 3309867) (lf 1026919678603984948)) (node (node (lf 2214846487) (lf 909811792090497050) (lf 2214846487) (lf 2214846487)) (lf 112163810721930) (lf 3424627) (lf 105559156654144)) (node (node (lf 90067113590792198824411146) (lf 8560118005998136262698) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (lf 14832803997) (lf 1116998270033264704) (lf 1117009263874359380))) (node (node (node (lf 1138699) (lf 1044909887320227848) (lf 1138699) (lf 1138699)) (lf 101167352037526) (lf 136905574121688) (lf 9150449846254446313516)) (node (node (lf 14295408787) (lf 7305739392490930634764) (lf 14295408787) (lf 14295408787)) (lf 13624729795) (lf 3522875) (lf 100062672257078)) (node (node (lf 15235080355) (lf 891806189405683744) (lf 15235080355) (lf 15235080355)) (lf 647239) (lf 112159246352395) (lf 9150539929242110165056)) (node (node (lf 97318390292645) (lf 1044943972181000254) (lf 97318390292645) (lf 97318390292645)) (lf 1603338648727339044) (lf 9329049686) (lf 1117018059967430756)))) (node (node (node (node (lf 1138821) (lf 1103509463866605616) (lf 1138821) (lf 1138821)) (lf 62126769446957) (lf 66528037642341) (lf 9150395794262824747036)) (node (node (lf 112711552966797) (lf 7453277314084833198088) (lf 112711552966797) (lf 112711552966797)) (lf 16711622837) (lf 3293453) (lf 819754095341912116)) (node (node (lf 14564139145) (lf 7305658332095684329492) (lf 14564139145) (lf 14564139145)) (lf 125908377182341) (lf 3539285) (lf 7822284280641524072506)) (node (node (lf 8412526040113556504708) (lf 7453277329477995986980) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 119311307530389) (lf 864790093830291508) (lf 1117009263874179144))) (node (node (node (lf 872488965) (lf 7305541231908302716936) (lf 872488965) (lf 872488965)) (lf 12282388643) (lf 925801) (lf 1116978477548503068)) (node (node (lf 139273) (lf 8560262102494514708488) (lf 139273) (lf 139273)) (lf 12685107357) (lf 3440925) (lf 98961818452020)) (node (node (lf 15944730714125) (lf 7305658333195195957270) (lf 15944730714125) (lf 15944730714125)) (lf 5973286981) (lf 3506533) (lf 9150539925943575281722)) (node (node (lf 3825508361) (lf 8560081975002093977638) (lf 3825508361) (lf 3825508361)) (lf 16711885013) (lf 102263910383674) (lf 1117004865827717196))) (node (node (node (lf 73735) (lf 7231799291609604079624) (lf 73735) (lf 73735)) (lf 9002857885867424759956) (lf 2040053) (lf 7084369473998944649260)) (node (node (lf 12013756563) (lf 891789696731185164) (lf 12013756563) (lf 12013756563)) (lf 35737953509409) (lf 3457325) (lf 1116991671688364084)) (node (node (lf 1297054836638056464) (lf 7305658335394219212826) (lf 1297054836638056464) (lf 1297054836638056464)) (lf 5167996941) (lf 3375481) (lf 1116998268757803072)) (node (node (lf 102266125508746) (lf 7453367408067613327408) (lf 102266125508746) (lf 102266125508746)) (lf 1859683) (lf 9329000520) (lf 125351842578518))) (node (node (node (lf 614411) (lf 6789140484234552836104) (lf 614411) (lf 614411)) (lf 3825655861) (lf 2007229) (lf 1116987273641525292)) (node (node (lf 12147925125) (lf 7969903243938975268876) (lf 12147925125) (lf 12147925125)) (lf 15235375299) (lf 3227973) (lf 9150503894947532996662)) (node (node (lf 6778298403) (lf 108856349278240) (lf 6778298403) (lf 6778298403)) (lf 1513271052682756112) (lf 85770967367708) (lf 105560633163840)) (node (node (lf 97318390243469) (lf 8560262135479863541828) (lf 97318390243469) (lf 97318390243469)) (lf 128108474425541) (lf 136348770959450) (lf 1103472077786349576)))) (node (node (node (node (lf 1138823) (lf 1103509465343000646) (lf 1138823) (lf 1138823)) (lf 12886352044) (lf 8121032805) (lf 819740901605031964)) (node (node (lf 7527046286980976582794) (lf 7231952413996934955016) (lf 7527046286980976582794) (lf 7527046286980976582794)) (lf 1414164371814629418) (lf 3244303) (lf 837768494254080052)) (node (node (lf 118759605059720) (lf 7305739396888977145876) (lf 118759605059720) (lf 118759605059720)) (lf 1026937276495052932) (lf 3359067) (lf 9150449853951027707962)) (node (node (lf 100066766635142) (lf 8560118002699601379364) (lf 100066766635142) (lf 100066766635142)) (lf 9003002018649834406084) (lf 1116991671687872523) (lf 136347495612488))) (node (node (node (lf 4630618117) (lf 666607513789169672) (lf 4630618117) (lf 4630618117)) (lf 6863008549520194945170) (lf 974899) (lf 85769423863836)) (node (node (lf 9731940489) (lf 7305577262904345001996) (lf 9731940489) (lf 9731940489)) (lf 12685058221) (lf 3178785) (lf 9150503893848021368884)) (node (node (lf 1279038238836817932) (lf 7305739397988488773654) (lf 1279038238836817932) (lf 1279038238836817932)) (lf 7047159881) (lf 3441003) (lf 1026922977138868282)) (node (node (lf 7046832137) (lf 909818389160509478) (lf 7046832137) (lf 7046832137)) (lf 190221619183690) (lf 105562176553024) (lf 1117004865827848268))) (node (node (node (lf 1237127) (lf 7305604282303086018568) (lf 1237127) (lf 1237127)) (lf 1499191) (lf 8121147479) (lf 9150422824656682041388)) (node (node (lf 46732801122323) (lf 747674508118507532) (lf 46732801122323) (lf 46732801122323)) (lf 12953518256) (lf 3424565) (lf 864791188845625398)) (node (node (lf 2885984291) (lf 7305739400187512029210) (lf 2885984291) (lf 2885984291)) (lf 112713566560397) (lf 3473785) (lf 8412634137495366893632)) (node (node (lf 26941055131685) (lf 1044936275599540280) (lf 26941055131685) (lf 26941055131685)) (lf 15369789603) (lf 136347495497739) (lf 136347495825494))) (node (node (node (lf 1663115) (lf 6789149491433807593480) (lf 1663115) (lf 1663115)) (lf 8120639543) (lf 991297) (lf 954857686519414828)) (node (node (lf 7822230220957683957892) (lf 6125012668180596998164) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 46734412161093) (lf 3260743) (lf 100062672371766)) (node (node (lf 55528894341157) (lf 1044943972181000224) (lf 55528894341157) (lf 55528894341157)) (lf 6107603027) (lf 1116978477548142599) (lf 105560633196608)) (node (lf 792728653582860428) (lf 1099005867797004452) (lf 1117018061242564708) (lf 1103490769484300296)))) (node (node (node (node (lf 1204363) (lf 5682227753418909384712) (lf 1204363) (lf 1204363)) (lf 3691421747) (lf 7584161865) (lf 864776895194464284)) (node (node (lf 1187979) (lf 882780298319216648) (lf 1187979) (lf 1187979)) (lf 103366643826858) (lf 3162391) (lf 7822284277342989189172)) (node (node (lf 102814874558611) (lf 8560172037099036901396) (lf 102814874558611) (lf 102814874558611)) (lf 98530627489893313900199942) (lf 3490139) (lf 1026922976333332538)) (node (node (lf 7046750245) (lf 8560172045895129923620) (lf 7046750245) (lf 7046750245)) (lf 48934106488855) (lf 100064618741814) (lf 1117018059967332424))) (node (node (node (lf 11074084997) (lf 6789068426640514777096) (lf 11074084997) (lf 11074084997)) (lf 11363446580124630417428) (lf 1666396739890462770) (lf 1026906484464451612)) (node (node (lf 1812111379) (lf 6125012663782550487052) (lf 1812111379) (lf 1812111379)) (lf 35738356244535) (lf 3408169) (lf 98963563397172)) (node (node (lf 990878240020267148) (lf 738675003700281370) (lf 990878240020267148) (lf 990878240020267148)) (lf 50033081294923) (lf 3285391) (lf 1116994970223247418)) (node (node (lf 1400875) (lf 792726997066711082) (lf 1400875) (lf 1400875)) (lf 1810645) (lf 105560632983563) (lf 116555749474388))) (node (node (node (lf 4899086345) (lf 792708304429383688) (lf 4899086345) (lf 4899086345)) (lf 100617327796375) (lf 8121032793) (lf 864785692495446060)) (node (node (lf 10182836931262867980292) (lf 7453250294686092181516) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 13356277955) (lf 3359035) (lf 864791191127326774)) (node (node (lf 12013838499) (lf 8560199061995336056858) (lf 12013838499) (lf 12013838499)) (lf 120960038027404) (lf 3219847) (lf 954868680159297600)) (node (node (lf 1351106279510458404) (lf 8560181064089500958776) (lf 1351106279510458404) (lf 1351106279510458404)) (lf 57731139264581) (lf 116555749425163) (lf 136347495776346))) (node (node (node (lf 80999653353768227677749252) (lf 7453232278088559411208) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 8120705081) (lf 3227907) (lf 1026915280557473836)) (node (node (lf 100065692762246) (lf 8559982885914686996500) (lf 100065692762246) (lf 100065692762246)) (lf 97926090784102505085681668) (lf 3178833) (lf 100063075057718)) (node (node (lf 99517413499013) (lf 6789149506826970382372) (lf 99517413499013) (lf 99517413499013)) (lf 116562394103954) (lf 94567328710700) (lf 9150611986836148224064)) (node (lf 3288719399) (lf 1908935) (lf 136347495825419) (lf 1103490770692259866))))) (node (node (node (node (node (lf 548883) (lf 1103490771497566246) (lf 548883) (lf 548883)) (lf 4362477615) (lf 1630375) (lf 7822230220953321111580)) (node (node (lf 112710479126669) (lf 6789194527430081380360) (lf 112710479126669) (lf 112710479126669)) (lf 136902151184567) (lf 3195149) (lf 7084369478396991160372)) (node (node (lf 12416360585) (lf 972858889278324756) (lf 12416360585) (lf 12416360585)) (lf 125908377247941) (lf 3424597) (lf 1116992771199942710)) (node (node (lf 1026919682631049378) (lf 8560054952304818077732) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 1531270608053633044) (lf 819754091852234763) (lf 1117004865827602504))) (node (node (node (lf 1597603) (lf 6493884492663606050824) (lf 1597603) (lf 1597603)) (lf 12148170915) (lf 199018786078762) (lf 954848888547246108)) (node (node (lf 2214731789) (lf 8560172030501967134728) (lf 2214731789) (lf 2214731789)) (lf 12953559227) (lf 3326231) (lf 864790092018352180)) (node (node (lf 1286173) (lf 1044917583901622294) (lf 1286173) (lf 1286173)) (lf 7047028807) (lf 3391845) (lf 918836586081779770)) (node (node (lf 7046750217) (lf 6789194543922755797030) (lf 7046750217) (lf 7046750217)) (lf 66526426882133) (lf 918836587893719098) (lf 9150539935839179931724))) (node (node (node (lf 13221666949) (lf 6124994647185017716744) (lf 13221666949) (lf 13221666949)) (lf 101716973625493) (lf 1859763) (lf 7084360466799689891884)) (node (node (lf 10403111059) (lf 738667307118886924) (lf 10403111059) (lf 10403111059)) (lf 35738356228129) (lf 3375405) (lf 9150611980239078457396)) (node (node (lf 2080595991) (lf 972862187813208090) (lf 2080595991) (lf 2080595991)) (lf 13624688778) (lf 3506547) (lf 1026926274868215872)) (node (node (lf 102815948431523) (lf 7453313364872084783152) (lf 102815948431523) (lf 102815948431523)) (lf 14832738461) (lf 112159514787912) (lf 1117009263874408532))) (node (node (node (lf 106507) (lf 6125057697579801018376) (lf 106507) (lf 106507)) (lf 100617260679318) (lf 136905574121656) (lf 954857684640268332)) (node (node (lf 117110136283283) (lf 7453313345080875483148) (lf 117110136283283) (lf 117110136283283)) (lf 14161600707) (lf 3309887) (lf 100063074910262)) (node (node (lf 15235113123) (lf 891809487940616224) (lf 15235113123) (lf 15235113123)) (lf 5302214727) (lf 864776894657298443) (lf 105559156768832)) (node (node (lf 97318390292621) (lf 1044953867785797694) (lf 97318390292621) (lf 97318390292621)) (lf 13134550210374361710628) (lf 136348770959446) (lf 136347495825514)))) (node (node (node (node (lf 1204357) (lf 1103509464403476536) (lf 1204357) (lf 1204357)) (lf 7583834161) (lf 62129454227529) (lf 7822239228152575868956)) (node (node (lf 6346382602072256233604) (lf 7969786148149640167432) (lf 6346382602072256233604) (lf 6346382602072256233604)) (lf 16711688377) (lf 3326221) (lf 819754095744565300)) (node (node (lf 101165137297544) (lf 6494019607249497178132) (lf 101165137297544) (lf 101165137297544)) (lf 1026937276964839618) (lf 3408215) (lf 864793388808405050)) (node (node (lf 1026919682631049348) (lf 7969786163542802956324) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 117112149942421) (lf 98962086723595) (lf 6040502344))) (node (node (node (lf 1409359877) (lf 7453115184498247565320) (lf 1409359877) (lf 1409359877)) (lf 12282388627) (lf 925745) (lf 9150503880653881835548)) (node (node (lf 3288604689) (lf 6051198665889813790732) (lf 3288604689) (lf 3288604689)) (lf 12953559221) (lf 3473693) (lf 98963563282484)) (node (node (lf 18143888187405) (lf 7305703369191469744150) (lf 18143888187405) (lf 18143888187405)) (lf 7047028805) (lf 3539301) (lf 102262098280506)) (node (node (lf 7046897701) (lf 7305739406784581795878) (lf 7046897701) (lf 7046897701)) (lf 1777877) (lf 102262098051083) (lf 1026932872743518284))) (node (node (node (lf 188423) (lf 7305586267904576503816) (lf 188423) (lf 188423)) (lf 9002839869819446395028) (lf 2007269) (lf 819749697698054188)) (node (node (lf 14161240211) (lf 972854491231813644) (lf 14161240211) (lf 14161240211)) (lf 106115557171377) (lf 3522861) (lf 837769593363054646)) (node (node (lf 1297071879269629980) (lf 6494019610548032061466) (lf 1297071879269629980) (lf 1297071879269629980)) (lf 5167947789) (lf 3408249) (lf 7822338327135587500096)) (node (node (lf 837764100167843978) (lf 7969885249331675054128) (lf 837764100167843978) (lf 837764100167843978)) (lf 7181475939) (lf 9060614216) (lf 1117018059967332438))) (node (node (node (lf 1155211) (lf 7969732104954111623176) (lf 1155211) (lf 1155211)) (lf 66524279136309) (lf 1810621) (lf 918828889500385324)) (node (node (lf 14295408773) (lf 8560262104693537964044) (lf 14295408773) (lf 14295408773)) (lf 1613893) (lf 3342661) (lf 954863183674900534)) (node (node (lf 3557138469) (lf 127550328651808) (lf 3557138469) (lf 3557138469)) (lf 1513271052682723344) (lf 85771235803164) (lf 1116998268757917760)) (node (node (lf 103915728511117) (lf 8560262136579375169606) (lf 103915728511117) (lf 103915728511117)) (lf 125909316706469) (lf 125351842578443) (lf 1103473177297993736)))) (node (node (node (node (lf 1204359) (lf 1103509465611436106) (lf 1204359) (lf 1204359)) (lf 11879678096) (lf 7047258185) (lf 9150404801462079504412)) (node (node (lf 7527046286980775231620) (lf 7305739390291907379208) (lf 7527046286980775231620) (lf 7527046286980775231620)) (lf 1414164371814629402) (lf 3178773) (lf 9150422829054728552500)) (node (node (lf 118759605043336) (lf 7453313349478921994260) (lf 118759605043336) (lf 118759605043336)) (lf 8412670172895966150788) (lf 3391835) (lf 954865381221662778)) (node (node (lf 3288653861) (lf 891802890870964260) (lf 3288653861) (lf 3288653861)) (lf 9003002018649834406036) (lf 1116991672963498036) (lf 7516930120))) (node (node (node (lf 4630683653) (lf 6051198663690790535176) (lf 4630683653) (lf 4630683653)) (lf 1482805) (lf 811091) (lf 1116978477548617756)) (node (node (lf 11879456909) (lf 7969660049559096819724) (lf 11879456909) (lf 11879456909)) (lf 12685058205) (lf 3211553) (lf 954862082821095476)) (node (node (lf 86322065875085) (lf 8560117995003019984918) (lf 86322065875085) (lf 86322065875085)) (lf 5973286921) (lf 3457387) (lf 9150611983537613340730)) (node (node (lf 7046897673) (lf 7305793449980110340134) (lf 7046897673) (lf 7046897673)) (lf 190221619183642) (lf 105562444988480) (lf 1117004865827897420))) (node (node (node (lf 1368199) (lf 7453178234893030866952) (lf 1368199) (lf 1368199)) (lf 34638441930775) (lf 8121147447) (lf 864785691287486508)) (node (node (lf 29139004465157) (lf 7305658327697637818380) (lf 29139004465157) (lf 29139004465157)) (lf 106115490054320) (lf 3473717) (lf 7527136373262611120182)) (node (node (lf 2886000675) (lf 7453313352777456877594) (lf 2886000675) (lf 2886000675)) (lf 121509793800333) (lf 3506553) (lf 918839884616663104)) (node (node (lf 26941055131661) (lf 7305793459875714990136) (lf 26941055131661) (lf 26941055131661)) (lf 1859779) (lf 136348770959432) (lf 125351842578522))) (node (node (node (lf 1155085) (lf 747672309095251976) (lf 1155085) (lf 1155085)) (lf 4362543157) (lf 925761) (lf 9150539918246993887276)) (node (node (lf 10256632915856606773254) (lf 6789095454835348815892) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 55530505183301) (lf 3391821) (lf 100063075024950)) (node (node (lf 99517413499043) (lf 1044946171204288544) (lf 99517413499043) (lf 99517413499043)) (lf 6107619411) (lf 1116978478555529244) (lf 1116998268757950528)) (node (lf 846773498580123788) (lf 9003056068993060733092) (lf 136347495776267) (lf 1103509461182251016)))) (node (node (node (node (lf 1335435) (lf 630578716770140168) (lf 1335435) (lf 1335435)) (lf 3959857203) (lf 8121032777) (lf 864776896133988380)) (node (node (lf 1187975) (lf 891787497708175368) (lf 1187975) (lf 1187975)) (lf 103366643826842) (lf 3211543) (lf 864790090273521716)) (node (node (lf 85772310036618) (lf 7969885233938512265236) (lf 85772310036618) (lf 85772310036618)) (lf 12027628456416746422278) (lf 3539291) (lf 102261695512634)) (node (node (lf 3288653833) (lf 7969885242734605287460) (lf 3288653833) (lf 3288653833)) (lf 12618104419557713788998) (lf 100063074762763) (lf 7517061192))) (node (node (node (lf 13221568645) (lf 7231790284410349322248) (lf 13221568645) (lf 13221568645)) (lf 1387137825643986964) (lf 2007267) (lf 9150611967044938924060)) (node (node (lf 1812127763) (lf 6272586616372495335436) (lf 1812127763) (lf 1812127763)) (lf 35738356244527) (lf 3424553) (lf 1116991671688151092)) (node (node (lf 990895282651873428) (lf 747682203089240090) (lf 990895282651873428) (lf 990895282651873428)) (lf 50032947060803) (lf 3482023) (lf 918839882200711232)) (node (node (lf 58827831877675) (lf 7305703380186586021930) (lf 58827831877675) (lf 58827831877675)) (lf 1810637) (lf 105562445316160) (lf 1117009263874228308))) (node (node (node (lf 9740205138888510980100) (lf 828737101985218568) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 101167352135846) (lf 8121032761) (lf 8412580083304722071596)) (node (node (lf 10182981046450943836164) (lf 8560054939110678544396) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 13624713411) (lf 3391803) (lf 864791191529979958)) (node (node (lf 15235063971) (lf 891802890870751264) (lf 15235063971) (lf 15235063971)) (lf 990904631520952460) (lf 3416479) (lf 8412670166292385923136)) (node (node (lf 1351106279510458380) (lf 8560199078488010473528) (lf 1351106279510458380) (lf 1351106279510458380)) (lf 55531981545509) (lf 116557561593940) (lf 136347495825498))) (node (node (node (lf 81000833945388945089052676) (lf 7969741112153366380552) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 106115288719541) (lf 3514795) (lf 9150611975841031946284)) (node (node (lf 10134659209) (lf 738671705165398036) (lf 10134659209) (lf 10134659209)) (lf 97926681079912863791333380) (lf 3244369) (lf 1116992771199811638)) (node (node (lf 125906229502117) (lf 7305658340891777351716) (lf 125906229502117) (lf 125906229502117)) (lf 1744981) (lf 94565516541963) (lf 105560633327680)) (node (lf 4228259887) (lf 1908903) (lf 136348770959472) (lf 134703462531104))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 1103509463195516966) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (lf 4362477613) (lf 127558517047462) (lf 810733700873879580)) (node (node (lf 112711552868493) (lf 7231916385199915925512) (lf 112711552868493) (lf 112711552868493)) (lf 16711622839) (lf 3244301) (lf 819754093999734836)) (node (node (lf 14563844233) (lf 1044916484389994516) (lf 14563844233) (lf 14563844233)) (lf 117111747289221) (lf 3473749) (lf 1116992771199991862)) (node (node (lf 1026915284114751620) (lf 6789194542823244169252) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1531272257522401300) (lf 864790093561856052) (lf 116554004594760))) (node (node (node (lf 7158066364012550996100) (lf 6789032397843495747592) (lf 7158066364012550996100) (lf 7158066364012550996100)) (lf 12148170899) (lf 199018785882154) (lf 85767678918684)) (node (node (lf 139277) (lf 7969885227341442498568) (lf 139277) (lf 139277)) (lf 12685107381) (lf 3375389) (lf 9150449850652492824628)) (node (node (lf 18143888236565) (lf 6789140491931134230550) (lf 18143888236565) (lf 18143888236565)) (lf 4899528713) (lf 3424613) (lf 9150503897146556252218)) (node (node (lf 3288637449) (lf 7305703377987562766374) (lf 3288637449) (lf 3288637449)) (lf 66526426882121) (lf 102263910219834) (lf 112157702930508))) (node (node (node (lf 13221798021) (lf 6493929528659879837704) (lf 13221798021) (lf 13221798021)) (lf 103915996881045) (lf 1728691) (lf 810742498443296812)) (node (node (lf 12013723795) (lf 747674506507845644) (lf 12013723795) (lf 12013723795)) (lf 35738356162593) (lf 3391789) (lf 98963563561012)) (node (node (lf 4228112407) (lf 8560027925209495666714) (lf 4228112407) (lf 4228112407)) (lf 1679437) (lf 3539315) (lf 105560230395968)) (node (node (lf 837764100167843978) (lf 8560118009296671146032) (lf 837764100167843978) (lf 837764100167843978)) (lf 1810649) (lf 9328836680) (lf 7516930134))) (node (node (node (lf 221195) (lf 6272631650169745866760) (lf 221195) (lf 221195)) (lf 1515577) (lf 136905573990584) (lf 94563771940908)) (node (node (lf 12147990677) (lf 8560117989505461846028) (lf 12147990677) (lf 12147990677)) (lf 15235342531) (lf 3350935) (lf 1116992771199664182)) (node (node (lf 8338730055520019054755) (lf 891813885987192864) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 7583932489) (lf 85771235688476) (lf 1026926274868330560)) (node (node (lf 95119232770189) (lf 7969885260326791331908) (lf 95119232770189) (lf 95119232770189)) (lf 1603336999258325028) (lf 7516930059) (lf 1103458883646619656)))) (node (node (node (node (lf 1335429) (lf 1103490773510832196) (lf 1335429) (lf 1335429)) (lf 106114751766673) (lf 7584161893) (lf 819740899860201500)) (node (node (lf 7526974222789667537028) (lf 8560081958509419560968) (lf 7526974222789667537028) (lf 7526974222789667537028)) (lf 1116998273120780468) (lf 3162383) (lf 9150404814656219037748)) (node (node (lf 118757323341960) (lf 7305703368091958116372) (lf 118757323341960) (lf 118757323341960)) (lf 954875284410613892) (lf 3424599) (lf 8412580091001303466042)) (node (node (lf 3691372583) (lf 8560081973902582349860) (lf 3691372583) (lf 3691372583)) (lf 121510599237829) (lf 98963563118603) (lf 7114244168))) (node (node (node (lf 4630585349) (lf 8559919828922833928200) (lf 4630585349) (lf 4630585349)) (lf 12550824099) (lf 974947) (lf 954848890426392604)) (node (node (lf 270353) (lf 6124985642184786214924) (lf 270353) (lf 270353)) (lf 12953559213) (lf 3490077) (lf 1116991671688036404)) (node (node (lf 1279039888305635348) (lf 8560081966206000955414) (lf 1279039888305635348) (lf 1279039888305635348)) (lf 4899512329) (lf 3359083) (lf 1116994970223034426)) (node (node (lf 7046733833) (lf 8560118003799113007142) (lf 7046733833) (lf 7046733833)) (lf 16711885013) (lf 1116994970222805003) (lf 9150611993433217990732))) (node (node (node (lf 581639) (lf 8559964864919107715080) (lf 581639) (lf 581639)) (lf 9002857884217955877012) (lf 2007253) (lf 9150404810258172526636)) (node (node (lf 1220629) (lf 1044912086343483404) (lf 1220629) (lf 1220629)) (lf 12953551032) (lf 3375413) (lf 837769593765707830)) (node (node (lf 1297071879269629968) (lf 8560054946807259938842) (lf 1297071879269629968) (lf 1297071879269629968)) (lf 1495237412451287052) (lf 3424633) (lf 918839882871832640)) (node (node (lf 102266058326154) (lf 8560181059691454447664) (lf 102266058326154) (lf 102266058326154)) (lf 1876195) (lf 9329049672) (lf 7517061206))) (node (node (node (lf 1269899) (lf 8560027915313891016712) (lf 1269899) (lf 1269899)) (lf 4362543159) (lf 16376365244) (lf 9150503889449974857772)) (node (node (lf 14295670933) (lf 8559964871516177481748) (lf 14295670933) (lf 14295670933)) (lf 42336097181763) (lf 3162439) (lf 954863184077553718)) (node (node (lf 6778363941) (lf 891820483057057824) (lf 6778363941) (lf 6778363941)) (lf 1728595) (lf 85767946993675) (lf 1026926274868363328)) (node (lf 103915460010125) (lf 128108474179749) (lf 125353654616164) (lf 1103478674856214536)))) (node (node (node (node (lf 1335431) (lf 1103509466550960216) (lf 1335431) (lf 1335431)) (lf 12886352016) (lf 66528037642313) (lf 837755300114546716)) (node (node (lf 253969) (lf 7453313342881852227592) (lf 253969) (lf 253969)) (lf 1414162721943142426) (lf 3195157) (lf 864790089333997620)) (node (node (lf 1269787) (lf 8560117993903508357140) (lf 1269787) (lf 1269787)) (lf 1026937276964839556) (lf 3440987) (lf 102260353335354)) (node (node (lf 3825524773) (lf 7305793448880598712356) (lf 3825524773) (lf 3825524773)) (lf 9003002017000365523092) (lf 864791193073483830) (lf 136347495645256))) (node (node (node (lf 9463472261) (lf 6124985639985762959368) (lf 9463472261) (lf 9463472261)) (lf 1387139475112869924) (lf 811059) (lf 85769423896604)) (node (node (lf 11879456905) (lf 8559964867118130970636) (lf 11879456905) (lf 11879456905)) (lf 12684992669) (lf 3244321) (lf 954862084565925940)) (node (node (lf 103914386186381) (lf 7305793441184017317910) (lf 103914386186381) (lf 103914386186381)) (lf 7047028745) (lf 3506539) (lf 102262098444346)) (node (node (lf 10920940896786848202788) (lf 8560181054193896308774) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 190221619118106) (lf 954868679756480523) (lf 116555749441620))) (node (node (node (lf 1630343) (lf 738665108095631368) (lf 1630343) (lf 1630343)) (lf 34638307581975) (lf 7986667575) (lf 7822284272944942678060)) (node (node (lf 46732801187861) (lf 6494019602851450667020) (lf 46732801187861) (lf 46732801187861)) (lf 4765294659) (lf 3506485) (lf 7822284278442500816950)) (node (node (lf 11208532131) (lf 8560117997202043240474) (lf 11208532131) (lf 11208532131)) (lf 120960038027460) (lf 3539321) (lf 9150503900445091135552)) (node (node (lf 24741897609229) (lf 8560172056890246201400) (lf 24741897609229) (lf 24741897609229)) (lf 1859747) (lf 1117004865827602443) (lf 1117018059967332442))) (node (node (node (lf 42333143965709) (lf 7231871349203642138632) (lf 42333143965709) (lf 42333143965709)) (lf 66524816023605) (lf 3162371) (lf 94565516886060)) (node (node (lf 10256777031044682629126) (lf 7305604288900155785236) (lf 10256777031044682629126) (lf 10256777031044682629126)) (lf 55531042054213) (lf 3457357) (lf 1116992771199778870)) (node (node (lf 125905692565667) (lf 1044953867785797664) (lf 125905692565667) (lf 125905692565667)) (lf 14295916739) (lf 1116978478823964700) (lf 1026926275271098432)) (node (lf 846771849111306380) (lf 1099004218327990436) (lf 136348770959466) (lf 1103478675124649996)))) (node (node (node (node (lf 1597579) (lf 6051162634893771505672) (lf 1597579) (lf 1597579)) (lf 3959873587) (lf 16712016101) (lf 8412580074508629049372)) (node (node (lf 9664807046) (lf 7305793433487435923464) (lf 9664807046) (lf 9664807046)) (lf 103366643761306) (lf 3227927) (lf 864790090541957172)) (node (node (lf 102265051635850) (lf 8560181044298291658772) (lf 102265051635850) (lf 102265051635850)) (lf 13356253318) (lf 3318163) (lf 102262098165818)) (node (node (lf 7046832167) (lf 8560181053094384680996) (lf 7046832167) (lf 7046832167)) (lf 12618104419557713788950) (lf 1116992772206690358) (lf 136347495776328))) (node (node (node (lf 11074117765) (lf 7305577260705321746440) (lf 11074117765) (lf 11074117765)) (lf 1387139475112755220) (lf 2007251) (lf 85769424027676)) (node (node (lf 10403094675) (lf 6789095450437302304780) (lf 10403094675) (lf 10403094675)) (lf 35738356244511) (lf 3457321) (lf 98963563429940)) (node (node (lf 990895282651873420) (lf 828746997589868570) (lf 990895282651873420) (lf 990895282651873420)) (lf 58829979623499) (lf 3359091) (lf 954868679756546112)) (node (node (lf 58827831894059) (lf 7453277332776530870314) (lf 58827831894059) (lf 58827831894059)) (lf 1810589) (lf 1116998269764829248) (lf 9150611997831264501844))) (node (node (node (lf 9731907717) (lf 882780298318970888) (lf 9731907717) (lf 9731907717)) (lf 101167352135830) (lf 13872496543862660726840) (lf 864785693569187884)) (node (node (lf 10182981059645083369476) (lf 7305703363693911605260) (lf 10182981059645083369476) (lf 10182981059645083369476)) (lf 14161584323) (lf 3473723) (lf 9150449851752004452406)) (node (node (lf 11476983971) (lf 1044925280483049504) (lf 11476983971) (lf 11476983971)) (lf 120960037978252) (lf 3383707) (lf 954868681233039424)) (node (node (lf 1351104630041640972) (lf 8560262128882793775160) (lf 1351104630041640972) (lf 1351104630041640972)) (lf 57731139018789) (lf 1117009263874179083) (lf 125351842627684))) (node (node (node (lf 81000834017446539126980612) (lf 8560036922513145774088) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 12416639157) (lf 3383707) (lf 94565517049900)) (node (node (lf 12416376969) (lf 747678904554356756) (lf 12416376969) (lf 12416376969)) (lf 117111747289283) (lf 3342673) (lf 1026920778115612726)) (node (node (lf 125905692565637) (lf 7969741127546529169444) (lf 125905692565637) (lf 125905692565637)) (lf 48933972254741) (lf 94567329038380) (lf 1116998268758081600)) (node (lf 3154468903) (lf 15637995687) (lf 774704905331245084) (lf 1103478676735262756))))))
set_option maxRecDepth 524288 in
private def p16833 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1c400e8a0d14ff29fc0fb4ae3837a0a5c21284df8a5e137a4a7c1bd0232253a570c09b04292a9e2288aa695bf0ac45134add85620b3a513c06d00de289a56dc01b01f52b6623682d4919b04ac46641e5816a079404841cd82b2073256bc8e70062245a56ac3cd07cd2b4e238877c95a311cc23a87e4959f11d43ee455988e21dca01ac0350ab102660268098959b011c0134acb87aa1122564c20f055e021c0fa4ac7818a03ea562c221056a092a561c0b501212b06114829a957f0f140458140957b0eec1e44abb81ce092a55cc0ef0512092a55bc3bb08dd14ce05f812089eb0a34233431787c213d4299430d861a004418b4ab585ba0c3a559c4d9046d2ac622283f6955f088c1504aad8a0614941f0843507012aae0be824e9553110c1f983f1008e0b7c1874aa7855a11ba552c22104992a8e18283f695430f4c0134a9f87a60f44013442780d601a42134a9d855211ba54dc0e90729082e10581dc9533035c0994a97843a0a5a54ac15903912a4e035806915230f342144a8f86e60ee2546c00d0305287e1e28a1f0562027c036813e951711b41ab4a898292291403d4a878082023a542c341068a0b745024a83806201340528a8101ea126c2414a81825a01ea53fc451089a062253ec3bf028100de01b808e94f701bc04f8015023929e612a8a4094ef02dc53ac03d140529ce0a3825714810b9e1e1846e83db07b423742e585ce0b942244a7185c20c3a537c373076529b6110824894d7132c0ed42cd859a11ba534c00b1405299e023830e94cb052c03e8a45890a12d206dc07b01b612642434a1185b60c7a505c34d00f9157e16d830e8abb112c237443b89c610ea2acc37f01b915461d083c88a9311ec26744fb891e13ec1b5454787de0c4a2a2c2db0625150603d84890972052a170c2e105be112229ec37305e60e0229dc065148914d605585408a4f102450840f5828603d227ec06509f9091602182448a430cd4505405d8096017203fc06500fd01ee032807a8637013c18d40f7809a03da03ec06500f9143e2a8850e897b154425e44f58aa2149a274c55d09e9131e2ae84c68953157425440078a92001a24cc5490931123e2ac848e88ef156423b44e389d2138a26cc4e909b1133627484cc896313a4258451b8a42146a288c5210a211426290850889f3148427c44af8a4212ba297c53d0a6913de29e84f68a5314f4294447b8abe11ea27fc55f0a5d139e27384fe89db139c27644b98a7612e221dc547087514fe2a2843a88f714fc21d400788f6001a23bc477000d05960388164812b01b404a409180da02421f9c44d07e50936228824c849f1144127419380aa064a1a1c0730685073e03881ce839301c40e441c780e2071a0e6c0710399118e2258462872b113c1ca40fb80a603ea047c06d011d0236036808c812701b404943f1889a0fc21fcc44d07f10fd622683f487ef11341fb4399889e0e621c9c44f07250e5e227839684971144125425188a20942124c45104911196225846493e301bc4f8411d80de0472090c06f02410b8e171831e94c700ec0304a6183be132e26a813b8a7a132a09cc13b08da04e2529ca530291297e01b80b31405147e1f7831089cb147c27240f5817203d252ec0230629296e23a814e94b3055c0c341cb80e2072a07fc0ff04c92916522807e947f294c0a7434180e60d0204cc099147e03da2a0c32f06d113f6015807e8903120427e448f891e0262298c55d0a8210ea23cc007013214c423c44c38a3e130a51ec071147913ae2a484ea94af28e42ad4a45948a02620f3c03f03ce05640c144918922026251dc0551475070e03481c289bb157426e4a55809602a40a1814901ea294e24f84b694a313fc273848c949f02d40f58210948f01b405a81eb148d293626a84bf8a7a12fa23ec47d0a1114562ae85148a9f15442a745038aba140a525c21d0471292610e82948ab7087411b4245848a060a240c5490901136e2af84da890b156c2424a47807e0232522c48f0ab2120a249c49301310c7604c831d092613c62a484f0948700ec5014a41809a03d224fc549093d28fe24f85490925126e2ac849a947b05640e744ef8ab213ba298c55b0921047e037811e892f156c24b434580e60d120c6c55d0a6106160c2800f031928ee0ab8192946b00440128182824701bc0914163946a136a0b0c16102c6112250fc2b1143d11f623e8554825f04640974a398a9a13462ae84d0946f1144110824a946b157c2674a3386e60e0a282c5510a09144e289855f094d11fe23f8513076528c61d883c8945f0ed414a84e18a3614842704a2d87020ecc515c5011453157c2894a27877e04fa512c3b50a8710ec28b85510a85288e14e829f045e0722269c55109a528861ba83b4943f0f1450f416582ca072250fc085027d2876158846e94370f04182835694330e8c50bc371070128560068023061d284e0ad8159054128465058325114d283e15482a0941b0abc2374a0b86660c8c45444a18a7612820aec15b02ba112218fc057063d282634182a90e75281e1de835a940b0ef41af44678896119a030c051016e0182501c05100c105e60c08179004d10fe21f8a01878a27fe15b846e93fb0ac44fdc3c508dd071e0af81c693f30cfc21349f78a9a14962ae852493eb0ef423749f3867e0ee24f8c0cd023927be1bb8379004d) (ReplayFast.packedGroup 6 0x15c4658053124602e402a8961005a027400a8125104e0484148896b028e080412b8a7309460664272895d05820b0c10881d103c6258c02a805712c205540ff80a300ca012400c80090386130426180070916066427e81a512ba0d1c17789730a3e25ba054c7f3011a015402b819d12c102363f9805700aa014c0f7808d0152050c1c7892a81531fcc12080a9005a015c02a8053065e0cdc0a584b7093220dc198819d125626d40a489b68663015c02989c9139e24b40a4c54701720df406e408d811a0cc43f9832f066e14341208511017207bc01680cf00ae0524161856906fa0f0c06e8141092a293c24d8a73033226522b4c2410fe607bc1978337011a0cc42868511017205241618057019e027400c800904222afc187880f0aab0efc237450d80ae015400c8009100a14344da451180ae014c00c80090ff224dc286cb2b08dd0526054802d00ae050c52a814904ae12dc0cc89e113c612644ca80dd06fa151a198c1ef0482033c02980510662043a1cecae704210e3e0ce892c83df090409280150fe60cbc08e81ee84870e3c18741ef824e049402b809d00aa00243fd88271296254c4ac808f06aa07b40ce8950811b1fcc1208057013a0024235846d04860494093883f104e02340f7895303da20da121c7f3048211b41e48331019e014c028810d05620adc04e824286630e843f983ad076215a42b5857506e2114c1ce850d0a22140c2aa845f066228623f4c241019e20ea121c211048620da09bc09d002a002409b87e9011920de41e805712fa06644c442438012005c12181828fe7014402b87f3114e0cac44f83c9106b0064004882b877620da3f9c3c70482014402b8861015e20ac3f9846e9057014402b8053109a050c05c805510f220ac0a584b7093e29cc44e482b80ae0144096882b013a015c0288015001204940938835011922560968a649127110c1cb485f80ae014442f832110c1224602b80511122227c19688a891230c94443c32111492176190882890a70c84443484b80a60144190884a90930f3c1f8484180aa0144057885883db027416681ed042120fe00a81230556047241dc05300a2043241cc42f08bd11f623e8380901f0cbc407424190760c9c12044f195f20fa2120c24109e220ec19a8057065e20e44f3483d840606744be483b89e2090402b80511076229c1958839113d20ee02883230642228c41cc3c9003200241c88837877a0c3a41ac8530fd30aa4090456380320024227844d062513ce04e821689e3090427984f1064a01540288109075a21cc42e8563040222422b1c32100a2224c00c8009061e0d1c2b1805510e622642a3886b015e014c424814306c60274024848f0966053c1618195042e2212278c4f309e20902279c24100ae04241d6891900ae0154193833713b626b42a3899089e3015c02881091129128619a833713d90906120805700a220fc19b891f066a247441e805512160eb42a3819912110906193824089270eb418743eb88be11ec2a5424180a21fa4029810f078e20f41d6884108de151c41a801900120c4c1f583b1107600541bd805100aa20dc3f4809d089209041418217032a20e2000c4f309e21284249800101ed23061e783f2911f223c43f489788a22ca2419c42110630f3c1fb4547803200242a34827904e250409588ca904f04b409388c0886710e4219839c8483090400a801704660a941474819903620cc40c81291061206e40d881d0256214240dc12d024e206a2b1c05100ca01ac2b1882706a6225a420c05700a22104192883e909f015c0298051109e0c94426486380ae0144431832510c12466193832f13a920f602b883d064e0cbc48c483d80ae014441f832110790a16142846492fb015c02a805110f225f40d389a6965b152411b488d832a0664446488f832a223a55fc2b7157d2cae1e183c5061d2ca615a89fa964f0a941684b2580aa014c110826096470f3c203499180ae014444a81991321098e02a805304c529fe2358a7e96170aa414e416182c2064a048c08d01222b2615589fa8f4f051c05c8a7885d70bac22446f5856e178e09f8a7d017e048a2f0c52f0a3110c627f84ce885f114c22a8431085e11c42398ac90a6e146c37a876b0bc2178c3e383b50766027c3e7811706720cfc3d38b0b0c6604643968b2184522c7e152829c95931bd43b585e10bc61f1c04f87cf0846109419f81bb0f4e2b2433b81bd0e5a2c761528ac087b7133c26c847b0aae0f6c22f4b1b80a601440874b19854a11ba188c37706212c5e17b8b15879a0f82589c43108662bb2562c27f15892c4617a841107c108ee0b8823b09aa135c294850907c610d41c14b0f85ee2ab255ac3f307e2011c55a4317879a0c5c2114b0d844e03941274b0b877a02141ad4a5d801a2972584c16f040e0782583c04101292c161e68b0387c62ace559852c960301b4038817d03ed270e4e188e703aa271a23cc2d908f12bfe00e819287570eac2334afd8762119a480c2f911eb14fc28483809163240447a812911612bde1de8af695f7113c2374af98a521352456c21b04710cf647e812911590cee19d833d08f12436036807111ae04ac4864af780e601b41ad4af582de2bce1e683e295e30cfc1d94aef823217aa214c3cd037a0cfc2144aed87062bae11c8ae989b2142a573c28903052b96157806d0016)) (q (ReplayFast.packedGroup 6 0xaac14187e891071534292850315e6220c1c1490980ea2c22466cae9070921d643a8ad49197216c267453f88ae086c29f48c385f20bdc3c1439f86ea0e7a44ec50900290e7e1cf83b49137118c233840904ce2c0a44ac49315a911fe23f85228fd308a43f481e29123115c2a4c21b0a9108ee207823a9117086414e4883819e05a4127487b879a1092289c51315f22bca3fcc17316090e7e3fc839e85d70bac1a24879804a0dea43bc38509262c522a0c1730a4d0e7619f82f9002a0e7428381170a5e150415048759452148a431c49307d12186111885c90bf086c1b98aec905f0094417485d8512090242dca290769158e10d816d0ac521661798a188a87150c4f9485789ee141a42ac37313e5214e0078025061d214622683cf0891213e139827b0d09213610481da909709e441ec26b107920be010837b105d2106420829a9093005c04f484780de0a72422c419083a1ab2421c06f00e20a7a420c22f0462009a059c1410166043a41fc29f00e2288a41ec2750dbd20ee11487e904c9059614d8165089120de223825e906b0a3c086482f889a08bc1e984489043086411b481d883e119240dc16d046d203e18f8406900b113456447fd82ba060a3fdc2dd06851fe628785168fe719e43ba85110df91fa6048829a8deb113c1e08b188aeb27dc22f456b84520a8a2b4c3710f91158e13582368ac30be45564547819e08fa2a0c1bb15210e1e57583868a770fe41f983091541149e10d823688bb11741f14521850e119228fc411162d144e10d8269046d144610d82690a1b05cc11b44fd807e025227dc26d1566063a279c21b04da08da272c37107050bae17482ea898701e41a744c184520a7221cc52b0a5a1364284843904790bbe13b82ee887310e41c244b782d208da252c2f9142d128e239859086d70dac54744a189c20a5a24ec0110311125e5748380892b11cc3be44938a1214aa248c25f091f031408e448b8a9a1344281823908fb10e41c1442d85da0fda06ec41f109102c605880dc873b0dcc5478a2b07010e3e269851686d7144c54c4353952e058c2ad435185ee2862198c269115905fe0bf83f68633190c06b87c485df09b436d42cd889a11ba162c3bf0de90b06052854084af029c505424380622a02120c2b51575080614683aa83fb0ab455c41fb85662c020f7c0e7158907b60338069152d079e0b681de83c708a412e41c3888a101a0cac04301e5063e17c8ad481bf037c4668944826f0eec1ca40f5864e01ea058c0b10a4d03760588521115502c619384a0815b106c20c879a811b02f409480a5011900de059803681531124170809d87ae009a048c15f039102360a182c514a629e2024c3bf13fd002600480dc805b0f140a040098012070c3f4802d0092213c41a856300a601441d685471086023404e8846811b01440298055032a2112024c327109500661e08396802b0dcc1c04009815a20d406e808d015a005403a83ad003200241ad830e802b00b412087e901ba070c056808d0ac601540288015108221ec410806b015201240f688708093014402a8859009207f443a4049828602e402a80510092090c0a782c710e900563f480dd038602b4046856300a2006400483ad106a0c3c1ad801510c6151c0f68857032a216a00ac0ad0032002406e83ad061e0d1c01681c3011a20d41ad856300a2005404880b100d6019c42a813708dd02c6057814306c6012421684fa8123090401687e9038602b404680af02860d8c2b180b900920244035824314b613ea048c05103da222a00ac24101ba02b404683b1003200241d6830f062620d42b18049002a12940c780f4802b00b4057834706b60d8c3f48019002a005c273836b08e20f3c23a846f0b7e024414182890466051a046c0ad01ba00640048493015a158c3f48351011a027616684f2811b02b41a980dd038600b402a8051011a01944108825064a20bc1d68547032a207a046c0ad06a60d441a381c3005a09040678051002a027442d881d06c6218c058808d028a214441f814102390236018805100aa21640fd80b90092078c29d849703b2023442b409d815a0d4c1a381c3048202e4016805500a2012400a8143013a208441280af03f6090c0a58125023a206a04ec143048200c40528894812311ac04e8009055202420f1c49d04021242056c02d038607bc02881e310a607ec06e87e910be02b444884610286090405c804904ae21741608321029e090c034856111060a240f38832858301440e181e3005a214c42f82c70642226a12bc02d038607bc02881e310a607ec42f80ad0286090405c804900ca04b40a58243896e12cc24f848f04030c6407b41e3838603743f4802d0482014442f8891028611840f184f31066074416181eb10ba00c40ffc12d014a2a220f7c05500a20c8443b41e3813a08520e1c327005905261b9847c828f0dec22440df825a049c46140dd8482033c58d40a9803200241aa8242811b002400b854707de06241be823501bd01ee197833713d100b63f9824100ae02344b380a912ca00b403d809d0012023c02b87fd077e07b203dc0570ffa07b41aa8148805b015c02a8961005a232c051814701ba121c03d81d1038606644ae41c3813a002400b839c81bb051c02b8053124602e402a8961005a12640cc80dd034a25741be89730a8e0526197896e828f) (ReplayFast.packedGroup 6 0x4a447b48c991e604a447f48bf9192049c45f49f782da05bc36249f380761ff24f1c4150fc52786522815093ab2bfc04f413f856204fa4e7c3a708a6107413c845f1472206a4e4c459084126de06480fa852b087c14a49ad828628fc520418f8776063a276c4ed0919269e01d83f10311269615b855c87e70f3c20f83f282bf057c0c9499581ae22b24c8c19103052626112802701c2092a484c2a7049d222e13f8885855a0b3a381c451121119fe156867e8db709f451b467f84fa29b2270c4e10769016602c867f0db51be61e18a9a8de70f0c50e46ed8312061c121c2b3044209fc12540a5814a090a19dc2a7110901761438afc809b01ac19d4001809a0002017c32f005e0172371c20f013d1b361ba811907691a2e06b8a4a8c230acc237430f808a0c3a233c6f30e061c141d883c908ce1be423683bb077e099c14583750dda184434580d70d9a0e0c1d186e28d9b14042858a2909b20ed45258239022e222c366470388e21c0a09bc3ad026d25f615282ce86bb01b4039835c92e70f4418183f0926f24dc3b1496f88e600b24b5c2b114f9258e1b9838492bb27bc42e495986f2048a4a8c3d302ee0fca1e2c3c5059924de3a583a30ed9248e13d82790d2d247e13a86b28d3309e434c491992461b02485c2790d3d24261108aca920306f40ed450d8a1a23d61d283a90e8122760218182912b13642ab845e91230c141af439786060ddc1cb487580e621d212bc03304ad2216111824a91070084546487585ba009a1a1c2e9068521861d683988207097408182648ad325142b487bc90bb1d64224484f85b60892424c6bd108f09d43b6483d84f609e434e47e984f209ec34d422782da156a112c225044e009a3acc22b045a009a3a8cb0d049e089401346db938e06744d740c381861d8a36ac2330891030e13a86b88183030406184488cff19fc4d281a511090b1604f808305891a1613a87808cff067c0d988728ccb19843324671889a0122332c83d0d1e09bc353466184f2213a32fc3bf1419193635d83a70d59192e5428a068ba317441d483a50ccd174633883a70cc9144623884730e921dac1d187608a1b1cfc1d3875889f70efc2a88016892b13c411b43e7879a2c421edc47109290e7643a89f286b30efc1e442ef879a108a00bc01703cb0efc0c7c3ad079100b600485d0802f0f9c01682ef108e063c155883f022e0b3c1338017043207941b983b50a2e134c23886c70a1a19fa0f2c4710fb1005e15582d1077e0a6c0e4800f002e00940f28adf068a0c4c1ac42ef90c2063a120c54d08bd00b61f38471079a063c155883f085e242c08b802d0432088c1778241144a13ea177c6730dde1adc3dd87b702e624da016c18f0556242c1f3847115be0a6c0e48017004a0bbc1ed824109f60e7401687e90dd20d14326835902e60bb4288402d85560b3c56f83bf0d620f24016884889f71afc3f486fa87b719cc37786b7043605cc48f42ef90ba063a120c37306e21f1a0c7c3e70482088c114818f08e60bbc3af418f848208a4111844104320f9c1e683db08e62b2432f84fb06e61fa432586d502e6063a27dc65b0db21d440b984fa8cbf1a7c342869906e6115448043db879a090411183e708e61982177c6a30ee2197c36d817305de086c1b98455046e135c1ed889c8fd30f3423d477d84361fe2330c3bf05561a6c3ad865702e61d64229837512321fa436b424184820f9c4418473085e1a943b087730efa19840b98373079a246447a86dc910711c41f3424187ce11cc1208ad28f6711cc2388660848311c4239842f0f660aac3b9837308260904441845e90b70dcc1b88764908f11c43e047b388e211cc3b047a985f224221f3c3e708821a061df82ab08dd152634181730d95144644a80148a0b1a9c24bc4750d95124e1d884f487cf0aac42383bf07ce0b3c168829b0392003c00b849303cb07944a8814089270efc1e4809f005b0214084802c87cf0efc155849310760f9c4a2850510b61fa42a486810efe1ecc38282f9092e14422a4c3cd073a1d5c33787a90a921baa42dc2ab077e1ee433a87c30ec60f342a487e90de11416249883b07ce25141558891053a045c28282f910b514161da85170a0a0054484c2f70f0922461f38945055619d43e187630f4a1ae414e811713e6146409d80e7121229f21f3c7db0f7a19e43e487ab079a0dc417c83810a0e14a40b783e690b70e0442d850090770efc51847f38812152e1d884628927254c2a58945159211443f9883b08ea23d43f286830fa6124c38383cd1121152622b85490a2120ee2a58945159211443f987630efe1db41e688f510761b7a47ac2ab077e1fa241dc457043623d417b874a8fe70efc35c86a70c92256408b83b50a2e1464282813b002a0bb4484835e8a970d1c1df82ab0fb61ef43e483cd06e2152c22886c10fe61fa641d87e902060f223f9c6fd11221fca4acc2ab053916ce2d982670011254e155855d877e15724a8c2cf02120f224a2c37306ea1ee24a0c0090b650d661df8359010a027a2f0c5e113e524de1ba8918813b0f5404e447b88aa11ea495c2ff072d248e13a8774923f06ec16782d104ce080c535823689271b2c2888706831f0be40c784930029247621084068a972b243d5424184ce090223dc21b04da11ec47a83db0a9608dc1ef845e9233086c1368b2c9217))) (q (q (ReplayFast.packedGroup 6 0xb7623682dc82c70cc40b188b4912b225452548c784f6083432144e180460044079429589c20a52462c4190c41230e50a8364917b137414b43df926a249c1ef8930916b0aec14a48b1843a209a453c7290c2e035c34948a195d208f2057c0e301da009a000c0af00010db6057836c867b0c9419e44fb87b213ea00bc3d9002d1d8e159876291330f04495488f85c60d6a2d8c3bd0791015602a83230b61015602a832b066a227a02ac05513cd221e5918a3b1181219e09d81e08df30ac443341678322059a364c05d01f51b1e1d686f88d47123c2f24491898208a4248453d875214f213bc6c704ee1b1c23a84930d4509de23886c884e3113c55b426984d21a9436582710d1909a613486dd04ee1c1a134c26904da1e02440c27f131203ac51b487f82da05bc36140c7818e08ca439c3c1072521c6441819490d7087411e45e1867e178421144ed82320a5217dc03305f613b403e419b82e614942688a2507c5065e0cd819690d3230c3c482f50f45213e17c884e8297050c0a5484f843a125202bc057109d21961a588a08a770b9418f44df80420094429853b06250a4e21284df05250e4654f817d07ed06ae05f811c834705f423683911562093a0cdc19b034606aa0cbc19b035606840cb886e87cb05c41f2823e907f008400681868db70ab433f80430db50936110827f01d60932415c2b702790f9657c83e4904f05c4582482385662aaa16ec35f06b60b741a241d5812209920e9c1d511c223440e988dc8ea311b416740558b620cbc453400380aa000a1c8c30306160e443a8461188a21842252c3a509491d8e0bd80f1049d17de15882d083ab07544e081d7131d07560ec81d5130917ce15686da8133088c484400382ae16f2000c36302860c8c1cd800100060262000c32302860e6c00045eb880211222f2cb0b01220a8a000c0010635032602a825b08920b8406489ef06f5173e02880b7013d16f61708acc81070adc04181408a670e5437c85328b630c8419388a28b4322fc458456b8ec6188c06b86a68a8b1134228815703110db61b1832306d911e6023831486cb011407941b580da07040fb41ad8082151204cc0990002001418d419b8336264c4d781991131066e0d681a5033621aa0d6c97b035e21ca0d5c1ab130206d443241ab835606b443f435d81960482025c88f06ca012c1ae888f06ca012c4344365911e06a40d7819b10e10d760cf8864867b0c9c4434329956a0c3218ec33f00f223aa16cc2a5107d004e00982d90832173a16cc41d00250a1613f8aa4848b0dc41d28382842306f4039806d00e201bc03c88db117a0cfc08c85aa81bf037c45a41c387820c141ae41c1801600740c441bf88e611c42de40138026007c18f41458256077a03dc409065201ea009c7f30025028e19e88f080b3231449d812b11f9012e0d281b3035e25e2009c24515be17dc14281a50096004c04d807300da018c038806f0b860b644ea85a100b216c456d82bb1346252446989b3125226c40e081bf014600ac0a280bd06ca11e202cc409050a06940d981b50bee0b6402c801301362754038806f0386283a02cc0130136275403882110b0601644d0828f037a29542d842d98b8609142fb82850366012c04d807300da018c038806f0ad616c42f282110b0606f44df89bd11ae26ec194836505b2028c15f82bd06391796036800b00e2007453f8048848b01c403782450b6215ac14281a5035e06d412285b114aa29ac009809b0016007420489d5051e25ec5918188848b15dc2fb8285036a06bc0d981a5003a102441181930be60f3c12285e50b06240426484d30ab6222c2ca45e5889a007c0058a0d10560fc2122c24503f616542ad84cf14522bbc2f28a210bd5091604d8071003a01bc1088583037a260c4dc894d048a2432265c22709962402411c577104601b403788d5129604a44b04823850a0ca42ea481f80e201bc1148a0e8bfb04ac4634285904e29e45348071081229cc53e82850bee17f42d88583041206f4440428580160074204828508ca0a040c1881f104615e253ec06d00e211fc572852114c929e604d8215042e22ce157886785060b3a413c867081229e2412c8271165208e23a857e903f01b4038882314fa207c0e9882494fb07540eb886894f3026c00989d5164529a604d8a6894e701c4037856a94d701c4037829e90cf1fcc2f9429f854a0a7a2f9c8670be529962e184750bf9296e13a85c294ab01c403782a7155d219e20785fc9047208c43381d91101224e1e0830511262a8a529c2b7143105fe185817e811f07dc05a808e949f0f4c0bb8aa2948b11c43b54a4194be0432515ca2b0fe928fe226844b084128ae1938812908f09e44234a25886e08da511c451089a00ec0c48159030a11ac52f8a6303e9286637182d094171d8c238876093ff1e24238878a890b035c35940ab890a01f2017c0ab005d26ae06b862a8a8b11342278544927f0e8423483c885330a644f8816485cf113c15b82e6920b05c4135821b1609240e060802691ff05f446048f987820c141c9488f91f2223c43748f991f206740cc898e91f326040d389aa91e70efc08e447f88da07d21f0c373079a0be41f0833f08fd23261ba8af0917f232445f812b127d232609688be917704b409388ba916723cc45948af919222ba45ac8b511f204a448248f39206) (ReplayFast.packedGroup 6 0x44e08984930806044c3f9811305de0d2c1498163067a1e6433486ad043a05cc1d8889b079a1e7219ec35d08ea1a5c02e86d3057724143a341638826112c500829305761d24356862901ae04640b1831780ba1b9215dc009089611d42da88d713e90a4e18b841307fe0cf43a4866900ba1b943ce82bb043e0f340de8292867b0cf423a8655112e186c08c8747043e0f34571433d88ea0174369431788960acc4fa411393fe02b406d82ef0596127c18b879706e6044c357821d071e19ac0b983dd05620cf21eec2cf04ce0f7219ec62b04c6046419e43dd8ff21e7a1c7c009055e175450c431785de036c165849f022611c43ca86ad06e60c5c3728283059e0abc15886690c5205cc08c80d7067b0ed41c7886a862f0dcc22a826d062e11ec22f88eb0a9a0f745564317874a1e42177c3170b0e0c5c290842b062e0cf42cb83cd05de1e2423a873f0946189408c85e106ea1e1a177c33f05f20f84204846307420054283852f05dd165e18b879d08ea124c3a344a385621572215c4a3062d0cf638e871b0e2a1c6438f840f07c10c5e19e89ff05960c5c3ca879d015a0f8218bc329059610ac17c8597067e0c5a2cbc4710f3d16460108878893f127c38f4133823201e409945878f0611d4249873c8a431e54270c47509261d0a251c79908ea124c3a2449f88e21c82230c4710c51104e3ca84750e85100e3c484750e7d0ffe3cc835d88ea1d121a5c71f08ea1c2219ec78508e21e0a194c4710f2d0bae238878885971e6c238879884df1e2c3d4879a84c726ac3c5424785fe21ca0a8c86510510536144888482270ef45534097851225f2028ca7b163d00b60a8809702990026004826700a200b412382630b3e09ac442859080a701e40f0402d88e20024133826304e6166a004c053005a11c400485cc80a709bc028c05300a20ec4089426f851a091e137826700120b2c123426f848e2bf44b782eb164a091c2398afd048e09bc2cf42eb848e2bf42518275048d0b2e23a85cc848f091c4a082cb1282091c2d98b2504f2161a165c2730b2d091e2d98afd0b7d08b61d28a16834f069c43e41fd854e27d20b0c445088e058420341b181de07f4223813681eb03d419e88a8832b261c230898c81470f0c1cc4059814601640968127117104e6473812d12d102b609c8413015a10743cc41398272278c3d04139881e02b205ec8c10625023635784710d5901fe01d81570a8a280c0c9807f07fe100c508809b00760144381808d0442091c172888080ff055c0c9807f017a24ea064c9eb064227b205ec03b02ae1514501809b032610041fe80fd019202361f886ec80ff0ff40ab81930a42014401d81570a8a064c501809b0802298c0c483fd0e06023403f80bd14e2096416980db81b61d24238874a81bf09ec4bc40db88e611d43d040bd80fe014401d81570a8a064c501809b080206241fe87030192060c0e8819504a6297c1808759004e036c42e8abf019a097c08580bd01be18ac20c862880ff00ec0ab8a63030604e4478807e8273014401d81570a8a064c501809b080206241fe8703011a03240c181d1032a094c52f810504b2042c2de844914e2033455f80df017a106c20e8642817b24e44bb88ed1506248203fc0510076055c2a281931406026c200818907fa1c0c0468a5f00fe08a453882eb140d0236181895c80ff055c01d8a0307fa1c0c2a28193013610040648195011a00ec0c181d104a6280c0508a6314be02f403f8325027206c44b3407f924a25a44678031045a01fc243849f0f4e25b2116c34706960ca44ba40bd8076060c0e8825314be02f41168325126a2a0c473422d92662a0c47140bd8076060c0e88253140602845318a5f017a0c940d8813991be24b205ec253017a02e454188fd11c102f649788b7059604b44f080a4811b055c52f8a630076280c1fe87030a8a064c04d84010192094c050822d022e02340838139120e245c47780bd1221023601d81570a8a064c501809b0802298c1fe87030192065452f88f7127225dc4ef88ed011a279209cc139064a2094489890f1252231c462422d82ae00ec50183fd0e0615140c9809b08020d7402882e10b7a112406d80cd04590d7652f8a630076280c0c1809b00a21d640e781f5056e0d74270822c91ef0c944e681b113b108b647b832511f50656028803b02ae15140c98a03013610041fe892b0e0603240c4818314be065422489ef0c962aa20cac3a104b208a43ac822d022225cc162819492570e8413f893b01fa0f242368a3691bf27344b288df020e24aa05ec2cb017925e620c820d138d06fe0df8a6492c31dec23a87e292971ed420787ae9293081c106868286d30d841a5836914a201fa2a9caf30a52154c41c493b844209fc12f472588e21c92415c3bf105524c6383878105761cea381c03b03120f3c4d342e985d21c0a495ca83121d24a6305892784ea188a48fc6850d95243648f87569213055c52c81890566092a481c2af05a124063bc84130f0102f605e89ac91fb0b2c4d648f1855e0b521d5c19506ca0fda143c28707550d561aa8a8691d7295c22f429b854a0a6a06dc0510072240a05dc0bb0256036a46eca4d0371236e1ba81190bc1235e45a809e91ab0adc157862308ea190a257c8f908862a8a097c1191496133c26b84db095e2924164812e91a72ba451948b5810e)) (q (ReplayFast.packedGroup 6 0x2cc22a837d0a1a117c2a685250a060bbc55f84d10c890bbe1be86e3162e0bba059c37d08aa002406780e70a1a117c2a6852509a222b43508b170d2d028e47a845e802f0efc22a8009085a150415a813d022e2b1c18880a30eba143400b845f0e1616fc2a6821f1179028e15a83bf075a028c05985968a830024216845506221b742a08575874e01422a0c455085a0c4422f854d09a207942a04311957e0224286857507cd02261df82b70282022455f86c7075a0c4405143e787ce1d72216c0e901ce1d74482869a82372b1c22a8459157e020c04486f302361d043b583670e9d046e2818371142e046c21646f3948620d208dc3cb085614c408d859a8dc71d743b3874510b21d4a1f3c74d07ce1cfa36ec69d0cb21df43b3459b8436166a369c1710a4d1a46103867687f320cc1fc46698412196232fc76104821d52128c61f0e1e094410f829702321dba322c6450cba158c350464595e617f60b8816f0c89178623984710db916fe38581bd0cad166e10f86908a831d7432b85410d351116228859a81cb2a8c0e180e511250e461598b0d07220fdc22287628b7b0a0c169400f803a003a1e8c3d10bc1161e1bb8898893f107c443400f801e127a299c9590a65068e0fd81a2872307ec1c844139086104a2b0c47308e21de40cd87b288b711c42b0441d93ae0c844ed438d85c201160228314861f1124170838d061d04fe17b82f50e4502fe1df896b017e04fa20bc767048a1d720f5c1eb15850f4e2388586870f086c367416182f603ac04c40af8882058202bc8af117617f449e4009815e148c20483cf00ae2544009817f062e25cc00440af883a116406d805703ca02ba146c37902f102be2048057083a0144156844f015e11c43ce87830c520bac3c883d30e3e1e5410f828c815f10742d980ae85d70a9426f82d8855b0f3c2de407b80f60c94196889e84a319743bb81bd0e1d02561d685b080af025420e845901b6148c02b840911fe211420e844d0b66116c32f838680af015c04ac41d05d5015e20e845901b611c420b82ad083a148c2268057030209242aa87830b661b9413986690c52025403c828912fa07341e988d8849311344fa40578a46105c2d9828908120fe4156844d00260924128804500ae058220bc6e3082e116406d44178dc616cc22c841704d216fc37184170ac116fe1d484170a460f3c2d9840908e61b7446081690a4e135c28486d3142e16fa371c45b0dc6148c376c44d0b691b8e20e85230b661164204808d070f0f3c23886e50c5209b410d80d7070e1b4e17683f0867b1a2c06b833d09ad195608482ce891f11341f6848e8c4b0adc166461b88e61c422f0c30107e11576238855c8b7f1d0420b876a8b6716fc44585b28bab100c48145cd807e010c0a045bf8b7e173402384090a460b6c0c88183116616ca2e6c523079e10241f842db879e2c8c16d880e8b7f148c20488c08b6711cc2d9459f8606167a2dec30507e116ce20e85b28b6b0efc50e44198d6209dc19f86be87a7106420e879d0e3e06f433440e587a20f4c07245b388321d222cfc3cf06160e4a2cdc2b50aa900260048136891f0e242244395804a00440c341d584522c8458e848f03a90e4e227831708b903fe07f825c81e320fc1bd40e581e2039217fc3c1060e0e541c982ff00110c1e1e08377062e0024183839887ab0f5c1ea459794ea043a1eac44307aa00241ca41f583e20ee40fa458788e624022b0c4730d491576239862084c7098c52540e581ca009a291c4590159148623884730ef1144e07c802689ff0dc406b88a1070513c613d82730da512861b988cd149511861de861087bb06f414643b9807e0622132c48f04c90a66152829916390b2e22786f2851b0cfc1ba811909420ee2028c18f00a1098e08c88ca83e7148c27f887a82a305441a4834d105905ce091813e8227085c0f94051822605cc028828d12f9014602889fe82c704740d5883f013102be23886e480a3044c0b980af059601441d0897d04ce0a0c05685b107420d640b182630f521b9c357899502e213c2131c3a5047711c43c841638c560e943134051859602bc0898173054a08ec13180ad12fa0b44141805108c2058c37386af0cd6086c1ee416388e21e5433481630d5901461de8a0d041e110402844df93e20474118816484c7137c27d423b859602bc08981730a2625f413382830a421e8437386af04c6086c11d45218596044c0b980ad12fa099c238842f04821e0a289c01709bf17dc251ca6b08051186230862a815f044c04b8172812702d40494009801202ba0d1c00903450e460048390893f002426f409d8012027223dc00914a51176004885c8857002454f441380122102201c0090dc50ffe0048874844b0024112435d80121d62162c009058902a600480a88697002450f4179801205e204fc009013d009e0048026862f00244f741fd88a207f215dc2ab08a215520b9c40302e61d1406d828b0d2e0ec402e84630da6102415d417381b6112c08984750f320a2c3568317077a2a7433481730762017423186e50812144c3ce4317869611d406d828b0f3221a43c886290d5a035c1b883850a161364198831685170a2c57e434b82260aac2ae80da867b142412242ef8e7a12943a0429388ea1d02120c5610481058e0b980d71466141c285852909b208f411f843708b9) (ReplayFast.packedGroup 6 0x5f40188243044203bc230838d0096027403f82448097004c00c817d0841006601882210026114404e80bb003203bc07080eb0096296200cc0bb00260274018827f044211442f58401080a0064040809d08a200c4110801300fe17ac13f80bb0802101400c804b01f2043200cc24b08da0de41bb80190166242200cc17907e2060400c848f016102ee1fe809d806209fc110825c80970f3c05d83f0802700c413f8a6d0566012c0e3845104420a1407780e101ce222c1098421013a01b400981d30afe160c06f8578813b00c414280ef08a2088412680e101ce108404e814700a214ec064810700f5012e2288031044209fc14280ef01c229b415980e71116098407e82130842012a073c3cf062502c604d8a030162084205dc3ed028d02ce0238860813311cc23881a2812f01c4036809b0225007e00d801f06f502061ca80f08063020404b8030808b25243c08949036100c604082bb010207f4040816308a2088c0188045054e039c059815f14aa03840758027013a0b9448e404588a205f41e7811b01820c4a018c08102c6005c1118823013205ec0e881f302c2011404c822314aa027c050856902d2114411a8051015a068429d897112360ad44748031025a02ec17041f38102058c1118823084102a60f98af2808b088c1538a5508a2297402282df0151058e040830b04460a9c0b1829c8617020411182a708a20f3c22489f105390b8631e86390c5a18c41858640856b00dc03d4161813205d40b08a5506490a261e3810e84df0c041fc424f881e1f72103c2b505120b3a0f5c03f03d502062228080808b011423c824e8363082433140818362081c2308081060e0d5413782e086ab06c4183820708c202041c2826f86aa053413743858e721cac398872707c21cd2170c73b081e1cd2137c2e104dd0d56103846103620204183814d12c1020615988ff02fa18444198853039e07dc047808106a90b8623a82e10dbd06c6183820708c2046c1a080ad023e0e140d883910fba1c1c32187d30fca1ed408c8375043e115c1e6854283630c1c1038461023e0d0408d8385072211d40d8814d0dbd06c6103846103620b8610f82e10c461db43bf877508ae0f3408c83750a850e460a68310870b1f8439a863d0fae1ebc08c833f0842256a183c14d002d081e0a68213002e072c08f83070d061cec32187e50f021f740de8119040e2532183c017060e005c109820908ea188c389877f0eea06f408c894c866711c4377432d88e21cca192c317026d0c763e0833f0f4509be38387d30fca1f14137821f06e2115c1e6843a8627051c1fb43118e2611d439d426f8c861cec498870709da1f720d0c1a104dd0c2e17c839c860f11d433142e188ea1d5a0a3c2e1028d039607283a507521e420f8c4710c350326064833306560c8c4f440c981920cb419289e6811f023c0f841a183421efc17982f70f5d068617a82f70f49015e40c81a100ad06660cc8818852f0c1c1998296860f0a5c195833511490bbe0118312852f0a5c196832f1155066602c819900ad0a861dd8a0c852f27ac19b88a2834f069c446886d033a26320d3c9a9034e25fa108c5cb0b8a168c2bd856704221722146ca170ced094623886e8848b014429d807a81eb06841978327136901ee03d80f4845f0d9c316422d85ee218c1a840ed87820e5c074c345143502260748088802f005c2f040e38386224c55180e301da10aa00bc01707b500660e180ef0031089621a838483f70ea435641b580e206d20d1c7610e921d5429e8772802f11cc00b411b81de046a0a2c14507520e9c35a41458d560e9435440e58f6e0e9c3c440a394be29dc0fc401784e6115400b80e5034607ec004845908e21d84310876b0146153426384dd0a0608b412282ed01b621643aa83bd07f209243088169054e1ecc388821f037a051414b41fb88b20eb41dd80ef02360e641828b070ff611c452287b301b618843b98755074e0c720d1c01708aa002422c818f08e209a435287610c42028c51c89948283070c527830711f10396139818f01ca005c22a800902821d9c3ae83a508be153429284dd0a06068c12881fd05dd068e22882b313ea0bba0a0c01701ca063c0a084550012068c0fd854d08be0e841d2861d0cb208942d8874e844b05bc579852b09f20be403c834f067e1d920d1c0090346195c2928af483f7149428f805082830acc2288455001227d40a081a38a9a143422f41418012140c29282ef07cd039622c8665031e005c0a086a10c3e1d7407280d709ae142420b414188e20024352821b104d0396350861f132a1d7200cc30501ca161c14680188237068c0fd817d0722208c1cb830b0449039e11781c5016706ac1504017877e005c13380b301ce0ad40a0813d158e2902059c661002f005c05983bf062102ce00480170166079422a850d08be1534216811b0a8220142cd850309a2115442d85310796165c00a82ed08e20fdc25b86a48b2f1a7c2b1865a8a83005c0f2800901661154286845f0a9a140c286845910b611c41c080db05e61d5208dc1e50a1a0efc41582b700de046c0a0442d88aa117c067854d09a2140c45682450d3902ce1df80b306230ad416640b388aa11341df81e5059a1a6c2868681056e1c2c32b816d11d5005e22a8009002e0df4059850d08be15342928503112e0bba059c0170012)))) (q (q (q (ReplayFast.packedGroup 6 0x2aa0c6c1a1061a266a0b0c3d9082a01420a2c67501ae180209fc1710459047615782ce816305bc058411b82321b02089c3c106ad03be089800b003a03bc1ec818715ee01ea089c24111160f640778241030a01ec2de809f016a192a077c07f01dd040e1ae810304be064428940c984420f0406440f194be0d7a077c8b302f903261ea880f03220bfa04bc031040e022e04b808b04ce2b74018408b80620324077808b0c9503be0188adf09f60584042809e819300c40f2803107b20d641d08023077e0ac42e6818902b6056414d816907b220e42a9854d0a4a134413b855b07d204fc0284025804a127205dc185004500c618380ef002e00c404bc411012b0f64028403188b200c404b80bb0782113c50680bb012e1bd42388095019202ec04b86f5012a11c41e686470c9a1a4c41c81bd0a9a063421240bb81e20a9442185d5017503c604a81130236241419980f908e203c208dc113012a24142388612822702541e6811d02261154238869302361aea08ec4710d19046e10f81e8812b025c04a811b089e0f04506411b812a046c04b83bd1632110458f809b14f5046e13b84710f8218fc39b833d0f9d025604b8095017702ec08d85d108e219cc07c85fe8237066c23881f2817705141ec847110721adc2a68b0f00a1025e1ec84590026090c05d8097023601ec0b48251043611c458287b0823709b412840bb8236025e2398523002e03bc04b811d00f6065c05d4245843a0e1a05dc07b02d211c405d821b0a4e2c1426a852907d20be43e040bb81761bba08ec07b030a02cc238842f0239025e04b82438822014204bc243031e01ec0b4809704da091204bc07b02d2091429384d50a52025c1f442458c1a0be41f4852b0a12129430742438486102c30442438c0601ec13b81970c0a0f8430341978166061203dc07b00e214840cb807b04831164009817c832f063c0cb807b08e211cc2d9842f0a22197a0cbc01700f701c422c82410046099c2de82cf055e085405b818f08420144186807b080a065a115c2790455090622c803101de008a115c2730d11025e1ec8096844709ac369416387ae058a110c377048d084614580128137026c2ea41fd85322c820d1c1a31219008e0fe80710a46008c107cadf08f507f60388523004617dc0fdc215016a075615883590caa25aa011c1d51166008a0eac07103aa07ec0fe8471041e153441c80c90aea1f3a064c171120a0324582420f82e214942688af30da6119a0fec1fb03aa116400984710d6218243498277079a1aec46d86be823b1164009811c83f7059c01141d5804601c423881d483ef0ea407c41d58bde17520b3c4a3164d008e010816700e2008c0b88471085e07541dd81f7033615342a8883883ef194433b857511d50756011847102e207540cd81f38a9a039441c41d58cda1944427867282cf008c0c78459002611c421786b1023b1adc0fd8240804701c40b3802303aa0cb410e84710cf61f7c3d6863b0f960f743ea402380e2059c22c801300420cb4238867b0fbe1eb431d86ff10fe158c0de807914c1008615282d9023a008400680230392104a0f4c3a506e20faa0b3c459002611c436140ff850625f2059c44f054102c60b88646812f0bd4028407180fe01c40be8096813308a441b8850812f069c04c82e7079e069c1fb80b300e2025c04c859f004211340bf8303016204840b1819106ba0c3c55b81e901fe06642ae40b1879e0fdc181817f02ce02c20d3c07100fe05f403881a703a711642398a45074e036a0d3c07100fe002441c854d09a2069c23884730f66074c0f841a7879e0fdc05981f30452214453980710426167c1c4819101fe069a0f9c07100fe05f404cc09900e2144204cc071001220e42a68503013107be1558ac083a7089c35241c788ea14320d8c0a706d1068e13d8698830309ec13c858a82fb11c40bdc47304f21a920bcc51108e21574239876101f21a92038c0710293063c23880e480e302cc37c80708163058c2cf407182920f3c05882af041e0fdc54381f700e2027a058c3cf029202cc22c81d50396058c57080b10b3e0fe20b9c0c1075502c60a480b315c2173c22683cf03aa047c03f809308b223041fc83fd118628540a38219033211c405886290c66273c2ff4167838a0e4a0b1c22b02cd05861df80bf817e05ca0a4c5bd016504f613382ce823711c435840b381661bb400b411388e21ada059c0b300fe03ba07cc0d71626122c22f40b3831e01fc004847101661bbc34686130177035c21780f108be15342688503017503c637783a90dc902ce0c78471002e01fc004844d08aa02cc2ee86b70f4603c415787bb063a0f3c1fb82ed01ca117c2a684e9069e01d420181f881e318bc3e086730ac601e40b684d50276077c0de82eb0e5102ce22a818f08e201fc00480f10d6202cc356845f05e6153428180150d7d03c60c7847101e2002422a899509b2155c072845e81e3115431b8009079e0fdc31482ed0752052422f40ef88e203ae13c82730d19039e06b88cd1329038643384d481bf0abc16640c9843a1b3a05dc8ad047211f437740b383f61ada058c6b70c121ac435682f30d621afc0588857002902c632384190985027623681f881030994585407f88b2004a025c7a500f219d200cc1230279004e01881ef006209fc00982a70921004e22880130032) (ReplayFast.packedGroup 6 0x8fc435802b0da106c6551807083370ef454e413d81fe025a089c02b022609da025c04b00f21212094c957025225a2040c2290101044e13587048153058c347403181d600c2045c2af049100c622d800901521a4c01886b70d7e0dcc04586bb074a20e42a68515076a0ecc08c841901221822054c45b0012022c22682a513ea106415280310d6e1afc1b983b30d76145c1d2854f027a20e2045c6c301521aec01886b7074a022c2a6850306a2000a045c45308be16cc045845a8063193401886be81531164015808b04d100c601886bb06ea02a428b854f001220e4075c02b01d502a620c83b2806300c4165845a8063044c36183c1089e00c42d9827708e61a9450681fd0c8e1a4c0de80b10151044e18283ad04420d14089419781ba0fcc24f80470abd029e0538521014e1ecc053845b021a029c0cb819b0a9a069e0e9883883470ef403d419787a6029e0228185028e07a2043c26712fa043201ac3bb0619001612b84870932029c1bf8035000a065a017c02f0902021a0a7c4b3040a053a07bc4ef09360c6c00280f6832f0d3417d41918056022c115418d830a084c4c7418188ea1f4a0bfc3190d950386104856302da03820bdc509044905be0eb8a9882c7185406b86f082bb2b5c4ee81b111cd056e13c868682a309ac13986bc825304a44734145828a19220a3c14713ee05c4324414793ee19f20a0c45904de01c209fc4710005024615883c4811b02440a68103011a00ac13c813e811b040c048814d0119040e1338afc8123024423a8002812300ac278826715fa1d2a001c0030c520244028844d0b6a036a04ac44d056227ec2fb81eb03a9000e048800300261ab2001c1510776113c048800301b602542678a290f2a0dd41da81190281025604881470f42049404a80db02a201ec0b482370ab6086438f8103163d025604a815182a2024400487a0812b02443d08009012a1e641e0844d028e02443d0842f01b62c64076871f019e154444a4151828e02443d0878901ca03e20a3c0910f4200ac13686e482832c6438f411d879e107c51d880e81df0ebc04c40af855209c2048c0510113107c2a5400380a202bc001814105022072001c1510d5602bc1e7844d0006022407782290a76214420380910bca07bc4f840ef8cce1e3c3c880af00561c5c05ec209028d02263c880af079e11342e3895107e20b6c2cf8405155203bc08e829280071aac057802b079e11342e383d1055a0fc40448309101e11743c380bd05da000c0ad80cd0f1a081c38b84a101ae10fc313415b879e0f4415683f10612203c4c880bc815f056c333879102a208ec3c984750e820534355816d0dc2158c26a813b109a06ec232826704120f3c3c781470e2e0a6c057831f142228d41fa415182a21e420adc79102b6054620f815082b70f3c1f8895103260b6a0a8c4710f25051e0b684ca828301fc3c9413f8dce09ac357410d80561992063c15b018d03be2f583fd04b202ba061c5fd0d4205b432e4099883e118a043c361069214d202cc59102b9015e02b86690ed5003600682ee80af0834348402b842200ac02b805d0302296c2ca40578056099c2de82cf055e2b82015c02b00ba004a015c05d00ae03bc09f802b0192016406183a306e2026404f81f3010e281c502833905da28b2079c1c502c5016602c805d00ae03cc01583ad028207ca079c0f302dd03d62268a0081df20f442440c38fd2030a04cc099123103260bd891e8157110c0bf831680af099c08e802b8056015c0be409984f6242a02bc26715ba0264133897d0056116408f85bd031e027c2e780b50156069c2388a35110621c41bd810d10a2096c13c80570c1102ae07a83f9148e281204cc059005611c4077402b80ba02ac48f8147013200ac12480c9013d0266055802b04ce017448f8099057209240a3c1a306ce04fa04cc22903c61a8c04c410393e206ac09b40ab84ce2b7402e802b04ce0b3c4be811f0b7a027c2e780b5031e0f3c16e8a8502060fc41fc83fd07f621c402b80aa82070f3c2268267142a230c5088147021a096c59183ef0332190c117862a81eb0f3c22683010612040c03080f4820703041b240f582060452055c62b0c5a03d40a8402b831a061402c805d0d8a1f3402c826712fa1cd410e867d02da1e6c1618421015a1f8c10480ab0b9e21bc0c783350f7e00ac27f863c831b016402e816f8d8a09d43bd413f92461abc13a874a81e709ec13c86a081df09e436140c9810a0b72044c30106120d72037c3ff06b5016602e801300ba03bc1ec808900de002c00d806d0b2a07040b882750b862b7c2bb8059031e03ca044c05d01de032404486f90a09022606486f900ba03bc1ec81970112030c02e884707b20144056813e819303bc02e80c904ce14141ec8051082a182c08e897d030a192434a86c1023e05bc08c8421128d032602e80ef04ce0634493826701de01740c683d900a202b406480c301ae0bdc0b88190840f0aa426040c984ce03bc02e818d0d0a0f642108051019207ce1b381a281930eb4064419784ce03bc02e8197031b0f64028811d059e06140b8846d0b7a173c04f818f015a108443780b5031a0c9c447899e83d3084c055419787b206140b88213008a02aa0c8c43907d102ae0568421131d00ae09280ad084208544af818d0b9e0284042802d068e21bc46884b50056)) (q (ReplayFast.packedGroup 6 0x6c403381d10149019e00c844d079e08a422480670172207c05080aa80cf019c05cc01901fe1eca052c44d079e08a42248a95004d019e00c82a90492019a050c17701e5019e1e78019089a08a42248aa907fa006422682a90aaa020200cc149014a0f3c033802b00be153426880b90ab605a41fb82ed014203d400c850302da11c414686728173028422685b503e10296033805f0a9a134401580a500e205a42ad8724814b019c015805f0a9a134403881690ab6006428184710e521cb442c800281430064033823500be1534268802b014a01c40b4855b0141029600c8067014a02e4072816d0ba2022c0e340b980ce006405280b901ee11c40b68673049222d404f40f788e2177205cc3cf014a05a41fb830905da0504033805f0a9a140c2d9802b01f20f3c2268381142e0dbc2b6845c814b0064033802b00be1534268855b046a028611f8471114d006603383cf00be1534268802b036205a400c80a1047e033c076805f0a9a13440b4802b047e156c27e847103e2185c08f8283117d0286033802b00be153426883cf036205a42ad80a1089a05dc05588210891028602f854d0a2a070c2d385ab0b5223242d240198786189402f854d09a2019c1e781b1005605a42ad82350142151c1e188830031028615881f080cf08440f1405f80be16cc015842f08be0e8410a405f8b6600ac0d3404f889a05ca011c02308ed00e606b88d3047900ce0b68218805b0cd40ca402988ea0ec400280990fa9001602e800504221afc37d854b081200a2002c475000a001c108802d0d7e1eec20a8171045a1f1a016c005005a0844249869e805b001c206806702e20bdc1f4852d09b2088c249805d0db10016003802d081a0014143820108ea1b644828770800b00b41088201000900b61d782110d7e118c20482870df600a648287d8800f000c2708328800b11d434f400194be239c00280b7138e000400380fd005207440ec89c3152a264a014c969126a239c0148125035604a2014c143058200cc50889d6800f001402f800112d202dc0508a5f11ce245c0038139014a122425c8029029624d2014c10113be284417189d706560572000c9db000a0d8c4b480b7138e028452f805f0052277c191802d01fa24d41cd8001028603dc0a7402d92d2271c4738917000e04e40528489091a12e4273802d041a0db2014c00500be25a405b89c714be040408389350286001c0a882c713a5001e4e388e703a207644e1899302b2060c19d81cc800b280c0088005063e276a002ca5f140600e40028139122d00160118a7513ae0b5c0278a030072245c52189930052297c473834d04ae0c84243800509d6277c17e810107be05ac05c800682a3297c08388e715ae07fc48b411b84ee05c43f041038fb6190439c86cd0fa10306122822a80d30844081813d04ce043456e82cf12fa1d4403482af018200ac09a811b04d6193c30a816d0232288428b84d30382063c054411b86ea0304015868f0c16046c22b829504aa15441cf413d842203ae23880ea826b00ac37e826b0d81030601586d104d61a5203fc02b0d6609ac375406b83ae07ca034c15102b5019e23887bd092611d43ad4065959e1dd2031c55b086210a2011c20b08e6008a013c22903de27c41514023804608ec2f682110b1e05c411d820b046e008c2f680970422163c015806700d20d4c07f85ac8047009c031820b00ca002411b802300fe08ec2f3858f012220e42b883a1045e081c2ed406580c6113411d823700ce01a40b485e7042201942c782a506a616b2032c58f04e215542ed822f0ae1018e105807f041609cc105802b04f21612013c2370a9a149426384dd047601ac10584590bda04f42d681ed03e6082c2f680970cfe05a40328069004e05d40314027841617b404b867f0db6009c0c3406b8422153426884c7095201ac2c7859d0182158c2be40c1841609b4033806509e622b40b480cf00e203d444985711532176a035c58f00d622cc2be406b80ca01a40f3406383be15f2013c20b0b6600ac031806700d6019436d827d0cfe17cc0ba816907c60f2c013895511ca04d40d5402788a203041748026847711c41054237841611c42dd422f80ce01ac032836a8417063c033806b045e12ac25384d314520edc11b8211041608ec2b785b90b1a176406b833100ba1662117c211045e082c11d806700ca15942c48a990b6d08be105822f08ea15c2117c22f0422019c0328a99048108be23a85da8417019c035883b077e082c2628a2909b608bc2f485af151e0aac57d85de841720ec1218581047617040328069041617ea121c83b048e175c03580650bd2090c28c84f70ce217c41a782f50ba5091e41d80f50be217a412185190a5e2a4c2fa424380ce01ac1db424188ea163a11dc493046f019c03585e9046e146c1db42378bea14dc213422f83da08442c9411b82361a52115c23703e502c6058867a844b055c1dc4221933a0c844cc421f8746139210cc20900a508561418751079103a611080e882b700ac0ad86f682f7035c0b8823f07ca05ec26b4207895e01c20c8c1f1062105f60c8817c840b00ac42541f380621b2a0f5c4df023d065e06b837304c5047620f811d07a225cc0cb4165845205944f884c083d30cfc08c8a4b099e28a41db41e388e200c20ebc02b04d61c1a0e9c8dd0ab5071623984968383) (ReplayFast.packedGroup 6 0xec33e87e305860844362803701fe1ebc38080e100f2011a01dc03b0e6a0124002863d00d2063c10886c5032e1efa02ac0e10e0100ce33e87af0fc6084436280ff0e6a292c26a813b0065011e023863c80a30b0c023c0490ef500ee0b38960806f0a9401f4017802e1f1201ac3bd001100961d88025013200d2012c46307f600dc01d8211004a13d404c80c3008e11d443f404788ea02c201dc00304420c8c1958996806f009410880990309009601d83b1042200dc04c8025063d00ee01d80370762118c1088051008e0fbc01285b107920eec18a405180aa000a01dc0370762084401d83c90776014404c8188806f0ec401b8059016e0d6402e8a1100ad017600183c9077616c41088055142a230c364810e80b300dc1d884f5042d00de01b809d146100de1d88a31077a0eec1df803701320c3402bc00308c60fec02a40358b6200d41e4402d80d21dac02c876700061034108869d003e1d3c02f817100ba12ec0308057030a084c0dc818d005a000a030c02f0e1a22c43b4405980ca0284030874f04221a7402f876b0ed20d0402c80050c3a000c19f89a508360bcc32c821300ae05b44e589d107de262a032c0ef00bd0186108869d00be018430e805901420c1406e40618ed2017c3b580f512a6196405e870c80bf063c00b876c80bb05840b8852515e61da202cc0d706fa005c3b6800500b208fc26b85091466258c1d0801901321d9a02cc16902e20fcc3b3400d801a0592028c00d00b1012600685b480870034024403f801a27d2018c00d0bd500a60068448801300345064007801a11ba002c00710760012003c005000e079400b4007800e00243d583670fb90046006868080131f74006800508ea27f43ba4005801200440028064803f0d9c00140058052002400f80050edd007e004801101121dd2002c009002200143ba401188e61564004c0110012007a017c00d0335004602e8010803f007c4598010803f1f7433c82110d82004401580ff0e6202f43ed4011831e007c24980110fae18e410886c10f7a093c09a817b05ee001a008c4930422007c36086fd0c72004401786790ac6038426b807500f214243d5800300621ef406b821f0f9100c61e08890805f124c00f808b0f56001c10886c10dfa18e409a80b30f7a0bcc2b480e6803f11c4008401985ee000a008c49300121f72007c18f002d0036007800d08d600640088a5f03f10066511800e8023003c008810b003224fc400401180221134225842108961134056880c8037005c3dc4011801a11ac16a801a801f007c226844b001e0044226844b03660674017400f801a113400f844b1006003c210880a80231fb40078010805f10844034019889a112c22784510031007e202801f07fa28ac001401f801a11a4226846b08a200bc01f8157006208940c2880906be1fdc00f81f4807f003401787ef035e1ffa018c0470a8900be0d9800d08d21134235845103521fac0ab8545044a0614023835f0fce07d43f8801f82be0d342d9801e802310843fa400f801a06940cf87ee801b003c226844b08420044202802f00190046017843d147e203c3fa801100c1003640987f514be298c006402f807e0b8c234802f0062223a017ca3f007e0b8c226844b089e0c340568815005e204201fc003089a112c01e83370842204a01ec327000500c60d68356801f113422580ac801b000c234844d089e1fd41908811061a0034007803d00dd009e00b81a0803f1134225894a8037112c228810c8033005c0a340038032000c028811d07e5006602e8003827e036c0468003029a1abc00c862b071e19ac0c7878b00a211343cb81970e420a940fe82490dce1e1403c80e080331bb402840178036006415b8a27002e05242d9802b077e189422c8051003e10840138a01061a027c0418109020a0a5a013c2b7144e0efc40b81090106027a00fc2b7144e0efc312801f101a280418682c5045214ec20e401f877e18942104019802e0064004821100be15342d9802b00cd006e00b85b3027a00241088178802f002400b400b8422021a004c00b079e11340048449004e037c1dd82af003e02e2004c0270016037c0d1803f147a00c400483bb00e605dc3388211079e013c0b480c70466006c2018ad904ce043c1d080aa807f059c013403194be298c23f40278422002c0138091007e038c00480710032052407588390a9a134409f84710062091440d806c807f002c013844d007e03b4021838b01d100fe108800b004e113402c8183061200fc50240718016009c048844d05d501b633981f70bfd009e01383ad157a009e00583cf00da01cc038844d004d01ce00c800a804f08444418059004e1b52036c00b00e2002c22680ff054a084404a81eb163e284c2238231113a27cc07d82891631002e00582b115be02e4005821102fa02ec00ecadf013e02140ea400b8422030404b802b0016027c05d864b016a16f2005c0c104220074005806d00e6062c503807a812f03040108097001203044e4811f039611c431d87d50e661f7c4a7867a81830abc108809b036a027a05cc40305a102ae22c88390a9a11c426880c100610286505805d14160224108875d0ebe1a6c3b0873f081a241436b4043808608443fe40678ac2116a013ca3511060dea00cc0a10032019c0e8844d079e08a42248027105e0722050c019079e))) (q (q (ReplayFast.packedGroup 6 0x4cc256852f13f1006e0108007037a0a441df8209003614e426681dd00ea02fa00dc005004208440068093000e06f44fc400d800e06f400080050522084452584d50a5e27e400d400b80020014003821100be0254525833f09aa133c2978a29084610d41d94007800e003400580310039002e01d800b0422009c03d81f302da004404480530992134c11f818f01bd009e1088475004e021c018cb2703f60162013c4750062009c03c4031807605b4018403b84062c9c0224031804e001400582110426029c0108341067e262c4e280a5051d001e003800d80e6007c0374007804e02bc00280110062084407c82a90042001c01e800d0076135c29b833f042203e42118437001608e201dc21101f2004401882a9000e003401e80f50a1200ec4b1400d842203ac00680ec807b023404b800d877a0032014c005068e0794008808d00420cfc00b80cf00de00f426782110082045c09180cd019621540148519079614bc211404183e6087441580fd00f500f6046833f145229ba01ac18f010600140e28087000216c405583a1146614045148a21022e04641a5805c805b00e41c1400d800a094c10883bf005a003c00680210122036c19f83cf009e0d04086828f122900b600e800501ea0dcc10883bf05f211d406d8021020e21da006c47504220efc236808d0112005c06481f301d60014097837303220034033803b01cd0036018800c8047018406b806c803702540468093017a01ca00cc0f30059005623a80788007084405c8005041e022c04c807f02ce065c0394001831e053424980150082000401a80b901ae0262000c015029a063c024849301d603bc104800301ae05b400080e100460782000c18f0926005400180d70002006c0a6804901d603bc10483a1008e04ac00c85171442001200cc16d09a612f428780fd020200f42194003829a063c024849301d603bc1048041002a00041d0808301260064095814d01560dc40018a170a0228a41da8004803305340c784930106000405583710082024c02480eb01de082400a83a10006285c2838501027628a400281dd076a06ec08b8119053e0212001c3bd05da00640858003001e09241fc8a05151603c452382e3111101060a6818f0092124c0204023899202a426980ff01f601b200ac0050092124c0a6805d031e014406c80d3016e00041d080eb008e012c045803501de08240b6803700c203ec08284d509ae016c25f813b0a12040c0f081db002a055403e81090046120a025c14d0083007c0754001831e01240a6849301d600041e483bd003e022a013c04900b1000603480cf0002044408a8a5f0b42031447983c8800300040c78049029a124c06782830152009c2d8804b055e20c405188530326016450a8853055e04840cc8041039e023a025c18f0092053424980eb01de012c07080ba804f009c1418001029a033c1f780e9077a03c401b810f018e26dc42840e98092063c0a6849301d603a406b80ba81d3063c07440278092063c0a6849301d6009c01a80b901ae03a600f8098804f0a0c01381130092063c0a68493015203ac02380ef146a16c402584fd14ce23a407088ed06fe020a013c00102d22302000c18f0092053424980eb008e01a4067800f08420004141802701d205c405c400180020452013c14d031e012424980eb001e108402380690152044c0c280350172009c10d84948227063c024814d092603ac02380cf12be049c096894711a2297c563810e817707cc00f8092817307cc07b82af017602e2001c3210005042e197800280b7016c001410985e2000a083c40d0005041603481d2817b01a405e410380d206da080c069037103f6034881a81f701a4113404b83a2012a07cc1f302ce03de23a808681eb028423a8016803b023423a8090801f003c00e407f801e01fa079c00f030102a600780a880d7003c035404b801e012a077c00f028903b6007816281d7003c0bf40e9801e051a072c00f126d038e007854881bf003c18c4045801e011206ec00f11a9036e007856a8187003c4a240c1801e282205dc00f0b2902de0078572816b003c2bb40b3801e17e2058c00f0fa502b6007872e8157003c35e409d801e1e0204cc00f0f49025e00786ea812b003c3374093801e1aca048c00f0ead023600787b48117003c3164089801e190a043c00f0d4d021600786948107003c35c4081801e1b7a03dc00f0d0501e6007866280e7003c3934071801e194a037c00f0e7501b6007872a80cf003c3834065801e188a030c00f0c31017e007864880bb003c3054057801e18d202ac00f0c29014600786308043003c02b8ad10efe084401080df0776044c02a81670e7100860078ad10efe01441088113031e0154010873880af003c10881130236003c568877f00a2015c39c805982ce008202bc00f00a2084413b82910ab6133c5148102806308a4585808113e200c202ac00f000a084413b80510c82065c3e14051801e1f9423a80490efd00ce1df8033013d011e20d800280770bcc00140398746000a019c08505ba178a00ec961006600e400e863c80731f340238735000a046410886c5043a00ec33e818f0f7e035c00183a3043e00e4280850b09b612c40b78a96806700ec02380510c7a0154015828300660b4c049811f117d01563d7803b0cfa014431e80790fc6084402a86c4808f) (ReplayFast.packedGroup 4 0x37c03d806902da08fc26b85090022005406f8017000a28cc01c80b0802b11d400882110142019404380db000a0dcc00c801b002a03945194015800a0dcc10880870006142c28484d90a7e0204015868b047e06440178014803710dc01c83830a16136410282388023000c00881bf006500560b68078801308441de8009007e001406480dd032e0302007c06d004628ca006c0690ab6008c11f400b832e015a003c0370007000c0468005000e08440f9821d0162002c03d800d01120f74010400d80060234014800d0dda000c0588005000e08440f9808d0192292c2678a2911920082006c0030162002c03d8005000e08440f9808d001e01a407180630041002e005804300060844064809d000a0dd4046800703e6087414880b30112046409780d5019e03ac06883ad026e0eec2998343144228bc28b851d05920afc15e84d30962138c098855b152e01dc0a9804d1285002e001808d000a08440f980070002083c035808903d20082001c2110042002c00682af017209c4001820f00020014003801b002a00ac0cb809b016a027a00dc05100d207a200ac005000e00540348196802b083c000800500ae0154034803910bd003600f801c8017002c00a8021000e02f410880f6801701a4003821100420014000800b037a0034049801b00ba)) (q (ReplayFast.packedGroup 2 0x140048013000e000403680ad0072003c28584d9002a01c40b6800c800301a4000801300120014008800a8003004c0048051000200140618262802b0024157803f0005004e02480088023000452584d70a120dc40164009802a004c00881d1002a005c0048002802300540088013802607ca008c011002a) (ReplayFast.packedGroup 0 0x25031e08440008009000600d400380848003)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok16833 : (runProg 6 (evenMask 217) (s16833,get4 s16833 0) p16833).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123555.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H1_R1_H3_R1_H4_R1_H2_R1_H1_R1_H3_R1_H4_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z304 := (m.upC 6 0 [7, 14] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z318 := (m.upC 6 1 [7, 4] (by decide))
  have Z319 := (m.upC 6 1 [7, 2] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z335 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z336 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z342 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z344 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z363 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z398 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z418 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z421 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z422 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z424 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z427 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z430 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z431 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z461 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z462 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z464 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z469 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z470 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z476 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z514 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z515 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z522 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z545 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z580 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z581 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z582 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z586 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z587 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z588 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z593 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z594 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z595 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z609 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z649 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z650 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z651 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z653 := (m.upC 13 0 [12, 15, 9] (by decide))
  have Z654 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z657 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z663 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z677 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z683 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z686 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z710 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z716 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z722 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z781 := (m.lowC 15 0 [14, 13, 11, 31, 47] (by decide))
  have Z783 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z784 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
  have Z817 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z823 := (m.upC 16 0 [18, 20, 0] (by decide))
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
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z976 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z977 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z978 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z979 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z980 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z988 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z989 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z990 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1041 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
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
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1110 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1116 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1137 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1141 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1146 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1315 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1340 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1358 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1396 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1554 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1555 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1556 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1616 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1713 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1714 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1744 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1746 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1770 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1824 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1828 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1830 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1834 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1835 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1836 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1837 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1871 := (m.sepC 36 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1876 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1879 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1921 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1922 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1923 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1925 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1937 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1949 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1955 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1957 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1968 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1971 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1974 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1975 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1976 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1984 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2023 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2042 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2052 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2054 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2055 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2083 := (m.sepC 40 (by decide))
  have Z2086 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2089 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2095 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2117 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2119 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2131 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2151 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2157 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2159 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2161 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2164 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2171 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2173 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2180 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2185 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2187 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2188 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2198 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2210 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2256 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2280 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2284 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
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
  have Z2401 := (m.sepC 46 (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2437 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2454 := (m.sepC 47 (by decide))
  have Z2481 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2506 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2507 := (m.sepC 48 (by decide))
  have Z2512 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2535 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2541 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2542 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2547 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2548 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2560 := (m.sepC 49 (by decide))
  have Z2563 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2570 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2576 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2581 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2582 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2584 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2585 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2586 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2589 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2596 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2602 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2607 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2608 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2610 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2611 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2612 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2613 := (m.sepC 50 (by decide))
  have Z2645 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2646 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2649 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2652 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2655 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2658 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2663 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2666 := (m.sepC 51 (by decide))
  have Z2677 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2678 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2679 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2680 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2681 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2682 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2683 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2684 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2685 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2686 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2694 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2718 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2740 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2741 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2743 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2744 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2825 := (m.sepC 54 (by decide))
  have Z2856 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2862 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2869 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2895 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2898 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2931 := (m.pinC 56 0 (by decide))
  have Z2932 := (m.pinC 56 1 (by decide))
  have Z2939 := (m.upC 56 0 [58, 48] (by decide))
  have Z2940 := (m.upC 56 0 [58, 40] (by decide))
  have Z2941 := (m.upC 56 0 [58, 24] (by decide))
  have Z2945 := (m.upC 56 0 [48, 40] (by decide))
  have Z2946 := (m.upC 56 0 [48, 24] (by decide))
  have Z2947 := (m.upC 56 0 [40, 24] (by decide))
  have Z2948 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2951 := (m.upC 56 1 [57, 48] (by decide))
  have Z2952 := (m.upC 56 1 [57, 40] (by decide))
  have Z2953 := (m.upC 56 1 [57, 24] (by decide))
  have Z2961 := (m.upC 56 1 [48, 40] (by decide))
  have Z2962 := (m.upC 56 1 [48, 24] (by decide))
  have Z2963 := (m.upC 56 1 [40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2996 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3021 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3022 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3034 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3055 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3095 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3177 := (m.pinC 61 0 (by decide))
  have Z3178 := (m.pinC 61 1 (by decide))
  have Z3179 := (m.upC 61 0 [60, 63] (by decide))
  have Z3184 := (m.upC 61 0 [63, 57] (by decide))
  have Z3185 := (m.upC 61 0 [63, 53] (by decide))
  have Z3186 := (m.upC 61 0 [63, 45] (by decide))
  have Z3187 := (m.upC 61 0 [63, 29] (by decide))
  have Z3205 := (m.upC 61 1 [57, 45] (by decide))
  have Z3206 := (m.upC 61 1 [57, 29] (by decide))
  have Z3209 := (m.upC 61 1 [45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [60, 63, 57, 53, 45, 29] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3428 := (m.bitC 10 4 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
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
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3923 := (m.poolC true [31] [2, 4] 1 0 (by decide))
  have Z3931 := (m.poolC true [37] [2, 4] 1 0 (by decide))
  have Z4071 := (m.poolC true [13, 31] [4] 0 0 (by decide))
  have Z4076 := (m.poolC true [13, 35] [4] 0 1 (by decide))
  have Z4082 := (m.poolC true [13, 41] [2] 1 0 (by decide))
  have Z4086 := (m.poolC true [13, 42] [2] 1 0 (by decide))
  have Z4088 := (m.poolC true [13, 42] [4] 0 1 (by decide))
  have Z4091 := (m.poolC true [13, 44] [4] 0 0 (by decide))
  have Z4111 := (m.poolC true [13, 55] [4] 0 0 (by decide))
  have Z4113 := (m.poolC true [13, 59] [2] 0 0 (by decide))
  have Z4114 := (m.poolC true [13, 59] [2] 1 0 (by decide))
  have Z4116 := (m.poolC true [13, 59] [4] 0 1 (by decide))
  have Z4204 := (m.poolC true [21, 31] [4] 0 1 (by decide))
  have Z4208 := (m.poolC true [21, 35] [4] 0 1 (by decide))
  have Z4243 := (m.poolC true [21, 55] [4] 0 0 (by decide))
  have Z4244 := (m.poolC true [21, 55] [4] 0 1 (by decide))
  have Z4247 := (m.poolC true [21, 59] [4] 0 0 (by decide))
  have Z4248 := (m.poolC true [21, 59] [4] 0 1 (by decide))
  have Z4255 := (m.poolC true [25, 26] [4] 0 0 (by decide))
  have Z4262 := (m.poolC true [25, 31] [2] 1 0 (by decide))
  have Z4263 := (m.poolC true [25, 31] [4] 0 0 (by decide))
  have Z4264 := (m.poolC true [25, 31] [4] 0 1 (by decide))
  have Z4283 := (m.poolC true [25, 44] [4] 0 0 (by decide))
  have Z4303 := (m.poolC true [25, 55] [4] 0 0 (by decide))
  have Z4306 := (m.poolC true [25, 59] [2] 1 0 (by decide))
  have Z4307 := (m.poolC true [25, 59] [4] 0 0 (by decide))
  have Z4308 := (m.poolC true [25, 59] [4] 0 1 (by decide))
  have Z4318 := (m.poolC true [26, 31] [2] 1 0 (by decide))
  have Z4339 := (m.poolC true [26, 44] [4] 0 0 (by decide))
  have Z4358 := (m.poolC true [26, 55] [2] 1 0 (by decide))
  have Z4359 := (m.poolC true [26, 55] [4] 0 0 (by decide))
  have Z4362 := (m.poolC true [26, 59] [2] 1 0 (by decide))
  have Z4364 := (m.poolC true [26, 59] [4] 0 1 (by decide))
  have Z4376 := (m.poolC true [28, 35] [4] 0 1 (by decide))
  have Z4380 := (m.poolC true [28, 37] [4] 0 1 (by decide))
  have Z4388 := (m.poolC true [28, 42] [4] 0 1 (by decide))
  have Z4392 := (m.poolC true [28, 44] [4] 0 1 (by decide))
  have Z4408 := (m.poolC true [28, 52] [4] 0 1 (by decide))
  have Z4411 := (m.poolC true [28, 55] [4] 0 0 (by decide))
  have Z4415 := (m.poolC true [28, 59] [4] 0 0 (by decide))
  have Z4416 := (m.poolC true [28, 59] [4] 0 1 (by decide))
  have Z4422 := (m.poolC true [31, 35] [2] 1 0 (by decide))
  have Z4424 := (m.poolC true [31, 35] [4] 0 1 (by decide))
  have Z4431 := (m.poolC true [31, 41] [4] 0 0 (by decide))
  have Z4439 := (m.poolC true [31, 44] [4] 0 0 (by decide))
  have Z4459 := (m.poolC true [31, 55] [4] 0 0 (by decide))
  have Z4460 := (m.poolC true [31, 55] [4] 0 1 (by decide))
  have Z4462 := (m.poolC true [31, 59] [2] 1 0 (by decide))
  have Z4463 := (m.poolC true [31, 59] [4] 0 0 (by decide))
  have Z4464 := (m.poolC true [31, 59] [4] 0 1 (by decide))
  have Z4472 := (m.poolC true [35, 37] [4] 0 1 (by decide))
  have Z4480 := (m.poolC true [35, 42] [4] 0 1 (by decide))
  have Z4484 := (m.poolC true [35, 44] [4] 0 1 (by decide))
  have Z4500 := (m.poolC true [35, 52] [4] 0 1 (by decide))
  have Z4502 := (m.poolC true [35, 55] [2] 1 0 (by decide))
  have Z4504 := (m.poolC true [35, 55] [4] 0 1 (by decide))
  have Z4506 := (m.poolC true [35, 59] [2] 1 0 (by decide))
  have Z4507 := (m.poolC true [35, 59] [4] 0 0 (by decide))
  have Z4508 := (m.poolC true [35, 59] [4] 0 1 (by decide))
  have Z4547 := (m.poolC true [37, 59] [4] 0 0 (by decide))
  have Z4559 := (m.poolC true [41, 44] [4] 0 0 (by decide))
  have Z4579 := (m.poolC true [41, 55] [4] 0 0 (by decide))
  have Z4580 := (m.poolC true [41, 55] [4] 0 1 (by decide))
  have Z4583 := (m.poolC true [41, 59] [4] 0 0 (by decide))
  have Z4610 := (m.poolC true [42, 55] [2] 1 0 (by decide))
  have Z4612 := (m.poolC true [42, 55] [4] 0 1 (by decide))
  have Z4616 := (m.poolC true [42, 59] [4] 0 1 (by decide))
  have Z4639 := (m.poolC true [44, 55] [4] 0 0 (by decide))
  have Z4643 := (m.poolC true [44, 59] [4] 0 0 (by decide))
  have Z4644 := (m.poolC true [44, 59] [4] 0 1 (by decide))
  have Z4683 := (m.poolC true [49, 55] [4] 0 0 (by decide))
  have Z4684 := (m.poolC true [49, 55] [4] 0 1 (by decide))
  have Z4687 := (m.poolC true [49, 59] [4] 0 0 (by decide))
  have Z4688 := (m.poolC true [49, 59] [4] 0 1 (by decide))
  have Z4715 := (m.poolC true [52, 59] [4] 0 0 (by decide))
  have Z4716 := (m.poolC true [52, 59] [4] 0 1 (by decide))
  have Z4721 := (m.poolC true [55, 59] [2] 0 0 (by decide))
  have Z4723 := (m.poolC true [55, 59] [4] 0 0 (by decide))
  have Z4724 := (m.poolC true [55, 59] [4] 0 1 (by decide))
  have Z4934 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [13, 25, 44] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [13, 26, 42] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [13, 26, 52] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [13, 31, 42] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [13, 31, 49] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [13, 35, 42] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [13, 42, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [13, 42, 59] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [13, 44, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [13, 44, 59] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [13, 49, 55] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [13, 49, 59] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [13, 52, 55] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [13, 52, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [21, 31, 42] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [21, 31, 44] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [21, 31, 49] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [21, 31, 52] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [21, 35, 42] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [21, 41, 42] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [21, 42, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [21, 44, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [21, 49, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [21, 49, 59] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [21, 52, 55] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [21, 52, 59] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [25, 26, 42] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [25, 26, 49] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [25, 26, 52] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [25, 31, 42] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [25, 31, 44] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [25, 31, 49] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [25, 31, 52] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5354 := (m.poolC true [25, 35, 42] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [25, 41, 42] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [25, 42, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [25, 42, 59] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [25, 44, 55] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [25, 44, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [25, 49, 55] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [25, 49, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [25, 52, 55] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [25, 52, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [26, 28, 52] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [26, 31, 44] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [26, 31, 52] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [26, 35, 42] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [26, 35, 52] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [26, 41, 52] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [26, 42, 52] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [26, 42, 55] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [26, 42, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [26, 44, 52] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [26, 44, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [26, 44, 59] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [26, 49, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [26, 49, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [26, 52, 55] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [26, 52, 59] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5512 := (m.poolC true [28, 31, 42] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [28, 31, 49] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5523 := (m.poolC true [28, 35, 42] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [28, 35, 44] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [28, 35, 49] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [28, 35, 52] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [28, 42, 55] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [28, 42, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [28, 44, 59] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [28, 49, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [28, 49, 59] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [28, 52, 55] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [28, 52, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [31, 35, 42] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [31, 35, 44] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [31, 35, 49] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [31, 35, 52] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [31, 37, 42] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [31, 37, 44] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [31, 37, 49] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [31, 41, 42] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [31, 41, 44] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [31, 41, 49] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [31, 41, 52] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [31, 42, 44] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [31, 42, 49] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [31, 42, 52] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [31, 42, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [31, 42, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [31, 44, 49] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [31, 44, 52] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [31, 44, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [31, 44, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [31, 49, 52] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [31, 49, 55] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [31, 49, 59] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [31, 52, 55] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [31, 52, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [35, 41, 42] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [35, 42, 44] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [35, 42, 52] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [35, 42, 55] [] 0 0 (by decide))
  have Z5678 := (m.poolC true [35, 42, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [35, 44, 55] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [35, 44, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [35, 49, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [35, 49, 59] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [35, 52, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [35, 52, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [37, 42, 55] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [37, 42, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [37, 44, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [37, 49, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [37, 49, 59] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [37, 52, 55] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [37, 52, 59] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [41, 42, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [41, 42, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [41, 44, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [41, 44, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [41, 49, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [41, 52, 55] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [41, 52, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [42, 44, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [42, 44, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [42, 49, 55] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [42, 49, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [42, 52, 55] [] 0 0 (by decide))
  have Z5812 := (m.poolC true [42, 52, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [42, 55, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [44, 49, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [44, 49, 59] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [44, 52, 55] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [44, 52, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [44, 55, 59] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [49, 52, 55] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [49, 52, 59] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [49, 55, 59] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [52, 55, 59] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [57] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 9] [57] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 17] [57] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [57] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 23] [57] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 33] [57] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 34] [57] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 51] [57] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 23] [57] 1 0 (by decide))
  have Z6206 := (m.poolC false [10, 34] [57] 1 0 (by decide))
  have Z6266 := (m.poolC false [12, 34] [57] 1 0 (by decide))
  have Z6322 := (m.poolC false [15, 34] [57] 1 0 (by decide))
  have Z6358 := (m.poolC false [17, 23] [57] 1 0 (by decide))
  have Z6386 := (m.poolC false [17, 43] [57] 1 0 (by decide))
  have Z6406 := (m.poolC false [18, 23] [57] 1 0 (by decide))
  have Z6422 := (m.poolC false [18, 34] [57] 1 0 (by decide))
  have Z6442 := (m.poolC false [18, 51] [57] 1 0 (by decide))
  have Z6502 := (m.poolC false [23, 33] [57] 1 0 (by decide))
  have Z6526 := (m.poolC false [23, 51] [57] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 51] [57] 1 0 (by decide))
  have Z6602 := (m.poolC false [33, 34] [57] 1 0 (by decide))
  have Z6622 := (m.poolC false [33, 51] [57] 1 0 (by decide))
  have Z6646 := (m.poolC false [34, 51] [57] 1 0 (by decide))
  have Z6666 := (m.poolC false [36, 51] [57] 1 0 (by decide))
  have Z6694 := (m.poolC false [43, 51] [57] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 12] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6720 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 34] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 36] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 9, 12] [] 0 0 (by decide))
  have Z6733 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 9, 17] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6737 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 9, 27] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 9, 33] [] 0 0 (by decide))
  have Z6741 := (m.poolC false [3, 9, 34] [] 0 0 (by decide))
  have Z6746 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 10, 17] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 10, 18] [] 0 0 (by decide))
  have Z6753 := (m.poolC false [3, 10, 23] [] 0 0 (by decide))
  have Z6754 := (m.poolC false [3, 10, 27] [] 0 0 (by decide))
  have Z6756 := (m.poolC false [3, 10, 33] [] 0 0 (by decide))
  have Z6757 := (m.poolC false [3, 10, 34] [] 0 0 (by decide))
  have Z6762 := (m.poolC false [3, 10, 51] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 12, 15] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 12, 34] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 12, 36] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 15, 34] [] 0 0 (by decide))
  have Z6791 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 17, 43] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6807 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 18, 36] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 43] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6832 := (m.poolC false [3, 23, 34] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 23, 36] [] 0 0 (by decide))
  have Z6835 := (m.poolC false [3, 23, 43] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 34] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 36] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 30, 34] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 33, 43] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 34, 43] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 34, 51] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 43, 51] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6894 := (m.poolC false [5, 9, 34] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 9, 43] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 10, 51] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 12, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 12, 18] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 12, 20] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 12, 27] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 12, 34] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 12, 43] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 15, 34] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 15, 43] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6985 := (m.poolC false [5, 23, 34] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 34] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 36] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 36, 43] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 43, 51] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [9, 10, 51] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [9, 12, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [9, 12, 18] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [9, 12, 27] [] 0 0 (by decide))
  have Z7061 := (m.poolC false [9, 12, 34] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [9, 12, 43] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [9, 12, 51] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7075 := (m.poolC false [9, 15, 34] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [9, 15, 43] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7088 := (m.poolC false [9, 17, 34] [] 0 0 (by decide))
  have Z7100 := (m.poolC false [9, 18, 34] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7121 := (m.poolC false [9, 23, 34] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [9, 27, 34] [] 0 0 (by decide))
  have Z7131 := (m.poolC false [9, 27, 36] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [9, 27, 51] [] 0 0 (by decide))
  have Z7145 := (m.poolC false [9, 33, 34] [] 0 0 (by decide))
  have Z7150 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7154 := (m.poolC false [9, 34, 43] [] 0 0 (by decide))
  have Z7156 := (m.poolC false [9, 34, 51] [] 0 0 (by decide))
  have Z7168 := (m.poolC false [9, 43, 51] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [10, 15, 34] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [10, 15, 51] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [10, 17, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [10, 18, 30] [] 0 0 (by decide))
  have Z7220 := (m.poolC false [10, 18, 34] [] 0 0 (by decide))
  have Z7241 := (m.poolC false [10, 23, 34] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [10, 23, 51] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [10, 27, 33] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [10, 27, 34] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [10, 27, 51] [] 0 0 (by decide))
  have Z7265 := (m.poolC false [10, 33, 34] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [10, 43, 51] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [12, 15, 17] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [12, 15, 18] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [12, 15, 27] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [12, 15, 34] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [12, 15, 36] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [12, 15, 43] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [12, 17, 51] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [12, 18, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [12, 18, 34] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [12, 20, 23] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [12, 20, 51] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [12, 23, 34] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [12, 27, 34] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [12, 27, 36] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [12, 27, 51] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [12, 33, 34] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [12, 36, 51] [] 0 0 (by decide))
  have Z7404 := (m.poolC false [15, 17, 34] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7416 := (m.poolC false [15, 18, 34] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [15, 20, 34] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [15, 23, 34] [] 0 0 (by decide))
  have Z7446 := (m.poolC false [15, 27, 34] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [15, 30, 34] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7461 := (m.poolC false [15, 33, 34] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7472 := (m.poolC false [15, 34, 51] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [15, 36, 51] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [15, 43, 51] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [17, 18, 34] [] 0 0 (by decide))
  have Z7497 := (m.poolC false [17, 18, 43] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 23, 34] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [17, 23, 36] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 23, 43] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 27, 34] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [17, 30, 34] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 33, 43] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [17, 34, 43] [] 0 0 (by decide))
  have Z7550 := (m.poolC false [17, 34, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [18, 23, 34] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [18, 23, 43] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 27, 34] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [18, 30, 34] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [18, 30, 36] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7616 := (m.poolC false [18, 34, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7636 := (m.poolC false [20, 23, 34] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [20, 23, 36] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [23, 27, 36] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [23, 33, 34] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [23, 33, 36] [] 0 0 (by decide))
  have Z7714 := (m.poolC false [23, 34, 43] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [23, 34, 51] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [23, 36, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 30, 51] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [27, 33, 34] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 33, 51] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 34, 43] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [27, 34, 51] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 36, 51] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 43, 51] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [30, 33, 34] [] 0 0 (by decide))
  have Z7780 := (m.poolC false [30, 34, 51] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [30, 43, 51] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [33, 34, 43] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [33, 34, 51] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [33, 43, 51] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [34, 43, 51] [] 0 0 (by decide))
  intro h20 h40 h64 h76 h80 h84 h95 h100 h104 h112 h115 h118 h127
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u40 := posOk (f:=f) (i:=40) ((cell (p:=z) (x:=39) (s:=0) (by decide) (by decide)).mpr h40)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u12 := (R u76 Z546 76)
  have u48 := (R u112 Z2454 112)
  have u51 := (R u115 Z2613 115)
  have u57 := Z2931
  have u121 := Z2932
  have u123 := (R u127 (R u121 (R u115 Z3055 115) 121) 127)
  have u62 := Z3177
  have u126 := Z3178
  have u61 := (R u64 (R u62 Z3179 62) 64)
  have u58 := (R u64 (R u62 Z3184 62) 64)
  have u54 := (R u64 (R u62 Z3185 62) 64)
  have u46 := (R u64 (R u62 Z3186 62) 64)
  have u30 := (R u64 (R u62 Z3187 62) 64)
  have u128 := (R u64 Z3264 64)
  have u125 := (R u127 (R u126 (R u121 Z3151 121) 126) 127)
  have u119 := (R (R u127 (R (R (R Z3259 u95 95) u123 123) u125 125) 127) u128 128)
  have u111 := (R (R u127 (R (R (R Z3260 u95 95) u123 123) u125 125) 127) u128 128)
  have u103 := (R u119 (R u111 (R u71 Z2023 71) 111) 119)
  have u47 := (R u111 Z2401 111)
  have u109 := (R u127 (R u112 (R u111 Z2430 111) 112) 127)
  have u107 := (R u127 (R u112 (R u111 Z2433 111) 112) 127)
  have u79 := (R u127 (R u112 (R u111 Z2437 111) 112) 127)
  have u55 := (R u119 Z2825 119)
  have u120 := (R u127 (R u119 (R u115 Z2856 115) 119) 127)
  have u117 := (R u127 (R u119 (R u115 Z2862 115) 119) 127)
  have u87 := (R u127 (R u119 (R u115 Z2869 115) 119) 127)
  have good : Claims4 f s16833 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),Z6386,(R u1 Z12 1),(R u1 Z12 1)⟩,(R u7 Z1146 7),(R u119 (R u115 Z2652 115) 119),Z4935⟩,⟨⟨Z285,Z6818,Z285,Z285⟩,Z1424,Z3353,(R Z5308 u117 117)⟩,⟨⟨(R u76 Z581 76),(R Z7072 u80 80),(R u76 Z581 76),(R u76 Z581 76)⟩,Z1744,Z3707,Z5497⟩,⟨⟨Z910,Z7499,Z910,Z910⟩,(R (R Z2157 u46 46) u58 58),Z4247,(R Z5650 u120 120)⟩⟩,⟨⟨⟨(R u65 Z31 65),Z6718,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u121 Z1265 121),(R (R (R Z2718 u84 84) u100 100) u120 120),(R Z4988 u120 120)⟩,⟨⟨Z334,Z6857,Z334,Z334⟩,(R Z1498 u125 125),Z3427,Z5346⟩,⟨⟨(R Z650 u109 109),Z7168,(R Z650 u109 109),(R Z650 u109 109)⟩,(R u40 Z1819 40),Z3763,(R Z5530 u100 100)⟩,⟨⟨(R u20 Z978 20),Z7567,(R u20 Z978 20),(R u20 Z978 20)⟩,Z2242,Z4364,(R (R Z5705 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z6746,(R u65 Z68 65),(R u65 Z68 65)⟩,Z1315,(R u121 Z2953 121),(R Z5052 u117 117)⟩,⟨⟨(R u65 Z421 65),Z6925,(R u65 Z421 65),(R u65 Z421 65)⟩,Z1574,Z3521,(R Z5395 u109 109)⟩,⟨⟨(R Z704 u80 80),(R Z7300 u80 80),(R Z704 u80 80),(R Z704 u80 80)⟩,(R (R (R Z1921 u103 103) u109 109) u117 117),Z3835,(R (R Z5589 u100 100) u107 107)⟩,⟨⟨Z1041,Z7641,Z1041,Z1041⟩,(R u126 Z2391 126),Z4463,(R (R Z5783 u117 117) u120 120)⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R Z6786 u80 80),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,(R Z1391 u123 123),Z3117,(R Z5244 u120 120)⟩,⟨⟨(R u76 Z469 76),Z6990,(R u76 Z469 76),(R u76 Z469 76)⟩,(R u65 Z1695 65),Z3595,(R (R Z5445 u100 100) u107 107)⟩,⟨⟨(R u65 Z851 65),(R Z7416 u80 80),(R u65 Z851 65),(R u65 Z851 65)⟩,(R u40 (R u7 Z1981 7) 40),Z3923,(R Z5614 u120 120)⟩,⟨⟨(R (R Z1102 u30 30) u54 54),(R Z7769 u95 95),(R (R Z1102 u30 30) u54 54),(R (R Z1102 u30 30) u54 54)⟩,(R (R Z2581 u54 54) u58 58),(R (R Z4610 u107 107) u120 120),(R Z5858 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z6502,(R u65 Z19 65),(R u65 Z19 65)⟩,(R u20 Z1195 20),Z2666,(R Z4949 u120 120)⟩,⟨⟨Z290,Z6832,Z290,Z290⟩,(R u76 Z1432 76),Z3376,Z5321⟩,⟨⟨(R u76 Z588 76),Z7088,(R u76 Z588 76),(R u76 Z588 76)⟩,Z1757,Z3713,(R Z5509 u100 100)⟩,⟨⟨(R Z914 u84 84),Z7515,(R Z914 u84 84),(R Z914 u84 84)⟩,Z2164,Z4263,(R (R Z5669 u100 100) u120 120)⟩⟩,⟨⟨⟨Z35,Z6723,Z35,Z35⟩,(R u121 Z1274 121),(R (R Z2744 u54 54) u61 61),(R (R Z4999 u100 100) u120 120)⟩,⟨⟨(R u7 Z339 7),Z6867,(R u7 Z339 7),(R u7 Z339 7)⟩,(R u126 Z1535 126),Z3452,(R Z5353 u100 100)⟩,⟨⟨Z654,(R Z7218 u95 95),Z654,Z654⟩,Z1828,Z3780,(R Z5548 u120 120)⟩,⟨⟨(R u20 Z983 20),Z7584,(R u20 Z983 20),(R u20 Z983 20)⟩,Z2256,(R Z4392 u109 109),(R Z5723 u107 107)⟩⟩,⟨⟨⟨Z88,Z6754,Z88,Z88⟩,Z1336,(R (R (R u121 Z2964 121) u123 123) u125 125),Z5206⟩,⟨⟨(R u65 Z428 65),(R Z6936 u80 80),(R u65 Z428 65),(R u65 Z428 65)⟩,(R u64 Z1616 64),Z3530,(R Z5413 u117 117)⟩,⟨⟨(R Z779 u12 12),(R Z7323 u95 95),(R Z779 u12 12),(R Z779 u12 12)⟩,(R u40 Z1925 40),Z3854,(R (R Z5595 u100 100) u120 120)⟩,⟨⟨(R (R Z1072 u87 87) u117 117),Z7705,(R (R Z1072 u87 87) u117 117),(R (R Z1072 u87 87) u117 117)⟩,(R (R u112 (R (R Z2506 u80 80) u104 104) 112) u128 128),(R (R Z4484 u100 100) u109 109),(R (R Z5794 u107 107) u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z206 1) 7),Z6795,(R u7 (R u1 Z206 1) 7),(R u7 (R u1 Z206 1) 7)⟩,Z1395,(R u126 Z3205 126),(R (R Z5255 u100 100) u120 120)⟩,⟨⟨(R u76 Z479 76),Z7014,(R u76 Z479 76),(R u76 Z479 76)⟩,(R u65 Z1703 65),Z3620,(R Z5461 u120 120)⟩,⟨⟨Z864,(R Z7451 u80 80),Z864,Z864⟩,(R (R u40 Z2052 40) u48 48),Z4082,(R (R Z5621 u107 107) u117 117)⟩,⟨⟨Z1110,Z7801,Z1110,Z1110⟩,(R (R Z2586 u54 54) u58 58),(R Z4643 u109 109),Z5958⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z6622,(R u65 Z23 65),(R u65 Z23 65)⟩,(R (R Z1229 u84 84) u87 87),Z2680,(R Z4962 u117 117)⟩,⟨⟨Z296,(R Z6839 u95 95),Z296,Z296⟩,Z1447,Z3384,Z5327⟩,⟨⟨(R (R u76 Z595 76) u80 80),Z7126,(R (R u76 Z595 76) u80 80),(R (R u76 Z595 76) u80 80)⟩,(R Z1761 u100 100),Z3722,(R Z5518 u120 120)⟩,⟨⟨(R u115 Z958 115),Z7524,(R u115 Z958 115),(R u115 Z958 115)⟩,Z2180,Z4306,(R (R (R Z5677 u100 100) u107 107) u120 120)⟩⟩,⟨⟨⟨(R u1 Z40 1),Z6732,(R u1 Z40 1),(R u1 Z40 1)⟩,(R u121 Z1280 121),(R u57 Z2940 57),Z5019⟩,⟨⟨(R u40 (R u7 Z344 7) 40),Z6891,(R u40 (R u7 Z344 7) 40),(R u40 (R u7 Z344 7) 40)⟩,(R u126 Z1542 126),Z3458,(R Z5370 u120 120)⟩,⟨⟨(R (R Z676 u30 30) u46 46),Z7249,(R (R Z676 u30 30) u46 46),(R (R Z676 u30 30) u46 46)⟩,Z1834,Z3803,(R Z5564 u109 109)⟩,⟨⟨(R u20 Z988 20),(R Z7598 u95 95),(R u20 Z988 20),(R u20 Z988 20)⟩,(R u112 (R u76 Z2287 76) 112),Z4416,(R (R Z5747 u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z6764 u80 80),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1340,(R u126 (R u121 Z2998 121) 126),(R Z5232 u120 120)⟩,⟨⟨Z446,Z6957,Z446,Z446⟩,(R (R (R Z1656 u80 80) u95 95) u128 128),Z3564,Z5429⟩,⟨⟨(R (R Z784 u12 12) u48 48),Z7346,(R (R Z784 u12 12) u48 48),(R (R Z784 u12 12) u48 48)⟩,Z1955,Z3861,(R Z5600 u109 109)⟩,⟨⟨Z1076,Z7721,Z1076,Z1076⟩,(R u121 Z2541 121),(R Z4506 u100 100),(R (R Z5812 u107 107) u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z232 65) 71),Z6807,(R u71 (R u65 Z232 65) 71),(R u71 (R u65 Z232 65) 71)⟩,Z1401,(R u64 (R u62 Z3275 62) 64),(R Z5268 u107 107)⟩,⟨⟨Z486,Z7054,Z486,Z486⟩,Z1714,Z3645,Z5471⟩,⟨⟨(R u20 Z879 20),(R Z7466 u80 80),(R u20 Z879 20),(R u20 Z879 20)⟩,(R u57 Z2086 57),(R Z4111 u120 120),(R (R Z5628 u109 109) u117 117)⟩,⟨(R Z1124 u118 118),(R Z2607 u118 118),Z4687,Z5998⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z6713,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1235,(R u20 Z2684 20),Z4977⟩,⟨⟨(R u7 Z317 7),Z6846,(R u7 Z317 7),(R u7 Z317 7)⟩,Z1490,Z3415,Z5341⟩,⟨⟨Z609,Z7145,Z609,Z609⟩,Z1770,Z3738,(R (R Z5524 u100 100) u109 109)⟩,⟨⟨(R u20 Z973 20),Z7542,(R u20 Z973 20),(R u20 Z973 20)⟩,Z2188,(R Z4339 u109 109),(R (R Z5695 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z63 65),Z6737,(R u65 Z63 65),(R u65 Z63 65)⟩,(R (R Z1311 u30 30) u58 58),(R u57 Z2947 57),(R Z5034 u109 109)⟩,⟨⟨(R u1 Z389 1),Z6918,(R u1 Z389 1),(R u1 Z389 1)⟩,Z1547,Z3472,Z5380⟩,⟨⟨(R Z699 u80 80),Z7288,(R Z699 u80 80),(R Z699 u80 80)⟩,Z1871,Z3809,(R Z5582 u117 117)⟩,⟨⟨(R u20 Z996 20),Z7633,(R u20 Z996 20),(R u20 Z996 20)⟩,(R (R Z2320 u46 46) u61 61),(R Z4439 u109 109),(R Z5759 u107 107)⟩⟩,⟨⟨⟨Z141,(R Z6780 u80 80),Z141,Z141⟩,Z1369,Z3071,(R Z5238 u107 107)⟩,⟨⟨Z460,Z6972,Z460,Z460⟩,(R u1 Z1672 1),Z3570,(R Z5435 u109 109)⟩,⟨⟨(R u65 Z843 65),Z7370,(R u65 Z843 65),(R u65 Z843 65)⟩,(R Z1972 u104 104),Z3866,(R Z5608 u107 107)⟩,⟨⟨Z1088,Z7750,Z1088,Z1088⟩,Z2560,(R Z4559 u109 109),(R (R (R Z5832 u109 109) u117 117) u120 120)⟩⟩,⟨⟨⟨Z267,Z6811,Z267,Z267⟩,(R u20 Z1409 20),Z3319,(R Z5290 u109 109)⟩,⟨⟨(R u76 Z522 76),Z7064,(R u76 Z522 76),(R u76 Z522 76)⟩,Z1729,Z3677,(R (R Z5484 u109 109) u117 117)⟩,⟨⟨Z899,Z7490,Z899,Z899⟩,(R u121 Z2119 121),Z4204,(R Z5640 u120 120)⟩,⟨(R Z1128 u118 118),(R Z2612 u118 118),(R Z4721 u120 120),Z6206⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z6406,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1182,(R u115 Z2655 115),Z4939⟩,⟨⟨Z287,Z6821,Z287,Z287⟩,(R u76 Z1426 76),Z3372,(R Z5310 u120 120)⟩,⟨⟨(R u76 Z582 76),(R Z7075 u80 80),(R u76 Z582 76),(R u76 Z582 76)⟩,Z1746,Z3708,(R (R Z5503 u117 117) u120 120)⟩,⟨⟨(R Z911 u84 84),Z7501,(R Z911 u84 84),(R Z911 u84 84)⟩,(R (R Z2159 u46 46) u58 58),Z4248,(R (R Z5660 u100 100) u120 120)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z6719,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u121 Z1268 121),(R (R (R Z2740 u54 54) u55 55) u61 61),Z4989⟩,⟨⟨(R u7 Z335 7),Z6859,(R u7 Z335 7),(R u7 Z335 7)⟩,(R (R Z1499 u95 95) u125 125),Z3428,(R Z5348 u117 117)⟩,⟨⟨(R (R Z651 u79 79) u109 109),(R Z7195 u80 80),(R (R Z651 u79 79) u109 109),(R (R Z651 u79 79) u109 109)⟩,(R u40 Z1823 40),Z3775,Z5532⟩,⟨⟨(R u20 Z979 20),(R Z7569 u95 95),(R u20 Z979 20),(R u20 Z979 20)⟩,Z2244,(R Z4376 u100 100),(R Z5714 u120 120)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z6750,(R u65 Z69 65),(R u65 Z69 65)⟩,Z1325,(R u121 Z2961 121),(R Z5054 u120 120)⟩,⟨⟨(R u65 Z422 65),Z6928,(R u65 Z422 65),(R u65 Z422 65)⟩,Z1606,Z3524,(R Z5405 u120 120)⟩,⟨⟨(R u7 Z710 7),(R Z7301 u80 80),(R u7 Z710 7),(R u7 Z710 7)⟩,(R (R Z1922 u109 109) u117 117),Z3837,(R (R Z5590 u100 100) u109 109)⟩,⟨⟨Z1044,Z7650,Z1044,Z1044⟩,(R u126 Z2393 126),Z4464,(R Z5784 u117 117)⟩⟩,⟨⟨⟨Z194,(R Z6791 u80 80),Z194,Z194⟩,(R (R Z1392 u95 95) u123 123),(R (R Z3118 u123 123) u128 128),Z5245⟩,⟨⟨(R u76 Z470 76),Z6994,(R u76 Z470 76),(R u76 Z470 76)⟩,(R u65 Z1698 65),Z3596,(R (R Z5450 u100 100) u117 117)⟩,⟨⟨(R u65 Z853 65),(R Z7427 u80 80),(R u65 Z853 65),(R u65 Z853 65)⟩,(R u40 (R u7 Z1984 7) 40),Z3931,Z5615⟩,⟨⟨Z1103,(R Z7780 u95 95),Z1103,Z1103⟩,(R (R Z2582 u54 54) u58 58),(R (R Z4612 u107 107) u120 120),(R Z5860 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z6526,(R u65 Z20 65),(R u65 Z20 65)⟩,Z1197,Z2677,Z4950⟩,⟨⟨Z293,Z6833,Z293,Z293⟩,(R u76 Z1436 76),Z3378,(R Z5323 u117 117)⟩,⟨⟨(R u76 Z592 76),Z7100,(R u76 Z592 76),(R u76 Z592 76)⟩,Z1758,Z3715,Z5511⟩,⟨⟨Z915,Z7516,Z915,Z915⟩,Z2166,Z4264,(R Z5670 u100 100)⟩⟩,⟨⟨⟨(R u1 Z36 1),Z6724,(R u1 Z36 1),(R u1 Z36 1)⟩,(R u121 Z1276 121),(R u64 (R u40 Z2895 40) 64),(R Z5000 u100 100)⟩,⟨⟨(R u40 (R u7 Z341 7) 40),Z6879,(R u40 (R u7 Z341 7) 40),(R u40 (R u7 Z341 7) 40)⟩,(R u126 Z1536 126),Z3454,(R (R Z5354 u100 100) u107 107)⟩,⟨⟨Z657,Z7220,Z657,Z657⟩,(R u40 Z1829 40),Z3782,Z5549⟩,⟨⟨(R u20 Z984 20),Z7586,(R u20 Z984 20),(R u20 Z984 20)⟩,(R u112 Z2280 112),(R Z4408 u117 117),(R Z5730 u109 109)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z6756,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1337,(R u126 (R u121 Z2992 121) 126),Z5209⟩,⟨⟨(R u65 Z430 65),(R Z6939 u80 80),(R u65 Z430 65),(R u65 Z430 65)⟩,Z1623,Z3531,(R Z5415 u120 120)⟩,⟨⟨(R (R Z780 u12 12) u48 48),Z7325,(R (R Z780 u12 12) u48 48),(R (R Z780 u12 12) u48 48)⟩,(R u40 Z1928 40),Z3858,(R Z5596 u100 100)⟩,⟨⟨(R (R Z1073 u87 87) u117 117),Z7706,(R (R Z1073 u87 87) u117 117),(R (R Z1073 u87 87) u117 117)⟩,Z2507,(R (R Z4500 u100 100) u117 117),(R (R Z5804 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z207 1) 7),Z6796,(R u7 (R u1 Z207 1) 7),(R u7 (R u1 Z207 1) 7)⟩,(R u20 Z1396 20),(R u126 Z3206 126),(R Z5256 u100 100)⟩,⟨⟨(R u76 Z480 76),Z7023,(R u76 Z480 76),(R u76 Z480 76)⟩,(R u65 Z1704 65),Z3635,Z5462⟩,⟨⟨(R u20 Z868 20),(R (R Z7454 u80 80) u95 95),(R u20 Z868 20),(R u20 Z868 20)⟩,(R (R u40 Z2054 40) u48 48),(R Z4086 u107 107),(R (R Z5622 u107 107) u120 120)⟩,⟨⟨Z1114,Z7813,Z1114,Z1114⟩,Z2589,(R Z4644 u109 109),Z5974⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z6646,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R (R Z1230 u84 84) u87 87) u120 120),(R u20 Z2681 20),(R Z4963 u120 120)⟩,⟨⟨Z297,Z6840,Z297,Z297⟩,(R (R Z1469 u30 30) u61 61),Z3385,(R Z5337 u120 120)⟩,⟨⟨(R (R u76 Z597 76) u80 80),Z7130,(R (R u76 Z597 76) u80 80),(R (R u76 Z597 76) u80 80)⟩,(R Z1762 u100 100),Z3733,Z5519⟩,⟨⟨(R (R Z964 u84 84) u87 87),Z7529,(R (R Z964 u84 84) u87 87),(R (R Z964 u84 84) u87 87)⟩,Z2183,Z4307,(R (R Z5678 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z6733 u80 80),(R u1 Z42 1),(R u1 Z42 1)⟩,Z1282,(R u57 Z2941 57),(R (R Z5026 u107 107) u120 120)⟩,⟨⟨(R u71 Z361 71),Z6894,(R u71 Z361 71),(R u71 Z361 71)⟩,(R u126 Z1544 126),Z3469,Z5371⟩,⟨⟨(R (R Z677 u30 30) u46 46),Z7250,(R (R Z677 u30 30) u46 46),(R (R Z677 u30 30) u46 46)⟩,(R u40 Z1835 40),Z3805,(R Z5574 u120 120)⟩,⟨⟨(R u20 Z989 20),(R Z7599 u95 95),(R u20 Z989 20),(R u20 Z989 20)⟩,(R (R (R Z2316 u46 46) u47 47) u61 61),(R Z4422 u100 100),(R Z5748 u117 117)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z6772,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1341,(R u57 Z3021 57),Z5233⟩,⟨⟨Z450,(R Z6962 u95 95),Z450,Z450⟩,(R (R (R Z1657 u80 80) u95 95) u128 128),Z3566,(R Z5431 u100 100)⟩,⟨⟨(R u1 Z817 1),Z7355,(R u1 Z817 1),(R u1 Z817 1)⟩,Z1957,Z3862,Z5602⟩,⟨⟨Z1077,(R Z7739 u95 95),Z1077,Z1077⟩,(R u121 Z2542 121),(R Z4507 u100 100),(R (R Z5814 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z233 65) 71),Z6808,(R u71 (R u65 Z233 65) 71),(R u71 (R u65 Z233 65) 71)⟩,(R u20 Z1403 20),(R u64 (R u62 Z3277 62) 64),(R Z5274 u120 120)⟩,⟨⟨Z491,Z7055,Z491,Z491⟩,Z1723,Z3647,(R (R Z5477 u107 107) u117 117)⟩,⟨⟨Z882,(R Z7472 u80 80),Z882,Z882⟩,(R u57 Z2089 57),Z4113,(R (R Z5629 u109 109) u120 120)⟩,⟨(R Z1125 u118 118),(R Z2608 u118 118),Z4688,Z6002⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z6715,(R u65 Z28 65),(R u65 Z28 65)⟩,(R u57 Z1239 57),(R u20 Z2685 20),(R Z4979 u100 100)⟩,⟨⟨(R u71 Z318 71),(R Z6848 u95 95),(R u71 Z318 71),(R u71 Z318 71)⟩,(R (R Z1495 u95 95) u125 125),Z3422,Z5342⟩,⟨⟨Z631,Z7150,Z631,Z631⟩,Z1787,Z3739,(R Z5526 u100 100)⟩,⟨⟨(R u20 Z974 20),Z7544,(R u20 Z974 20),(R u20 Z974 20)⟩,Z2198,(R Z4358 u120 120),(R Z5696 u100 100)⟩⟩,⟨⟨⟨(R u65 Z64 65),Z6738,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1312 u58 58),(R (R (R u57 Z2948 57) u58 58) u61 61),(R Z5044 u120 120)⟩,⟨⟨(R u1 Z392 1),Z6919,(R u1 Z392 1),(R u1 Z392 1)⟩,Z1554,Z3509,(R (R Z5387 u107 107) u120 120)⟩,⟨⟨(R Z700 u80 80),(R Z7293 u80 80),(R Z700 u80 80),(R Z700 u80 80)⟩,Z1873,Z3823,(R Z5584 u120 120)⟩,⟨⟨Z1023,(R Z7634 u95 95),Z1023,Z1023⟩,(R u126 (R u112 Z2386 112) 126),(R Z4459 u120 120),(R (R Z5765 u109 109) u120 120)⟩⟩,⟨⟨⟨(R u20 Z160 20),(R Z6782 u80 80),(R u20 Z160 20),(R u20 Z160 20)⟩,Z1381,(R u64 Z3088 64),(R Z5239 u109 109)⟩,⟨⟨(R Z461 u12 12),Z6976,(R Z461 u12 12),(R Z461 u12 12)⟩,(R u65 Z1689 65),Z3589,(R Z5439 u117 117)⟩,⟨⟨(R u65 Z845 65),Z7386,(R u65 Z845 65),(R u65 Z845 65)⟩,(R (R Z1974 u104 104) u118 118),Z3868,(R Z5609 u109 109)⟩,⟨⟨(R (R Z1098 u30 30) u54 54),Z7752,(R (R Z1098 u30 30) u54 54),(R (R Z1098 u30 30) u54 54)⟩,Z2563,(R Z4579 u120 120),(R (R Z5833 u109 109) u117 117)⟩⟩,⟨⟨⟨Z268,Z6812,Z268,Z268⟩,(R u20 Z1412 20),Z3321,(R Z5300 u120 120)⟩,⟨⟨(R (R Z545 u79 79) u107 107),Z7066,(R (R Z545 u79 79) u107 107),(R (R Z545 u79 79) u107 107)⟩,Z1734,Z3689,(R (R Z5485 u109 109) u120 120)⟩,⟨⟨Z907,Z7491,Z907,Z907⟩,(R (R Z2131 u107 107) u109 109),(R Z4208 u100 100),Z5641⟩,⟨(R u7 Z1135 7),(R u119 (R u115 Z2645 115) 119),(R Z4723 u120 120),Z6266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z6422,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u20 Z1187 20),(R u119 (R u115 Z2658 115) 119),Z4942⟩,⟨⟨Z288,Z6829,Z288,Z288⟩,Z1427,Z3373,Z5314⟩,⟨⟨(R u76 Z586 76),(R Z7078 u80 80),(R u76 Z586 76),(R u76 Z586 76)⟩,Z1755,Z3710,(R Z5504 u117 117)⟩,⟨⟨(R Z912 u84 84),Z7510,(R Z912 u84 84),(R Z912 u84 84)⟩,(R (R Z2161 u46 46) u58 58),Z4255,(R Z5661 u100 100)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z6720,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u121 Z1270 121),(R (R (R Z2741 u54 54) u55 55) u61 61),(R Z4992 u100 100)⟩,⟨⟨(R u7 Z336 7),Z6861,(R u7 Z336 7),(R u7 Z336 7)⟩,(R u126 Z1530 126),Z3430,(R Z5349 u120 120)⟩,⟨⟨Z652,(R Z7200 u80 80),Z652,Z652⟩,(R u40 Z1824 40),Z3776,(R Z5539 u120 120)⟩,⟨⟨(R u20 Z980 20),Z7578,(R u20 Z980 20),(R u20 Z980 20)⟩,Z2245,Z4380,Z5715⟩⟩,⟨⟨⟨(R u65 Z70 65),Z6751,(R u65 Z70 65),(R u65 Z70 65)⟩,Z1328,(R u121 Z2962 121),Z5195⟩,⟨⟨(R u65 Z424 65),(R Z6932 u80 80),(R u65 Z424 65),(R u65 Z424 65)⟩,Z1612,Z3527,Z5406⟩,⟨⟨(R u7 Z716 7),(R Z7303 u80 80),(R u7 Z716 7),(R u7 Z716 7)⟩,(R (R (R Z1923 u103 103) u109 109) u117 117),Z3840,(R Z5592 u100 100)⟩,⟨⟨Z1054,Z7691,Z1054,Z1054⟩,(R u126 Z2394 126),(R Z4472 u100 100),(R Z5786 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z195 1) 7),Z6793,(R u7 (R u1 Z195 1) 7),(R u7 (R u1 Z195 1) 7)⟩,(R (R Z1393 u95 95) u123 123),(R (R Z3119 u123 123) u128 128),(R Z5248 u100 100)⟩,⟨⟨Z476,Z6995,Z476,Z476⟩,(R u65 Z1700 65),Z3611,(R (R Z5451 u100 100) u120 120)⟩,⟨⟨(R u65 Z856 65),(R Z7437 u80 80),(R u65 Z856 65),(R u65 Z856 65)⟩,(R u7 Z1990 7),Z4071,(R (R Z5617 u107 107) u109 109)⟩,⟨⟨Z1105,(R Z7792 u95 95),Z1105,Z1105⟩,(R Z2584 u58 58),(R Z4616 u107 107),(R (R Z5869 u117 117) u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z6562,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u20 Z1200 20),Z2678,Z4956⟩,⟨⟨Z294,Z6835,Z294,Z294⟩,(R u76 Z1439 76),Z3380,(R Z5324 u120 120)⟩,⟨⟨(R (R u76 Z593 76) u80 80),Z7107,(R (R u76 Z593 76) u80 80),(R (R u76 Z593 76) u80 80)⟩,(R Z1759 u100 100),Z3718,(R Z5512 u107 107)⟩,⟨⟨(R Z916 u84 84),Z7518,(R Z916 u84 84),(R Z916 u84 84)⟩,Z2171,(R Z4283 u109 109),(R (R (R Z5672 u100 100) u107 107) u109 109)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z6725,(R u1 Z37 1),(R u1 Z37 1)⟩,(R u121 Z1277 121),(R u64 (R u40 Z2898 40) 64),Z5010⟩,⟨⟨(R u7 Z342 7),Z6887,(R u7 Z342 7),(R u7 Z342 7)⟩,(R u126 Z1539 126),Z3455,(R (R Z5360 u100 100) u120 120)⟩,⟨⟨Z663,Z7241,Z663,Z663⟩,(R u40 Z1830 40),Z3783,(R (R Z5556 u107 107) u120 120)⟩,⟨⟨(R u20 Z985 20),Z7590,(R u20 Z985 20),(R u20 Z985 20)⟩,(R u112 (R u76 Z2281 76) 112),(R Z4411 u120 120),(R Z5740 u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z6757,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1338,(R u126 (R u121 Z2996 121) 126),(R Z5219 u120 120)⟩,⟨⟨(R u65 Z431 65),(R Z6942 u80 80),(R u65 Z431 65),(R u65 Z431 65)⟩,Z1643,Z3534,(R Z5427 u117 117)⟩,⟨⟨(R (R Z781 u12 12) u48 48),Z7332,(R (R Z781 u12 12) u48 48),(R (R Z781 u12 12) u48 48)⟩,(R u40 Z1937 40),Z3859,Z5598⟩,⟨⟨(R Z1074 u117 117),Z7714,(R Z1074 u117 117),(R Z1074 u117 117)⟩,(R u57 Z2512 57),(R (R Z4502 u100 100) u120 120),(R Z5805 u107 107)⟩⟩,⟨⟨⟨(R u71 (R u65 Z221 65) 71),Z6802,(R u71 (R u65 Z221 65) 71),(R u71 (R u65 Z221 65) 71)⟩,Z1398,(R u126 Z3209 126),(R Z5265 u120 120)⟩,⟨⟨(R u76 Z481 76),Z7032,(R u76 Z481 76),(R u76 Z481 76)⟩,Z1712,Z3641,(R Z5469 u117 117)⟩,⟨⟨(R u20 Z875 20),(R (R Z7459 u80 80) u95 95),(R u20 Z875 20),(R u20 Z875 20)⟩,(R (R u40 Z2055 40) u48 48),(R Z4088 u107 107),(R Z5623 u107 107)⟩,⟨⟨Z1116,Z7828,Z1116,Z1116⟩,Z2596,(R Z4683 u120 120),Z5978⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z6666,(R u65 Z25 65),(R u65 Z25 65)⟩,(R (R (R Z1231 u84 84) u87 87) u120 120),(R u20 Z2682 20),Z4964⟩,⟨⟨Z298,Z6841,Z298,Z298⟩,(R (R Z1470 u30 30) u61 61),Z3412,Z5338⟩,⟨⟨(R (R u76 Z598 76) u80 80),Z7131,(R (R u76 Z598 76) u80 80),(R (R u76 Z598 76) u80 80)⟩,Z1763,Z3735,(R Z5522 u100 100)⟩,⟨⟨(R u20 Z971 20),(R Z7532 u95 95),(R u20 Z971 20),(R u20 Z971 20)⟩,Z2185,Z4308,(R (R (R Z5684 u100 100) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u1 Z44 1),Z6734,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1288,(R u57 Z2945 57),(R Z5027 u107 107)⟩,⟨⟨(R u71 Z363 71),Z6897,(R u71 Z363 71),(R u71 Z363 71)⟩,(R u126 Z1545 126),Z3470,(R Z5373 u107 107)⟩,⟨⟨Z683,Z7255,Z683,Z683⟩,(R u40 Z1836 40),Z3806,Z5575⟩,⟨⟨(R u20 Z990 20),Z7605,(R u20 Z990 20),(R u20 Z990 20)⟩,(R (R (R Z2318 u46 46) u47 47) u61 61),(R Z4424 u100 100),(R Z5750 u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z6773,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1347,(R u57 Z3022 57),(R Z5235 u100 100)⟩,⟨⟨Z457,Z6964,Z457,Z457⟩,(R (R Z1658 u80 80) u128 128),Z3568,Z5432⟩,⟨⟨(R u1 Z823 1),Z7356,(R u1 Z823 1),(R u1 Z823 1)⟩,Z1968,Z3863,(R Z5605 u120 120)⟩,⟨⟨Z1079,Z7741,Z1079,Z1079⟩,(R u121 (R u115 Z2547 115) 121),(R Z4508 u100 100),(R (R Z5825 u109 109) u120 120)⟩⟩,⟨⟨⟨Z247,(R Z6809 u95 95),Z247,Z247⟩,(R u20 Z1405 20),(R u64 (R u62 Z3279 62) 64),Z5275⟩,⟨⟨(R Z514 u12 12),Z7058,(R Z514 u12 12),(R Z514 u12 12)⟩,Z1724,Z3672,(R (R Z5478 u107 107) u120 120)⟩,⟨⟨Z895,(R Z7477 u80 80),Z895,Z895⟩,(R u57 Z2095 57),Z4114,(R Z5630 u109 109)⟩,⟨(R Z1126 u118 118),Z2610,(R Z4715 u117 117),Z6022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z6716 u80 80),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u57 Z1242 57),(R u20 Z2686 20),(R Z4982 u107 107)⟩,⟨⟨(R u71 Z319 71),(R Z6849 u95 95),(R u71 Z319 71),(R u71 Z319 71)⟩,(R (R Z1496 u95 95) u125 125),Z3424,(R Z5343 u107 107)⟩,⟨⟨(R (R Z647 u79 79) u109 109),Z7154,(R (R Z647 u79 79) u109 109),(R (R Z647 u79 79) u109 109)⟩,(R Z1788 u51 51),Z3741,(R (R Z5528 u100 100) u117 117)⟩,⟨⟨(R u20 Z976 20),Z7548,(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z2210 u47 47),(R Z4359 u120 120),(R (R (R Z5702 u100 100) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u65 Z65 65),Z6740,(R u65 Z65 65),(R u65 Z65 65)⟩,(R (R Z1313 u30 30) u58 58),(R u121 Z2951 121),Z5045⟩,⟨⟨(R u1 Z398 1),Z6920,(R u1 Z398 1),(R u1 Z398 1)⟩,Z1555,Z3510,(R Z5388 u107 107)⟩,⟨⟨(R Z701 u80 80),(R Z7294 u80 80),(R Z701 u80 80),(R Z701 u80 80)⟩,Z1876,Z3830,(R Z5587 u100 100)⟩,⟨⟨Z1032,Z7636,Z1032,Z1032⟩,(R u126 (R u112 Z2388 112) 126),(R Z4460 u120 120),(R Z5766 u109 109)⟩⟩,⟨⟨⟨(R Z163 u12 12),(R Z6783 u80 80),(R Z163 u12 12),(R Z163 u12 12)⟩,(R (R Z1389 u95 95) u123 123),(R u64 Z3089 64),Z5241⟩,⟨⟨(R Z462 u12 12),Z6980,(R Z462 u12 12),(R Z462 u12 12)⟩,(R u65 Z1692 65),Z3591,(R Z5440 u120 120)⟩,⟨⟨(R u65 Z847 65),(R Z7404 u80 80),(R u65 Z847 65),(R u65 Z847 65)⟩,(R Z1975 u118 118),Z3875,Z5611⟩,⟨⟨(R (R Z1100 u30 30) u54 54),Z7757,(R (R Z1100 u30 30) u54 54),(R (R Z1100 u30 30) u54 54)⟩,Z2570,(R Z4580 u120 120),(R (R Z5835 u109 109) u120 120)⟩⟩,⟨⟨⟨Z269,Z6814,Z269,Z269⟩,Z1421,Z3337,Z5301⟩,⟨⟨(R u76 Z574 76),(R Z7068 u80 80),(R u76 Z574 76),(R u76 Z574 76)⟩,Z1735,Z3691,(R Z5486 u109 109)⟩,⟨⟨Z908,Z7494,Z908,Z908⟩,Z2136,(R Z4243 u120 120),(R (R Z5647 u117 117) u120 120)⟩,⟨(R u7 Z1137 7),(R u119 (R u115 Z2646 115) 119),(R Z4724 u120 120),(R Z6322 u80 80)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z6442,(R u1 Z18 1),(R u1 Z18 1)⟩,(R u20 Z1193 20),(R (R u115 Z2663 115) u123 123),(R Z4944 u109 109)⟩,⟨⟨Z289,Z6831,Z289,Z289⟩,(R u76 Z1430 76),Z3375,(R Z5318 u107 107)⟩,⟨⟨(R u76 Z587 76),(R Z7080 u80 80),(R u76 Z587 76),(R u76 Z587 76)⟩,Z1756,Z3712,(R Z5506 u120 120)⟩,⟨⟨(R Z913 u84 84),Z7512,(R Z913 u84 84),(R Z913 u84 84)⟩,(R (R Z2162 u46 46) u58 58),Z4262,(R (R Z5663 u100 100) u107 107)⟩⟩,⟨⟨⟨(R u65 Z34 65),Z6721,(R u65 Z34 65),(R u65 Z34 65)⟩,(R u121 Z1271 121),(R (R (R Z2743 u54 54) u55 55) u61 61),(R (R Z4993 u100 100) u107 107)⟩,⟨⟨(R u40 (R u7 Z338 7) 40),Z6865,(R u40 (R u7 Z338 7) 40),(R u40 (R u7 Z338 7) 40)⟩,(R u126 Z1533 126),Z3451,Z5350⟩,⟨⟨Z653,Z7205,Z653,Z653⟩,(R u40 Z1825 40),Z3778,Z5540⟩,⟨⟨(R u20 Z982 20),Z7581,(R u20 Z982 20),(R u20 Z982 20)⟩,Z2250,(R Z4388 u107 107),(R (R Z5722 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z6753,(R u65 Z71 65),(R u65 Z71 65)⟩,Z1331,(R u121 Z2963 121),(R Z5205 u120 120)⟩,⟨⟨(R u65 Z427 65),(R Z6933 u80 80),(R u65 Z427 65),(R u65 Z427 65)⟩,Z1614,Z3528,(R (R Z5412 u117 117) u120 120)⟩,⟨⟨(R u7 Z722 7),Z7318,(R u7 Z722 7),(R u7 Z722 7)⟩,Z1924,Z3841,(R (R Z5594 u100 100) u117 117)⟩,⟨⟨(R Z1070 u87 87),Z7695,(R Z1070 u87 87),(R Z1070 u87 87)⟩,(R u112 (R u111 Z2481 111) 112),(R (R Z4480 u100 100) u107 107),(R (R (R Z5793 u107 107) u109 109) u120 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z205 1) 7),Z6794,(R u7 (R u1 Z205 1) 7),(R u7 (R u1 Z205 1) 7)⟩,Z1394,(R (R Z3120 u123 123) u128 128),(R (R Z5249 u100 100) u107 107)⟩,⟨⟨(R u76 Z478 76),Z6999,(R u76 Z478 76),(R u76 Z478 76)⟩,(R u65 Z1701 65),Z3613,(R Z5452 u100 100)⟩,⟨⟨Z859,(R Z7446 u80 80),Z859,Z859⟩,(R u40 Z2042 40),(R Z4076 u100 100),(R Z5619 u107 107)⟩,⟨⟨Z1108,Z7799,Z1108,Z1108⟩,(R (R Z2585 u54 54) u58 58),(R (R Z4639 u109 109) u120 120),Z5954⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z6602,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1222,(R u20 Z2679 20),(R Z4957 u107 107)⟩,⟨⟨Z295,Z6837,Z295,Z295⟩,(R Z1442 u84 84),Z3382,Z5325⟩,⟨⟨(R (R u76 Z594 76) u80 80),Z7121,(R (R u76 Z594 76) u80 80),(R (R u76 Z594 76) u80 80)⟩,(R Z1760 u100 100),Z3719,Z5515⟩,⟨⟨(R u20 Z922 20),Z7520,(R u20 Z922 20),(R u20 Z922 20)⟩,Z2173,(R Z4303 u120 120),(R (R (R Z5676 u100 100) u107 107) u117 117)⟩⟩,⟨⟨⟨(R u1 Z39 1),Z6729,(R u1 Z39 1),(R u1 Z39 1)⟩,(R u121 Z1279 121),(R u57 Z2939 57),(R Z5018 u120 120)⟩,⟨⟨(R u40 (R u7 Z343 7) 40),Z6888,(R u40 (R u7 Z343 7) 40),(R u40 (R u7 Z343 7) 40)⟩,(R u126 Z1541 126),Z3456,(R Z5361 u100 100)⟩,⟨⟨(R (R Z675 u30 30) u46 46),Z7246,(R (R Z675 u30 30) u46 46),(R (R Z675 u30 30) u46 46)⟩,(R u40 Z1831 40),Z3801,(R Z5557 u107 107)⟩,⟨⟨(R u20 Z986 20),Z7595,(R u20 Z986 20),(R u20 Z986 20)⟩,(R u76 Z2284 76),Z4415,Z5741⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z6762,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1339,(R u126 (R u121 Z2997 121) 126),Z5220⟩,⟨⟨Z440,(R Z6944 u80 80),Z440,Z440⟩,(R (R (R Z1655 u80 80) u95 95) u128 128),Z3563,(R Z5428 u120 120)⟩,⟨⟨(R (R Z783 u12 12) u48 48),Z7341,(R (R Z783 u12 12) u48 48),(R (R Z783 u12 12) u48 48)⟩,(R (R Z1949 u46 46) u54 54),Z3860,(R Z5599 u107 107)⟩,⟨⟨(R (R Z1075 u87 87) u117 117),Z7716,(R (R Z1075 u87 87) u117 117),(R (R Z1075 u87 87) u117 117)⟩,(R u121 (R u115 Z2535 115) 121),(R (R Z4504 u100 100) u120 120),(R (R (R Z5811 u107 107) u117 117) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z231 65) 71),Z6804,(R u71 (R u65 Z231 65) 71),(R u71 (R u65 Z231 65) 71)⟩,(R u20 Z1399 20),(R (R u126 (R (R Z3210 u118 118) u125 125) 126) u128 128),Z5266⟩,⟨⟨(R u76 Z482 76),Z7051,(R u76 Z482 76),(R u76 Z482 76)⟩,Z1713,Z3642,(R Z5470 u120 120)⟩,⟨⟨(R u20 Z877 20),(R Z7461 u80 80),(R u20 Z877 20),(R u20 Z877 20)⟩,Z2083,(R Z4091 u109 109),(R Z5626 u109 109)⟩,⟨Z1119,Z2602,(R Z4684 u120 120),Z5986⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z6694,(R u65 Z26 65),(R u65 Z26 65)⟩,(R (R (R Z1233 u84 84) u87 87) u120 120),Z2683,(R Z4976 u120 120)⟩,⟨⟨(R u7 Z304 7),Z6842,(R u7 Z304 7),(R u7 Z304 7)⟩,(R (R Z1472 u30 30) u61 61),Z3413,(R Z5340 u100 100)⟩,⟨⟨Z599,Z7135,Z599,Z599⟩,(R Z1764 u100 100),Z3737,(R (R Z5523 u100 100) u107 107)⟩,⟨⟨(R u20 Z972 20),Z7539,(R u20 Z972 20),(R u20 Z972 20)⟩,Z2187,Z4318,(R (R Z5685 u100 100) u109 109)⟩⟩,⟨⟨⟨(R u65 Z62 65),Z6735,(R u65 Z62 65),(R u65 Z62 65)⟩,(R (R Z1310 u30 30) u58 58),(R u57 Z2946 57),(R (R Z5033 u109 109) u120 120)⟩,⟨⟨(R u71 Z366 71),Z6915,(R u71 Z366 71),(R u71 Z366 71)⟩,(R u126 Z1546 126),Z3471,(R Z5379 u120 120)⟩,⟨⟨Z686,Z7265,Z686,Z686⟩,(R u40 Z1837 40),Z3808,(R (R Z5581 u117 117) u120 120)⟩,⟨⟨(R u20 Z992 20),Z7616,(R u20 Z992 20),(R u20 Z992 20)⟩,(R (R (R Z2319 u46 46) u47 47) u61 61),Z4431,(R (R Z5758 u107 107) u120 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z6779 u80 80),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1358,(R u57 Z3034 57),Z5237⟩,⟨⟨Z459,Z6971,Z459,Z459⟩,(R u1 Z1663 1),Z3569,Z5433⟩,⟨⟨(R u65 Z840 65),Z7360,(R u65 Z840 65),(R u65 Z840 65)⟩,(R (R Z1971 u104 104) u118 118),Z3864,Z5606⟩,⟨⟨Z1082,Z7746,Z1082,Z1082⟩,(R u121 (R u115 Z2548 115) 121),Z4547,(R Z5826 u109 109)⟩⟩,⟨⟨⟨Z262,Z6810,Z262,Z262⟩,Z1407,Z3317,(R (R Z5282 u107 107) u120 120)⟩,⟨⟨(R Z515 u12 12),Z7061,(R Z515 u12 12),(R Z515 u12 12)⟩,Z1726,Z3675,(R Z5479 u107 107)⟩,⟨⟨Z897,(R Z7484 u80 80),Z897,Z897⟩,(R u121 Z2117 121),Z4116,(R Z5639 u117 117)⟩,⟨(R Z1127 u118 118),(R Z2611 u118 118),(R Z4716 u117 117),Z6058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z6717,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u57 Z1248 57),(R u115 Z2694 115),Z4985⟩,⟨⟨(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),Z6856,(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103),(R (R (R (R u71 Z333 71) u79 79) u87 87) u103 103)⟩,(R (R Z1497 u95 95) u125 125),Z3425,(R Z5344 u109 109)⟩,⟨⟨(R (R Z649 u79 79) u109 109),Z7156,(R (R Z649 u79 79) u109 109),(R (R Z649 u79 79) u109 109)⟩,(R (R (R Z1813 u100 100) u103 103) u107 107),Z3756,(R (R Z5529 u100 100) u120 120)⟩,⟨⟨(R u20 Z977 20),Z7550,(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z2212 u47 47),Z4362,(R (R Z5703 u100 100) u117 117)⟩⟩,⟨⟨⟨(R u65 Z67 65),Z6741,(R u65 Z67 65),(R u65 Z67 65)⟩,(R (R Z1314 u30 30) u58 58),(R u121 Z2952 121),(R (R Z5051 u117 117) u120 120)⟩,⟨⟨(R u65 Z418 65),Z6922,(R u65 Z418 65),(R u65 Z418 65)⟩,Z1556,Z3512,(R (R Z5394 u109 109) u120 120)⟩,⟨⟨(R Z702 u80 80),(R Z7297 u80 80),(R Z702 u80 80),(R Z702 u80 80)⟩,Z1879,Z3833,(R Z5588 u100 100)⟩,⟨⟨Z1038,Z7637,Z1038,Z1038⟩,(R u126 (R u112 Z2390 112) 126),Z4462,Z5777⟩⟩,⟨⟨⟨(R u76 Z178 76),(R Z6785 u80 80),(R u76 Z178 76),(R u76 Z178 76)⟩,(R (R Z1390 u95 95) u123 123),(R Z3095 u58 58),(R Z5243 u117 117)⟩,⟨⟨(R Z464 u12 12),Z6985,(R Z464 u12 12),(R Z464 u12 12)⟩,(R u65 Z1694 65),Z3594,Z5441⟩,⟨⟨(R u65 Z849 65),(R Z7409 u80 80),(R u65 Z849 65),(R u65 Z849 65)⟩,(R (R Z1976 u104 104) u118 118),Z3881,(R Z5613 u117 117)⟩,⟨⟨(R (R Z1101 u30 30) u54 54),Z7764,(R (R Z1101 u30 30) u54 54),(R (R Z1101 u30 30) u54 54)⟩,Z2576,Z4583,(R (R Z5857 u117 117) u120 120)⟩⟩,⟨⟨⟨Z270,Z6816,Z270,Z270⟩,(R u76 Z1423 76),Z3341,(R (R Z5307 u117 117) u120 120)⟩,⟨⟨(R u76 Z580 76),(R Z7069 u80 80),(R u76 Z580 76),(R u76 Z580 76)⟩,Z1743,Z3696,(R Z5496 u120 120)⟩,⟨⟨Z909,Z7497,Z909,Z909⟩,Z2151,(R Z4244 u120 120),(R Z5648 u117 117)⟩,⟨(R u7 Z1141 7),(R u115 Z2649 115),(R Z4934 u120 120),Z6358⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p16833 ok16833)
